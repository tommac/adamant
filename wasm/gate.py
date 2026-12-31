#!/usr/bin/env python3
"""Refuse the browser port and Parley when a privileged action can be reached without the kernel's decision.

  gate.py            check the sources, print what was proven

Each function in ACTIONS must state the precondition given there (the rules are in authority.bfc).
BAIFAI's strict gate (build-total) must then prove, for every function with a precondition and
every caller of one, that each such call meets it: authz allowed this caller this operation, or
the function requires the same of its own caller. It also proves what authz, az and az_if
promise: their status is the decision for the operation and the caller they were given.

The strict gate does not accept the port as a whole: its byte helpers are not proven total.
So each function is proven in a module of its own, made from the sources:
  - the function itself, unchanged except that bytes, strings and lists become numbers whose
    value is unknown;
  - the rules, unchanged, over a decision whose value is unknown;
  - every other function it calls, reduced to its types, precondition and promise. The body
    calls itself, which keeps the prover from using anything else about the result.
A value that is unknown here can only make a proof fail, never pass. tests/authorization.py
checks that, and that removing a check is refused.

Three things are read off the text instead: the wording of the preconditions and rules, that a
caller value is read from the state and never made up, and that nothing in ONLY is called from
elsewhere.

Shown: no call reaches an action without its decision. Not shown: that the helpers are free of
traps, or that a caller value was read before the request changed anything.
Python only rewrites text and checks results here.
"""
from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

import build

# What the operator requires of each action, by the rules of authority.bfc.
FLAG = "(== (@may_if {} {} {}) 200)"
ACTIONS = {
    "draft_store": ["(@drafts $3 $5 $6)", "(@reaches $6 1 $1)", "(@writes_to $0 $6 1 $1)"],
    "draft_drop": ["(@allowed 12 $3 $4)", "(@owns $1 $4)"],
    "draft_publish": ["(@commits $2 $3)", "(@publishes $2 $3)", "(@owns $1 $3)"],
    "commit_bank": ["(@commits $2 $3)"],
    "snap_create": ["(@allowed 13 $1 $2)"],
    "snap_restore": ["(@allowed 14 $2 $3)"],
    "kv_tx": ["(@allowed 16 $5 $6)", "(@reaches $6 2 $1)", "(@writes_to $0 $6 2 $1)"],
    "rec_stage": ["(@allowed 16 $5 $6)", "(@reaches $6 2 $1)", "(@writes_to $0 $6 2 $1)"],
    "svc_deploy": ["(@allowed 17 $9 $10)", *(FLAG.format(op, flag, "$10") for op, flag in ((53, "$4"), (53, "(@keeps_state $2)"), (54, "$5"), (15, "$6"), (16, "$7")))],
    "svc_run": ["(@runs $3 $4)"],
    "evaluate": ["(@allowed 23 $3 $4)"],
    "svc_probe": ["(@allowed 23 $2 $3)"],
    "svc_keep": ["(@runs $4 $5)"],
    "t_serve": ["(@allowed 24 $4 $5)"],
    "serve_ask": ["(@allowed 24 $4 $5)"],
    "serve_keep": ["(@allowed 24 $7 $8)"],
    "serve_put": ["(@allowed 24 $3 $4)"],
    "serve_commit": ["(@allowed 24 $1 $2)"],
    "rcpu": ["(@allowed 23 $2 $3)", FLAG.format(15, "(.6 $1)", "$3"), FLAG.format(16, "(.7 $1)", "$3")],
    "config_do": ["(@allowed 10 $7 $8)", FLAG.format(32, "$3", "$8"), FLAG.format(38, "$4", "$8")],
    "rotate": ["(@allowed 37 $3 $4)"],
    "power_set": ["(@allowed 20 $4 $5)", FLAG.format(32, "(> $2 0)", "$5"), FLAG.format(55, "(> $3 0)", "$5")],
    "t_fw": ["(@allowed 18 $3 $4)", FLAG.format(32, "$2", "$4")],
    "t_cert": ["(@allowed 26 $3 $4)", FLAG.format(32, "$2", "$4")],
    "attest": ["(@allowed 33 $2 $3)"],
    "t_p256": ["(@allowed 34 $2 $3)"],
    "t_mint": ["(@makes $2 $3)"],
    "t_task": ["(@makes $6 $7)"],
    "t_give": ["(@makes $2 $3)"],
    "t_revoke": ["(@allowed 36 $1 $2)"],
    "task_add": ["(@makes $6 $7)", "(== (@admits $0 $1 $2 $7) 200)", "(@affords $0 (.2 $7) $4)", "(@terms_fit $0 (.2 $7) $1 $5)"],
    "task_give": ["(@makes $4 $5)", "(@feeds $5 $1 (@lin $0))", "(@pays $0 (.2 $5) $2)"],
    "task_end": ["(@makes $3 $4)", "(@governs $4 $1 (@lin $0))"],
    "tasks_end": ["(@allowed 36 $1 $2)"],
    "t_revoke_cap": ["(@makes $2 $3)"],
    "t_caps": ["(@makes $1 $2)"],
    "t_journal": ["(@allowed 35 $2 $3)"],
    # An entry of the journal charges the task that it names, which has to have that much left.
    "jot": ["(@pays $0 $1 $4)"],
    "jot_gift": ["(@affords $0 $1 $3)"],
    "jot_give": ["(@pays $0 $1 $3)"],
    "jot_hold": ["(@pays $0 $1 $3)"],
    # No order without its amount reserved, for a recipient that the maker's place names, as often as the task said its id.
    "order_place": ["(@allowed 33 $7 $8)", "(== (@orders_to $0 $8 $1 $2 $4 $5) 200)", "(@pays $0 (.2 $8) (@ord_cost $0 $4))", "(@unplaced $0 (.2 $8) $6)"],
    "ord_sign": ["(@allowed 33 $2 $3)"],
    "ord_reply": ["(@allowed 33 $3 $4)"],
    "t_place": ["(@allowed 33 $6 $7)"],
    "order_heard": ["(@allowed 33 $6 $7)", "(@receipt_good $0 $1 $2 $3 $4)"],
    "order_said": ["(@allowed 35 $5 $6)", "(@decides $0 $1 $2 $3 $6)"],
    # What a task has besides its rights is for itself and for those above it. Whoever works in its branch acts with its rights, on a copy.
    "t_work": ["(@allowed 60 $2 $3)"],
    "br_as": ["(@tends $0 $1 $2)"],
    "br_view": ["(@tends $0 $1 $3)"],
    "br_call": ["(@br_is $0 $1)", "(@tends $0 $1 $5)"],
    "br_asked": ["(@br_is $0 (.2 (@asker $0)))"],
    "br_keep": ["(@tends $0 $1 $7)"],
    "br_store": ["(@tends $0 $1 $7)", "(@br_is $0 $1)", "(@pays $0 $1 $5)"],
    "br_plan": ["(@tends $0 $3 $6)", "(== (.2 $2) $3)", "(== (@plan_status $1 $2 $4 $5) 200)", "(@pays $0 $3 (@plan_cost (@br_items $0 $3) $4 $5))"],
    "br_open": ["(@makes $2 $3)", "(@feeds $3 $1 (@lin $0))"],
    "t_changes": ["(@tends $0 $1 $2)"],
    "t_resume": ["(@tends $0 $1 $2)"],
    "t_events": ["(@tends $0 $1 $3)"],
    "checked": ["(@tends $0 $1 $2)"],
    "receipt_of": ["(@tends $0 $1 $3)"],
    "goal_give": ["(@goals $3 $4)"],
    "goal_set": ["(@feeds $4 $1 (@lin $0))", "(@pays $0 (.2 $4) (@goal_cost $0 $2))"],
    "checkpoint_set": ["(@allowed 60 $4 $5)", "(@tends $0 (.2 $5) $5)", "(@pays $0 (.2 $5) $3)"],
    "task_hand": ["(@allowed 60 $2 $3)", "(@tends $0 $1 $3)", "(> (@next_seal $0 $1) 0)", "(@pays $0 (.2 $3) (@hand_cost $0))"],
    # Published is exactly what was checked, by somebody above it who could write every name of it, while its checks pass.
    "adopt_do": ["(@allowed 11 $4 $5)", "(@adoptable $0 $1 $2 $3 $5)", "(== (@barred (@br_items $0 $1) 0 $0 $5) -1)", "(@tends $0 $1 $5)", "(@meets $0 $1 $5)"],
    "adopt_store": ["(@allowed 11 $4 $5)"],
    # The workbench works for whoever pays for its time first; a branch and what it has passed are for its task and those above it.
    "t_code": ["(@allowed 61 $2 $3)"],
    "job_put": ["(@pays $0 (.2 $7) (@job_cost $3))"],
    # What was compiled goes into force with a commit of the caller, who can write every file of it, and only what has passed.
    "pub_put": ["(== (@may 8 $3) 200)"],
    "pub_walk": ["(== (@may 8 $5) 200)", "(== (@may 11 $5) 200)", "(@may_mods $0 $5 $2 0)"],
    "pub_do": ["(== (@may 8 $5) 200)", "(== (@may 11 $5) 200)", "(@may_mods $0 $5 $2 0)", "(== (.0 (@pub_state $0 $1 $2 $3 $5)) 1)"],
    # Other machines. Nothing goes to one without the operator's word for it and for all that is in it, and before it is paid for. Only a text that an admitted
    # machine signed does anything, and only what its place in the rules allows. A value counts once the workbench here has found that it keeps the promise.
    "t_node": ["(== (@may $2 $3) 200)"],
    "nd_sign": ["(@allowed 62 $2 $3)"],
    "nd_set": ["(@allowed 63 $4 $5)", "(@pays $0 (.2 $5) (@nd_cost $0))"],
    "wk_give": ["(@allowed 62 $7 $8)", "(== (@nd_takes $0 $2 (.6 $1) (.5 $1)) 200)", "(@pays $0 (.2 $8) (@wk_cost $0 (.6 $1) (.3 $1)))"],
    "t_do": ["(@allowed 62 $5 $6)", "(@nd_from $0 $2 $1 $3)"],
    "wk_do": ["(@allowed 62 $6 $7)", "(@nd_from $0 $2 $1 $3)", "(== (@nd_admits $0 $1 $2) 200)"],
    "t_stop": ["(@allowed 62 $4 $5)", "(@nd_from $0 $2 $1 $3)"],
    "t_answer": ["(@allowed 62 $4 $5)", "(@nd_from $0 $2 $1 $3)"],
    "wk_take": ["(== (@wk_verdict $0 $1 $2) 200)"],
    "wk_done": ["(@wk_fine $0 $1)"],
    # Messages: from the caller only, to somebody who may be written to and has room, and paid for; from another machine only what it signed for a recipient that listens.
    "t_mail": ["(@allowed 60 $3 $4)"],
    "ml_send": ["(@allowed 60 $4 $5)", "(@tends_too $0 (.2 $5) $5)", "(@ml_open $0 $2 $3 $5)", "(@pays $0 (.2 $5) (@ml_bill $0 $1 $2))"],
    "ml_listen": ["(@allowed 60 $4 $5)", "(@tends_too $0 (.2 $5) $5)", "(@pays $0 (.2 $5) (@ml_cost $0 0))"],
    "far_send": ["(@allowed 62 $4 $5)", "(== (@nd_role (@paps $0) $2 4) 1)", "(@pays $0 (.2 $5) (@ml_cost $0 (@ml_size $1)))"],
    "t_letter": ["(@allowed 62 $4 $5)", "(@nd_from $0 $2 $1 $3)"],
    "far_put": ["(@allowed 62 $4 $5)", "(@nd_from $0 $2 $1 $3)", "(@far_new $0 $1 $2)", "(@pays $0 (.2 $5) (@ml_cost $0 (bytes_len $1)))"],
    "t_heard": ["(@allowed 62 $4 $5)", "(@nd_from $0 $2 $1 $3)"],
    "code_state": ["(@tends $0 $1 $2)"],
    "code_ask": ["(@tends $0 $1 $2)"],
    "adopt_accs": ["(@tends $0 $1 $2)"],
}
# The rules themselves. The last ones accept one of several operations; the number behind one of `drafts` is what else has to hold.
OPERATIONS = {"commits": (11, 13, 14, 32, 37), "publishes": (11, 32), "runs": (24, 51, 52), "makes": (35, 64)}
DRAFTS = {8: 0, 9: 1, 39: 0}
RULES = {
    "renews": "(if $0 (== (@may 58 $1) 200) false)",
    "decision": "(@authz_decide (@authz_row $0) (.0 $1) (.1 $1))",
    "may": "(bits (@decision $0 $1) 0 16)",
    "may_if": "(sel $1 (@may $0 $2) 200)",
    "allowed": "(& (== $1 $0) (== (@may $1 $2) 200))",
    "owns": "(== (@may_if 55 (!= $0 (.2 $1)) $1) 200)",
    "reaches": "(if (== (.3 $0) 0) true (@within $0 $1 $2))",
    "governs": "(@lin_under $2 $1 (.2 $0))",
    "feeds": "(if (@governs $0 $1 $2) (if (== (.2 $0) 1) true (== (@ld64 $2 (w+ (@lin_at $2 $1 0) 8)) (.2 $0))) false)",
    "admits": "(if (@task_place (.2 $3) (@lin_stay (@lin $0) 0 0)) (@task_admit (.0 $3) $1 (@r $0 968) $2 (.2 $3) (w+ (@r $0 16) 1) (@lin_of $0 (.2 $3) 40) (@lin_stay (@lin $0) 0 0)) 507)",
    "pays": "(== (@lacks $0 $1 $2 0) -1)",
    "affords": "(== (@lacks $0 $1 $2 1) -1)",
    "goals": "(if (@makes $0 $1) true (@allowed 60 $0 $1))",
    "terms_fit": "(if (@under (@lin_says $0 $1 352) (@lin_text $3 0)) (@orders_fit $0 $1 $2 $3) false)",
    "under": "(let ((h (> (bytes_len $1) 0))) (@term_under (if (> (bytes_len $0) 0) 1 0) (if h 1 0) (if (if h (@paths_in $0 $1 0) false) 1 0)))",
    "writes_to": "(if (< (.2 $1) 16) true (@in_write (@lin_says $0 (.2 $1) 352) $2 $3))",
    "orders_to": "(@order_admit $4 (@lin_of $0 (.2 $1) 608) (@uptime $0) $5 (@lin_of $0 (.2 $1) 32) (if (@recipient $0 (.2 $1) $2 $3) 1 0))",
    "recipient": "(let ((w (@lin_says $0 $1 480))) (if (| (== (bytes_len w) 0) (| (== (bytes_len $3) 0) (> (bytes_len $3) 128))) false "
                 "(if (@in_write w 2 $2) (if (@utf8_ok $3 0) (== (@rec_said $0 $2) $3) false) false)))",
    "plan_status": "(@orders_to $0 $1 (.2 $2) $3 (.3 $2) (@order_until $0 (.5 $2) $1))",
    "unplaced": "(if (! (@keeps_orders)) false (if (>= (@ord_id (@ods $0) $1 $2 8) 0) false (< (bytes_len (@ord_room (@ods $0) (@lin $0))) 32776)))",
    "ord_open": "(let ((t (@ods $0)) (o (@ord_at t $1 8))) (if (< o 0) false (if (== (@order_next (@ld64 t (w+ o 24)) $2 1) 0) false "
                "(if (>= (@hold_rest (@ld64 t (w+ o 40)) $3) 0) (| (== $2 2) (== $3 0)) false))))",
    "receipt_good": "(if (@ord_open $0 $1 $2 $3) (let ((t (@ods $0)) (o (@ord_at t $1 8)) (w (@sl t o (w+ o 512)))) "
                    "(@ed_ok (@rcpt_key (@lin_text w 136)) $4 (@rcpt_msg (@rcpt_text (@ord_text $0 w) $2 $3)))) false)",
    "tends": "(if (== $1 (.2 $2)) (>= (@lin_at (@lin $0) $1 0) 0) (@governs $2 $1 (@lin $0)))",
    "above": "(if (== $1 (.2 $2)) false (@governs $2 $1 (@lin $0)))",
    "br_is": "(if (< $1 16) false (== (@lin_of $0 $1 688) 1))",
    "br_word": "(let ((w (@r $0 960))) (if (if (@in_copy $0) false (@br_is $0 (@r $0 976))) (band w -4278255616) w))",
    "in_copy": "(== (@r $0 32) 3)",
    "adoptable": "(== (@adopt_no $0 $1 $2 $3 $4) 200)",
    "adopt_no": "(@adopt_admit (@br_gen $0 $1) (@r $0 288) (if (== $3 (@br_gen $0 $1)) $2 -1) (@br_ver $0 $1) (if (@above $0 $1 $4) 1 0) (if (@br_is $0 $1) 1 0))",
    "meets": "(if (@tends $0 $1 $2) (.0 (@checked $0 $1 $2)) false)",
    "may_write": "(if (== (@may 16 $2) 200) (& (@reaches $2 2 $1) (@writes_to $0 $2 2 $1)) false)",
    "may_file": "(if (== (@may (if (== $2 1) 9 8) $3) 200) (& (@reaches $3 1 $1) (@writes_to $0 $3 1 $1)) false)",
    "tends_too": "(if (< $1 16) (== (.2 $2) 1) (@tends $0 $1 $2))",
    "nd_from": "(if (< $1 0) false (@ed_ok (@nd_key (@paps $0) $1) $3 (@nd_msg $2)))",
    "nd_takes": "(let ((p (@paps $0)) (im (@nd_image $0))) (if (| (< $1 0) (== (@nd_now $0) 0)) 403 (@place_admit (@nd_role p $1 1) (@nd_is (if (== im (@zeros 32)) false (== im (@sl (@pap_text p $1) 32 64)))) "
                "(@nd_is (@data_all (@nd_file p $1 \"data\") $3 0)) $2 (@pap_num p $1 1) (.0 (@wk_open p (@nd_key p $1) 0 (@nd_now $0) 0 (tup 0 0))) (@pap_num p $1 2))))",
    "nd_admits": "(let ((p (@paps $0)) (im (@nd_image $0))) (@work_admit (@nd_role p $2 2) 1 (@nd_is (== (@nd_hex $1 \"to\") (@nd_me $0))) (@nd_is (if (== im (@zeros 32)) false (== im (@nd_hex $1 \"image\")))) "
                 "(@nd_now $0) (@nd_num $1 \"until\") (@nd_num $1 \"ms\") (@pap_num p $2 1)))",
    "wk_verdict": "(let ((p (@paps $0)) (at (@wk_at p (@nd_num $1 \"number\") 0)) (mine (if (< at 0) false (== (@wk_sha p at 0) (@nd_key p $2)))) (same (& (== (@nd_hex $1 \"work\") (@wk_sha p at 4)) (== (@nd_hex $1 \"image\") (@wk_sha p at 3))))) "
                  "(@result_admit (if (< at 0) 0 (@wk_state p at)) (@wk_gen p at) (@nd_num $1 \"generation\") (@nd_is mine) (@nd_is same) (@nd_now $0) (@pap_num p at 2)))",
    "wk_fine": "(if (& (== (@ld64 (@paps $0) (w+ $1 16)) 8) (== (@wk_state (@paps $0) $1) 2)) (== (@ans_file (@wk_seen $0 $1) \"valid\") (@s \"true\")) false)",
    "decides": "(if (@ord_open $0 $1 $2 $3) (== (.2 $4) 1) false)",
    "drafts": "(case $1 " + " ".join(f"({n} (& (== $0 {removes}) (== (@may $1 $2) 200)))" for n, removes in DRAFTS.items()) + " (_ false))",
} | {name: "(case $0 " + " ".join(f"({n} (== (@may $0 $1) 200))" for n in ops) + " (_ false))" for name, ops in OPERATIONS.items()}
# These too say what they have to say, word for word, but no proof looks into them: which module may run or be linked, and who may change what one has to be.
WORDS = {
    "acc_has": "(if (| (>= $3 (bytes_len $0)) (== (bytes_len $2) 0)) false (if (if (== (@acc_name $0 $3) $1) (== (@sl $0 (w+ $3 96) (w+ $3 128)) (@sha256 $2)) false) true (@acc_has $0 $1 $2 (@pap_end $0 $3))))",
    "spec_free": "(let ((r (@acc_at (@paps $0) (@spec_name $2) 0 -1))) (if (< r 0) (| (< (list_len (@acc_all (@paps $0) 0 (list_new Bytes))) 32) (== (@lin_of $0 $1 8) 1)) (| (== $2 (@acc_spec (@paps $0) r)) (== (@lin_of $0 $1 8) 1))))",
    "code_run": '(let ((g (@made_of (@code_good $0 $1 $3) $2 0)) (v (@code_seen $1 (@code_path $2 ".bf")))) (if (> (bytes_len g) 0) g (if (@acc_has (@paps $0) $2 v 0) v b"")))',
    "may_mods": '(if (>= $3 (list_len $2)) true (if (@may_file $0 (@code_path (@nth $2 $3) ".bfc") 0 $1) (@may_mods $0 $1 $2 (+ $3 1)) false))',
    "keeps_state": '(== $0 8)',
    "handler_is": '(if (== $1 8) (if (@has_bench) (>= (@acc_by (@paps $0) $2 0) 0) false) (== (@handler_sha $0 $1) $2))',
    "acc_by": '(if (>= $2 (bytes_len $0)) -1 (if (if (if (== (@ld64 $0 (w+ $2 16)) 5) (== (@sl $0 (w+ $2 96) (w+ $2 128)) $1) false) (== (@acc_at $0 (@acc_name $0 $2) 0 -1) $2) false) $2 (@acc_by $0 $1 (@pap_end $0 $2))))',
    "ml_reach": "(if (== $1 $2) false (if (== $2 1) true (if (< (@lin_at (@lin $0) $2 0) 0) false (| (== $1 1) (== (@wk_root $0 $1) (@wk_root $0 $2))))))",
    "ml_verdict": "(let ((s (@ml_stream (@paps $0) $1 $2 $3))) (@mail_admit (.0 s) (if (== $4 0) (w+ (.0 s) 1) $4) $5 (@ml_wait (@paps $0) $1 $2 $3 (@uptime $0) 0 0) (.1 s)))",
    "ml_open": "(== (.0 (@ml_all $0 $1 (@jws $1 1) 0 $2 $3)) 200)",
    "ml_bill": "(@ml_cost $0 (w* (@arr_count $2 (@jws $2 1) 0) (@ml_size $1)))",
    "far_new": "(let ((v (@far_verdict $0 $1 $2))) (| (== v 200) (== v 206)))",
    "ml_all": "(if (@arr_done $1 $2) (tup (if (| (< $3 1) (> $3 8)) 400 200) 0) (let ((e (@val_end $1 $2)) (n (@arr_next $1 e)) (t (@ml_one $1 $2)) (v (if (@ml_reach $0 (.2 $5) t) (@ml_verdict $0 t (.2 $5) (@zeros 32) $4 (w- $4 1)) 403))) "
              "(if (| (<= n $2) (>= $3 8)) (tup 400 t) (if (!= v 200) (tup v t) (@ml_all $0 $1 n (+ $3 1) $4 $5)))))",
    "far_verdict": "(let ((p (@paps $0)) (t (@nd_num $1 \"task\")) (s (@ml_stream p t (@nd_num $1 \"sender\") (@nd_key p $2)))) (if (| (!= (@nd_role p $2 4) 1) (| (< (.1 s) 1) (< (@nd_num $1 \"seq\") 1))) 403 "
                   "(if (!= (@nd_hex $1 \"to\") (@nd_me $0)) 421 (if (== (@nd_now $0) 0) 503 (if (>= (@nd_now $0) (@nd_num $1 \"until\")) 410 (@ml_verdict $0 t (@nd_num $1 \"sender\") (@nd_key p $2) (@nd_num $1 \"seq\") (@nd_num $1 \"after\")))))))",
    "nd_msg": '(@j (list Bytes (@s "ADAMANT-NODE-v1") b"00" (@st32 (bytes_len $0)) $0))',
    "wk_seen": "(let ((t (.12 $0)) (a (@job_at t (@wk_key $0 $1) 0))) (if (if (< a 0) true (!= (@ld64 t (w+ a 8)) 3)) b\"\" (@job_text t a)))",
    "wk_key": "(@job_key (@wk_root $0 (@ld64 (@paps $0) (w+ $1 8))) (@look_ms) 0 (@look_task $0 $1))",
    "data_all": "(if (>= $2 (bytes_len $1)) true (let ((n (@ld32 $1 $2)) (e (w+ (w+ $2 4) n))) (if (| (<= e $2) (> e (bytes_len $1))) false (if (@data_covers $0 (@sl $1 (w+ $2 4) e) (@jws $0 1)) (@data_all $0 $1 e) false))))",
    "serve_code": '(let ((v (.1 $0)) (h (@sl v (w+ $1 160) (w+ $1 192))) (a (@acc_by (@paps $0) h 0))) (if (| (< a 0) (!= (@ld32 v (w+ $1 4)) 8)) b"" (let ((m (@code_in v (@acc_name (@paps $0) a) ".bf"))) (if (== (@sha256 m) h) m b""))))',
}
# Functions that write what the actions protect or say who is calling, and the only ones that may call each.
ONLY = {
    "own_grant": {"first", "svc_keep", "serve_put", "serve_commit"},
    "caller": {"nobody", "seal_accept", "root_text", "seat", "br_as"},
    "wdrafts": {"new_drafts", "fresh", "br_copy", "br_settle"},
    "new_drafts": {"draft_store", "rec_stage", "undraft"},
    "undraft": {"draft_drop", "draft_publish"},
    "dr_apply": {"draft_publish", "br_settle", "pub_view"},
    "wlive": {"commit_bank", "reserved", "kv_tx", "svc_deploy", "svc_probe", "live64", "snap_create", "recover", "aud_ring", "br_view", "br_copy", "br_settle", "adopt_put", "pub_do",
              "look_task",                 # which gives no state away, only the text of a question
              "pub_view"},                 # nor does this: it is for reading files only
    "live64": {"svc_run", "svc_keep"},
    # In the image's program the volumes are on the disk: st_slim drops their copies in memory, st_fetch reads a snapshot again, which snap_load authenticates
    "wdisk": {"on_disk", "snap_create", "refusals_save", "st_slim", "st_fetch"},
    "on_disk": {"commit_bank", "reserved"},
    "reserved": {"reserve"},
    "reserve": {"kv_issue"},
    "kv_issue": {"kv_tx", "rec_stage"},
    # Records that are in force for everybody at once: what a service stores, and what an adoption commits in the same step
    "kv_tx": {"svc_keep", "serve_put", "adopt_rec"},
    "wcert": {"t_cert", "restore_certs"},
    "wlin": {"task_add", "task_give", "lin_after", "lin_book", "lin_gave", "lin_held", "ord_done", "with_head", "fresh", "rec_sealed", "br_open", "goal_set", "task_hand", "lin_back"},
    "lin_after": {"task_end", "tasks_end", "tasks_over", "adopt_end"},
    "wods": {"order_place", "ord_done", "lin_after", "with_head", "rec_sealed"},
    "ord_done": {"order_heard", "order_said"},
    "lin_let": {"ord_done"},
    "lin_book": {"jot", "jot_end"},
    "lin_held": {"jot_hold"},
    "lin_gave": {"jot_gift", "jot_give"},
    "lin_end": {"lin_over", "task_end", "tasks_end", "adopt_end"},
    "lin_over": {"tasks_over"},
    "row_put": {"lin_book", "lin_gave", "lin_held", "lin_let", "lin_fold", "task_give", "br_open", "goal_set", "task_hand", "lin_back"},
    "wjrn": {"jrn_add", "with_head"},
    "jrn_add": {"jot", "jot_end", "jot_gift", "jot_give", "jot_hold", "jot_back"},
    "jot": {"commit_bank", "reserve", "br_store", "goal_set", "checkpoint_set", "task_hand", "job_put", "serve_book", "wk_give", "nd_set", "ml_send", "ml_listen", "far_send", "far_put"},
    "jot_free": {"task_end", "tasks_end", "tasks_over", "adopt_end", "wk_end", "wk_take", "wk_drop", "ml_goes"},
    "jot_end": {"jot_free", "ord_done"},
    "jot_hold": {"order_place"},
    "jot_gift": {"task_add"},
    "jot_give": {"task_give"},
    "auth_mode": {"rotate", "unseal", "auth_init"},
    "app_exec_node": {"svc_result", "evaluate"},
    "svc_result": {"svc_run"},
    "ed_sign": {"attest", "ord_sign", "nd_sign"},
    "ord_sign": {"ord_reply"},
    "p256_sign": {"t_p256"},
    "goal_set": {"goal_give"},
    "wpaps": {"made_keep", "br_store", "br_open", "goal_set", "checkpoint_set", "adopt_end", "lin_after", "with_head", "rec_sealed", "serve_book", "wk_give", "nd_set", "wk_end", "wk_take", "wk_drop",
              "ml_send", "ml_goes", "ml_listen", "far_send", "far_put", "pub_end"},
    "pub_end": {"pub_do"},
    "pub_do": {"pub_walk"},
    "br_copy": {"br_view"},
    "br_as": {"br_view"},
    "adopt_recs": {"adopt_put"},
    "adopt_put": {"adopt_do"},
    "adopt_store": {"adopt_do"},
    "adopt_end": {"adopt_store"},
    "adopt_rec": {"adopt_recs"},
    "seal_new": {"t_made", "t_handoff"},
    # What the workbench has said about a module gets into the volume and on record only when a branch is adopted.
    "wjobs": {"job_put", "job_begun", "job_done", "wk_look", "nd_keep", "t_stop"},
    "job_put": {"job_ask"},
    "jot_back": {"job_done", "wk_end"},
    "lin_back": {"jot_back"},
    "adopt_code": {"adopt_put"},
    "adopt_accs": {"adopt_do"},
    "code_recs": {"adopt_accs", "pub_do"},
    "accs_put": {"adopt_end", "pub_end"},
    "acc_put": {"accs_put"},
    "run_task": {"q_run", "serve_ask", "wk_here", "wk_do", "t_stop"},
    # A piece is done only by the way through wk_done, which looks at what the workbench said.
    "wk_end": {"wk_done", "wk_look", "wk_drop", "wk_take", "t_answer"}, "wk_new": {"wk_end", "wk_take", "wk_drop"}, "wk_done": {"wk_look"}, "wk_take": {"t_answer"},
    "serve_keep": {"serve_ask"}, "serve_put": {"serve_keep"}, "serve_book": {"serve_keep"}, "serve_commit": {"serve_keep"},
}
# Functions that make something last, and how each of them writes it down in the journal: charged, given away, or free because a task ends.
LASTS = {"commit_bank": "jot", "reserve": "jot", "task_add": "jot_gift", "task_give": "jot_give",
         "task_end": "jot_free", "tasks_end": "jot_free", "tasks_over": "jot_free",
         "order_place": "jot_hold", "ord_done": "jot_end",
         "br_store": "jot", "goal_set": "jot", "checkpoint_set": "jot", "task_hand": "jot", "adopt_end": "jot_free",
         "job_put": "jot", "job_done": "jot_back", "serve_book": "jot",
         "wk_give": "jot", "nd_set": "jot", "wk_end": "jot_back", "wk_take": "jot_free", "wk_drop": "jot_free",
         "ml_send": "jot", "ml_listen": "jot", "far_send": "jot", "far_put": "jot", "ml_goes": "jot_free"}
# Where a caller value may come from. own_grant is a constant, so its promise is proven from the kernel's matrix.
CALLER, GRANT = "asker", "own_grant"
# The decision itself is an unknown number, and so are the answer about a new task and whether this build keeps orders or has a workbench: with the page's
# constant "no", nothing behind that question would be reached, and so nothing would be proven.
UNKNOWN = {"decision", "may", "admits", "keeps_orders", "has_bench"}
# Its result says which operation is asked for.
KEPT = {"svc_call_op"}
# The type of the machine's state
STATE = "Os"

HEAD = re.compile(r"^(fn|type|adt|packed|test) ([A-Za-z_]\w*)")
TOKEN = re.compile(r'\s+|;[^\n]*|b?"(?:[^"\\]|\\.)*"|[()\[\]{}]|[^\s()\[\]{}";]+')
CALL = re.compile(r"@([A-Za-z_]\w*)")
# Operations on bytes, strings and lists, and the unknown value that replaces each.
OPAQUE = {"bytes_len": "x_size", "list_len": "x_size", "bytes_concat": "x_cat", "str_to_bytes": "x_bytes", "list_get": "x_item",
          "clock_now": "x_clock"}
OPAQUE_FNS = [("x_lit", ["I"], "I"), ("x_size", ["I"], "I"), ("x_cat", ["I", "I"], "I"), ("x_bytes", ["I"], "I"),
              ("x_item", ["I", "I"], "(+ () I)"), ("x_clock", [], "I")]


def tokens(text: str) -> list[str]:
    toks = TOKEN.findall(text)
    if "".join(toks) != text:
        raise SystemExit(f"cannot read: {text[:80]}")
    return [t for t in toks if not t.isspace() and not t.startswith(";")]


def tree(text: str) -> list:
    """The text as nested lists of tokens."""
    stack: list[list] = [[]]
    for t in tokens(text):
        if t in "([{":
            stack.append([t])
        elif t in ")]}":
            done = stack.pop()
            stack[-1].append(done)
        else:
            stack[-1].append(t)
    return stack[0]


def products(t):
    """The tuple types in a type."""
    if not isinstance(t, str):
        if t[:2] == ["(", "*"]:
            yield t
        for x in t:
            yield from products(x)


def split(text: str) -> list[str]:
    """Items separated by blanks outside brackets."""
    out, depth, cur = [], 0, ""
    for c in text:
        depth += (c in "([{") - (c in ")]}")
        if c.isspace() and depth == 0:
            out, cur = out + [cur] * bool(cur), ""
        else:
            cur += c
    return out + [cur] * bool(cur)


class Fn:
    def __init__(self, name: str, text: str):
        self.raw, text = text, re.sub(r"\s+eff\([^()]*\)", "", text, count=1)
        self.name, self.text = name, text
        self.calls = set(CALL.findall(text)) - {name}
        short = re.match(r"fn \w+ ([0-8]):", text)
        if short:
            self.args, self.ret, self.pre, self.post, self.dec = ["I"] * int(short[1]), "I", "", "", ""
            return
        head, depth, end = text[text.index("("):], 0, 0
        for end, c in enumerate(head):
            depth += (c in "([{") - (c in ")]}")
            if c == ":" and depth == 0:
                break
        params, rest = re.split(r"\)\s*->", head[:end], maxsplit=1)
        parts = split(rest)
        self.args, self.ret = split(params[1:]), parts[0]
        clause = dict(zip(parts[1::2], parts[2::2]))
        self.pre, self.post, self.dec = clause.get("?", ""), clause.get("!", ""), clause.get("~", "")


class Source:
    def __init__(self, texts: list[str]):
        self.types, self.fns, cur = {}, {}, None
        items: list[tuple] = []
        for line in "\n".join(texts).split("\n"):
            m = HEAD.match(line)
            if m:
                cur = (m[1], m[2], [line])
                items.append(cur)
            elif cur and not line.startswith((";", "!")):
                cur[2].append(line)
        for kind, name, lines in items:
            body = "\n".join(lines).rstrip()
            if kind == "fn":
                if name in self.fns:
                    raise SystemExit(f"{name} is defined twice")
                self.fns[name] = Fn(name, body)
            elif kind == "type":
                self.types[name] = body.split("=", 1)[1].strip()
        for f in self.fns.values():
            f.calls &= self.fns.keys()
        # What conditions name, and what that calls.
        named = {n for f in self.fns.values() for n in CALL.findall(f.pre + f.post)} & self.fns.keys()
        self.decides = self.reach(named) | KEPT

    def reach(self, names) -> set[str]:
        seen, todo = set(), list(names)
        while todo:
            n = todo.pop()
            if n not in seen:
                seen.add(n)
                todo += self.fns[n].calls
        return seen

    def flat(self, t: str) -> bool:
        """Numbers and booleans only."""
        t = self.types.get(t, t)
        return t in ("I", "B", "()") or t.startswith("(*") and all(self.flat(x) for x in split(t[2:-1]))

    def shape(self, t: str) -> str:
        """The type with aliases resolved and a number in place of bytes, strings and lists."""
        t = self.types.get(t, t)
        if t.startswith("(*"):
            return "(* " + " ".join(self.shape(x) for x in split(t[2:-1])) + ")"
        return "I" if t in ("Bytes", "S") or t.startswith("[") else t

    def subjects(self) -> list[str]:
        """Functions to prove: those with a precondition or a promise, and those that call one with a precondition."""
        guarded = {n for n, f in self.fns.items() if f.pre}
        return [n for n, f in self.fns.items() if f.pre or f.post or f.calls & guarded]

    def kept(self, name: str, real: set[str]) -> str:
        """The function's text, without its measure if it no longer calls itself when only `real` keep their bodies:
        BAIFAI refuses a measure that nothing compares."""
        f, back, todo = self.fns[name], set(), [name]
        while todo:
            new = (set(CALL.findall(self.fns[todo.pop()].text)) & real) - back
            back |= new
            todo += new
        return f.text if name in back or not f.dec else f.text.replace(f" ~ {f.dec}", "", 1)

    def module(self, name: str) -> str:
        """The module that proves one function."""
        used, real, stubs = list(self.fns[name].calls), {name}, set()
        unknown = UNKNOWN - ({*UNKNOWN} if name == GRANT else set())
        while used:
            n = used.pop()
            if n in real or n in stubs:
                continue
            f = self.fns[n]
            if n in RULES.keys() - unknown or n == GRANT or n not in unknown and all(map(self.flat, [*f.args, f.ret])) and (
                    n in self.decides or "I" not in " ".join(map(self.shape, f.args))):
                real.add(n)
                used += f.calls
            else:
                stubs.add(n)
                used += set(CALL.findall(f.pre + f.post)) & self.fns.keys()
        write = Writer(self)
        granted = write.granted() if GRANT in real - {name} else ""
        out = [f"type {n} = {self.shape(t)}" for n, t in self.types.items()]
        out += [write.stand_in(*x) for x in OPAQUE_FNS]
        out += [write.code(self.kept(n, real)) if n in real else granted if n == "may" and granted else write.stand_in(n, f.args, f.ret, f.pre, f.post)
                for n, f in self.fns.items() if n in real or n in stubs]
        return "!bf2 adamant_authority\n" + "\n".join(self.slim(out, real | stubs)) + "\n"

    def slim(self, lines: list[str], names: set[str]) -> list[str]:
        """The proof without the parts of the state from number 8 on that nothing in it reads or changes. Such a part is only copied from
        one state into the next, so two states that were equal without it came from the same one and are equal with it."""
        width = len(split(self.types[STATE][2:-1]))
        others = {t for t in self.types if t != STATE and any(len(x) == width + 2 for x in products(tree(self.types[t])))}
        others |= {t for t, d in self.types.items() if others & set(re.findall(r"\w+", d))}
        if any(others & set(re.findall(r"\w+", " ".join([*self.fns[n].args, self.fns[n].ret]))) for n in names):
            return lines
        trees, used = [tree(x) for x in lines], set()

        def look(t) -> None:
            if isinstance(t, str):
                return
            if t[:2] == ["(", "tup"] and len(t) == width + 2:
                used.update(j for j, x in enumerate(t[2:]) if x[:2] not in (["(", f".{j}"], ["(", "@x_lit"]))
                for j, x in enumerate(t[2:]):
                    look(x[2] if x[:2] == ["(", f".{j}"] else x)
                return
            if len(t) == 3 and re.fullmatch(r"\.\d+", str(t[1])):
                used.add(int(t[1][1:]))
            for x in t:
                look(x)
        look(["(", *trees])
        kept = [j for j in range(width) if j < 8 or j in used]

        def cut(t):
            if isinstance(t, str):
                return t
            if len(t) == width + 2 and (t[1] == "tup" or t[1] == "*"):
                t = t[:2] + [t[2 + j] for j in kept]
            elif len(t) == 3 and re.fullmatch(r"\.\d+", str(t[1])) and int(t[1][1:]) >= 8:
                t = [t[0], f".{kept.index(int(t[1][1:]))}", t[2]] if int(t[1][1:]) in kept else t
            return [cut(x) for x in t]

        def text(t) -> str:
            return t if isinstance(t, str) else t[0] + " ".join(map(text, t[1:])) + {"(": ")", "[": "]", "{": "}"}[t[0]]
        return [" ".join(map(text, cut(["(", *t])[1:])) for t in trees]


class Writer:
    """Writes functions with unknown numbers in place of bytes, strings and lists."""

    def __init__(self, src: Source):
        self.src, self.known = src, {}

    def unknown(self, key: str) -> str:
        """An unknown number, the same for the same literal."""
        return f"(@x_lit {self.known.setdefault(key, len(self.known) + 1)})"

    def code(self, text: str) -> str:
        def item(t) -> str:
            if isinstance(t, str):
                return self.unknown(t) if t.endswith('"') else re.sub(r"^((?:->)?)(?:Bytes|S)(:?)$", r"\1I\2", t)
            if t[0] == "[":
                return "I"
            if t[0] != "(":
                raise SystemExit(f"cannot rewrite {t}")
            xs = [item(x) for x in t[1:]]
            if xs and xs[0] == "list":
                return "".join(f"(@x_cat {x} " for x in xs[2:]) + "(@x_lit 0)" + ")" * len(xs[2:])
            if xs and xs[0] in OPAQUE:
                xs[0] = "@" + OPAQUE[xs[0]]
            return "(" + " ".join(xs) + ")"
        return " ".join(map(item, tree(text)))

    def granted(self) -> str:
        """An unknown decision, except what the proof of GRANT has shown about its constant."""
        f = self.src.fns[GRANT]
        who = split(f.text.rsplit(":", 1)[1].strip()[1:-1])[1:]
        known = "".join(f"(if (== $0 {op}) 200 " for op in re.findall(r"@may (\d+) \$ret", f.post))
        same = f"(& (== (.0 $1) {who[0]}) (== (.1 $1) {who[1]}))"
        return self.stand_in("may_else", ["I", "Au"], "I") + f"\nfn may(I Au)->I:(if {same} {known}(@may_else $0 $1){')' * known.count('(if')} (@may_else $0 $1))"

    def value(self, t: str, name: str) -> str:
        if t.startswith("(*"):
            return "(tup " + " ".join(self.value(x, name) for x in split(t[2:-1])) + ")"
        if t.startswith("(+"):
            return "(inj 0 (+ () I) ())"
        number = "0" if name.startswith("x_") and name != "x_clock" else self.unknown(name)
        return {"I": number, "B": f"(== {number} 0)", "()": "()"}[t]

    def stand_in(self, name: str, args: list[str], ret: str, pre: str = "", post: str = "") -> str:
        """The types, precondition and promise of a function, with a body that says nothing else."""
        shapes, ret = [self.src.shape(a) for a in args], self.src.shape(ret)
        if not args:
            return f"fn {name}()->{ret}:{self.value(ret, name)}"

        def zeroed(t: str, path: str) -> tuple[str, str]:
            """The first number inside a value of type t, and that value with the number set to 0."""
            if t == "I":
                return path, "0"
            parts = split(t[2:-1])
            k = next(k for k, x in enumerate(parts) if "I" in x)
            leaf, inner = zeroed(parts[k], f"(.{k} {path})")
            return leaf, "(tup " + " ".join(inner if j == k else f"(.{j} {path})" for j in range(len(parts))) + ")"

        # The call to itself has to meet the precondition too, so the number that changes is, if possible, in an argument that the
        # conditions do not name. Otherwise that call is not proven, and the build stops.
        said = {int(k) for k in re.findall(r"\$(\d+)", pre + post)}
        numbers = [n for n, t in enumerate(shapes) if "I" in t]
        n = next((n for n in numbers if n not in said), numbers[0])
        leaf, reset = zeroed(shapes[n], f"${n}")
        again = " ".join(reset if j == n else f"${j}" for j in range(len(args)))
        need = f" ? {self.code(pre)}" if pre else ""
        if pre and not post and n in said:
            # The conditions name every number there is, so the one that changes is another one, in a function without conditions.
            all_of = " ".join(f"${j}" for j in range(len(args)))
            k = len(args)
            return (f"fn {name}_x({' '.join(shapes)} I)->{ret} ~ (sel (== ${k} 0) 0 1):(if (== ${k} 0) {self.value(ret, name)} (@{name}_x {all_of} 0))\n"
                    f"fn {name}({' '.join(shapes)})->{ret}{need}:(@{name}_x {all_of} {zeroed(shapes[n], f'${n}')[0]})")
        result = self.value(ret, name)
        if post:
            m = re.fullmatch(r"\(== \(\.(\d) \$ret\) (\(.*\))\)", post)
            # A promise of another form is left out here. It is proven in the module of its function; whoever calls that knows less, and proves no more.
            if m:
                parts = [self.value(x, name) for x in split(ret[2:-1])]
                parts[int(m[1])] = self.code(m[2])
                need, result = f"{need} ! {self.code(post)}", "(tup " + " ".join(parts) + ")"
        return (f"fn {name}({' '.join(shapes)})->{ret}{need} ~ (sel (== {leaf} 0) 0 1):"
                f"(if (== {leaf} 0) {result} (@{name} {again}))")


def requires(f: Fn) -> list:
    """The conditions of a precondition that must all hold."""
    def flat(t) -> list:
        return [c for x in t[2:] for c in flat(x)] if t[:2] == ["(", "&"] else [t]
    return [c for t in tree(f.pre) for c in flat(t)]


def missing(src: Source) -> list[str]:
    """Actions whose precondition is not the required one, and rules that say something else."""
    def body(f: Fn) -> list:
        return tree(f.text.split(":", 1)[1])
    return [n for n, need in ACTIONS.items() if n not in src.fns or sorted(map(str, requires(src.fns[n]))) != sorted(str(tree(c)[0]) for c in need)] \
        + [n for n, rule in {**RULES, **WORDS}.items() if n not in src.fns or body(src.fns[n]) != tree(rule)]


def around(src: Source) -> list[str]:
    """Functions that call one of ONLY without being allowed to."""
    return [n for n, f in src.fns.items() if any(raw in f.calls and n not in by for raw, by in ONLY.items())]


def untold(src: Source) -> list[str]:
    """Functions that make something last without an entry in the journal."""
    return [n for n, by in LASTS.items() if n not in src.fns or by not in src.fns[n].calls]


def made_up(src: Source) -> list[str]:
    """Functions that pass a caller value which they neither got as one nor read from the state."""
    def bad(f: Fn) -> bool:
        whole, read, other = tree(f.text), set(), set()

        def names(t) -> None:
            if isinstance(t, str):
                return
            if t[:2] == ["(", "let"]:
                for _, var, value in t[2][1:]:
                    (read if value[:2] in (["(", "@" + CALLER], ["(", "@" + GRANT]) else other).add(var)
            for x in t:
                names(x)

        def passes(t) -> bool:
            if isinstance(t, str):
                return False
            g = src.fns.get(t[1][1:]) if len(t) > 1 and isinstance(t[1], str) and t[1].startswith("@") else None
            for x, kind in zip(t[2:], g.args if g else []):
                own = isinstance(x, str) and (x in read - other or x.startswith("$") and x[1:].isdigit() and f.args[int(x[1:])] == "Au")
                if kind == "Au" and not own and x[:2] not in (["(", "@" + CALLER], ["(", "@" + GRANT]):
                    return True
            return any(map(passes, t))
        names(whole)
        return passes(whole)
    return [n for n, f in src.fns.items() if n not in {*RULES, GRANT} and bad(f)]


def capped(src: Source) -> list[str]:
    """Functions whose termination measure has a cap that an input can reach: the first steps then leave it as it is, and a build that checks
    measures stops there. The browser build leaves the checks out, so its tests cannot show it. A number minus something needs no more than
    that number; everything else gets the largest cap."""
    def reached(t) -> bool:
        if t[:2] != ["(", "clamp"] or len(t) != 5 or not str(t[4]).isdigit():
            return True
        x, cap = t[2], int(t[4])
        return cap < 1 << 62 and not (x[:2] == ["(", "-"] and str(x[2]).isdigit() and int(x[2]) <= cap)
    return [n for n, f in src.fns.items() if f.dec and any(map(reached, tree(f.dec)))]


# The promise of own_grant takes 8.2 GiB with BAIFAI 2.2.0, which stops at 8 unless told otherwise; the others take a fraction of that.
MEMORY_MIB = "14336"


def prove(module: str) -> list[tuple[str, str]]:
    """Refusals of the strict gate as (code, function); empty when the module is accepted."""
    host = os.environ.get("BAIFAI_BIN", build.BAIFAI / "target/release/baifai")
    with tempfile.TemporaryDirectory() as tmp:
        src, out = Path(tmp) / "authority.bfc", Path(tmp) / "authority.bf"
        src.write_text(module, encoding="utf-8")
        r = subprocess.run([str(host), "--json", "build-total", "--no-cache", str(src), str(out)], text=True, capture_output=True,
                           env=os.environ | {"BAIFAI_COMPILER": str(build.ROOT / "toolchain/rebuilt.bf"), "BAIFAI_MAX_MEMORY": MEMORY_MIB})
        try:
            rep = json.loads(r.stdout or r.stderr)
        except ValueError:
            raise SystemExit(f"the strict gate gave no report: {(r.stdout + r.stderr)[-2000:]}")
        if r.returncode == 0 and rep.get("success") and out.exists():
            return []
    return [(d["code"], d.get("alias") or "") for d in rep.get("diagnostics", [])] or [("E_NO_PROOF", "")]


def sources() -> list[Path]:
    return [build.ROOT / f"{m}.bfc" for m in build.KERNEL] + [build.HERE / f"{m}.bfc" for m in build.HAL]


def parley() -> list[Path]:
    """Parley's sources (Makefile): the same modules without the page, and its own."""
    return [p for p in sources() if p.stem not in ("tab", "site", "http", "ui")] + [build.HERE / "record.bfc", build.HERE / "catalog.bfc", build.ROOT / "parley/parley.bfc"]


def image() -> list[Path]:
    """The program of the ARM64 image (Makefile): HTTP too, and its own disk."""
    return [p for p in sources() if p.stem not in ("tab", "site", "ui")] + [build.HERE / "record.bfc", build.HERE / "catalog.bfc"] \
        + [build.ROOT / f"bare/{m}.bfc" for m in ("docs", "text", "site", "tools", "store", "machine")]


def programs() -> list[tuple[Source, list[str]]]:
    """Each program and the functions to prove in it. The lists of Parley and the image leave out those whose proof is the port's, word for word: a
    function with the same text can call one that differs."""
    port, own, img = (Source([p.read_text(encoding="utf-8") for p in ps] + [build.which_program(b"")]) for ps in (sources(), parley(), image()))
    both = port.types.keys() & own.types.keys() & img.types.keys()

    def proof(src: Source, name: str) -> list[str]:
        return [line for line in src.module(name).split("\n") if not line.startswith("type ") or {line.split()[1]} <= both]
    return [(port, port.subjects())] + [(s, [n for n in s.subjects() if n not in port.fns or proof(port, n) != proof(s, n)]) for s in (own, img)]


def jobs() -> int:
    return max(1, min(6, (os.cpu_count() or 4) // 2))


def main() -> dict:
    progs, bad = programs(), []
    for src, _ in progs:
        bad += [("E_ACTION_UNGUARDED", n) for n in missing(src)] + [("E_GOES_AROUND", n) for n in around(src)] + [("E_NOT_IN_JOURNAL", n) for n in untold(src)] + [("E_CALLER_MADE_UP", n) for n in made_up(src)] + [("E_MEASURE_CAPPED", n) for n in capped(src)]
    todo = [(src, n) for src, names in progs for n in names]
    if not bad:
        with ThreadPoolExecutor(jobs()) as pool:
            bad = [(c, f"{n} -> {a}" if a != n else n) for (_, n), r in zip(todo, pool.map(lambda x: prove(x[0].module(x[1])), todo)) for c, a in r]
    if bad:
        raise SystemExit("a privileged action can be reached without its decision:\n" + "\n".join(f"  {c} {n}" for c, n in dict.fromkeys(bad)))
    return {"actions": len(ACTIONS), "proven_functions": len(todo)}


if __name__ == "__main__":
    print(json.dumps(main()))
