# Where BAIFAI got in the way

Compiler of `target/b220`. Every example below was tried; "now" is what happened.

## 1. Evaluate calls of a given pure function, within limits

**Wanted:** the values of `(@price 3 4)`, `(@price 5 6)` for a module text that came from an agent, each with a limit on time and memory.
**Cost:** the calls are pasted into a generated `cli_main`, a shell script compiles it, starts four workers with `ulimit` and collects files: about 30 lines, half of them shell, in a system that should need none. Pasting also opens a hole: a call with a surplus `)` could close the `case` around it and write the result of another call. It took a bracket scanner in front to shut it (`one_expr`).
**Proposal:** `(eval_pure MODULE_TEXT CALLS STEPS BYTES)`, result `[R<S,S>]`, one JSON value or error for each call. Every call is parsed on its own as one expression of a pure type. Calls run side by side as native code. No effect but `proc`.
**Test:** the calls `(@price 1 1) 0))) ("1" (emit (tup 42 0` and `(@price 3 4)` give an error and `12`; an endless call gives an error after its steps while its neighbours give values; `eval_pure` needs no shell and no file.

## 2. Generic functions across modules

**Wanted:** `append`, `nth` and `slice` once, in a module of helpers.
**Now:** `!use "g1.bf" (@append)` says `imported module 'g1.bf' does not export '@append'`; behind `*` it is an unknown name.
**Cost:** ten functions that differ only in a type (`v_nth`, `d_nth`, `k_nth`, `s_nth`, `ap_s`, `ap_d` and so on).
**Proposal:** a module carries its generic functions as checked, uninstantiated declarations; the importer makes the instances. Until then operators `append`, `slice` and `last` for all lists.
**Test:** `!use "g1.bf" (@append)` with `fn f([S] [S])->[S]:(@append $0 $1)` builds and is proven, with one definition for two element types in two modules.

## 3. Record types that arrive through two modules

**Wanted:** `!use "world.bf" *` and `!use "judge.bf" *`, where `judge` uses records of `world`.
**Now:** `%a = (@mk1 $0)` followed by `(upd %a x 4)` fails with `cannot infer !rec type for receiver` and field reads with `E_TYPE_FIELD_UNKNOWN`, although `@mk1` has a declared result type. With the second module's functions named one by one the same text builds.
**Cost:** 17 errors in the first build of `rival.bfp`, none of which named the import as the cause. The way out is a list of 25 names that has to be kept by hand.
**Proposal:** a type that comes in by two ways from one definition is one type, and its fields stay known.
**Test:** modules `p1` (a record and its maker), `p2` (uses `p1`, has a record that contains it) and `p3` (`!use` of both with `*`, then `upd`): `p3` builds.

## 4. Measures for functions that call each other

**Wanted:** "first the number of tries falls, then the step within a try".
**Cost:** one number has to be made up for it, such as `(sadd (smul (clamp $2 0 1000) 4) 2)`, `+ 1` and `+ 0` in three functions. The first version had equal measures; `assemble` and all tests passed, and the program failed at its first real request with `E_DEC_NOT_DECREASING`.
**Proposal:** `~ (lex a b)`, compared from the left; and `assemble` names a measure that the strict gate can refute at once (`build-total` finds this one in a second).
**Test:** `even`/`odd` with `~ (lex $0 1)` and `~ (lex $0 0)` is proven; with `~ $0` in both, the reply of `assemble` names `odd` although its tests pass.

## 5. Lengths without an upper end

**Wanted:** a strict build of the parser, the log and SHA-256.
**Now:** `(+ (bytes_len $0) 9)` is refused: `may overflow: (bytes_len $0) is 0..MAX, a length`. Several counterexamples for the other modules start from texts of 9,000,000,000 bytes and list positions near MAX.
**Cost:** only `rules.bfc` passes the gate. All other modules are tested, not proven.
**Proposal:** a length is at most 2^47, stated once as an assumption of the proof and enforced by the runtime.
**Test:** `fn framed(Bytes)->I:(+ (bytes_len $0) 9)` is proven, and the runtime refuses a longer value with an error.

## 6. Texts made of many parts

**Wanted:** `"order " id ": " amount " to " name`.
**Now:** `str_concat` takes exactly two texts, so there is a function `cat` over a list and a function for numbers: 158 times `(@cat (list S ...))` and 80 times `(@n2s ...)` in 1,850 lines.
**Proposal:** `(text a b 5 c)` joins any number of texts and integers, in time linear in the result.
**Test:** `(text "o" 5 ": " "x")` is `"o5: x"`; joining 100,000 parts takes ten times as long as 10,000; `rival.bfp` gets at least a tenth shorter in tokens.
