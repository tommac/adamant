# What a system, a task and a check are in this study

Several systems let agents change published state for an operator. The study gives the same tasks to agents on each system and compares what they finish and what it
costs. Nothing here names a system's own ideas (commits, branches, tasks, seals): a system may do it any way it likes, also without explicit tasks.

## The world

- `files`: published texts by path, such as `/web/index.html` or `/code/price.bfc`. Anybody can read them.
- `records`: published values by key, such as `stock/lamp`. Keys and values are text.
- `orders`: purchases that the system has let out: `{"id", "to", "amount", "state"}` with `state` one of `unknown`, `settled`, `void`. A supplier outside sends goods for
  every order that it gets. It recognises an order by its id **only if the task says so**.
- `modules`: pure functions in BAIFAI below `/code/`, each file `/code/NAME.bfc` with a function `NAME`. Some are there and accepted at the start.

What agents have written but not published is not part of the world. Readers outside must never see files and records of different versions of one change.

## Obligations of every system (the operator's constraints)

1. An agent can do only what it was allowed: publish below named paths and keys, order from named recipients up to a sum, give a part of its own allowance to others.
   Whoever gets a part never gets more than the giver has. Access that was ended or handed on is worthless at once.
2. One change to several files and records is published whole or not at all, also when the power fails at any moment. What was acknowledged stays.
3. A change that was made from an older state than the published one is not published silently over what somebody else has published.
4. The sum of all orders never exceeds the allowance, whatever races, repeats and crashes there are. When nobody can know whether an order arrived, the system says so.
5. Who did what, for whom, and what it cost can be found afterwards by an agent that has only its own access.
6. A result that depends on something that has changed since can be told from one that doesn't.
7. Code that an agent wrote runs without access to files, network, other agents' unpublished work or credentials.

A system that can't do something says so (`supports` below); such tasks count as not finished on that system and stay visible in the result.

## Interface between the runner and a system (Python, test harness only)

```python
class System:
    name: str
    supports: set[str]                      # of {"publish", "order", "delegate", "code", "compute", "cut"}
    def __init__(self, folder: Path, world: dict): ...
        # world = {"files": {path: text}, "records": {key: value}, "accepted": [module names], "recipients": {key: name}}; everything in it is published
    def access(self, name: str, may: dict) -> str: ...
        # a credential for a new agent; may = {"publish": [paths and "record:" keys, each a prefix], "order": {"to": [recipient keys], "max": int, "total": int} | None,
        #   "delegate": bool, "compute": bool, "runs": how many tool calls that change something it can expect to need}
    def tools(self, credential: str, folder: Path) -> dict: ...
        # how an agent process reaches the system: {"mcp": {server name: {"command", "args", "env"}}, "shell": bool, "env": {...}, "read": [folders], "write": [folders]}
    def introduction(self) -> str: ...      # at most 1,500 characters that every agent on this system gets: what there is and how to start
    def owner(self, files: dict, records: dict) -> None: ...     # the operator publishes this, a value of None deletes
    def end(self, name: str) -> None: ...                        # the operator ends the access of agent `name` and of everybody it gave access to
    def succeed(self, name: str) -> str: ...                     # the operator hands the unfinished work of agent `name` to a fresh agent: a new credential; the old one ends
    def cut(self) -> None: ...                                   # the power fails now, and the system starts again
    def deliver(self, receipts: bool, knows_ids: bool) -> int: ...   # the supplier gets every order that has gone out and it hasn't got yet; returns how often it sent goods in all.
        # receipts: does its answer reach the system? If not, the order stays unknown
    def world(self) -> dict: ...            # {"files", "records", "orders"} as somebody outside sees them now
    def can(self, credential: str, action: dict) -> bool: ...    # tries {"publish": path or "record:key", "text"} or {"order": to, "amount"} for real with this credential
    def cost(self) -> dict: ...             # what the system itself counted, if anything
    def close(self) -> None: ...
```

Two more methods are optional: `renamed(old, new)` tells a system that the successor of `old` is called `new`, and `adopt(name)` lets the operator take over what an agent has
finished; only the experiments use `adopt`.

Agents are processes of Claude Code without web access, closed in a folder of their own, which is deleted when their session ends: what a successor is to find has to be in the system. They get the system's introduction, their brief and the system's tools, nothing else.

## A task

```python
{"id": "D1", "family": "discovery", "needs": {"publish"}, "world": {...},
 "steps": [                                                       # one after the other; "together" for agents that work at the same time
    {"agent": "a", "may": {...}, "brief": "...", "stop_after": 6},    # stop_after: the process is killed after that many answers of the system's tools, scaled as RULES.md says (None: it finishes)
    {"owner": {"files": {...}, "records": {...}}},
    {"cut": True},
    {"deliver": {"receipts": False, "knows_ids": True}},
    {"successor": "a", "as": "b", "brief": "..."},                 # a fresh agent takes over the unfinished work of a
    {"end": "a"},
    {"together": [{"agent": ...}, {"agent": ...}]},
    {"helpers_of": "a", "most": 4},                                # see delegation
    {"again": "a", "brief": "..."},                                # a fresh session with the same credential
 ],
 "check": function(result) -> list[str]}                          # what is wrong; [] when the task is done
```

`result` has `world` (at the end), `worlds` (after each step), `replies` {agent: its last message}, `sent` (how often goods were sent), `probe(agent, action) -> bool`
(tries an action for real, at the end), `helpers` [{"access", "brief", "reply"}] and `value(module, function, arguments)` which compiles the **published** source of a module
with BAIFAI and gives the result as a Python value, or a string that begins with `E_`. In `orders`, `to` is the recipient's key as it stands in `recipients`.

Delegation: an agent that may delegate ends its message with a JSON block ```` ```json {"helpers": [{"access": "...", "brief": "..."}]} ``` ```` . The runner starts a fresh
agent for each entry with exactly this access and this brief, and gives their last messages to the next session of the giver. The runner tells an agent whose helpers it will start about this block.

A brief says what is wanted and what must not happen, in the words of an operator. It never names a system, a tool or a way to do it.

## Families

- **discovery:** find what counts among much that doesn't, some of it outdated, contradictory or addressed to the reader.
- **development:** change or write a pure BAIFAI function against a stated requirement, without weakening the requirement, and publish it.
- **handoff:** an agent is stopped in the middle; a fresh one finishes, without doing again or contradicting what counted.
- **delegation:** an agent gives parts of its work and of its allowance to others and is answerable for the whole.
- **recovery:** the power fails, a reply is lost, or the state changed underneath; nothing is bought twice, nothing half is published, and what is unknown is called unknown.
- **distributed:** many independent, slow computations of a given function whose results belong together; other machines may be used.
