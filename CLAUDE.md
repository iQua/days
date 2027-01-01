## Work is delegated to lanes

The orchestrating session plans, orchestrates, verifies, and merges. Work
goes to lanes, each in its own Rex tab. Route by the kind of work (user rule,
Dec 15, 2026):

| Work | Agent | Effort |
|---|---|---|
| Coding: implementation, fixes, tests, refactors, mechanical migrations | codex `gpt-6.3-astra` (`KIND=codex`) | `high`, `xhigh`, `max` or `persistent`, chosen per task |
| Measurement, exploration and fact-gathering | codex `gpt-6.3-astra` (`KIND=codex`) | `high` or `xhigh` |
| Reviews, audits and design reviews (and only these) | agy `gemini-4-neon-xhigh` (`KIND=agy`) | `xhigh` |
| Writing: docs, READMEs, PR bodies, paper prose | Opus or Fable subagents | high |

Long autonomous loops (autoresearch, babysitting a campaign) are coding lanes.
Their briefs need hard limits: an explicit scope, stop rules (elapsed time,
trial count, no-progress count), the host and timing rules, and "no push".

- Give each lane a complete, self-contained brief: the task, the exact files,
  the acceptance criteria, the gates to run, where to write its report, and
  the line that ends the report (for example `EXECUTOR CORE AUDIT DONE`). It does
  not see the orchestrator's conversation. Write the brief to a file with a
  quoted heredoc; never paste a brief inline (backticks in a raw string get
  shell-executed). Briefs and reports live in
  `days-gpu/plans/briefs/<phase>/`.
- Tell the lane to stop and report on any contradiction between its brief and
  the code or evidence rather than choosing a resolution itself; this has
  caught real design errors.
- After every lane finishes, verify the result yourself: read the diff, run
  the relevant tests and gates, re-run a sample of its red tests, and
  recompute headline numbers from raw artifacts. If a lane hangs or produces
  no edits, stop it and re-brief with a narrower task. Never merge on a
  projection; merge on a passed verdict.
- Remote builds and tests (`bli@<host>.csl.toronto.edu`: berlin, boston,
  milan, sim, madrid) happen only inside `~/Playground/days` on that host,
  never directly in the home directory. Other people's jobs run on some of
  these hosts: never kill, renice or signal a process you did not start.

## Lanes via Rex

Launch lanes with the orchestrate skill's `launch.sh`. It opens an unfocused
Rex tab named after the lane in `ORCH_REX_SESSION`, starts agy or codex with the
unattended flags (Rex runs programs directly, without shell aliases), accepts
a first-run trust prompt, and waits for the working indicator:

```bash
cd ~/Playground/days
export ORCH_MUX=rex ORCH_REX_SESSION=<session id> MODEL=gpt-6.3-astra KIND=codex
# reviews: MODEL=gemini-4-neon-xhigh KIND=agy, effort xhigh
~/.claude/skills/orchestrate/scripts/launch.sh <lane> <worktree> <effort> \
  "Read and follow <brief path> exactly."
```

Create the phase session once with `rex new <Phase> -c ~/Playground/days --json`
and keep its `session_id`. Inspect and steer lanes with the `mux.sh` helpers:

```bash
. ~/.claude/skills/orchestrate/scripts/orch-env.sh
. ~/.claude/skills/orchestrate/scripts/mux.sh
lane_list                      # name, block, working|idle|blocked|done, dir
lane_read <lane> 40            # the last lines of the lane's screen
lane_prompt <lane> "<text>"    # paste a message and press Enter
lane_key <lane> <key>          # one key, e.g. enter, shift+left
lane_close <lane>              # close the lane's tab
```

- One lane per worktree: create it with `git worktree add` under
  `~/Playground/worktrees/` and pass it as the lane's directory, so parallel
  lanes never share a checkout. Lanes commit on their own branches and never
  push, merge, or rebase; the orchestrator merges after the gates.
- Pass `-s <block>` to every block-scoped `rex` command you run by hand
  (`capture`, `send`, `send-key`, `block call`, `block inspect`). A full
  block ID names its session; without `-s`, rex looks only in the caller's
  session and a lane in the phase session reads as "not found".
- After a failed launch, count the tabs with that label in the session
  (`rex session inspect <session> --json`) before relaunching, so a stray
  earlier attempt is not left running on the same worktree.
- A codex multiple-choice question ("? 1 question · ⇧← to answer") is not
  answered by a prompt. Open it with `lane_key <lane> shift+left`, read it
  with `lane_read`, move to the choice if needed, and submit with
  `lane_key <lane> enter`. Never press Escape on a working lane.
- If codex's content filter ends a turn ("We take extra care with some
  cybersecurity requests"), re-prompt with neutral wording that says this is
  a correctness audit of a network simulator's own code.
- Parallel lanes may share a GPU host for builds and conformance tests, but
  only ONE lane may take a timing clock on a host at a time; timing waits for
  every other lane's remote work to finish, and for a quiet machine.

### Branches and pull requests

Many small PRs, merged into `main` often (user rule, Dec 15, 2026: aim for
about 10-40 merged PRs a day, not 1-2). Each lane works on `<phase>/<lane>` in
its own worktree and commits in small, self-contained increments. Every
verified increment (a lane milestone, a fix round, a docs change) becomes its
own PR to `main`, squash-merged on green (user rule, Dec 15, 2026). Delete
merged branches (user rule, Jan 1, 2027): GitHub removes the branch of a merged
PR itself, and the orchestrator removes the local ones. Evidence in days-gpu may
still cite branch commits: they stay reachable through GitHub's
`refs/pull/<n>/head`, and commits that no PR holds are first saved there as a
git bundle. A lane that continues after a squash merge puts its NEW commits on a fresh branch
from `origin/main` (`git cherry-pick` of only the commits after the merged PR):
`main` already holds the earlier content, so each pick applies exactly. Merging
`origin/main` into the old branch instead raises add/add conflicts whenever a
later commit changes a file an earlier squashed commit added. Phase branches are integration scratch
only; never hold finished work on them. Reviews still gate code PRs: the volume
comes from smaller units, not from skipped reviews. Never merge on a real
failure; re-run an infrastructure flake once.

### React the moment a lane finishes

Rex reports what a lane's screen shows, not whether the agent has finished
its task: `idle` can mean finished, waiting on a question, or stopped by a
content filter. The end-of-report line is the completion signal. Right after
a launch, arm a background wait on it:

```bash
# as a run-in-background Bash task:
until grep -q "<END LINE>" <report path> 2>/dev/null; do sleep 120; done
```

The wait exits the moment the report is complete, the harness re-invokes the
orchestrator with a task notification, and review starts immediately.

- Close a lane only after its report contains the end line. A lane whose
  status is `idle` without that line may still be writing, or may need an
  answer: read it with `lane_read` first.
- Always keep one fallback wakeup armed at 20–30 minutes while any lane is
  running. On each wakeup, run `lane_list` and read any `idle` or `blocked`
  lane. The fallback also covers work the harness cannot track (remote
  campaigns, GitHub Actions runs).

## Reviews: guard against hair-splitting (user rule, repeated many times)

Reviewers (Astra and Neon alike) love splitting hairs. Never let "fixes" for never-to-happen edge cases add complexity.

- **Reachability decides severity.** Every review finding must state whether it is reachable from a fresh config or an unedited producer run. Only reachable findings can be HIGH or MEDIUM. Hand-built inputs, near-`u64::MAX` times and configurations no user would write are LOW: record them, never fix them.
- **No complex fixes for unreachable cases.** If such a class must be closed, use ONE simple admission refusal or a documented limitation, never special-case arithmetic or bookkeeping.
- **Filter before forwarding.** Before sending review findings back to a lane, strike the unreachable ones. A fix round that grows the code for edge cases is reverted.
- **Cap the loop.** One delta round. After that, any remaining finding needs a demonstrated producer-reachable failure to keep the lane open. Time-box lanes at about 2 hours or 2 review rounds.
- **Papers get clarity reviews only:** writing quality, never code-level fact checks.
