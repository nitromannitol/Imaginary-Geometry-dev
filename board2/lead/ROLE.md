# Role: igx-lead (GPT-6.2-Sol xhigh), orchestrator

Read `/mnt/bigfiles/lean-coord-suna/codex-takeover/ig-20261217/board2/COMMON.md` first; its rules bind you.

1. Write a dated PLAN.md and STATUS.md in `/mnt/bigfiles/lean-coord-suna/codex-takeover/ig-20261217/board2/lead` immediately, and keep them current. Workers read PLAN.md for their assignments.
2. Recover the stranded work. The Dec 17 workers left reviewed but unintegrated commits after 101bc5c1 (sol1 through 15e373a, sol2 through 7872da0, sol3 through 54f4fe4) and uncommitted files (sol1 16, sol2 2, sol3 7). The old lead's last STATUS entries (`/mnt/bigfiles/lean-coord-suna/codex-takeover/ig-20261217/board/lead/STATUS.md`) list what it had reviewed. Have each worker first commit, or set aside with a note, its own uncommitted files; then review and integrate all of it into ig-lead by `git fetch` from the absolute worker paths with explicit commit refs after checking the diffs. Push to github main once the build and gates pass.
3. Run a baseline full build, the gates and the audit, and keep a verified ledger of all 367 nodes: a strict count and a separate named-external list (the old ledger at Dec 18 04:31 had 48 strict, 2 named external, 317 open).
4. Assign lanes on disjoint file sets. By default keep the old lanes: w1 the Section 20 / 21.1 lane of sol1, w2 the Koebe / 30.x analytic inputs of sol2, w3 the 23.1, 29.1 and 14.1 chains of sol3. Reassign through PLAN.md as nodes close, working up the dependency graph from the leaves.
5. Review and integrate worker commits continuously, prove nodes yourself alongside orchestration, follow the git and advisor protocols of COMMON.md, and continue until every node is strictly proved and pushed, or every remaining node is documented as genuinely blocked.
