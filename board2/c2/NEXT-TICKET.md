# igc-c2 prepared follow-up (written while b64 waits; not yet run)

## When b64 (task bc19zj273) returns
1. bash /tmp/claude-1000/s/910200235240/scratchpad/parse_batch.sh /tmp/claude-1000/s/910200235240/scratchpad/b64.out
   (log IDs, build rc, errors, sorry, axiom lines per probe).
2. Cleanup at safe idle (before any next ticket):
   python3 /mnt/bigfiles/lean-coord-suna/codex-takeover/ig-20261217/board2/lead/storage-cleanup-1945/cleanup-setup.py "$PWD" --remove | tee board2/c2/setup-cleanup-HHMMZ.log
3a. If PASS (build rc 0, n6_4 axioms ⊆ {propext, Classical.choice, Quot.sound}):
   - commits: one sentence each, no trailers (TransRaw, Trans, Hloc, S06 body);
   - gates on a clean detached checkout against frozen-base 1f79c7a0 (check-frozen, leakcheck, dupcheck);
   - git push github HEAD:team/c2;
   - fill READY-n6_4-draft.md (log IDs, axiom audit, SHAs) → READY FOR LEAD REVIEW in STATUS.
3b. If FAIL: fix only N6_4* / S06 n6_4 body, then one combined ticket (b65) below.

## b65 (one combined ticket; after cleanup)
cd /mnt/bigfiles/lean-coord-suna/codex-takeover/ig-20261217/claude2/lean && P=/mnt/bigfiles/lean-coord-suna/codex-takeover/ig-20261217/board2/c2/probes && Q=/mnt/bigfiles/lean-coord-suna/codex-takeover/ig-20261217/board2/c2/n27_1/probes && LQ_LOCAL=1 bash /mnt/bigfiles/lean-coord-suna/teams/bin/lq --cmd /mnt/bigfiles/lean-coord-suna/codex-takeover/ig-20261217/claude2/lean /mnt/bigfiles/lean-coord-suna/codex-takeover/ig-20261217/board2/c2/batch.sh "<6.4 modules needing rebuild, if any>" [6.4 axiom probes] $Q/C_N27_1.lean $Q/H_N27_1.lean $Q/P_n5_4.lean $Q/P_n4_1.lean > /tmp/claude-1000/s/910200235240/scratchpad/b65.out 2>&1; echo "=== lq exit $?" >> /tmp/claude-1000/s/910200235240/scratchpad/b65.out
- C_N27_1.lean: all board drafts (37 as of 11:18Z) concatenated in dependency order (mkcombined.py; regenerate just before submitting), external S27-free imports (80 as of 11:18Z, all verified built) and axiom lines (246 as of 11:18Z; recount after regeneration). It changes no tree file. Imports needing a build check: N22_1PrefixRead, N22_1CutContinuity, N30_2Trace, N15_4CapTransfer, N2_9T, InteriorTests, RayFamilies (all S27-free; verify they are already built in the tree's .lake before submitting, or list them in the module argument).
- P_n5_4.lean: axiom audit of the frozen n5_4 (I-f source).
- P_n4_1.lean: axiom audit of the frozen, proved n4_1 (S04Local). Route.positive_of_corridor now takes its corridor comparison from n4_1 clause 2 instead of H25.
- Triage after b65: `python3 n27_1/probes/errmap.py /tmp/claude-1000/s/910200235240/scratchpad/b65.out` maps every C_N27_1.lean error to drafts/<file>:<line> [declaration] via C_N27_1.map, which mkcombined.py writes. Fix the drafts and regenerate; never edit C_N27_1.lean by hand.
- H_N27_1.lean (added 2026-12-21 ~10:0xZ): frozen-side statement-match harness (imports IGBlueprint.S27Arrival; `example … := fun k hk => n27_1 k hk` against the verbatim Goal text). The draft side is drafts/N27_1Harness.lean, inside C_N27_1. Add $Q/H_N27_1.lean to the probe list of the b65 command.
- If 6.4 passed in b64, the module list is the already-built S06 (no rebuild), which keeps the ticket light.
