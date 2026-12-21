# NEXT-TICKET (c2)

## b66 is PENDING (lq ticket 1797858795490110928.627039, background task bmxcdre4i, queued 2026-12-21T13:13Z)
- Modules: IGBlueprint.Lib.N6_4Hloc and IGBlueprint.S06.
- Probes: A_N6_4Hloc, A_S06_n6_4, n27_1 C_N27_1 and H_N27_1.
- Immutable while queued (hashes in /tmp/claude-1000/s/910200235240/scratchpad/b66.sha): N6_4Hloc b014d27d, S06 75dd5e61, C_N27_1 f5b6b3d7, H_N27_1 d1399719, batch.sh 6fbb1421. Do not run mkcombined.py.
- Full probe output now goes to board2/c2/probe-out/<probe>.out.

### When b66 returns
1. Run parse_batch.sh on b66.out. Grep the lean log for errors and for `depends on axioms`.
2. Run the cleanup at safe idle and log it to setup-cleanup-HHMMZ.log.
3. If 6.4 PASSES: check the hashes against b66.sha, then commit N6_4Hloc and the S06 n6_4 body as two separate one-sentence commits. Run the gates on the exact HEAD, push team/c2, fill READY-n6_4-draft.md, then post READY in STATUS and in READY-CUMULATIVE.
4. If 6.4 FAILS: fix only N6_4Hloc or the S06 body, then resubmit, folding in the 27.1 retry.
5. For 27.1: run `python3 n27_1/probes/errmap.py <lean log>`; errmap needs the lean log path, not b66.out. Then fix the drafts, regenerate C_N27_1 and fold it into the next ticket.

## (historical) b65 is PENDING (task b3q9i2eho, lq ticket 1797856573647146879.554668, out /tmp/claude-1000/s/910200235240/scratchpad/b65.out)
Immutable while queued: IGBlueprint/Lib/N6_4Trans.lean, N6_4Hloc.lean, S06.lean (uncommitted) and n27_1/probes/C_N27_1.lean (do NOT run mkcombined.py until b65 returns; draft edits are fine). Hashes: /tmp/claude-1000/s/910200235240/scratchpad/b65.sha.
When b65 returns:
1. parse_batch.sh b65.out, and grep the lean log for errors and 'depends on axioms'.
2. Run the cleanup at safe idle and log it.
3. 6.4 PASS (build rc 0, n6_4 standard-only): commit Trans, Hloc and S06 separately (one sentence each, no trailers; check the hashes match b65.sha first). Then run the gates per commit or on the final commit, push, fill READY-n6_4-draft.md, post READY FOR LEAD REVIEW and update READY-CUMULATIVE.
4. 6.4 FAIL: fix only N6_4* or the S06 body.
5. 27.1: python3 n27_1/probes/errmap.py b65.out (maps C_N27_1 errors to drafts). Fix the drafts, regenerate, and combine any next ticket with the 6.4 retry if one is needed.

## Drafts written after b65 was frozen (go into the next ticket's C_N27_1; as of 2026-12-21T12:51Z)
- New files: N27_1PrefixState, N27_1MapBackCode, N27_1CapStepState, N27_1CapRead.
- Additions: MapBack (ofFun_tip_eq_portion, mapped_toEdge_portion, tip_norm_le_one, edge_mem_upper), OpeningLift (norm_f_le_one, continuousAt_f, one_lt_norm_f, im_inv_nonneg), CapStep.capStepDecoderX (already in b65).
- New external imports to confirm as built and S27-free before the next ticket: N1_1RestartJoin (free), N5_2 (free), N30_1PrefixParts (free), N4_6ChartCode (free), N4_6PullCongr.
- Triage b65 first: errmap line numbers refer to the C_N27_1 text of 12:35Z. OpeningLift and MapBack have changed since, so match errors by declaration name.

## (historical) b64 plan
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
- C_N27_1.lean: all board drafts (47 in b65; 48 in drafts as of 12:41Z) concatenated in dependency order (mkcombined.py; regenerate just before submitting), external S27-free imports (88 as of 12:22Z, all verified built) and axiom lines (387 in b65; 403 in A_N27_1 as of 12:41Z; recount after regeneration). It changes no tree file. Imports needing a build check: N22_1PrefixRead, N22_1CutContinuity, N30_2Trace, N15_4CapTransfer, N2_9T, InteriorTests, RayFamilies (all S27-free; verify they are already built in the tree's .lake before submitting, or list them in the module argument).
- P_n5_4.lean: axiom audit of the frozen n5_4 (I-f source).
- P_n4_1.lean: axiom audit of the frozen, proved n4_1 (S04Local). Route.positive_of_corridor now takes its corridor comparison from n4_1 clause 2 instead of H25.
- Triage after b65: `python3 n27_1/probes/errmap.py /tmp/claude-1000/s/910200235240/scratchpad/b65.out` maps every C_N27_1.lean error to drafts/<file>:<line> [declaration] via C_N27_1.map, which mkcombined.py writes. Fix the drafts and regenerate; never edit C_N27_1.lean by hand.
- H_N27_1.lean (added 2026-12-21 ~10:0xZ): frozen-side statement-match harness (imports IGBlueprint.S27Arrival; `example … := fun k hk => n27_1 k hk` against the verbatim Goal text). The draft side is drafts/N27_1Harness.lean, inside C_N27_1. Add $Q/H_N27_1.lean to the probe list of the b65 command.
- If 6.4 passed in b64, the module list is the already-built S06 (no rebuild), which keeps the ticket light.
