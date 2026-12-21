# Question 003 · Five definition values · 2026-12-20

**ACCEPT all five exact rows.** Under Ahmed’s 16:20 UTC rule I authorize the lead to append the following block once, in this order, to `/mnt/bigfiles/lean-coord-suna/codex-takeover/verification-20261217/ig/audit-defeq.txt` for candidate `28ec5702d82af483210b395c230b9d983ccb1802` against frozen baseline `472f0b54df88b525b9dabe0752b5a892b3efcfd8`.

```text
C IGBlueprint.Passage.confinedHelper def 3180582753 4091915642
C IGBlueprint.Passage.firstAt def 2617372532 2717213664
C IGBlueprint.PlaneRay.clean def 7599139 2674717240
C IGBlueprint.RecordCap.valid def 926016952 2565361980
C IGBlueprint.WallCollar.sector def 1392321610 73658315
```

Only those five complete records are accepted. Keep the historical tools and register, active checker code, `audit-base.txt`, source, proofs and frozen tags unchanged. This decision is independent of Question 002.

| SHA-256 check | Digest |
| --- | --- |
| Active register before append, 88 rows | `c2effd90ab3f03c1a6791796f5b22fa99e98540584f27792e1afa3cb4121b3b6` |
| Exact five rows including final LF, identical to `current-hashes.txt` | `1b74ff06462818446cd99be7f1b6ad0448a5c6c47a9455b39f6f2414ef554e9d` |
| Expected register after direct append, 93 rows | `0d42c263b11e7d69f13487cc0d5eecd5f3bf65d0f16d82524df4e1b2f76d25b8` |

## Independent review

I verified the clean candidate and tag, the active audit rules and the 29a4830 precedent. I checked the evidence in `board2/lead/frozen-defeq-28ec` against the raw LQ logs and the candidate’s audit directory ending in `.vNBQh7`. C1’s final independent ACCEPT at 16:29 UTC agrees.

- All 40 old-context source files in the reconstructed import closure match the frozen commit byte for byte. The five declaring files also match both the published `04ad5918cc682d5d2faae1158670c508c2f69be6` and the candidate. The four other closure files with changes contain added library imports and proof replacements.
- The five old type and value records from `1220-161549-1837666-old-context` match the sealed audit base exactly. The five current rows each occur once in `1220-160740-1815481`. Only the value column changed in each pair.
- I checked the evidence checksums, dump procedure and five fully typed equalities in `Check.lean`. Each compares the current constant with the old explicit body by `rfl`. LQ `1220-161648-1840592` passed with only two auxiliary-lemma warnings. Both proof names have unchanged sealed theorem records. All 46 other explicit `IGBlueprint` names in the checks, counting those two proofs, have unchanged audit rows.
- The same-type constant-false replacement of `Passage.firstAt` failed exactly at `rfl` in `1220-161648-1840593`, with a single type mismatch. The archived negative log matches the raw log byte for byte.

This establishes definitional equality **in the candidate environment** after re-elaborating the old explicit terms. It does not independently compare every transitive dependency across environments or isolate a particular instance as the cause. The evidence meets the active audit’s exact-row standard. No acceptance extends to a different hash.

## Publication condition

The saved audit is byte-identical to the raw LQ output. I compared all 6,480 frozen names in memory. Of 93 differing records, 88 were already accepted and exactly the five above remained. The proposed append leaves zero unmatched records on that output. I independently counted 367 nodes, 60 strict, 4 modulo reviewed externals, 303 open and zero axiom declarations. The imported probes still include the nonstrict helper `IGBlueprint.Lib.N29_1.ae_localRule`. This decision changes no proof classification.

The lead may proceed with the append and full active audit rerun on the same clean built HEAD. Publication remains contingent on successful verification, the complete ledger and all required gates. I reviewed existing evidence without running Lean or builds and wrote only this answer. I did not update the register or publish.

**Decision complete.**
