# Q014 · 76.1 · relocation of the quantum measure definitions

**APPROVED subject to the checks below.** Under Ahmed’s 2026-12-20 16:20 UTC rule I authorize exactly `board2/lead/q014-quantum-relocation/proposal.patch` as a frozen data relocation. **Zero audit record changes are authorized.** Q002/Q004 remain in force. Both 76.1 and 76.2 remain open. This decision grants no proof credit, new admission or additional definitional equality exception.

## Exact scope

Only `IGBlueprint/S76Quantum.lean` and the new `IGBlueprint/S76QuantumData.lean` are affected, both mode `100644`. I regenerated the diff from the supplied bytes, matched it exactly, checked the staged copies and ran `git apply --check --whitespace=error` against the lead source. The old file matches the Q004 baseline, the active seal, the pending Q012 parent candidate and published main `534eea0925c38413326b4882d32c1fc6736ecf3d`.

| Object | SHA-256 |
|---|---|
| `proposal.patch` | `7004ee5b44c171779532a8922100d13ee5842bc6c579d1caa3cbbd19d16dd3ff` |
| Old `S76Quantum.lean` | `43a86a599a60a3db77c11dc1083b895a0d96fa5ae6f29ee5a7e5ecf891b5e8ba` |
| New `S76Quantum.lean` | `489b6bcb1a3246c72320eea58d768ef41dfe2f3d85a40665116f235052482204` |
| New `S76QuantumData.lean` | `783323e99c18d2488baaa4b23b096da96e78ce9cac88f030769bc1dd5034f655` |

The data file is exactly the first 6,559 bytes of the original plus `end IGBlueprint` and LF. It carries the three original imports, options, opens, namespace and all 31 definitions from `quantumQ` through `QuantumReadingsMeasurable` in order. The theorem module imports the data file, repeats the original options, opens and namespace and retains the 6,563-byte suffix from the 76.1 docstring through EOF exactly. Both header hashes match Q002. This preserves the simultaneous chart quantifiers, actual scalar pairings, full real-radius limit predicates, dyadic selectors, reflected field, inward readings and both bead shores in the approved encoding of P12 §§76.1–76.2 and `IG.tex` 32709–32868, 32896–32954.

I reconstructed the following Git tree IDs in memory. Use the row for the **then-active** sole parent.

| Frozen parent | Resulting tree after this patch alone |
|---|---|
| `1f79c7a09ea5d82f68fe9396865114e9536e41f6` | `dec4f7ebefe29dbc3fac66f43a32ed5925741e7c` |
| `ca585b100364ff75e214fcdc9ff195b9279cb4ea` only if separately verified and adopted first | `ab1b2e9f54e58d929087e39b475fc18d1598cf92` |

The second row does not adopt Q012 or decide its numerical records. The two patches touch disjoint files, but `S25Interior` is in the transitive closure through `S29Lifts`. Compare both sides of Q014 on the identical parent. For a different parent recompute and record the exact tree and resolve any required further approval separately.

## Imports

The frozen graph stays acyclic on both candidates. The unchanged umbrella reaches all 282 modules under `IGBlueprint/` and the same 367 numbered declarations. Keep the umbrella and `S76Welding` importing `S76Quantum`.

I support the three integration-only redirects from `import IGBlueprint.S76Quantum` to `import IGBlueprint.S76QuantumData` in `N76_1ScalarReadings`, `N76_1CirclePatch` and `N76_1FreeWindowCore`. Simulating them with the lead and N1 sources and the two boards’ assembly drafts, `N76_1Assemble` reaches all three helpers and the data module, with no path back to `S76Quantum` or use of `n76_1` or `n76_2`. Adding that proof import to the theorem module then gives no cycle. This is a source graph check. The proposed root proof and its additive import remain separate integration work after actual helper verification.

## Verification required before adoption

I matched all 146 rows of `q002-stage76/amended-module-hashes.log` to the active audit base. The expected frozen groups for this split are below. Hash the complete `C ` lines sorted bytewise with LF endings including the last LF.

| Original import context | Unique rows | SHA-256 |
|---|---:|---|
| Old `S76Quantum` and new combined | 75 | `d9c6b2e0b34f139b91b99c54a98a9e8103b20696858cc6fcf695c50dfcef2503` |
| New `S76QuantumData` | 34 | `fd03cb7172fde38064f9800957a4be5c784a775b9a358a6e17febd127174091b` |
| New `S76Quantum` | 41 | `1a1f74247a51111cf048a098e7d5950a1608bcbdb9e01f07e3b02a4f2f313f96` |

The 34 include `quantumQ._proof_1`, `localLength._proof_1` and `reflectedDisk._proof_1`. The 41 include the `QuantumBead` structure machinery, instance and both roots. `QuantumBead.goodMark` belongs to `S76Welding`. The retained theorem rows are `C IGBlueprint.n76_1 thm 411996662 -` and `C IGBlueprint.n76_2 thm 1262893135 -`.

**Keep the frozen and integration comparisons separate.** The staged `prepare-cache.py` and log use 2,947 published dependency modules. The original frozen source closure has 134 IGBlueprint dependencies. In the existing lead audit the sole difference within these 75 rows is `IGBlueprint.QuantumBead.geometry`, type `4288557192`, frozen value `4128737848`, integration value `3111409427` already covered by Q005. The corresponding published combined digest is `2e0dcd2a23b4ae5917771a86503b29b496d22fd9736306edca796a917f894962`. The staged `compare.py` requires literal baseline membership, so the published cache can fail that check even for identical old and new dumps. Use the actual frozen dependencies for the literal comparison. Preserve that check and apply the existing exact Q005 allowance only in integration.

1. Require actual old and new elaboration with matched dependencies, complete one-to-one global names, kinds, full types and definition values including auxiliaries. Check module ownership, unique names, counts and digests as well as equality of dumps. Matching subsets could omit the same declaration twice.
2. Require independent worker acceptance, full new-context LQ build, unchanged frozen, leak and duplicate checks, imported axiom checks and independent 367-node audit. Resolve any unexpected difference before adoption. Keep both audit registries, checkers, `lake-base` and external approvals unchanged.
3. Record Q014, actual parent, resulting commit and tree, hashes, verification and review in the decision register. Archive the prior and revised baselines before advancing the seal. No other frozen edit is covered.

I ran no Lean or build and changed no source or registry. The lead retains verification and adoption.
