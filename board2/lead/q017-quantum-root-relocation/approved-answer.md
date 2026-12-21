# Q017 · Relocate only the 76.1 theorem

**APPROVED subject to verification. Q017 supersedes the held Q014 relocation.** Under Ahmed’s 2026-12-20 16:20 UTC rule I authorize the exact prospective frozen revision below **only after direct Q012 has passed the Q015 checks, been adopted and been published**. No other parent, Q014 data split, local instance trial or helper redirect is covered. **Zero audit record changes.** Both 76.1 and 76.2 remain open.

## Exact revision

| Object | Authorized identifier |
|---|---|
| Sole parent | `ca585b100364ff75e214fcdc9ff195b9279cb4ea` |
| Parent tree | `e714b387aec42ed7686a028560c4261e25f6c4ba` |
| Commit | `6a79ad853f186e4395db393db7d9424cbcd2cd68` |
| Resulting tree | `02bec33acd3c958982bf198da6aac39d17575932` |
| `lead/q017-quantum-root-relocation/proposal.patch` SHA-256 | `605af4284d13b20b2997984b53196cec9c85a6220f00dce56a5efa5ee5dea88b` |

I checked both commit objects, reproduced the patch byte for byte and reconstructed the complete tree from the parent with these four files, mode `100644`.

| File | Parent SHA-256 | Proposal SHA-256 |
|---|---|---|
| `IGBlueprint/S76Quantum.lean` | `43a86a599a60a3db77c11dc1083b895a0d96fa5ae6f29ee5a7e5ecf891b5e8ba` | `98344b16080bb00123db4d2d0354444706ed9efa3dfea20b6fa7dc7e57d3594b` |
| `IGBlueprint/S76QuantumArea.lean` | new file | `468f6b548de6943b2c71b655214f0ab8ebfe7b97289424cb62f3de73cd1678b6` |
| `IGBlueprint/S76Welding.lean` | `c047621436ce13852cff654a8962845ffef21f2cb367d4580118a63be7ea5945` | `e36666c2d8d6d79287914b6bce4466219115f8c2ff8ae7cbf1986d0e78b25027` |
| `IGBlueprint.lean` | `a4edaeb7ee98e55a7b0a7eb8f1a871acc607ea97827e9f084d3b84254566da98` | `8566173940c77a61b3d2f04392deba437748db1a253d1d7929e7e8533078ef5e` |

Original `S76Quantum.lean` lines 144–177, including the docstring, theorem, existing `:= by` with `sorry` and trailing blank line, move verbatim. The 1,874-byte block has SHA-256 `85540fe858fe057360fbc2ef24839e8711a00029813af00ba119228c85af9a2c`. Removing exactly that block gives the new `S76Quantum`. The new `S76QuantumArea` imports `IGBlueprint.S76Quantum` and uses the original options, opens and namespace. `S76Welding` changes only its quantum import to `IGBlueprint.S76QuantumArea`, retaining the Q004 ContinuousMap import. The umbrella keeps `S76Quantum` and adds `S76QuantumArea` immediately after it.

The two theorem headers retain their Q002 SHA-256 values, `f9ec643d9ce91aebd6baf9b021764b965209860b91a471b79781dcead818d273` for 76.1 and `a4a8dc32a4af02349e2695385dd74d81dd1af3fbaaddc66269cf89986d9d1333` for 76.2. In particular the measurable readings, Dirichlet area and reflected boundary fields, diffuse full support, and quantification over all charts **inside** each almost-sure event are unchanged. This preserves the simultaneous rule, including random charts, in P12 §§76.1–76.3 and `IG.tex` 32709–32868. No mathematical repair or proof credit follows from this move.

## Owners and digest expectations

Only `IGBlueprint.n76_1` changes owner, from `IGBlueprint.S76Quantum` to `IGBlueprint.S76QuantumArea`. Its name stays fixed. The latter module owns exactly the first row below. The next two remain in `IGBlueprint.S76Quantum` with all other retained declarations, including structure machinery, instance and auxiliaries.

```text
C IGBlueprint.n76_1 thm 411996662 -
C IGBlueprint.n76_2 thm 1262893135 -
C IGBlueprint.quantumQ._proof_1 thm 2547959801 -
```

Keep the original references to `quantumQ._proof_1` in `planeUnitPinned`, `smoothedMedianAt` and `thinInwardLaw`, with respective values `850649384`, `2521899734` and `280789592`. No `smoothedMedianAt._proof_1` may appear. `QuantumBead.goodMark` stays in `IGBlueprint.S76Welding`, as do its other 39 records.

I matched all 146 frozen Section 76 records in `q002-stage76/amended-module-hashes.log` to the Q015 candidate registry and checked the published counterparts in `current-amended-hashes.log` and the old Q014 quantum dump. The following are **expected** SHA-256 digests. Sort the full `C ` lines bytewise, with one LF per line including the last. Require unique names and exact membership before hashing.

| Group | Rows | Frozen | Published |
|---|---:|---|---|
| Original `S76Quantum` or new pair | 75 | `d9c6b2e0b34f139b91b99c54a98a9e8103b20696858cc6fcf695c50dfcef2503` | `2e0dcd2a23b4ae5917771a86503b29b496d22fd9736306edca796a917f894962` |
| New `S76Quantum` | 74 | `ce316e9e7673c32abb870efa9fbd8d7448bcfdcb0d17e119553dcc93235c971b` | `6eca2baf3dc2dbf204e13896b450ee03e6936e14167e459d56ab763676273d43` |
| New `S76QuantumArea` | 1 | `e723a9840e9f704044c8b70fa479ec3c2b2c79d0411221249fdb18f927cc4595` | `e723a9840e9f704044c8b70fa479ec3c2b2c79d0411221249fdb18f927cc4595` |
| `S76Welding` on either side | 40 | `4596bb6a575cb68d75c7cae88334e130e140c6c71b3164510df242e08aef6902` | `dc338e574390ebe2ce0966d07c064ff3fd355de9fe2b7721ab1568d552e5690e` |
| Combined on either side | 115 | `914ac8fc3d813469ffcff8c2165927aaebd658a4714e155a7401cc2ef0dd1074` | `10ae6ddbb2ae6ac26e7a384211bd5b9e576b6f2bf3955659f868a9083344dd14` |

For the same 115 records, sorting full `OWNER <fully qualified module> C ...` lines with the same LF rule gives these additional checks.

| Owner map | Frozen | Published |
|---|---|---|
| Parent | `3480423c46335551b5745ac0b50f4253435a0928a114f88a34a5f45190ca0b06` | `cbb03f7a8838ca14602471efcd6c738230a9da92aed1f7417309986ec28abd33` |
| Proposal | `d40f8f03160f33275b881937ac5898f3bc5d24a5d2590da8a7a59344f8e47f6d` | `c6a254c2a63e8a08c37ee51cf2277b7776eb85e963506635bd39b9656628c0e3` |

The only cross-context differences here are the two existing Q005 definition values. `QuantumBead.geometry` has type hash `4288557192` and values `4128737848` frozen, `3111409427` published. `quantumWedge` has type hash `3038035170` and values `2601743259` frozen, `4267276089` published. Require literal old/new equality **within** each context. Preserve Q015 `audit-base.txt` SHA-256 `802057a454573a2f0213332c12db6481ee5872797465222714bbe5a6179a015e` and `audit-defeq.txt` SHA-256 `42f1fc44e18442a1b64ca8e3afd77695770bf82343c4e96338e6bf108fb95bcb`. No checker, `lake-base`, external approval or dependency record change is authorized.

## Imports and remaining verification

I checked both frozen import graphs. The umbrella reaches all 281 original and all 282 proposed modules under `IGBlueprint/`, acyclically, with the same 367 unique numbered theorems. An import of `S76Quantum` alone now omits 76.1. The umbrella and `S76Welding` still expose it. I found no other direct use in the lead sources.

With the prospective proof import of `IGBlueprint.Lib.N76_1Assemble` in `S76QuantumArea`, I reproduced `root-closure.tsv` exactly from the lead sources and the lead and N1 drafts, SHA-256 `6a9d181ca36d231fe173d117ac9ecbad0c46d03929940064e18c934fb14916f9`. Its 3,425 IGBlueprint modules include the area root. The 3,424 reachable from assembly include `S76Quantum` and have no path to the area root or `S76Welding`. Keep the original `S76Quantum` imports in `N76_1ScalarReadings`, `N76_1CirclePatch` and `N76_1FreeWindowCore`. The additive proof import and proof application are separate integration work.

**Guard against a proof dependency on 76.2.** The assembly closure contains its declaration. Per `nodes.tsv`, 76.1 has no declared ancestors and 76.2 uses both 76.1 and 76.3. Check the actual transitive proof dependencies and imported axioms of any later 76.1 proof. Neither 76.2 nor a hidden admission is available to prove it. Conversely, importing the area or welding module back into `S76Quantum` for 76.2 would create a cycle. The inward-wedge step in `IG.tex` 32909–32954 and DMS `proof.tex` 6656–6664 remains a separate obligation. A further frozen relocation for 76.2 would need its own decision.

1. **Run the paired elaborations before adoption.** Use the exact direct Q012 dependencies on both frozen sides and the identical post-Q012 published dependency snapshot on both published sides. `S25Interior` is transitive. Rebuild each side’s own welding module against its corresponding imports. Check all 115 records, owners, full type representations and definition/opaque values including auxiliaries, and actual umbrella completeness. Compare by declaration after separating the owner lines. The dump’s `-` for theorem values supplies no proof-body evidence.
2. **Hold on any extra, missing or changed declaration or expression.** I confirmed the Q014 extra proof, three changed references and five owner-sensitive binder differences. The old published `n76_1` type contains no `S76Quantum` suffix. Its 133,261-byte `reprStr ci.type` without LF has SHA-256 `28c954715a17a1825f73f92dcd94b21af251d5569bcf1bdd00cad9547ab51d33`. This is a diagnostic from the earlier context. Fresh paired raw equality controls, including binder metadata in the retained `QuantumBead` machinery. Report any difference verbatim for review without normalizing it away.
3. Require independent acceptance, actual LQ full build and affected replay, imported standard-only checks for proofs, unchanged frozen/leak/duplicate gates and the independent 367-node audit with unchanged proof counts for this move. Archive the parent and revised baselines and record Q017, the Q014 supersession, exact hashes, checks and review before advancing the seal.

I ran no Lean or build and made no source, registry or tag changes. Verification and adoption remain with the lead.
