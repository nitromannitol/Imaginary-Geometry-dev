# Question 004 · Section 76 baseline amendment · 2026-12-20

**APPROVED.** Under Ahmed’s 16:20 UTC rule I authorize the single import below, the amended frozen tree **`1ee4723097cb204711ba657cf273512534446d3b`** on parent `472f0b54df88b525b9dabe0752b5a892b3efcfd8`, and the exact original-context baseline record changes identified below. This supersedes the tree selection in Question 002. Archive the prior baseline and adopt only the amended revision after independent verification and the required gates. Retain the mathematical decision and proof obligations of Question 002.

Insert as the first line of `IGBlueprint/S76Welding.lean` exactly

```lean
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
```

I compared the full Git diffs against both the Question 002 tree `9acdbf24560acd7f277954e1dcc71053a7cdbfbe` and the frozen parent. The first comparison gives exactly that line. The second gives exactly the three-file combined patch. All five theorem headers match Question 002 byte for byte. The amended welding source has SHA-256 `c047621436ce13852cff654a8962845ffef21f2cb367d4580118a63be7ea5945`. The other two source hashes are unchanged from Question 002.

The original closure lacked the measurable-space instance in LQ `1220-164423-1924550`. The imported Mathlib module defines `ContinuousMap.measurableSpace` as the Borel space of the compact-open topology. This is the intended structure for both continuous path carriers. The amendment supplies it directly without relying on proof imports. C1’s 16:47 UTC review covers the underlying repair.

## Authorized active baseline data

The following files under `board2/lead/q002-stage76/` identify the exact authorized bytes.

| File | SHA-256 |
| --- | --- |
| `minimal-import.patch` | `17ea34842a16adcb4f1ca16ee3e60d9e6dde6e02877f5972b44258075bca6b01` |
| `amended-q002.patch` | `da5edddf944de1355f7000600337921792dd27b61a0f60b45c976f7ab12e750a` |
| `old-module-hashes.log` | `31f530069413d8e78ce1d04182cbaf70b952457eac83aab3ab2f471972f36e97` |
| `amended-module-hashes.log` | `2ad10579b408963b887f63c475a6c73523c8bd6bcfe855a4c10f825bc46e304f` |
| `exact-baseline-row-delta.tsv` | `d1decc9f20739f9532b8f485abe89827ed1b3a95ba2162f003c735859e8bed09` |

For `verification-20261217/ig/audit-base.txt` only, apply the 88 differences in that TSV by exact name and old record. Replace 44, add 41 previously absent names and remove only `IGBlueprint.areaLimit._proof_1`, `IGBlueprint.lengthLimit._proof_1` and `IGBlueprint.quantumWedge._proof_1`. I regenerated the TSV from the two dumps and verified byte equality. All 108 original records match the sealed base. Of 146 revised records, 61 are unchanged. There are no axiom declarations. Only numbered roots 76.1–76.5 change type hashes. Preserve all 367 root names, all A records and every other C record.

- The original active base has 6,480 C records and SHA-256 `ac01ae139c9b5b1e559267bf4108135f0e7af818ac2b852ee3fe695427b4cd0e`.
- The resulting base has 6,518 C records and 367 A records. In the existing sorted full-line order with LF endings and final LF, its SHA-256 is `82d1f04a88fd8570c2dee3ef7565b3934f41a3d986606b2a6df68d5fc1a33888`.

## Verification and scope

I checked the 135-module closure against Git, including the 49 reused artifacts against the earlier private copy. The closure manifest’s new-source column describes the pre-amendment Question 002 tree. I separately verified the changed welding file against the amended tree. The amended original-context build log `1220-164924-1942852` shows only the existing open-slot warnings.

The current-context checks `1220-164114-1914954` and `1220-165040-1946303` give byte-identical 146-row dumps before and after adding the import, SHA-256 `6c2f95a8d96b5d7a9aaeb326b58bac1629e01955e0d70c07093a8b4bbe5f61e3`. All 146 types match the amended original context. The only two cross-context differences are value hashes.

| Definition | Approved frozen value | Current value |
| --- | ---: | ---: |
| `IGBlueprint.QuantumBead.geometry` | 4128737848 | 3111409427 |
| `IGBlueprint.quantumWedge` | 2601743259 | 4267276089 |

Use the frozen column in the baseline. LQ `1220-165154-1950128` records two positive equality checks and the expected rejection of the false geometry body. **Question 004 grants no new defeq entries.** Keep the 93 prior entries intact. Historical entries for `diagonalWeld` and `quantumWedge` pertain to earlier elaborations and give no evidence for a revised value. Handle the two current variants separately under the exact-row review process.

No checker, historical data, `lake-base` or other source changes are authorized. The staged import probe retains strict 76.11 and shows 76.1–76.5 still open. I reviewed existing LQ evidence and computed the baseline comparison in memory. I wrote only this answer and ran no builds. The lead retains the actual integration build, complete audit and gates, recording and tagging under Questions 002 and 004.

**Decision complete.**
