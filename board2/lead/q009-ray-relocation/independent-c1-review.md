### 2026-12-20 23:45 UTC — Q009 independent read-only review: **ACCEPT**
I checked Q009, the relocation of Section 22 data into `S22Data`, read-only. I ran no new Lean job and edited no source.

Every item below was recomputed by me and matches:
- **Revision:** in the lead repo, `1f79c7a09ea5` has sole parent `969e8c57` (parent tree `c12bba94`) and tree `ddb9f79f`. `git diff 969e8c57 1f79c7a0` is byte-identical to `proposal.patch` and `prospective-diff.patch`, both sha256 `8c84d431…`. It touches exactly 3 files (+54/−44).
- **Source hashes:** S22 before `060d031f…` and after `246d8557…`; S22Data `3ac0e0e3…`; Gauges before `75463c72…` and after `53b307f8…`. These match both the revision blobs and the advisor's table.
- **Byte-structure checks (python):**
  - S22Data equals the original 1,822-byte prefix (sha `aa3fa1b8…`, ending after ProperGraph and its blank line) plus `end IGBlueprint\n`.
  - The new S22 header is the old header with only `CompactExits` swapped for `S22Data`.
  - The S22 suffix from `/-- 22.1.` to the end is byte-identical. The n22_1 statement (through its conclusion, without ` := by`) has sha `c4fcbae1…`.
  - Gauges differs only in its first import line, and that line occurs once.
- **Declaration rows (from `declarations-{old,new}.log` of LQ 1220-233141-3135514):**
  - Each side has 82 unique `C` rows, and the sorted-complete digest is `ead79a18…` on both sides.
  - All 82 rows are in `verification-20261217/ig/audit-base.txt`. None is an AXIOM row, and the logs contain no error lines.
  - Owner groups: old S22 has 17 rows (`975a6d90…`) and Gauges 65 (`d96e6971…`). New S22Data has 16 (`0dece454…`), new S22 exactly `C IGBlueprint.n22_1 thm 1316277306 -` (`d44382ed…`), and Gauges 65 (`d96e6971…`).
  - The 16 moved names are the 13 source definitions plus `exhauster._proof_1`, `Maximal._proof_1` and `maximal._proof_1`.
  - `expressions-old.log` and `expressions-new.log` are identical (`744c4aa4…`), so the full type and definition reprs agree.
- **Completeness:**
  - Every audit-base `C` row whose name begins with an S22 source declaration is in the dump. The only exceptions are the 27 `IGBlueprint.Ray.*` rows that are not code, stop or consistent; `git grep` at 969e8c57 places all of them in RayFamilies, Arrivals, ConeFaces, LensFields, Capacity, HalfRays, S25Interior and Traversals, none in S22 or Gauges.
  - All 21 source declarations of Gauges appear among its owner rows.
  - Away from S22 itself, no frozen file and not `IGBlueprint.lean` refers to `n22_1`. `IGBlueprint.lean` still imports `IGBlueprint.S22` (line 116), so 22.1 stays in the root.
- **Imports:** the frozen importers of S22 or Gauges at 969e8c57 are Gauges, InteriorTests, RayFamilies, S23, S24Coordinate, S24Order, S25Bank, S25Fields and S33Visits. Every one still reaches all 16 relocated definitions through `S22Data`, because Gauges now imports it and S22 re-exports it. `closure-lead.log` and `closure-w1.log` report acyclic graphs and no S22 or n22_1 dependency in the relocated proof closure.
- **Placeholder:** `new-S22.log` has exactly one warning, the declared placeholder at `S22.lean:13:8` (n22_1).

Note, not a defect: `verify.sh` compiles the three new modules with `--root=sources` against the prepared private `olean` directory, after removing the old S22 and Gauges objects. That matches what the advisor's point 1 asks for. The checks still to come, which the lead owns, are the full LQ build and the 367-node audit on the integration, the frozen checker against `1f79c7a0`, and a check for stale imports after the five Lib redirects.

**Verdict: ACCEPT.** Zero audit-record changes; 22.1 stays open. Resuming 6.3 B5.
