## 2026-12-21T06:12:26Z — Q012/Q015 independent read-only actual comparison review: **ACCEPT** (direct route); no discrepancy
I ran no Lean and no LQ, and made no live, registry or tag edits. My checks were Python and read-only git (my repo, and the lead repo via git -C …/lead/lean cat-file/diff only).
1. **Hashes.** I recomputed all files. Each matches advisor/answers/015.md:
   - audit-base-before 82d1f04a…1c33888
   - candidate 802057a4…179a015e
   - row-delta a2280be3…0fe3106c
   - old-decl 610de269…95851a
   - new-decl 1a79a67b…7046ea
   - prospective-diff.patch e7e1fa21…791b9f
   - 012.patch aba27369…564b7
   - S25Interior old 8b4878fb…09c14a9c and new 98040844…5d9e9
   The active verification-20261217/ig/audit-base.txt is byte-identical (cmp) to audit-base-before.txt.
2. **Registry bytes.** `diff before candidate` shows exactly one changed line, line 394: `C IGBlueprint.Aimed def 1141422911 727039327` → `… 60769315`. Sizes are 370473 → 370472 (LF preserved). Nothing else changed.
3. **Commit, tree and parent.**
   - ca585b10 (lead repo): the object hash recomputes exactly; tree e714b387; sole parent 1f79c7a0. git diff --raw shows only `:100644 100644 818af6a2 7d3a78f8 M IGBlueprint/S25Interior.lean`, and the diff sha256 = e7e1fa21 = prospective-diff.patch.
   - I independently recomputed tree e714b387 from 1f79c7a0's tree with only that blob substituted, in Python without writing objects, and got an exact match.
   - Blob 818af6a2 = git hash-object of old/…/S25Interior.lean, and it is also the blob at 1f79c7a0 and at published 534eea09. Blob 7d3a78f8 = new/….
   - Q014 route, for the record: 8d66b021 recomputes; sole parent 86667078 (Q014, whose parent is 1f79c7a0); same raw diff and diff sha. Its tree ab1b2e9f recomputes exactly. Q014 itself remains held, per 015.
4. **Names, types, owners and values.** I parsed both dumps independently:
   - Both dumps have the same 5 names with no errors, all with owner IGBlueprint.S25Interior.
   - kind and type hash are identical, and the full type repr is byte-identical for all 5, including n25_6 (thm 812024330 -).
   - The values of Ray.fresh, Ray.lands and terminalTest are byte-identical. Only the Aimed value differs.
5. **Sole Aimed replacement, structural.** I parsed both Lean.Expr reprs into trees:
   - Old has exactly one And node whose first conjunct has head IGBlueprint.IsComp.
   - In new, at the same path, that node is And (LE.le … A X) (And E1 (And E2 REST)). The subset arguments are exactly IsComp's last two arguments (X = half \ c.trace, A), reversed.
   - E1 and E2 both have head Filter.Eventually. E1 mentions Curve.trace and realPt; E2 mentions exchange, Exists and Eq.
   - REST is identical, and the whole tree outside the replaced node is identical. This is exactly 012.patch: IsComp (half \ c.trace) A became A ⊆ half \ c.trace ∧ (∀ᶠ u in 𝓝 0, F (realPt u) ∈ c.trace) ∧ (∀ᶠ u in 𝓝 0, ∃ v, F (exchange (realPt u)) = realPt v).
6. **Dependency context.** It is the actual published one, not a rebuilt minimal frozen closure:
   - prepare-cache.py asserts the lead tree is at HEAD 534eea09 and clean. It copies the transitive IGBlueprint import closure of S25Interior, and its log reports 1142 modules and 2284 artifacts.
   - I recomputed the closure from git objects at 534eea09 and got 1142 modules. The snapshot holds exactly those .olean files (none missing, none extra), plus the compiled S25Interior.olean.
   - All 1142 snapshot .olean files are sha256-identical to the ones in my own independently built tree, which has the same 534eea09 sources for this closure.
   - verify.sh uses the same LEAN_PATH=olean:… for both sides: old compile then dump, then new compile then dump. The build logs show only the pre-existing sorry warning (old 51:8, new 53:8, shifted by the +2 lines), so 25.6 stays open.
   - LQ 1221-050712-3884763 records Q012 rc=0 with the same compare output. The first attempt (1221-033815-3691726) failed only on the missing InteriorTests.olean overlay, as preserved.
Verdict: **ACCEPT** Q012 direct route ca585b10 / tree e714b387 / parent 1f79c7a0 with the single registry line-394 replacement. Q014 route stays conditional on Q014's own adoption; Q014 is not reviewed here.
