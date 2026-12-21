# Four-file ordinary extraction (lead approval 07:24Z, LEAD-EXTRACTION-REVIEW.md): board drafts + verification plan

Files (prospective, sha256 in conservation.log):
- NEW  IGBlueprint/Lib/N15_6Cut.lean. N15_6Q's contiguous `### Dilations of the half-plane` block (dil_pt … image_cut,
  with `variable {f : SphereMap} {r : ℝ}`), 90 lines verbatim, namespace IGBlueprint.Lib.N15_6P.
  Imports: N4_5, N17_2Rev, N61_1K, N9_8D (all S08-free).
- MOD  IGBlueprint/Lib/N15_6Q.lean. Adds `import IGBlueprint.Lib.N15_6Cut` and removes the block; no other byte changes.
  Later declarations do not use the block's `variable`s (checked: no free f/r in later signatures).
- NEW  IGBlueprint/Lib/N6_6PocketSpec.lean. N6_6Pocket lines 36-193 verbatim (sign_ne_zero, sign_mul_self,
  ispec_of_chart, exists_base, exists_ispec), with namespace and opens unchanged (opens N15_6P).
  Imports: N6_6Rec, N4_5H, N17_2Ends, N19_2Geo, N7_1Curve, N6_3Iso, Derivatives, N15_6Cut (all S08-free).
  The moved text uses only cut, cut_eq, cut_off, stripChart_cut and image_cut from N15_6Q, all in the moved block, and
  no N15_6P name (checked).
- MOD  IGBlueprint/Lib/N6_6Pocket.lean. Adds `import IGBlueprint.Lib.N6_6PocketSpec` and removes the moved lines; no
  other byte changes.
check-conservation.py proves reinsertion reproduces both originals byte for byte (run: conservation.log).

Actual verification. This is one normal consolidated ticket, at safe idle only, after primary b-1221-0551 completes:
1. Before applying, at safe idle with no Lean: copy the current built N15_6Q and N6_6Pocket .olean/.ilean (built from
   the original sources; record their sha256) into extraction/old-olean/ for the old-side dump.
2. Apply the four files and recheck the prospective hashes. Record the source manifest.
3. In the ticket:
   - lake build N15_6Cut N15_6Q N6_6PocketSpec N6_6Pocket plus all affected direct consumers (list below), which
     transitively rebuilds their dependents.
   - DeclarationDump new side (four modules), and old side with LEAN_PATH=old-olean:… (two modules).
   - compare: the multiset of (name, kind, type hash, value hash) is identical. Owners change only for the moved
     names, to N15_6Cut / N6_6PocketSpec.
   - #print axioms for every moved name and every remaining public name of both owners: standard-only.
4. Static check: closures of N15_6Cut and N6_6PocketSpec exclude S08.
5. Gates. Then READY with exact evidence for the lead's independent review. No frozen changes and no other owner edits.

Affected direct consumers (import N15_6Q or N6_6Pocket in the current tree): N14_1Law, N15_6R, N3_2ActualLeftCover,
N3_2ShoreGap, N5_3RationalRepresentative, N6_3CoverAll (C1, in pending ticket), N6_6Branch, plus N6_6Pocket itself.
All are rebuilt in the verification ticket; their sources stay untouched.

Prepared tooling (board-only):
- ../stage-next.sh: after b-1221-0551 exits, it checks the original hashes, copies the four files and the eight
  N8_2 drafts into the tree, checks the prospective hashes, and runs the gates. It runs no Lean.
- ProbeDeclOld.lean runs in the probe phase, so `lake env lean` loads the existing oleans built from the original
  sources; no snapshot is needed. AuditDeclNew.lean runs after the build.
- compare-decls.py: the same multiset of (name, kind, type hash, value hash); owners change only
  N15_6Q→N15_6Cut and N6_6Pocket→N6_6PocketSpec.
- Batch modules: N15_6Cut N15_6Q N6_6PocketSpec N6_6Pocket, the 7 direct consumers (N14_1Law N15_6R
  N3_2ActualLeftCover N3_2ShoreGap N5_3RationalRepresentative N6_3CoverAll N6_6Branch), and N8_2Wall N8_2Couple N8_2Prox
  N8_2Shield N8_2Half N8_2PocketTop N8_2Pocket N8_2Root.
