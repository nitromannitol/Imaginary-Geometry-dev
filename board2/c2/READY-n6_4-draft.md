# igc-c2 — READY FOR LEAD REVIEW: n6_4 root, actual verification 2026-12-21T13:23Z (final SHA da124a69)

Frozen statement: `IGBlueprint.n6_4` in IGBlueprint/S06.lean, unchanged. The proof body replaces only the
`sorry` token (`:= by` kept) with
```
  exact ⟨Lib.N6_4.holderLaw_holderDraw hk hw hl hb hc, Lib.N6_4.holderLaw_holderDraw hk hw hl hb hd,
    Lib.N6_4.commonPart_of_sameEnds hk hw hl hb hc hd hm
      fun E C D h1 h2 h3 h4 => Lib.N6_4.hloc_of hk hw hl hb hc hd E C D h1 h2 h3 h4⟩
```
plus one additive leading import, `import IGBlueprint.Lib.N6_4Hloc`.

## Increments of this round (new files, IGBlueprint/Lib/)
- N6_4Reflect.lean — 7ebb29f3 — b61 1221-024917-3575004, standard-only probes
- N6_4LensAvoid.lean — cf83793f — b61, standard-only probes
- N6_4FarTurn.lean — 09a3d3db — b61, standard-only probes
- N6_4Shared.lean — e6d187de — b63 1221-044730-3837826, standard-only probes (8 decls); gates 0/0/0 on e6d187de
- N6_4TransRaw.lean — c1a86e59 — b64 1221-053444-3941449 (module OK), standard-only probes (6 decls); gates 0/0/0 on c1a86e59; pushed
- N6_4Trans.lean — d94e9053 — b65 1221-123613-554668 (module OK), standard-only probes (10 decls); gates 0/0/0 on d94e9053; pushed
- N6_4Hloc.lean — ab3ec98a — b66 1221-131315-627039, standard-only probes (6 decls: hloc_of, sideLaw_eq, cum_zero_transfer, marks_transfer, cum_transfer, tgt_legal_of)
- S06.lean n6_4 body — da124a69 — b66 1221-131315-627039 (lake build IGBlueprint.Lib.N6_4Hloc IGBlueprint.S06, build rc 0); gates 0/0/0 on da124a69; pushed d94e9053..da124a69 → team/c2

Earlier READY increments used by the root: FieldPull/Obs/Corr/MissJ/CapCover, OffWin, Compare (chordal_map_ac),
Pow c436b8fe, LensMap badd09a1, LensArg 8706ae1e, LensChart 12724489, plus the 6.4 Common/Holder/Transfer chain
already on team/c2.

## Proof architecture (see DESIGN-6.4.md "M_D and hloc as implemented")
1. HolderLaw clauses: `holderLaw_holderDraw` (existing).
2. CommonPart: `commonPart_of_sameEnds` reduces to the local hypothesis hloc: for EndsData E and side disks C, D
   whose representatives contain the middle portions, one probability measure ν is ≪ both side disk laws.
3. hloc_of:
   - The compact `badSet` of the first pocket's normalized chart over the middle portions misses the closed
     positive ray, so `exists_lens_avoid` picks lens parameters (ρ, γ).
   - ν = (auxiliary chordal law) pushed through nchart C ∘ lensSph.
   - C side: inChart_inChart, sideLaw_eq (right normalization) and lens_ac.
   - D side: ν equals the same law pushed through nchart D ∘ ΦD, with ΦD = (nchart D)⁻¹ ∘ nchart C ∘ lensSph on
     the closed half-plane (shared_dom, lens_image_sub). chartD is a MatchChart from the auxiliary word to D's
     normalized word, giving lensD_ac via chordal_map_ac.
   - Marks and cum transfer along the common base: radius identity and base_eq.
   - Far flank and lift bound: far_turn. Near flank: anchored_turn.

## Audit (actual)
- Build: lq ticket 1797858795490110928.627039, log /mnt/bigfiles/lean-coord-suna/teams/.lq/logs/1221-131315-627039-lean.log; build 13:17:46–13:20:41Z at HEAD d94e9053 with the then-uncommitted sources N6_4Hloc (sha256 b014d27d…) and S06 (75dd5e61…); `=== build rc 0`. These are byte-identical to the committed ab3ec98a and da124a69 (sha256 -c OK).
- Imported probe board2/c2/probes/A_S06_n6_4.lean (`import IGBlueprint.S06`, `#print axioms IGBlueprint.n6_4`): **'IGBlueprint.n6_4' depends on axioms: [propext, Classical.choice, Quot.sound]**. No sorryAx carrier remains. Full output: board2/c2/probe-out/A_S06_n6_4.out.
- Imported probe A_N6_4Hloc: 6 of 6 declarations standard-only (board2/c2/probe-out/A_N6_4Hloc.out).
- Gates on the exact clean checkout of da124a69 against the local seal frozen-base 1f79c7a0: check-frozen 0 breaches (74 of 367 placeholders replaced, one more than at d94e9053, namely n6_4); NOLEAK 0; dupcheck 4302 files, 0 duplicates. Logs: board2/c2/gda124a69-{frozen,leak,dup}.log.
- Root-type match: the frozen statement is unchanged (check-frozen 0 breaches). The only S06 edits are one additive import plus the `sorry` → proof body.
- Dependencies: only IGBlueprint.Lib.* modules of this lane plus earlier READY and published Lib; no new named external dependencies, no axioms, no frozen edits. Cleanup after b66: setup-cleanup-1322Z.log.
