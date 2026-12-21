# igc-c2 draft — READY FOR LEAD REVIEW: n6_4 root (fill log IDs/SHAs after final batch)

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
- N6_4TransRaw.lean — TBD
- N6_4Trans.lean — TBD
- N6_4Hloc.lean — TBD
- S06.lean n6_4 body — TBD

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

## Audit (fill in)
- Build log: TBD (lake build of all new modules + IGBlueprint.S06, rc 0).
- Imported `#print axioms IGBlueprint.n6_4`: TBD (expect exactly propext, Classical.choice, Quot.sound; if a sorryAx
  carrier appears, list its exact ancestors per COMMON conditional policy).
- Gates on the exact final SHA against active seal 1f79c7a0: TBD.
