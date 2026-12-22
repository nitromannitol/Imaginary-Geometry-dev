import IGBlueprint.Lib.N12_1FinRun

/-!
# Node 12.1: triviality of the observed end germ

`n12_1`: the exact statement of the node, with no hypothesis.

The laws of the walks, of a run and of a redraw, for two inputs with the same stubs, agree on the sets which
are measurable for all small stubs, with values `0` and `1` only (`wk_tt`, `exists_rep`, `rd_tt`). The records
`J h` for large `h` are fixed by the small stubs (`mat_of`), so the same holds for the completed joint germ of
the records, and the distance of the laws of the records tends to `0` (`gl_of_tt`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical NNReal ENNReal

namespace IGBlueprint.Lib.N12_1Fin

open IGBlueprint
open IGBlueprint.Lib.N9_4Fin (rd wk GP)

/-- **Node 12.1: triviality of the observed end germ.** -/
theorem n12_1 (k : ℝ) (hk : ordinary k) (p : Profile) (hp : p.valid) (hw : p.one = none) :
    (∀ x y, Middle x → Middle y → SameStubs x y →
      GermAndLimit (p.K k x) (p.K k y) jWalk ∧
      ∀ n, GermAndLimit (p.runLaw k n x) (p.runLaw k n y) jRun) ∧
    ∀ s t, usable s → usable t → SameStubs s.1 t.1 → SameStubs s.2 t.2 →
      GermAndLimit (p.redraw k s) (p.redraw k t) J := by
  refine ⟨fun x y hx hy h => ?_, fun s t hs ht h1 h2 => ?_⟩
  · have hr := same_tw hx.2.1 hy.2.1 h
    refine ⟨?_, fun n => ?_⟩
    · have key := gl_of_tt flt_twW (wk_tt hk hp hx hy hr) (e := id) measurable_id (obs := jWalk) measurable_jWalk
        (fun h h' h0 hh v w e => jWalk_mono h0 hh e) (S := SW')
        (ae_add_measure_iff.2 ⟨(wk_good hk hp hx).mono fun _ h => sw_good h.1, (wk_good hk hp hy).mono fun _ h => sw_good h.1⟩)
        fun v hv w hw h => jWalk_of hv hw h
      rwa [Measure.map_id, Measure.map_id, ← N9_4Fin.K_eq hw, ← N9_4Fin.K_eq hw] at key
    · obtain ⟨r⟩ := exists_rep hk hp hw n
      rw [r.eq x hx, r.eq y hy]
      exact gl_of_tt r.flt (r.tt x y hx hy hr) r.he measurable_jRun (fun h h' h0 hh v w e => jRun_mono h0 hh e) (S := r.S)
        (ae_add_measure_iff.2 ⟨r.good x hx, r.good y hy⟩) r.rcd
  · obtain ⟨M, hM⟩ := usable_gp hs
    obtain ⟨M', hM'⟩ := usable_gp ht
    have r1 := same_tw hs.2.2.1 ht.2.2.1 h1
    have r2 := same_tw hs.2.2.2.1 ht.2.2.2.1 h2
    have key := gl_of_tt flt_tw (rd_tt hk hM hM' r1 r2).1 (e := id) measurable_id (obs := J) measurable_J
      (fun h h' h0 hh v w e => J_mono h0 hh e) (S := {c | Middle c})
      (ae_add_measure_iff.2 ⟨(rd_tt hk hM hM (Rel.refl _) (Rel.refl _)).2, (rd_tt hk hM' hM' (Rel.refl _) (Rel.refl _)).2⟩)
      fun v hv w hw h => by
        obtain ⟨H, h0, m⟩ := mat_of (mid_good hv) (mid_good hw) h
        exact ⟨H, h0, m.J⟩
    rwa [Measure.map_id, Measure.map_id, ← N9_4Fin.redraw_eq hw, ← N9_4Fin.redraw_eq hw] at key

end IGBlueprint.Lib.N12_1Fin
