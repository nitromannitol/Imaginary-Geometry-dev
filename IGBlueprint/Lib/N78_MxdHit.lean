import IGBlueprint.Lib.N78_MxdTgt
import IGBlueprint.Lib.N78_MocInn
import IGBlueprint.Lib.N42_2_Avoid
import IGBlueprint.Lib.N27_4_ArcRead

/-!
# Node 78.1, `corr_cell`: the stopped line enters the half plane

`ae_hit`: a line stopped at a closed set which does not contain 0 has almost surely a point in the open half plane.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real ENNReal

namespace IGBlueprint.Lib.N78_Mxd

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib

variable {k : ℝ} {w : Word} {S : Set Sph}

/-- The start of a dense simple curve is not left along the boundary. -/
theorem hit_of {c : Curve} (hs : c.Simple) (h0 : c.run 0 = pt 0) (hd : c.trace ⊆ closure (c.trace ∩ half)) (hS : IsClosed S) (hz : pt 0 ∉ S) :
    ((c.through S).trace ∩ half).Nonempty := by
  have hpos : 0 < c.firstTime S := N27_4.firstTime_pos hS (by rwa [h0])
  have hle : c.firstTime S ≤ 1 := (N37_3.firstTime_mem c S).2
  have hF : IsClosed (c.run '' Icc (c.firstTime S) 1) := (isCompact_Icc.image (N17_2Window.continuous_run c)).isClosed
  have hn : pt 0 ∉ c.run '' Icc (c.firstTime S) 1 := by
    rintro ⟨t, ht, e⟩
    have h1 : t = 0 := hs ⟨hpos.le.trans ht.1, ht.2⟩ ⟨le_rfl, zero_le_one⟩ (e.trans h0.symm)
    linarith [ht.1]
  have h1 : pt 0 ∈ c.trace := ⟨0, ⟨le_rfl, zero_le_one⟩, h0⟩
  obtain ⟨x, hx, ⟨t, ht, rfl⟩, hh⟩ := mem_closure_iff.1 (hd h1) _ hF.isOpen_compl hn
  refine ⟨c.run t, ?_, hh⟩
  have h2 : t < c.firstTime S := by
    by_contra h
    exact hx ⟨t, ⟨not_lt.1 h, ht.2⟩, rfl⟩
  rw [Curve.through, N15_1.trace_part c le_rfl hpos.le hle]
  exact ⟨t, ⟨ht.1, h2.le⟩, rfl⟩

theorem ae_hit (hk : flowing k) (hw : w.ready) (hS : IsClosed S) (hz : pt 0 ∉ S) : ∀ᵐ c ∂stopLaw k w S, (c.trace ∩ half).Nonempty := by
  have ho : ordinary k := ⟨hk.1, hk.2.le⟩
  have hh : IsOpen half := OnePoint.isOpenEmbedding_coe.isOpenMap _ N1_1.isOpen_H
  have hm : MeasurableSet {c : Curve | (c.trace ∩ half).Nonempty} := by
    have e : {c : Curve | (c.trace ∩ half).Nonempty} = {c : Curve | c.trace ⊆ halfᶜ}ᶜ := by
      ext c
      exact (not_disjoint_iff_nonempty_inter.symm.trans (not_congr subset_compl_iff_disjoint_right.symm))
    rw [e]
    exact (N42_2.measurableSet_trace_closed hh.isClosed_compl).compl
  rw [stopLaw_chord hk hw hS]
  refine (ae_map_iff (N37_3.measurable_through hS).aemeasurable hm).2 ?_
  obtain ⟨h1, h2, h3, -⟩ := N8_1Fin.rdr_spec ho hw
  have h5 : ∀ᵐ c ∂chordal k w, 0 < (N8_1Fin.rdr k w c).life := by
    have h := N6_2Assembly.ae_life_pos ho hw
    rw [← h2] at h
    exact ae_of_ae_map h1.aemeasurable h
  have h6 : ∀ᵐ c ∂chordal k w, c.trace ⊆ closure (c.trace ∩ half) := by
    filter_upwards [h3, h5] with c hc hl
    have := N78_Moc.path_dense hc.2 hl
    rwa [hc.1] at this
  filter_upwards [h6, N5_2.ae_chordal_simple_ready hk hw, N15_1.ae_start_ready hk.1 hw] with c a b d
  exact hit_of b d a hS hz

end IGBlueprint.Lib.N78_Mxd
