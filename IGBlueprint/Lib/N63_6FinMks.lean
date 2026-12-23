import IGBlueprint.Lib.N63_6FinSeg
import IGBlueprint.Lib.N4_1Final

/-!
# Node 63.6: `MarkStep`

One Borel set of samples, full for every ready word, on which the chords of two marked windows are compared in all pairs of charts.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric Complex

namespace IGBlueprint.Lib.N63_6Fin

open IGBlueprint IGBlueprint.Lib
open N62_4 N62_4ChartLaw N6_3Nest N4_1

theorem marks_fin (w : Word) : w.marks.Finite := N42_1Fin.marks_finite w

theorem markStep : MarkStep := by
  intro k hk
  have hG : MeasurableSet ChartCodeGood := N62_4ChartLaw.measurableSet_univGood
  choose R hRm hR using fun i => meas_cw k hG i
  obtain ⟨G, S, E, U₀, hU₀, hfull, hT, hC⟩ := exists_carrier hk.1 (N4_1Final.n4_1 k hk.1).1 gauss diskRadiiNest diskRadiiNest_valid
    primCode (fun X z => (logCode X z).im) measurable_primCode (Complex.measurable_im.comp measurable_logCode)
    (fun _ => cnSet k) (fun _ => meas_cnSet k hG) R hRm fun i w x hw hx => by
      obtain ⟨L, h1, h2, h3, h4, h5, h6, h7⟩ := code_launch hk.1 i hw hx
      rw [hR i _ hx] at h3 h4
      exact ⟨L, h1, h2, h3, h4, h5, h6, h7⟩
  obtain ⟨S₂, h3, h4⟩ := N62_8Fin.exists_path_carrier ⟨hk.1, hk.2.le⟩
  refine ⟨{p | (cn k p.1, p.2) ∈ U₀} ∩ S₂, (hU₀.preimage (((meas_cn k).comp measurable_fst).prodMk measurable_snd)).inter h3.1,
    fun w hw => ?_, ?_⟩
  · have h5 := hfull (cn k w) (cn_ready hk.1 hw)
    rw [cn_paired hk.1 hw.1] at h5
    filter_upwards [h5, h3.2.2 w hw] with z a b using ⟨a, b⟩
  · intro p hp q hq L θ L' θ' SL SL' hf hh r hr
    obtain ⟨a1, a2, a3, -⟩ := h4 p hp.2
    obtain ⟨b1, b2, b3, -⟩ := h4 q hq.2
    have hw₁ := cn_ready hk.1 (h3.2.1 p hp.2)
    have hw₂ := cn_ready hk.1 (h3.2.1 q hq.2)
    have hT₁ : ∀ᵐ X ∂gauss, ∀ i, (cn k p.1, X) ∈ cnSet k → G i (cw k i (cn k p.1, X), E i (X, p.2.2)) = S i (X, p.2.1) :=
      (hT _ hp.1).mono fun X h i hi => by rw [hR i _ hi]; exact h i hi
    have hT₂ : ∀ᵐ X ∂gauss, ∀ i, (cn k q.1, X) ∈ cnSet k → G i (cw k i (cn k q.1, X), E i (X, q.2.2)) = S i (X, q.2.1) :=
      (hT _ hq.1).mono fun X h i hi => by rw [hR i _ hi]; exact h i hi
    have hheight : ∃ T : Set ℝ, T.Finite ∧ ∀ u ∈ Ioo (-1:ℝ) 1, u ∉ T →
        (cn k p.1).heights k (L u).re = (cn k q.1).heights k (L' u).re := by
      obtain ⟨A₁, hA₁, hA₁'⟩ := cn_heights hk.1 p.1
      obtain ⟨A₂, hA₂, hA₂'⟩ := cn_heights hk.1 q.1
      have W := SL.wl one_pos le_rfl
      have W' := SL'.wl one_pos le_rfl
      refine ⟨_, (W.pre (hA₁.union (marks_fin p.1))).union (W'.pre (hA₂.union (marks_fin q.1))), fun u hu hn => ?_⟩
      have hn₁ : (L u).re ∉ A₁ ∪ p.1.marks := fun h => hn (Or.inl ⟨hu, h⟩)
      have hn₂ : (L' u).re ∉ A₂ ∪ q.1.marks := fun h => hn (Or.inr ⟨hu, h⟩)
      rw [hA₁' _ fun h => hn₁ (Or.inl h), hA₂' _ fun h => hn₂ (Or.inl h)]
      exact hh u hu (fun h => hn₁ (Or.inr h)) fun h => hn₂ (Or.inr h)
    obtain ⟨ρ, hρ⟩ := exists_between hr.2
    obtain ⟨i, X, A, B, hA, hB, hseg, hAe, hBe, hcov, hX, hXg⟩ := mark_launch hk.1 hw₁ hw₂ (cn_cn hk.1 _) (cn_cn hk.1 _)
      a1 b1 a2 b2 hT₁ hT₂ hC SL SL' hheight hf (hr.1.trans hρ.1).le hρ.2
    have ha0 : (0 : ℝ) < i.1.1 := by exact_mod_cast i.2.1
    have hac : (i.1.1 : ℝ) < i.1.2.2 := by exact_mod_cast i.2.2.1.trans i.2.2.2.1
    have hc1 : (i.1.2.2 : ℝ) < 1 := by exact_mod_cast i.2.2.2.2
    have hval : ∀ p ∈ closure (onSphere (diskRadiiNest i).outer.inside), value p ∈ ball (0 : ℂ) 1 := by
      change ∀ p ∈ closure (onSphere (hCap (i.1.2.2 : ℝ))), _
      rw [N6_3Nest.onSphere_hCap, N6_3Nest.closure_semi (ha0.trans hac)]
      rintro _ ⟨u, hu, rfl⟩
      exact mem_ball_zero_iff.2 (hu.2.trans_lt hc1)
    refine follow_of_launch (diskRadiiNest_valid i) hA hB a1 b1 a2 b2 a3 hseg hr.2 SL.hol.continuousOn SL'.hol.continuousOn
      SL.inj SL.zero (N6_3Nest.pole_not_mem_closure (ha0.trans hac)) hval (code_sym hXg).hol.continuousOn hX.mapsTo hAe hBe
      (fun z hz => ?_) hr.1.le
    have hzK : z ∈ closure (onSphere (diskRadiiNest i).outer.inside) := by
      apply N4_1.closure_inner_subset (diskRadiiNest_valid i)
      apply frontier_subset_closure
      rw [N4_1.frontier_of_valid (diskRadiiNest_valid i).1]
      exact Or.inl hz
    change z ∈ (N6_3Nest.arc (i.1.1 : ℝ)).trace at hz
    obtain ⟨u, -, hu⟩ := N6_3Nest.mem_arc_trace hz
    have hvn : ‖value z‖ = (i.1.1 : ℝ) := by rw [hu]; exact N6_3Nest.norm_arcF ha0.le u
    by_contra hn
    obtain ⟨v, hv, he⟩ := hcov (mem_closedBall_zero_iff.2 ((not_lt.1 hn).trans hρ.1.le))
    have h6 := (code_sym hXg).inj (ball_subset_ball (hac.trans hc1).le hv) (hval z hzK) he
    rw [mem_ball_zero_iff, h6, hvn] at hv
    exact lt_irrefl _ hv

end IGBlueprint.Lib.N63_6Fin
