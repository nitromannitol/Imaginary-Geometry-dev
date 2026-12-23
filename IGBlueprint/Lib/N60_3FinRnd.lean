import IGBlueprint.Lib.N60_3FinWor
import IGBlueprint.Lib.N60_1FinAsm
import IGBlueprint.Lib.N60_2Fin

/-!
# Node 60.3: the random facts (`RandomStep`)

`turn_run`: the one turn of 60.2 for the lift of the path in the disc (the first part of the proof of 60.2). The rest is a collection of the
proofs of 60.1 (from 35.3 and 47.2) and 59.1.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N60_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Fusion (exposedShore)
open IGBlueprint.Lib.N60_1Fin (shore_ae family_ae)
open IGBlueprint.Lib.N51_1Fin.Tre (cut_ae)

theorem turn_run {d : Fusion} (hR : N49_3Fin.Run d.a (Fusion.r d)) (θ : ℝ → ℂ) (hθ : ContinuousOn θ (Icc 0 1))
    (hθ' : ∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (θ t) = (Fusion.r d).tip ((Fusion.time d : ℝ) * t).toNNReal) :
    Turn (fun t => (Fusion.r d).tip ((Fusion.time d : ℝ) * t).toNNReal) θ := by
  obtain ⟨hT, hpre, hend⟩ := N60_2Fin.sepStep d.a (Fusion.r d) hR
  have hT' : (0 : ℝ) < Fusion.time d := hT
  have hn : ∀ t, ‖(Fusion.r d).tip t‖ ≤ 1 := N49_3Fin.norm_tip hR.gen
  have himg : ∀ v ∈ Icc (0 : ℝ) 1, (fun t : ℝ => (Fusion.r d).tip ((Fusion.time d : ℝ) * t).toNNReal) '' Icc 0 v =
      (Fusion.r d).tip '' Icc 0 (Fusion.time d * v.toNNReal) := fun v hv => by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨_, ⟨zero_le, ?_⟩, rfl⟩
      rw [Real.toNNReal_le_iff_le_coe, NNReal.coe_mul, Real.coe_toNNReal _ hv.1]
      exact mul_le_mul_of_nonneg_left hx.2 hT'.le
    · rintro _ ⟨s, hs, rfl⟩
      have h2 := NNReal.coe_le_coe.2 hs.2
      rw [NNReal.coe_mul, Real.coe_toNNReal _ hv.1] at h2
      refine ⟨s / Fusion.time d, ⟨by positivity, by rw [div_le_iff₀ hT', mul_comm]; exact h2⟩, ?_⟩
      show (Fusion.r d).tip ((Fusion.time d : ℝ) * (s / Fusion.time d)).toNNReal = _
      rw [mul_div_cancel₀ _ hT'.ne', Real.toNNReal_coe]
  refine N60_2Fin.turnStep _ θ hθ hθ' (fun t _ => hn _) (fun v hv => ?_) ?_
  · rw [himg v ⟨hv.1, hv.2.le⟩]
    refine hpre _ ?_
    rw [← NNReal.coe_lt_coe, NNReal.coe_mul, Real.coe_toNNReal _ hv.1]
    exact mul_lt_of_lt_one_right hT' hv.2
  · rw [himg 1 ⟨zero_le_one, le_rfl⟩, Real.toNNReal_one, mul_one]; exact hend

/-- An interval of accesses is not on the real line. -/
theorem half_pts {d : Fusion} (hF : Fused d) (h : volume {x : ℝ | Fusion.chart d (realPt x) ∈ frontier (Fusion.cell d) ∩ frontier half} = 0)
    (a b : ℝ) (hab : a < b) : ∃ y ∈ Ioo a b, Fusion.chart d (realPt y) ∈ half := by
  by_contra hn
  push Not at hn
  have hsub : Ioo a b ⊆ {x : ℝ | Fusion.chart d (realPt x) ∈ frontier (Fusion.cell d) ∩ frontier half} := fun y hy => by
    obtain ⟨t, ht, e⟩ := yy_surj .left y
    refine ⟨?_, ?_⟩
    · rw [← per_trace hF .left]
      exact ⟨t, Ioo_subset_Icc_self ht, by rw [per_in ht, e]⟩
    · rw [half_open.frontier_eq]
      exact ⟨chart_maps hF (N9_8.realPt_mem_closure_half y), hn y hy⟩
  have h1 := measure_mono_null hsub h
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h1
  linarith

theorem randomStep : RandomStep := by
  intro h35 h47 h59 K w u hK hw hu
  obtain ⟨hfam, hae⟩ := family_ae h47 hK hw hu
  have hsl : ∀ᵐ g ∂w.field K, ∀ c ∈ radialComparisons K w u, c.available K w g → Slit (c.slit K w g) (c.walks K w g) :=
    (ae_ball_iff hfam.1).2 fun c hc => N47_2Fin.slitStep K w c hK.1 hw (hfam.2.1 c hc)
  filter_upwards [shore_ae h35 h47 hK hw hu, cut_ae h35 hK hw hu, hae, hsl, hfam.2.2, h59 K w _ hK.1 hw hfam.1 hfam.2.1]
    with g ⟨hM, hsub, _, hz, _⟩ ⟨hR, hV, hC⟩ ⟨hun, hcmp⟩ hslg hcm h59g
  set d := fusedAt K w g u with hd
  have hF : Fused d := ⟨hu, hM, hR.whole, hsub, N49_3Fin.norm_tip hR.gen, turn_run hR⟩
  refine ⟨hF, fun t₀ ht₀ => ?_, h59g, half_pts hF hz⟩
  obtain ⟨t₁, h01, h1T⟩ := exists_between ht₀
  have hbf : ∀ t < Fusion.time d, (radialTarget K w u g).beforeFusion (w.circular K u) t := fun t ht s hs h =>
    absurd (hV.2.1.2 h) (not_le.2 (hs.trans_lt ht))
  obtain ⟨v, hv, c, hc, hrep⟩ := hcm t₀ t₁ h01 (hbf t₁ h1T)
  have hvT : v < Fusion.time d := hv.2.trans h1T
  exact ⟨c, hc, v, ⟨hv.1, hvT⟩, hfam.2.1 c hc, hvT, hrep, hcmp c hc hrep.1, hslg c hc hrep.1,
    N47_2Fin.offStep _ _ v hR.whole (hun v (hbf v hvT))⟩

end IGBlueprint.Lib.N60_3Fin
