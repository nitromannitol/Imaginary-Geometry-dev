import IGBlueprint.Lib.N78_MysPrb
import IGBlueprint.Lib.N78_MliRep
import IGBlueprint.Lib.N78_MxwPic
import IGBlueprint.Lib.N78_MspStp
import IGBlueprint.Lib.N12_2FinSet

/-!
# Node 78.1, `RepStep`: the harmonic part of the record is a function

If no distribution has the values `∫ g φ`, then `regular hWin g` is one fixed distribution `T0` (`not_rep`). The trace of the first seed line joins `zm` to the boundary, so it
meets all small circles around `zm` (`meets`); by `mean_ne` the harmonic part is almost surely not `T0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mys
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Mxf IGBlueprint.Lib.N78_Mxw

attribute [-instance] IGBlueprint.curveTopology

theorem not_rep {g : ℂ → ℝ} (h : ¬ ∃ T : HField, ∀ φ : HTest, T φ = ∫ z, g z * φ z) : regular hWin g = N78_Mli.T0 := by
  show Classical.epsilon _ = _
  unfold Classical.epsilon Classical.strongIndefiniteDescription
  rw [dite_eq_right h]
  rfl

theorem rep_of {g : ℂ → ℝ} (h : regular hWin g ≠ N78_Mli.T0) (φ : HTest) : regular hWin g φ = ∫ z, g z * φ z := by
  by_cases h1 : ∃ T : HField, ∀ φ : HTest, T φ = ∫ z, g z * φ z
  · exact Classical.epsilon_spec h1 φ
  · exact absurd (not_rep h1) h

/-- A curve from `z` to a point outside the half plane meets the small circles around `z`. -/
theorem meets {c : Curve} {z : ℂ} (h0 : pt z ∈ c.trace) (h1 : c.finish ∉ half) {ρ : ℝ} (hρ : ρ ∈ Ioo 0 z.im) :
    ∃ y ∈ c.finiteTrace, ‖y - z‖ = ρ := by
  by_contra hno
  push Not at hno
  have hball : closedBall z ρ ⊆ H := fun u hu => by
    have a1 : |(u - z).im| ≤ ‖u - z‖ := Complex.abs_im_le_norm _
    rw [Complex.sub_im] at a1
    have a2 : ‖u - z‖ ≤ ρ := by rw [← dist_eq_norm]; exact hu
    have a3 := neg_abs_le (u.im - z.im)
    have a4 := hρ.2
    show 0 < u.im
    linarith
  have hO : IsOpen (pt '' ball z ρ) := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
  have hC : IsClosed (pt '' closedBall z ρ) := ((isCompact_closedBall z ρ).image OnePoint.continuous_coe).isClosed
  have hinj : Function.Injective pt := OnePoint.coe_injective
  have hsub : c.trace ⊆ pt '' ball z ρ ∪ (pt '' closedBall z ρ)ᶜ := fun x hx => by
    by_cases hxC : x ∈ pt '' closedBall z ρ
    · obtain ⟨u, hu, rfl⟩ := hxC
      refine Or.inl ⟨u, ?_, rfl⟩
      have a1 : ‖u - z‖ ≤ ρ := by rw [← dist_eq_norm]; exact hu
      rw [mem_ball, dist_eq_norm]
      exact lt_of_le_of_ne a1 (hno u hx)
    · exact Or.inr hxC
  have hf : c.finish ∈ c.trace := fin_mem c
  have hf2 : c.finish ∈ (pt '' closedBall z ρ)ᶜ := fun ⟨u, hu, e⟩ => h1 (e ▸ ⟨u, hball hu, rfl⟩)
  obtain ⟨x, -, hx1, hx2⟩ := N12_2Fin.conn_trace c _ _ hO hC.isOpen_compl hsub ⟨_, h0, z, mem_ball_self hρ.1, rfl⟩ ⟨_, hf, hf2⟩
  exact hx2 (image_mono ball_subset_closedBall hx1)

variable {q θ : ℝ} {w : Word} {z : ℂ}

/-- A seed line starts at its point. -/
theorem ae_seed (hq : flowing q) (hz : z ∈ H) : ∀ᵐ h ∂w.field q,
    pt z ∈ (Ray.limitPath hWin z (seedLine q w z θ h)).trace ∧ (Ray.limitPath hWin z (seedLine q w z θ h)).finish ∉ half := by
  have hW := N62_2Fin.ae_wlk (θ := θ) hq (N7_1H.stepsOf_valid q w) hz
  rw [N43_2Fin.law_stepsOf w] at hW
  filter_upwards [hW, N78_Mco.seed_finish (θ := θ) (w := w) hq hz] with h ⟨p, h1⟩ h2
  refine ⟨?_, h2⟩
  show pt z ∈ (seedCurve q w z θ h).trace
  rw [show seedCurve q w z θ h = halfPath q θ (N7_1H.stepsOf q w) z h from congrFun (N78_Mpk.seedCurve_eq hz) h]
  exact (h1.trace _).2 (Or.inr (Or.inl rfl))

theorem closed_rec (zm zh : ℂ) (r : Three × Curve) : IsClosed (recSet zm zh r) :=
  (((N9_8.isClosed_finiteTrace _).union (N9_8.isClosed_finiteTrace _)).union (N9_8.isClosed_finiteTrace _)).union (N9_8.isClosed_finiteTrace _)

/-- **The harmonic part of the record is a function.** -/
theorem repStep : RepStep := by
  intro p hp j σ zm zh hzm hzh Cn hCn S hS g hg
  obtain ⟨⟨-, L', hL', hLe, hG⟩, -⟩ := hg
  have hm := N78_Msp.mean_harmonic p.q (movingWord p j)
  have : IsProbabilityMeasure ((movingWord p j).field p.q) := N78_Mli.gff_prob hm
  have hA : ∀ᵐ h ∂gffLaw hWin ((movingWord p j).mean p.q), IsOpen (H \ recSet zm zh (L' h)) ∧ H \ recSet zm zh (L' h) ⊆ QuantumZipper.H :=
    Eventually.of_forall fun h => ⟨QuantumZipper.isOpen_H.sdiff (closed_rec zm zh _), sdiff_subset⟩
  have hM := fun φ : HTest => N4_5M.condExp_of_greenGiven hG hA φ (N78_Mli.gff_int hm φ)
  have hK : ∀ᵐ h ∂gffLaw hWin ((movingWord p j).mean p.q), ∃ r > 0, ∀ ρ ∈ Ioo 0 r, ∃ y ∉ H \ recSet zm zh (L' h), ‖y - zm‖ = ρ := by
    filter_upwards [hLe, ae_seed (θ := 0) (w := movingWord p j) hp.1 hzm] with h e h1
    refine ⟨zm.im, hzm, fun ρ hρ => ?_⟩
    obtain ⟨y, hy, hy1⟩ := meets h1.1 h1.2 hρ
    refine ⟨y, fun h2 => h2.2 ?_, hy1⟩
    rw [e]
    exact Or.inl (Or.inl (Or.inl hy))
  filter_upwards [hLe, mean_ne hm hL' hA hM hG.2.2 hzm hK N78_Mli.T0] with h e h1 φ
  rw [e] at h1
  exact rep_of h1 φ

end IGBlueprint.Lib.N78_Mys
