import IGBlueprint.Lib.N23_1RadialCover

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N23_1
open IGBlueprint IGBlueprint.Lib

/-- The normalized radial logarithms obey the actual composition
law, including every closed-disk access. The normalization at zero
removes any ambiguity by a deck translation. -/
theorem radialCoverLog_add {W : Angle} (hW : Continuous W) {s t : ℝ≥0}
    (hs : diskGenerated W s) (ht : diskGenerated (RadSew.shiftW W s) t)
    (hst : diskGenerated W (s+t)) {z : ℂ} (hz : z ∈ closure D) :
    radialCoverLog W (s+t) z = radialCoverLog (RadSew.shiftW W s) t z +
      radialCoverLog W s (radialInv (RadSew.shiftW W s) t z) := by
  let W' := RadSew.shiftW W s
  let A := radialCoverLog W (s+t)
  let B := radialCoverLog W' t
  let C := radialCoverLog W s
  let F := radialInv W' t
  let G : ℂ → ℂ := fun z => B z+C (F z)
  have hW' : Continuous W' := RadSew.continuous_shiftW hW s
  have hW'c : ContinuousOn (fun u : ℝ => W' u.toNNReal) (Icc 0 (t : ℝ)) :=
    (hW'.comp continuous_real_toNNReal).continuousOn
  have ⟨hAc,hA0,hAe⟩ := radialCoverLog_spec hW hst
  have ⟨hBc,hB0,hBe⟩ := radialCoverLog_spec hW' ht
  have ⟨hCc,hC0,hCe⟩ := radialCoverLog_spec hW hs
  have hGc : ContinuousOn G (closure D) := hBc.add
    (hCc.comp ht.1 (fun z hz => RadSew.radialInv_mem_closure hW' ht.1 hz))
  have hF0 : F 0 = 0 := radialInv_zero hW'c
  have h0 : A 0 = G 0 := by
    change radialCoverLog W (s+t) 0 = radialCoverLog W' t 0+radialCoverLog W s (F 0)
    rw [hF0,hA0,hB0,hC0,NNReal.coe_add,Complex.ofReal_add]
    ring
  have he (u : ℂ) (hu : u ∈ D) : Complex.exp (A u) = Complex.exp (G u) := by
    by_cases hu0 : u = 0
    · subst u
      rw [h0]
    · have hFu : F u ∈ D := RadSew.radialInv_mem_D hW' hu
      have hFu0 : F u ≠ 0 := radialInv_ne_zero hW'c hu hu0
      change Complex.exp (radialCoverLog W (s+t) u) =
        Complex.exp (radialCoverLog W' t u+radialCoverLog W s (F u))
      rw [Complex.exp_add,hAe _ (subset_closure hu),hBe _ (subset_closure hu),hCe _ (subset_closure hFu),
        if_neg hu0,if_neg hu0,if_neg hFu0,RadSew.radialInv_add hW hu]
      change radialInv W s (F u)/u = F u/u*(radialInv W s (F u)/F u)
      field_simp [hu0,hFu0]
  have hEq := eq_of_exp_eq_on_D (hAc.mono subset_closure) (hGc.mono subset_closure) he h0
  have hclosed : IsClosed (closure D ∩ (fun z => (A z,G z)) ⁻¹' diagonal ℂ) :=
    (hAc.prodMk hGc).preimage_isClosed_of_isClosed isClosed_closure isClosed_diagonal
  have hsub : D ⊆ closure D ∩ (fun z => (A z,G z)) ⁻¹' diagonal ℂ :=
    fun u hu => ⟨subset_closure hu,hEq u hu⟩
  exact (closure_minimal hsub hclosed hz).2

/-- The lifted inverse charts sew without a deck error, simultaneously
on the closed upper half-plane. -/
theorem radialCoverInv_add {W : Angle} (hW : Continuous W) {s t : ℝ≥0}
    (hs : diskGenerated W s) (ht : diskGenerated (RadSew.shiftW W s) t)
    (hst : diskGenerated W (s+t)) {z : ℂ} (hz : 0 ≤ z.im) :
    radialCoverInv W (s+t) z =
      radialCoverInv W s (radialCoverInv (RadSew.shiftW W s) t z) := by
  let W' := RadSew.shiftW W s
  let e := Complex.exp (Complex.I*z)
  have he : e ∈ closure D := by
    rw [D,closure_ball _ one_ne_zero,mem_closedBall_zero_iff]
    dsimp [e]
    rw [Complex.norm_exp,Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub,
      Real.exp_le_one_iff]
    linarith
  have hstep := radialCoverInv_spec (RadSew.continuous_shiftW hW s) ht
  have heq := hstep.2.2.2.2.2.1 z hz
  unfold radialCoverInv
  rw [radialCoverLog_add hW hs ht hst he]
  have hread : Complex.exp (Complex.I*(z-Complex.I*radialCoverLog W' t e)) = radialInv W' t e := heq
  rw [hread]
  ring

end IGBlueprint.Lib.N23_1
