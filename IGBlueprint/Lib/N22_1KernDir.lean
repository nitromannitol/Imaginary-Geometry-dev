import IGBlueprint.Lib.N22_1FinFlat
import IGBlueprint.Lib.N22_1FinRs
import IGBlueprint.Lib.N22_1FinMean
import IGBlueprint.Lib.N26_1FinRecover

/-!
# Node 22.1, the conditional law of the ray: directions off the trace

Under an exit law `J` on `U` and at a stop `τ`, let `w` be a bounded function of the record at `τ`
and `θ ∈ C_c^∞(U)` with support off the trace where `w` does not vanish. The characters of the
proper field weighted by `w` transform under the tests `t Lθ` as those of the field itself
(`kern_dir`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N22_1Kern

open IGBlueprint LQGMetric LQGMetric.MarkovZB IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_3Fin
  IGBlueprint.Lib.N22_1Fin LQGMetric.MarkovHarm QuantumZipper QuantumZipper.K3

variable {U V O : Window} {m : ℂ → ℝ} {p : Seed}

/-- A grounded mean pairs to zero with `Lθ` for `θ` off the trace. -/
theorem grounded_lap (hU : properData U m) {e : PlaneRay} {s : ℝ} (hK : IsClosed (e.trace s))
    {ψ : ℂ → ℝ} (hψ : plateau (e.trace s) U ψ 1) {M : Fld U} (hM : e.grounded p m s M)
    (θ : zsSub (U : Set ℂ)) (hθ : tsupport θ.1 ⊆ e.outside s) : M (cmTestOn θ) = 0 := by
  have hm := hU.2.2.2.2
  have hb : Harmonic (e.outside s) (e.mean p s) := hM.1.1
  obtain ⟨S, hS⟩ := N26_1Fin.exists_source hK hm hb hψ
  have hSf : (S : ℂ → ℝ) = e.sourceTerm p s m ψ := funext hS
  have hs : tsupport (cmTestOn θ) ⊆ tsupport θ.1 := LQGMetric.MarkovHarm.tsupport_cmTest_subset θ.2
  have h1 := hM.2 ψ hψ (cmTestOn θ) fun z hz => ⟨θ.2.2.2 (hs hz), hθ (hs hz)⟩
  have h2 := src_lap hK hm hb hU.1.2 hψ hS θ hθ
  rw [h1]
  change against (m + dm e p s m ψ) (cmTestOn θ) +
    greenCov (points U \ e.trace s) (e.sourceTerm p s m ψ) (cmTestOn θ) = 0
  rw [← hSf, h2]
  have hm0 : ∫ z, m z * cmTestOn θ z = 0 :=
    LQGMetric.HarmLoc.integral_mul_cmTest_of_harmonic U.isOpen hm (zsTest θ.2) θ.2.2.2
  have i1 : Integrable fun z => m z * cmTestOn θ z := N26_1Fin.integrable_mul_test _ fun z hz =>
    (hm z ((cmTestOn θ).tsupport_subset hz)).1.continuousAt
  have i2 : Integrable fun z => dm e p s m ψ z * cmTestOn θ z :=
    N26_1Fin.integrable_mul_test _ fun z hz =>
      (N26_1Fin.contDiffAt_prod hm hb hψ (hθ (hs hz))).continuousAt
  have h3 : against (m + dm e p s m ψ) (cmTestOn θ) = ∫ z, dm e p s m ψ z * cmTestOn θ z := by
    unfold against
    have e1 : ∀ z, (m + dm e p s m ψ) z * cmTestOn θ z =
        m z * cmTestOn θ z + dm e p s m ψ z * cmTestOn θ z := fun z => by
      show (m z + _) * _ = _; ring
    simp only [e1]
    rw [integral_add i1 i2, hm0, zero_add]
  rw [h3, add_neg_cancel]

/-- The variance of `χ + t Lθ` in the complement of a closed set. -/
theorem green_shift (hU : ZBAdmissible U) {K : Set ℂ} (hK : IsClosed K) (θ : zsSub (U : Set ℂ))
    (hθ : tsupport θ.1 ⊆ Kᶜ) (t : ℝ) (χ : Test U) :
    greenCov (points U \ K) (χ + t • cmTestOn θ : Test U) (χ + t • cmTestOn θ : Test U) =
      greenCov (points U \ K) χ χ + 2 * (t * ∫ z, χ z * θ.1 z) + t ^ 2 * gradEnergy θ.1 := by
  have hθA : θ.1 ∈ zeroSpace (N26_1Fin.sv U K hK : Set ℂ) :=
    ⟨θ.2.1, θ.2.2.1, fun z hz => ⟨θ.2.2.2 hz, hθ hz⟩⟩
  have h1 := N26_1Fin.greenCov_quad hU (N26_1Fin.sv_le hK) t (cmTestOn θ) χ
  have h2 := N26_1Fin.greenCov_lap hU (N26_1Fin.sv_le hK) hθA χ
  have h3 := N26_1Fin.greenCov_lap hU (N26_1Fin.sv_le hK) hθA (cmTestOn θ)
  rw [← N26_1Fin.coe_cmTestOn θ] at h2 h3
  rw [← N26_1Fin.energy_eq_int hU θ, show energy (points U) θ.1 = gradEnergy θ.1 from
    en_eq_grad θ.2] at h3
  rw [h2, h3] at h1
  rw [add_comm χ (t • cmTestOn θ)]
  refine h1.trans ?_
  have : ∫ z, θ.1 z * χ z = ∫ z, χ z * θ.1 z :=
    integral_congr_ae (Eventually.of_forall fun z => mul_comm _ _)
  rw [this]
  show t ^ 2 * gradEnergy θ.1 + 2 * t * _ + greenCov (points U \ K) χ χ = _
  ring

/-- the record at a stop -/
abbrev rec (τ : PlaneRay → ℝ) (x : ExitPair U) : ℝ × PlaneRay := (τ x.1, x.1.absolute (τ x.1))

theorem trace_facts (hV : exitWindow V U) {J : Measure (ExitPair U)}
    (hJ : ExitPrescription p m V J) {τ : PlaneRay → ℝ} (hτ : exitStop V J τ) :
    ∀ᵐ x ∂J, IsClosed (x.1.trace (τ x.1)) ∧ x.1.trace (τ x.1) ⊆ closure (points V) := by
  filter_upwards [ae_adm hJ, hτ.2] with x h1 h2
  exact ⟨isClosed_trace _ _ h1.tendsto h1.good.2.1.continuousOn,
    h1.trace_subset hV.1 h2⟩

/-- **Weights of the past transform under the directions off the trace.** -/
theorem kern_dir (hU : properData U m) (hV : exitWindow V U) {J : Measure (ExitPair U)}
    (hJ : ExitPrescription p m V J) {τ : PlaneRay → ℝ} (hτ : exitStop V J τ)
    {w : ExitPair U → ℂ} (hw : AEStronglyMeasurable[readSigma J (rec τ)] w J) {C : ℝ}
    (hC : ∀ᵐ x ∂J, ‖w x‖ ≤ C) (θ : zsSub (U : Set ℂ))
    (hθ : ∀ᵐ x ∂J, w x ≠ 0 → tsupport θ.1 ⊆ x.1.outside (τ x.1)) (t : ℝ) (χ : Test U) :
    ∫ x, cis (x.2 (χ + t • cmTestOn θ)) * w x ∂J =
      (Real.exp (-(t ^ 2 * gradEnergy θ.1 / 2) - t * ∫ z, χ z * θ.1 z) : ℂ) *
        ∫ x, cis (x.2 χ) * w x ∂J := by
  have := hJ.1.1
  have hG : readSigma J (rec (U := U) τ) ≤ Prod.instMeasurableSpace :=
    readSigma_le _ _
  obtain ⟨M, hgr, hM⟩ := hJ.2.2 τ hτ
  obtain ⟨ψ, h1, h2, h3, W, hW, hKW, hψ1⟩ := N26_1Fin.exists_plateau (U := U) hV.2.2.1 hV.2.2.2
  have key : ∀ φ : Test U, ∫ x, cis (x.2 φ) * w x ∂J =
      ∫ x, charGaussian (M x φ) (greenCov (points U \ x.1.trace (τ x.1)) φ φ) * w x ∂J := fun φ => by
    have hci : Integrable (fun x : ExitPair U => cis (x.2 φ)) J := integrable_test measurable_snd φ
    have hprod : Integrable (fun x : ExitPair U => ContinuousLinearMap.mul ℝ ℂ (w x)
        (cis (x.2 φ))) J := by
      refine (hci.mul_bdd (c := C) (hw.mono hG) hC).congr (Eventually.of_forall fun x => ?_)
      exact mul_comm _ _
    have hpull := condExp_bilin_of_aestronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ) hw
      hprod hci
    have e1 : ∫ x, cis (x.2 φ) * w x ∂J = ∫ x, ContinuousLinearMap.mul ℝ ℂ (w x)
        (cis (x.2 φ)) ∂J := integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
    rw [e1, ← integral_condExp hG]
    refine integral_congr_ae ?_
    filter_upwards [hpull, hM.2.2 φ] with x h1 h2
    rw [h1]
    refine Eq.trans (congrArg (fun y => w x * y) h2) (mul_comm _ _)
  rw [key _, key _, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hθ, hgr, trace_facts hV hJ hτ] with x h4 h5 h6
  by_cases hw0 : w x = 0
  · rw [hw0]; ring
  have hθA := h4 hw0
  have e1 : M x (χ + t • cmTestOn θ) = M x χ := by
    rw [map_add, map_smul, grounded_lap hU h6.1 ⟨h1, h2, h3, W, hW, h6.2.trans hKW, hψ1⟩ h5 θ hθA,
      smul_zero, add_zero]
  rw [e1, green_shift hU.1.2 h6.1 θ hθA]
  refine Eq.trans ?_ (mul_assoc _ _ _)
  congr 1
  unfold charGaussian
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast; ring

end IGBlueprint.Lib.N22_1Kern
