import IGBlueprint.Lib.N22_1FinCap
import IGBlueprint.Lib.N22_1KernDir
import IGBlueprint.Lib.N22_1FinPieces

/-!
# Node 22.1, uniqueness: the mean of the plane field read from the mean of the proper field

`pm` is the conditional mean of the plane field at a stop: near the trace it is the conditional
mean of the proper field without the Green term of the grounding, far from the trace it is the
whole-plane mean of the ray. `pm_off`: off the trace it is the mean of the ray. `pm_near`: on tests
of `O` it is the proper mean up to a Green pairing.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N22_1Fin

open IGBlueprint LQGMetric LQGMetric.MarkovZB IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_3Fin

variable {U V O : Window} {m : ℂ → ℝ} {p : Seed} {e : PlaneRay} {s : ℝ}

/-- Two cutoffs: `η = 1` on `O`, and `ψ = 1` on the support of `η`. -/
structure Cuts (O U : Window) where
  η : ℂ → ℝ
  ψ : ℂ → ℝ
  hη : plateau (closure (points O)) U η 1
  hψ : plateau (tsupport η) U ψ 1

theorem exists_cuts (hO : insideCompactly O U) : Nonempty (Cuts O U) := by
  obtain ⟨η, hη⟩ := N26_1Fin.exists_plateau (U := U) hO.1 hO.2
  obtain ⟨ψ, hψ⟩ := N26_1Fin.exists_plateau (U := U) hη.2.1.isCompact hη.2.2.1
  exact ⟨⟨η, ψ, hη, hψ⟩⟩

namespace Cuts

variable (c : Cuts O U)

theorem η_one {z : ℂ} (hz : z ∈ closure (points O)) : c.η z = 1 := by
  obtain ⟨W, -, h1, h2⟩ := c.hη.2.2.2
  exact h2 (h1 hz)

theorem ψ_one {z : ℂ} (hz : z ∈ tsupport c.η) : c.ψ z = 1 := by
  obtain ⟨W, -, h1, h2⟩ := c.hψ.2.2.2
  exact h2 (h1 hz)

/-- The plateau `ψ` serves for every trace inside `O`. -/
theorem plate {K : Set ℂ} (hK : K ⊆ points O) : plateau K U c.ψ 1 := by
  obtain ⟨W, h0, h1, h2⟩ := c.hψ.2.2.2
  refine ⟨c.hψ.1, c.hψ.2.1, c.hψ.2.2.1, W, h0, fun z hz => h1 ?_, h2⟩
  refine subset_tsupport _ ?_
  rw [Function.mem_support, c.η_one (subset_closure (hK hz))]
  exact one_ne_zero

/-- a plane test cut to `U` -/
def cut (φ : TestC) : Test U :=
  ⟨fun z => φ z * c.η z, φ.contDiff.mul c.hη.1, φ.hasCompactSupport.mul_right,
    (tsupport_mul_subset_right).trans c.hη.2.2.1⟩

theorem cut_apply (φ : TestC) (z : ℂ) : c.cut φ z = φ z * c.η z := rfl

theorem cut_add (φ χ : TestC) : c.cut (φ + χ) = c.cut φ + c.cut χ :=
  TestFunction.ext fun z => by
    show (φ z + χ z) * c.η z = φ z * c.η z + χ z * c.η z
    ring

theorem cut_smul (a : ℝ) (φ : TestC) : c.cut (a • φ) = a • c.cut φ :=
  TestFunction.ext fun z => by
    show (a * φ z) * c.η z = a * (φ z * c.η z)
    ring

theorem cut_near {φ : TestC} (h : tsupport φ ⊆ points O) : c.cut φ = toW U φ := by
  have hO : points O ⊆ points U := fun z hz => c.hη.2.2.1 (subset_tsupport _ (by
    rw [Function.mem_support, c.η_one (subset_closure hz)]; exact one_ne_zero))
  refine TestFunction.ext fun z => ?_
  rw [show (toW U φ : ℂ → ℝ) z = φ z from congrFun (coe_toW (h.trans hO)) z, cut_apply]
  by_cases hz : z ∈ tsupport φ
  · rw [c.η_one (subset_closure (h hz)), mul_one]
  · rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]

/-- **The mean of the plane field.** -/
def pm (e : PlaneRay) (p : Seed) (s : ℝ) (m : ℂ → ℝ) (M : Fld U) (φ : TestC) : ℝ :=
  M (c.cut φ) - greenCov (points U \ e.trace s) (e.sourceTerm p s m c.ψ) (c.cut φ) +
    ∫ z, e.mean p s z * ((1 - c.η z) * φ z)

variable {c} {M : Fld U}

theorem int_out (hb : Harmonic (e.outside s) (e.mean p s)) (hK : e.trace s ⊆ points O)
    (φ : TestC) : Integrable fun z => e.mean p s z * ((1 - c.η z) * φ z) := by
  let ζ : TestC := ⟨fun z => (1 - c.η z) * φ z, (contDiff_const.sub c.hη.1).mul φ.contDiff,
    φ.hasCompactSupport.mul_left, fun _ _ => trivial⟩
  refine N26_1Fin.integrable_mul_test ζ fun z hz => (hb z ?_).1.continuousAt
  intro hzK
  obtain ⟨W, h0, h1, h2⟩ := c.hη.2.2.2
  have h3 : (ζ : ℂ → ℝ) =ᶠ[𝓝 z] 0 := by
    filter_upwards [h0.mem_nhds (h1 (subset_closure (hK hzK)))] with w hw
    show (1 - c.η w) * φ w = 0
    rw [h2 hw, sub_self, zero_mul]
  exact (notMem_tsupport_iff_eventuallyEq.2 h3) hz

theorem green_lin (hU : ZBAdmissible U) (hK : IsClosed (e.trace s)) (hm : Harmonic (points U) m)
    (hb : Harmonic (e.outside s) (e.mean p s)) (hKO : e.trace s ⊆ points O) (a b : ℝ)
    (φ χ : Test U) :
    greenCov (points U \ e.trace s) (e.sourceTerm p s m c.ψ) (a • φ + b • χ : Test U) =
      a * greenCov (points U \ e.trace s) (e.sourceTerm p s m c.ψ) φ +
        b * greenCov (points U \ e.trace s) (e.sourceTerm p s m c.ψ) χ := by
  obtain ⟨S, hS⟩ := N26_1Fin.exists_source hK hm hb (c.plate hKO)
  rw [← show (S : ℂ → ℝ) = e.sourceTerm p s m c.ψ from funext hS]
  have hs := N26_1Fin.sv_le (U := U) hK
  have h1 := N26_1Fin.greenCov_comm hU hs S (a • φ + b • χ : Test U)
  have h2 := N26_1Fin.greenCov_add_left hU hs (a • φ) (b • χ) S
  have h3 := N26_1Fin.greenCov_smul_left hU hs a φ S
  have h4 := N26_1Fin.greenCov_smul_left hU hs b χ S
  have h5 := N26_1Fin.greenCov_comm hU hs S φ
  have h6 := N26_1Fin.greenCov_comm hU hs S χ
  refine h1.trans (h2.trans ?_)
  rw [h3, h4, ← h5, ← h6]
  rfl

theorem pm_lin (hU : ZBAdmissible U) (hK : IsClosed (e.trace s)) (hm : Harmonic (points U) m)
    (hb : Harmonic (e.outside s) (e.mean p s)) (hKO : e.trace s ⊆ points O) (a b : ℝ)
    (φ χ : TestC) :
    c.pm e p s m M (a • φ + b • χ) = a * c.pm e p s m M φ + b * c.pm e p s m M χ := by
  unfold pm
  rw [cut_add, cut_smul, cut_smul, green_lin hU hK hm hb hKO, map_add, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul]
  have e1 : ∫ z, e.mean p s z * ((1 - c.η z) * (a • φ + b • χ : TestC) z) =
      a * (∫ z, e.mean p s z * ((1 - c.η z) * φ z)) +
        b * ∫ z, e.mean p s z * ((1 - c.η z) * χ z) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add
      ((int_out hb hKO φ).const_mul a) ((int_out hb hKO χ).const_mul b)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show e.mean p s z * ((1 - c.η z) * (a * φ z + b * χ z)) = _
    ring
  rw [e1]; ring

/-- Off the trace the plane mean is the mean of the ray. -/
theorem pm_off (hU : ZBAdmissible U) (hK : IsClosed (e.trace s)) (hm : Harmonic (points U) m)
    (hKO : e.trace s ⊆ points O) (hM : e.grounded p m s M) {φ : TestC}
    (hφ : tsupport φ ⊆ e.outside s) : c.pm e p s m M φ = ∫ z, e.mean p s z * φ z := by
  have hb : Harmonic (e.outside s) (e.mean p s) := hM.1.1
  have hsub : tsupport (c.cut φ) ⊆ tsupport φ := tsupport_mul_subset_left
  have h1 := hM.2 c.ψ (c.plate hKO) (c.cut φ) fun z hz => ⟨(c.cut φ).tsupport_subset hz, hφ (hsub hz)⟩
  unfold pm
  rw [h1]
  have e1 : against (m + c.ψ * (e.mean p s - m)) (c.cut φ) = ∫ z, e.mean p s z * c.cut φ z := by
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show (m z + c.ψ z * (e.mean p s z - m z)) * (φ z * c.η z) = e.mean p s z * (φ z * c.η z)
    by_cases hz : z ∈ tsupport c.η
    · rw [c.ψ_one hz]; ring
    · rw [image_eq_zero_of_notMem_tsupport hz]; ring
  have i1 : Integrable fun z => e.mean p s z * c.cut φ z :=
    N26_1Fin.integrable_mul_test _ fun z hz => (hb z (hφ (hsub hz))).1.continuousAt
  rw [e1, add_sub_cancel_right, ← integral_add i1 (int_out hb hKO φ)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  show e.mean p s z * (φ z * c.η z) + _ = _
  ring

/-- On tests of `O`. -/
theorem pm_near {φ : TestC} (h : tsupport φ ⊆ points O) :
    c.pm e p s m M φ = M (toW U φ) -
      greenCov (points U \ e.trace s) (e.sourceTerm p s m c.ψ) (toW U φ) := by
  unfold pm
  rw [cut_near c h]
  have : ∀ z, e.mean p s z * ((1 - c.η z) * φ z) = 0 := fun z => by
    by_cases hz : z ∈ tsupport φ
    · rw [c.η_one (subset_closure (h hz)), sub_self, zero_mul, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero, mul_zero]
  simp only [this, integral_zero, add_zero]

/-- **The plane mean on a splitting.** -/
theorem pm_split (hU : ZBAdmissible U) (hK : IsClosed (e.trace s)) (hm : Harmonic (points U) m)
    (hKO : e.trace s ⊆ points O) (hM : e.grounded p m s M) {φ χ ξ : TestC}
    {θ : zsSub ((⊤ : Opens ℂ) : Set ℂ)} (hφ : φ = χ + ξ + lapT θ) (hχ : tsupport χ ⊆ points O)
    (hξ : tsupport ξ ⊆ e.outside s) (hθ : tsupport θ.1 ⊆ e.outside s) :
    c.pm e p s m M φ = M (toW U χ) -
      greenCov (points U \ e.trace s) (e.sourceTerm p s m c.ψ) (toW U χ) +
        ∫ z, e.mean p s z * ξ z := by
  have hb : Harmonic (e.outside s) (e.mean p s) := hM.1.1
  have hl := fun a b φ χ => pm_lin (c := c) (M := M) hU hK hm hb hKO a b φ χ
  have h1 := hl 1 1 (χ + ξ) (lapT θ)
  have h2 := hl 1 1 χ ξ
  simp only [one_smul, one_mul] at h1 h2
  rw [hφ, h1, h2, pm_near hχ, pm_off hU hK hm hKO hM hξ,
    pm_off hU hK hm hKO hM ((lapT_tsupport θ).trans hθ)]
  have h3 : ∫ z, e.mean p s z * lapT θ z = 0 :=
    LQGMetric.HarmLoc.integral_mul_cmTest_of_harmonic hK.isOpen_compl hb (zsTest θ.2) hθ
  rw [h3, add_zero]

end Cuts

end IGBlueprint.Lib.N22_1Fin
