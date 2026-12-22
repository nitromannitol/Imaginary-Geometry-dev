import IGBlueprint.Lib.N22_1FinInv
import IGBlueprint.Lib.N22_1FinIdxB
import IGBlueprint.Lib.N22_1FinDict
import IGBlueprint.Lib.N22_1FinCore
import Mathlib.MeasureTheory.Function.FactorsThrough

/-!
# Node 22.1: a function of the past of the plane ray seen from the field near the ray

For a stop `τ` of the plane ray whose trace stays in the closure of `V`, and a bounded function `w`
of the past at `τ`, the conditional mean of `w` given the field modulo `r` is a function `β` of the
field on any window `O` around the closure of `V`, and `β` is unchanged by every direction `θ`
whose support avoids the trace where `w` does not vanish (`exists_local`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N22_1Fin

open IGBlueprint LQGMetric LQGMetric.MarkovZB IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_3Fin

/-- a bounded factor of the conditional mean -/
theorem exists_cond {Ω Y : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace Y] {P : Measure Ω}
    [IsFiniteMeasure P] {S : Ω → Y} (hS : Measurable S) {w : Ω → ℂ}
    (hw : AEStronglyMeasurable w P) {C : ℝ} (hC : ∀ᵐ x ∂P, ‖w x‖ ≤ C) :
    ∃ b : Y → ℂ, Measurable b ∧ (∃ B, ∀ y, ‖b y‖ ≤ B) ∧
      ∀ g : Y → ℂ, Integrable g (P.map S) →
        ∫ x, g (S x) * w x ∂P = ∫ x, g (S x) * b (S x) ∂P := by
  have hm : MeasurableSpace.comap S inferInstance ≤ mΩ := hS.comap_le
  have hwi : Integrable w P := Integrable.of_bound hw C hC
  obtain ⟨h, hh, hhe⟩ := (stronglyMeasurable_condExp (m := MeasurableSpace.comap S inferInstance)
    (μ := P) (f := w)).exists_eq_measurable_comp
  have hb : ∀ᵐ x ∂P, ‖h (S x)‖ ≤ C := by
    have h1 := ae_bdd_norm_condExp_of_ae_bdd_norm
      (m := MeasurableSpace.comap S inferInstance) hC
    filter_upwards [h1] with x hx
    rwa [hhe] at hx
  let b : Y → ℂ := fun y => if ‖h y‖ ≤ C then h y else 0
  have hbm : Measurable b :=
    Measurable.ite (measurableSet_le hh.measurable.norm measurable_const) hh.measurable
      measurable_const
  refine ⟨b, hbm, ⟨max C 0, fun y => ?_⟩, fun g hg => ?_⟩
  · by_cases hy : ‖h y‖ ≤ C
    · rw [show b y = h y from ite_eq_left hy]; exact hy.trans (le_max_left _ _)
    · rw [show b y = 0 from ite_eq_right hy, norm_zero]; exact le_max_right _ _
  · have hgi : Integrable (fun x => g (S x)) P := hg.comp_measurable hS
    have hgm : AEStronglyMeasurable[MeasurableSpace.comap S inferInstance] (fun x => g (S x)) P := by
      refine ⟨fun x => hg.1.mk g (S x), ?_, ?_⟩
      · exact hg.1.stronglyMeasurable_mk.comp_measurable (comap_measurable S)
      · exact ae_of_ae_map hS.aemeasurable hg.1.ae_eq_mk
    have hprod : Integrable (fun x => ContinuousLinearMap.mul ℝ ℂ (g (S x)) (w x)) P :=
      hgi.mul_bdd (c := C) hw hC
    have hpull := condExp_bilin_of_aestronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ) hgm
      hprod hwi
    refine (integral_condExp hm).symm.trans (integral_congr_ae ?_)
    filter_upwards [hpull, hb] with x h1 h2
    refine h1.trans ?_
    show g (S x) * (P[w | MeasurableSpace.comap S inferInstance]) x = _
    rw [hhe, show b (S x) = h (S x) from ite_eq_left h2]; rfl

section Local

variable {p : Seed} {ν : Measure (PlanePair p)} {τ : PlaneRay → ℝ} {M : PlanePair p → PlaneField}
  {n : PlanePair p → ℤ}

theorem lapT_tsupport {U : Opens ℂ} (θ : zsSub (U : Set ℂ)) : tsupport (lapT θ) ⊆ tsupport θ.1 :=
  LQGMetric.MarkovHarm.tsupport_cmTest_subset θ.2

/-- a harmonic mean pairs to zero with `Lθ` -/
theorem represents_lap {S : PlaneField} {A : Set ℂ} (hA : IsOpen A) {g : ℂ → ℝ}
    (hg : Harmonic A g) (c : ℝ) (hS : Represents S A fun z => g z + c) {U : Opens ℂ}
    (θ : zsSub (U : Set ℂ)) (hθ : tsupport θ.1 ⊆ A) : S (lapT θ) = 0 := by
  rw [hS _ ((lapT_tsupport θ).trans hθ)]
  have h1 : InnerProductSpace.HarmonicOnNhd (fun z => g z + c) A := fun z hz =>
    (hg z hz).add (InnerProductSpace.harmonicOnNhd_const c z (mem_univ z))
  exact LQGMetric.HarmLoc.integral_mul_cmTest_of_harmonic hA h1 (zsTest θ.2) hθ

variable (hp : p.good) (hJ : PlanePrescription p ν)
include hp hJ

/-- **Weights of the past transform under the directions off the trace.** -/
theorem green_dir (h : StopData ν τ M n) {w : PlanePair p → ℂ}
    (hw : AEStronglyMeasurable[Fst ν τ] w ν) {C : ℝ} (hC : ∀ᵐ x ∂ν, ‖w x‖ ≤ C) {U : Opens ℂ}
    (θ : zsSub (U : Set ℂ)) (hθ : ∀ᵐ x ∂ν, w x ≠ 0 → tsupport θ.1 ⊆ x.1.outside (τ x.1)) (t : ℝ)
    {χ : TestC} (hχ : resonant p.r χ) :
    ∫ x, x.2.character (χ + t • lapT θ) * w x ∂ν =
      (Real.exp (-(t ^ 2 * gradEnergy θ.1 / 2) - t * ∫ z, χ z * θ.1 z) : ℂ) *
        ∫ x, x.2.character χ * w x ∂ν := by
  have := hJ.1
  have hr := r_pos hp
  have hG := fst_le (ν := ν) τ
  have hres : resonant p.r (χ + t • lapT θ) := resonant_add hχ (resonant_of_mass (by
    rw [mass_smul', mass_lapT, mul_zero]))
  have key : ∀ φ : TestC, resonant p.r φ → ∫ x, x.2.character φ * w x ∂ν =
      ∫ x, charGaussian (M x φ) (greenCov (x.1.outside (τ x.1)) φ φ) * w x ∂ν := fun φ hφ => by
    have hci : Integrable (fun x : PlanePair p => x.2.character φ) ν :=
      Integrable.of_bound ((N21_2Fin.measurable_character hr hφ).comp
        measurable_snd).aestronglyMeasurable 1 (Eventually.of_forall fun x => (norm_character _ _).le)
    have hprod : Integrable (fun x : PlanePair p => ContinuousLinearMap.mul ℝ ℂ (w x)
        (x.2.character φ)) ν := by
      refine (hci.mul_bdd (c := C) (hw.mono hG) hC).congr (Eventually.of_forall fun x => ?_)
      exact mul_comm _ _
    have hpull := condExp_bilin_of_aestronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ) hw
      hprod hci
    have e1 : ∫ x, x.2.character φ * w x ∂ν = ∫ x, ContinuousLinearMap.mul ℝ ℂ (w x)
        (x.2.character φ) ∂ν := integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
    rw [e1, ← integral_condExp hG]
    refine integral_congr_ae ?_
    filter_upwards [hpull, h.green.2.2 φ hφ] with x h1 h2
    rw [h1, h2]
    exact mul_comm _ _
  rw [key _ hres, key _ hχ, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hθ, h.rep, ae_pit hp hJ τ] with x h1 h2 h3
  by_cases hw0 : w x = 0
  · rw [hw0]; ring
  have hθA := h1 hw0
  have hA : IsOpen (x.1.outside (τ x.1)) := h3.op.isOpen
  have e1 : M x (χ + t • lapT θ) = M x χ := by
    rw [map_add, map_smul, represents_lap hA h2.1.1 _ h2.2 θ hθA, smul_zero, add_zero]
  let θ' : zsSub (h3.op : Set ℂ) := ⟨(t • θ).1, (t • θ).2.1, (t • θ).2.2.1, by
    refine (closure_mono (Function.support_const_smul_subset t θ.1)).trans hθA⟩
  have e2 : (t • lapT θ : TestC) = lapT θ' := by
    rw [← lapT_smul]; exact lapT_congr rfl
  have e3 : greenCov (x.1.outside (τ x.1)) (χ + t • lapT θ : TestC) (χ + t • lapT θ : TestC) =
      greenCov (x.1.outside (τ x.1)) χ χ + 2 * (t * ∫ z, χ z * θ.1 z) + t ^ 2 * gradEnergy θ.1 := by
    rw [e2]
    refine (gc_add_lap (A := h3.op) h3.anch h3.ne χ θ').trans ?_
    rw [en_eq_grad θ'.2, show θ'.1 = (t • θ).1 from rfl, gradEnergy_smul']
    congr 3
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun z => by
      show (t * θ.1 z) * χ z = _
      ring)
  rw [e1, e3]
  refine Eq.trans ?_ (mul_assoc _ _ _)
  congr 1
  unfold charGaussian
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast; ring

variable (hsnd : ν.map Prod.snd = wpField p.r)
include hsnd

/-- **The conditional mean of the past given the field.** -/
theorem exists_local {K : Set ℂ} (hK : IsCompact K) (hKne : (interior K).Nonempty) {O : Window}
    (hKO : K ⊆ points O) (h : StopData ν τ M n)
    (hτ : ∀ᵐ x ∂ν, x.1.trace (τ x.1) ⊆ K) {w : PlanePair p → ℂ}
    (hw : AEStronglyMeasurable[Fst ν τ] w ν) {C : ℝ} (hC : ∀ᵐ x ∂ν, ‖w x‖ ≤ C) :
    ∃ β : ModField O p.r → ℂ, Measurable β ∧ (∃ B, ∀ y, ‖β y‖ ≤ B) ∧
      (∀ g : ModField O p.r → ℂ, Integrable g (ν.map fun x => x.2.part O) →
        ∫ x, g (x.2.part O) * w x ∂ν = ∫ x, g (x.2.part O) * β (x.2.part O) ∂ν) ∧
      ∀ (U : Opens ℂ) (θ : zsSub (U : Set ℂ)),
        (∀ᵐ x ∂ν, w x ≠ 0 → tsupport θ.1 ⊆ x.1.outside (τ x.1)) →
          DirInv (wpField p.r) (fun x => β (x.part O)) θ := by
  have := hJ.1
  have hr := r_pos hp
  have hW := (isWPField_wpField hr).1
  have hG := fst_le (ν := ν) τ
  have hpart := measurable_part hr O
  obtain ⟨b, hb, ⟨B, hB⟩, hbw⟩ := exists_cond (measurable_snd (α := PlaneRay) (β := WPField p.r))
    (hw.mono hG) hC
  have hdir : ∀ (U : Opens ℂ) (θ : zsSub (U : Set ℂ)),
      (∀ᵐ x ∂ν, w x ≠ 0 → tsupport θ.1 ⊆ x.1.outside (τ x.1)) → DirInv (wpField p.r) b θ :=
    fun U θ hθ t χ hχ => by
      have hc : ∀ φ : TestC, resonant p.r φ → ∫ x, x.character φ * b x ∂wpField p.r =
          ∫ x, x.2.character φ * w x ∂ν := fun φ hφ => by
        have hm := N21_2Fin.measurable_character (V := ⊤) hr hφ
        have hi : Integrable (fun x : WPField p.r => x.character φ) (ν.map Prod.snd) := by
          rw [hsnd]
          exact Integrable.of_bound hm.aestronglyMeasurable 1
            (Eventually.of_forall fun x => (norm_character _ _).le)
        rw [hbw _ hi, ← hsnd, integral_map measurable_snd.aemeasurable
          (f := fun x : WPField p.r => x.character φ * b x) (hm.mul hb).aestronglyMeasurable]
      rw [hc _ hχ, hc _ (resonant_add hχ (resonant_of_mass (by
        rw [mass_smul', mass_lapT, mul_zero])))]
      exact green_dir hp hJ h hw hC θ hθ t hχ
  -- locality
  have hloc := plane_local (r := p.r) hr hK hKne hKO (b := b)
    (MemLp.of_bound hb.aestronglyMeasurable B (Eventually.of_forall hB)) fun θ χ hχ => by
      have h1 := hdir _ θ (by
        filter_upwards [hτ] with x hx _
        exact θ.2.2.2.trans (compl_subset_compl.2 hx)) 1 χ hχ
      simpa only [one_smul, one_pow, one_mul] using h1
  obtain ⟨b', hb', hbb'⟩ := hloc
  obtain ⟨β₀, hβ₀, hβ₀e⟩ := hb'.exists_eq_measurable_comp
  let β : ModField O p.r → ℂ := fun y => if ‖β₀ y‖ ≤ B then β₀ y else 0
  have hβm : Measurable β :=
    Measurable.ite (measurableSet_le hβ₀.measurable.norm measurable_const) hβ₀.measurable
      measurable_const
  have hβb : ∀ᵐ x ∂wpField p.r, β (x.part O) = b x := by
    filter_upwards [hbb'] with x hx
    have h1 : β₀ (x.part O) = b x := by rw [hx, hβ₀e]; rfl
    rw [show β (x.part O) = β₀ (x.part O) from ite_eq_left (by rw [h1]; exact hB x), h1]
  refine ⟨β, hβm, ⟨max B 0, fun y => ?_⟩, fun g hg => ?_, fun U θ hθ t χ hχ => ?_⟩
  · by_cases hy : ‖β₀ y‖ ≤ B
    · rw [show β y = β₀ y from ite_eq_left hy]; exact hy.trans (le_max_left _ _)
    · rw [show β y = 0 from ite_eq_right hy, norm_zero]; exact le_max_right _ _
  · have hg' : Integrable (fun x : WPField p.r => g (x.part O)) (ν.map Prod.snd) := by
      have e : (ν.map fun x => x.2.part O) = (ν.map Prod.snd).map fun x : WPField p.r => x.part O :=
        (Measure.map_map hpart measurable_snd).symm
      rw [e] at hg
      exact hg.comp_measurable hpart
    rw [hbw _ hg']
    rw [← hsnd] at hβb
    refine integral_congr_ae ?_
    filter_upwards [ae_of_ae_map measurable_snd.aemeasurable hβb] with x hx
    rw [hx]
  · have e : ∀ φ : TestC, ∫ x, x.character φ * β (x.part O) ∂wpField p.r =
        ∫ x, x.character φ * b x ∂wpField p.r := fun φ =>
      integral_congr_ae (hβb.mono fun x hx => by simp only [hx])
    rw [e, e]
    exact hdir U θ hθ t χ hχ

end Local

end IGBlueprint.Lib.N22_1Fin
