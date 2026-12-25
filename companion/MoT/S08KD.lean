import IGBlueprint.Lib.N29_7WallsBase
import IGBlueprint.Lib.N35_4FinCho
import IGBlueprint.Lib.N37_4FinPck
import IGBlueprint.Lib.N40_4FinRsd
import MoT.S08KC
import MoT.S05M6

/-!
# Piece 8k2, part C: from the pinned field to the field of the experiment, and to random curves

* `split`: a field which is free after subtraction of the insertion is `G - θ log|z| + X`, `G` pinned, `X` random.
* `given_null`: a random null set which is known from `𝒟` has no area for a field which is free given `𝒟`, for all additive constants.
* `given_fin`, `given_inf`: finite area of bounded sets, infinite area of the plane, for all additive constants.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S08K

open MoT.Anc MoT.S03A2 MoT.S03F1 Anc6

variable {γ θ : ℝ} {U V : Window} {K : ℂ → ℂ → ℝ} {σ : Measure ℂ} {Ω : Type}

theorem shift_shift (h : Fld U) (a b : ℝ) : shift (shift h a) b = shift h (a + b) := by
  refine S03S2.fext fun φ => ?_
  rw [shift_eval, shift_eval, shift_eval]; ring

theorem split [MeasurableSpace Ω] {P : Measure Ω} (W : Win U V K σ) {h : Ω → Fld U}
    (hh : IsFree U K P fun ω => h ω - regular U (ins θ)) : ∃ (G : Ω → Fld U) (X : Ω → ℝ),
      (∀ ω, h ω = shift (G ω + regular U (ins θ)) (X ω)) ∧ AEMeasurable G P ∧ P.map G = gaussField U (pinKer K σ) := by
  obtain ⟨-, X, -, hG⟩ := free_pin W.flat W.pin hh
  refine ⟨_, X, fun ω => S03S2.fext fun φ => ?_, hG.meas, hG.map_eq⟩
  rw [shift_eval, S03S2.add_app, shift_eval]
  show _ = h ω φ - regular U (ins θ) φ + _ + _ + _
  ring

/-- The area of the field of the experiment is a multiple of the area of the pinned field with the insertion. -/
theorem ar_split (W : Win U V K σ) {G : Fld U} (hG : Fine γ θ V G) (x c : ℝ) :
    ar γ V (shift (shift (G + regular U (ins θ)) x) c) =
      ENNReal.ofReal (Real.exp (γ * (x + c))) • ar γ V (G + regular U (ins θ)) := by
  rw [shift_shift]
  exact ar_shift W.le (ar_add W.le hG.good (ins_loc θ U) ((ins_cont θ).mono W.off)).1 _

theorem split_null (W : Win U V K σ) {G : Fld U} (hG : Fine γ θ V G) {B : Set ℂ} (h0 : ar γ V G B = 0) (x c : ℝ) :
    ar γ V (shift (shift (G + regular U (ins θ)) x) c) B = 0 := by
  rw [ar_split W hG, Measure.smul_apply, (ar_add W.le hG.good (ins_loc θ U) ((ins_cont θ).mono W.off)).2,
    withDensity_absolutelyContinuous _ _ h0, smul_zero]

variable {𝒟 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {h : Ω → Fld U}

/-- Bounded sets have finite area, for all constants. -/
theorem given_fin (W : Win U V K σ) (hγ : γ ∈ Ioo 0 2) (hθ : θ < Q γ) (hh : FreeGiven 𝒟 P U K (fun _ => ins θ) h) :
    ∀ᵐ ω ∂P, ∀ c r : ℝ, ar γ V (shift (h ω) c) (Metric.ball 0 r) < ⊤ := by
  obtain ⟨G, X, e, mG, lG⟩ := split W (S08K4.free_of_given hh (ins_loc θ U))
  filter_upwards [ae_of_ae_map mG (lG ▸ ae_fine W hγ hθ)] with ω hG c r
  rw [e ω, ar_split W hG, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hG.fin r)

/-- The plane has infinite area, for all constants. -/
theorem given_inf {h : Ω → PlaneField} (hγ : γ ∈ Ioo 0 2) {w : ℝ} (hw : 0 < w)
    (hh : FreeGiven 𝒟 P ⊤ kerC (fun _ => ins (Q γ - w / (2 * γ))) h) :
    ∀ᵐ ω ∂P, ∀ c : ℝ, planeArea γ (shift (h ω) c) univ = ⊤ := by
  have hθ : Q γ - w / (2 * γ) < Q γ := by have := div_pos hw (mul_pos two_pos hγ.1); linarith
  obtain ⟨G, X, e, mG, lG⟩ := split .plane (S08K4.free_of_given hh (ins_loc _ ⊤))
  filter_upwards [ae_of_ae_map mG (lG ▸ ae_fine .plane hγ hθ), ae_of_ae_map mG (lG ▸ ae_infinite hγ hw rfl)] with ω hG hi c
  rw [← ar_plane, e ω, ar_split .plane hG, Measure.smul_apply, ar_plane, hi, smul_eq_mul]
  exact ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'

/-- **A null set known from `𝒟` has no area**, for all constants. -/
theorem given_null (W : Win U V K σ) (hγ : γ ∈ Ioo 0 2) (hθ : θ < Q γ) {X : Type} [MeasurableSpace X] {a : Ω → X}
    (hh : FreeGiven (MeasurableSpace.comap a inferInstance) P U K (fun _ => ins θ) h) {A : X → Set ℂ}
    (hA : MeasurableSet {q : X × ℂ | q.2 ∈ A q.1}) (h0 : ∀ᵐ ω ∂P, volume (A (a ω)) = 0) :
    ∀ᵐ ω ∂P, ∀ c : ℝ, ar γ V (shift (h ω) c) (A (a ω)) = 0 := by
  have hr : Measurable (restrictField V : Fld U → Fld V) := Lib.N2_3R.measurable_restrictField W.le
  have hB : MeasurableSet[(MeasurableSpace.comap a inferInstance).prod inferInstance]
      {q : Ω × Fld U | ar γ V q.2 (A (a q.1)) = 0} := by
    have hf : Measurable[(MeasurableSpace.comap a inferInstance).prod inferInstance]
        fun q : Ω × Fld U => (a q.1, restrictField V q.2) :=
      ((comap_measurable a).comp (@measurable_fst Ω (Fld U) (MeasurableSpace.comap a inferInstance) _)).prodMk
        (hr.comp (@measurable_snd Ω (Fld U) (MeasurableSpace.comap a inferInstance) _))
    exact hf (measurableSet_null γ V hA)
  have h1 := S05M6.freeze_ae hh W.flat.model.ker (ae_of_all _ fun _ _ => ins_loc θ U) hB (by
    filter_upwards [h0] with ω hω _ ν hν
    obtain ⟨G, X, e, mG, lG⟩ := split (h := fun y : Fld U => y) W hν
    filter_upwards [ae_of_ae_map mG (lG ▸ ae_fine W hγ hθ),
      ae_of_ae_map mG (lG ▸ pinned_null W hγ (measurable_prodMk_left hA) hω)] with y hG hn
    show ar γ V y (A (a ω)) = 0
    have h2 := split_null W hG hn (X y) 0
    rw [shift_shift, add_zero, ← e y] at h2
    exact h2)
  obtain ⟨G, X, e, mG, lG⟩ := split W (S08K4.free_of_given hh (ins_loc θ U))
  filter_upwards [h1, ae_of_ae_map mG (lG ▸ ae_fine W hγ hθ)] with ω hn hG c
  have hn' : ar γ V (h ω) (A (a ω)) = 0 := hn (mem_univ ω)
  have h3 : ar γ V (h ω) = ENNReal.ofReal (Real.exp (γ * (X ω + 0))) • ar γ V (G ω + regular U (ins θ)) := by
    rw [← ar_split W hG, shift_shift, add_zero, ← e ω]
  rw [h3, Measure.smul_apply, smul_eq_mul] at hn'
  rw [e ω, ar_split W hG, Measure.smul_apply, smul_eq_mul,
    (mul_eq_zero.1 hn').resolve_left (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne', mul_zero]

/-- Fubini for a cone and an independent random null set. -/
theorem cone_null_prod (hγ : γ ∈ Ioo 0 2) (w : ℝ) {X : Type} [MeasurableSpace X] {ν : Measure X} [SFinite ν] {A : X → Set ℂ}
    (hA : MeasurableSet {q : X × ℂ | q.2 ∈ A q.1}) (h0 : ∀ᵐ x ∂ν, volume (A x) = 0) :
    ∀ᵐ p ∂(coneField γ w).prod ν, planeArea γ p.1 (A p.2) = 0 := by
  have hr : Measurable (restrictField deletedPlane : PlaneField → Fld deletedPlane) := Lib.N2_3R.measurable_restrictField le_top
  have hm : MeasurableSet {p : X × PlaneField | planeArea γ p.2 (A p.1) = 0} :=
    (measurable_fst.prodMk (hr.comp measurable_snd)) (measurableSet_null γ deletedPlane hA)
  have h1 : ∀ᵐ p ∂ν.prod (coneField γ w), planeArea γ p.2 (A p.1) = 0 := by
    refine (Measure.ae_prod_iff_ae_ae hm).2 ?_
    filter_upwards [h0] with x hx using cone_null hγ w (measurable_prodMk_left hA) hx
  exact (Measure.measurePreserving_swap (μ := coneField γ w) (ν := ν)).quasiMeasurePreserving.ae h1

end MoT.S08K
