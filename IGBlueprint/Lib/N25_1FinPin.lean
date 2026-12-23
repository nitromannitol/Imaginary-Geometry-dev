import IGBlueprint.Lib.N25_1FinRest
import IGBlueprint.Lib.N25_1FinMean

/-!
# Node 25.1: the mean of the field given the germ

`exists_M`: there is a random distribution `M` whose pairings are `h φ - N φ`, where `N` is the
residual field, and the pinned `M` is recorded by the germ. In the plane the mass-zero pairings are
treated first, and then a random constant is added; modulo the period it is read from a character.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace Bornology
open scoped Real ENNReal

namespace IGBlueprint.Lib.N25_1Fin

open LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm LQGMetric.MarkovExt LQGMetric.MarkovGerm
  N22_1Fin N25_2Pin

open Classical in
/-- The fractional part of an angle. -/
def phase (w : ℂ) : ℝ := if 0 ≤ Complex.arg w then Complex.arg w / (2 * π)
  else Complex.arg w / (2 * π) + 1

theorem measurable_phase : Measurable phase :=
  Measurable.ite (measurableSet_le measurable_const Complex.measurable_arg)
    (Complex.measurable_arg.div_const _) ((Complex.measurable_arg.div_const _).add_const _)

theorem phase_cis (t : ℝ) : phase (cis (2 * π * t)) = Int.fract t := by
  have hπ := Real.pi_pos
  have h0 := Int.fract_nonneg t
  have h1 := Int.fract_lt_one t
  have hf : Int.fract t = t - ⌊t⌋ := rfl
  have ha : Complex.arg (cis (2 * π * t)) =
      toIocMod (mul_pos two_pos Real.pi_pos) (-π) (2 * π * t) := Complex.arg_exp_mul_I _
  by_cases hs : Int.fract t ≤ 1 / 2
  · have h2 : Complex.arg (cis (2 * π * t)) = 2 * π * Int.fract t := by
      rw [ha]
      refine (toIocMod_eq_iff _).2 ⟨⟨by nlinarith, by nlinarith⟩, ⌊t⌋, ?_⟩
      rw [hf, zsmul_eq_mul]; ring
    unfold phase
    rw [h2, ite_eq_left (by positivity)]
    field_simp
  · have hs' : 1 / 2 < Int.fract t := not_le.1 hs
    have h2 : Complex.arg (cis (2 * π * t)) = 2 * π * Int.fract t - 2 * π := by
      rw [ha]
      refine (toIocMod_eq_iff _).2 ⟨⟨by nlinarith, by nlinarith⟩, ⌊t⌋ + 1, ?_⟩
      rw [hf, zsmul_eq_mul]; push_cast; ring
    unfold phase
    rw [h2, ite_eq_right (by nlinarith)]
    field_simp; ring

theorem extC_add {U : Opens ℂ} (φ ψ : TestOn U) : extC U (φ + ψ) = extC U φ + extC U ψ := by
  ext z; rw [coe_extC]; show φ z + ψ z = extC U φ z + extC U ψ z; rw [coe_extC, coe_extC]

theorem extC_smul {U : Opens ℂ} (c : ℝ) (φ : TestOn U) : extC U (c • φ) = c • extC U φ := by
  ext z; rw [coe_extC]; show c * φ z = c * extC U φ z; rw [coe_extC]

theorem mass_smul' {U : Window} (c : ℝ) (φ : Test U) : mass (c • φ) = c * mass φ :=
  integral_const_mul c _

theorem integrable_test {U : Window} (φ : Test U) : Integrable (φ : ℂ → ℝ) :=
  φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport

theorem mass_sub' {U : Window} (φ ψ : Test U) : mass (φ - ψ) = mass φ - mass ψ :=
  integral_sub (integrable_test φ) (integrable_test ψ)

theorem mass_add' {U : Window} (φ ψ : Test U) : mass (φ + ψ) = mass φ + mass ψ :=
  integral_add (integrable_test φ) (integrable_test ψ)

/-- The mean-zero part of a test. -/
def mz {U : Window} (φ : Test U) : Test U := φ - mass φ • unitTest U

theorem mass_mz {U : Window} (hU : (points U).Nonempty) (φ : Test U) : mass (mz φ) = 0 := by
  unfold mz
  rw [mass_sub', mass_smul', mass_unitTest hU, mul_one, sub_self]

theorem mz_add {U : Window} (φ ψ : Test U) : mz (φ + ψ) = mz φ + mz ψ := by
  unfold mz; rw [mass_add', add_smul]; abel

theorem mz_smul {U : Window} (c : ℝ) (φ : Test U) : mz (c • φ) = c • mz φ := by
  unfold mz; rw [mass_smul', mul_smul, smul_sub]

theorem measurable_shift {U : Window} : Measurable fun q : Fld U × ℝ => shift q.1 q.2 := by
  refine InteractingSLE.Sobolev.measurable_distOn_iff.2 fun φ => ?_
  have h1 : Measurable fun q : Fld U × ℝ => q.1 φ :=
    (InteractingSLE.Sobolev.measurable_distOn_apply φ).comp measurable_fst
  simp only [shift_apply]
  exact h1.add (measurable_snd.mul_const _)

section

variable {Ω : Type} {L : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- A random distribution is known if its pairings are. -/
theorem com_fld {U : Opens ℂ} {M : Ω → DistOn U}
    (h : ∀ φ : TestOn U, Measurable[Com L P] fun x => M x φ) : Measurable[Com L P] M := by
  obtain ⟨mC, hmC⟩ : ∃ mC : MeasurableSpace Ω, mC = Com (mΩ := mΩ) L P := ⟨_, rfl⟩
  rw [← hmC] at h ⊢
  exact InteractingSLE.Sobolev.measurable_distOn_iff.2 h

end

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {b : Background} {h : Ω → Fld b.U} {r : ℝ} {E : Type} [MeasurableSpace E] {Z : Ω → E}
  {A : Ω → Window}

theorem aesm_rest {F : Fd b P h r} {N : TestC → Ω → ℝ} (hN : Resid F Z A N) (hr : Reg b P A)
    (hR : Recovers P Z A) (φ : Test b.U) (hφ : r * mass φ = 0) :
    AEStronglyMeasurable[germ b P h Z A] (fun x => h x φ - N (extC b.U φ) x) P :=
  aesm_of_com germ_le (rest_known hN hr hR φ hφ)

theorem exists_M_proper {F : Fd b P h r} {N : TestC → Ω → ℝ} (hN : Resid F Z A N)
    (hr : Reg b P A) (hR : Recovers P Z A) (h0 : r = 0) : ∃ M : Ω → Fld b.U, AEMeasurable M P ∧
      ∀ φ, ∀ᵐ x ∂P, M x φ = h x φ - N (extC b.U φ) x := by
  refine exists_mean (G := germ b P h Z A) germ_le F.meas (N := fun φ => N (extC b.U φ))
    (fun φ => hN.cg _) (fun φ ψ => ?_) (fun c φ => ?_) fun φ => aesm_rest hN hr hR φ
      (by rw [h0, zero_mul])
  · rw [extC_add]; exact hN.add _ _
  · rw [extC_smul]; exact hN.smul _ _

theorem exists_M_plane {F : Fd b P h r} {N : TestC → Ω → ℝ} (hN : Resid F Z A N)
    (hr : Reg b P A) (hR : Recovers P Z A) (hU : (points b.U).Nonempty) :
    ∃ M : Ω → Fld b.U, AEMeasurable M P ∧
      ∀ φ, ∀ᵐ x ∂P, M x φ = h x φ - N (extC b.U φ) x := by
  set ζ := unitTest b.U with hζ
  have hH : ∀ x φ, shift (h x) (-(h x ζ)) φ = h x (mz φ) := fun x φ => by
    unfold mz
    rw [shift_apply, map_sub, map_smul, smul_eq_mul]; ring
  obtain ⟨M', hM', hMe⟩ := exists_mean (G := germ b P h Z A) germ_le
    (H := fun x => shift (h x) (-(h x ζ))) (measurable_pin_constants.comp F.meas)
    (N := fun φ => N (extC b.U (mz φ))) (fun φ => hN.cg _)
    (fun φ ψ => by rw [mz_add, extC_add]; exact hN.add _ _)
    (fun c φ => by rw [mz_smul, extC_smul]; exact hN.smul _ _)
    (fun φ => by
      simp only [hH]
      exact aesm_rest hN hr hR (mz φ) (by rw [mass_mz hU, mul_zero]))
  refine ⟨fun x => shift (M' x) (h x ζ - N (extC b.U ζ) x), ?_, fun φ => ?_⟩
  · have h1 : AEMeasurable (fun x => h x ζ - N (extC b.U ζ) x) P :=
      (((InteractingSLE.Sobolev.measurable_distOn_apply ζ).comp F.meas).aemeasurable).sub
        (hN.cg _).meas
    exact measurable_shift.comp_aemeasurable (hM'.prodMk h1)
  · have e : extC b.U φ = mass φ • extC b.U ζ + extC b.U (mz φ) := by
      rw [← extC_smul, ← extC_add]; congr 1; unfold mz; abel
    filter_upwards [hMe φ, hN.lin (mass φ) (extC b.U ζ) (extC b.U (mz φ))] with x h1 h2
    have h3 : h x φ = mass φ * h x ζ + h x (mz φ) := by
      unfold mz; rw [map_sub, map_smul, smul_eq_mul]; ring
    rw [shift_apply, h1, hH, e, h2, h3]; ring

variable {E' : Type} [MeasurableSpace E'] {Z' : Ω → E'}

theorem known_M_proper {F : Fd b P h r} {N : TestC → Ω → ℝ} (hN : Resid F Z A N)
    (hr : Reg b P A) (hR : Recovers P Z' A) (h0 : r = 0) {M : Ω → Fld b.U}
    (hM : ∀ φ, ∀ᵐ x ∂P, M x φ = h x φ - N (extC b.U φ) x) :
    Measurable[Com (germ b P h Z' A) P] M :=
  com_fld fun φ => measurable_com_congr (hM φ) (rest_known hN hr hR φ (by rw [h0, zero_mul]))

theorem known_M_plane {F : Fd b P h r} {N : TestC → Ω → ℝ} (hN : Resid F Z A N)
    (hr : Reg b P A) (hR : Recovers P Z' A) (hU : (points b.U).Nonempty) (h0 : 0 < r)
    {M : Ω → Fld b.U} (hM : ∀ φ, ∀ᵐ x ∂P, M x φ = h x φ - N (extC b.U φ) x) :
    Measurable[Com (germ b P h Z' A) P] fun x => (Gauge.turns r).pin (M x) := by
  set ζ := unitTest b.U with hζ
  let ζ' : Test b.U := (2 * π / r) • ζ
  have hζ' : resonant r ζ' := ⟨1, by
    show r * mass ((2 * π / r) • ζ) = _
    rw [mass_smul', mass_unitTest hU]; field_simp; push_cast; ring⟩
  have h1 : Measurable[Com (germ b P h Z' A) P] fun x => Int.fract (M x ζ / r) := by
    refine measurable_com_congr ?_ (measurable_phase.comp (rest_known_cis hN hr hR ζ' hζ'))
    filter_upwards [hM ζ'] with x hx
    show _ = phase (cis (h x ζ' - N (extC b.U ζ') x))
    rw [← hx, ← phase_cis]
    congr 2
    show _ = M x ((2 * π / r) • ζ)
    rw [map_smul, smul_eq_mul]; ring
  refine com_fld fun φ => ?_
  have h2 : Measurable[Com (germ b P h Z' A) P] fun x => M x (mz φ) :=
    measurable_com_congr (hM _) (rest_known hN hr hR (mz φ) (by rw [mass_mz hU, mul_zero]))
  have e : (fun x => (Gauge.turns r).pin (M x) φ) =
      fun x => M x (mz φ) + Int.fract (M x ζ / r) * (r * mass φ) := funext fun x => by
    rw [pin_turns hU h0]
    unfold canon mz
    rw [shift_apply, map_sub, map_smul, smul_eq_mul]
    have h3 : Int.fract (M x ζ / r) = M x ζ / r - ⌊M x ζ / r⌋ := rfl
    rw [h3, sub_mul]
    have h4 : M x ζ / r * (r * mass φ) = M x ζ * mass φ := by field_simp
    rw [h4]; push_cast; ring
  rw [e]
  exact h2.add (h1.mul_const _)

end IGBlueprint.Lib.N25_1Fin
