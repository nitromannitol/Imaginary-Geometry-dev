import IGBlueprint.Lib.N21_3FinBr
import IGBlueprint.Lib.N21_3FinKap

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Complex ProbabilityTheory
open scoped Real

/-! # Node 21.3: functions of the ray with the same law under two prescriptions

`Sh J J' F` says that `F x.1` is, under both prescriptions, one measurable function of the ray
recovered from its driver. Integrals of such functions agree. -/

namespace IGBlueprint.Lib.N21_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_2Fin

variable {p : Seed} {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]

/-- One measurable function of the recovered ray under both laws. -/
def Sh (J J' : Measure (PlanePair p)) (F : PlaneRay → β) : Prop :=
  ∃ G : PlaneRay → β, Measurable G ∧ (∀ᵐ x ∂J, F x.1 = G (kapR x.1)) ∧
    ∀ᵐ x ∂J', F x.1 = G (kapR x.1)

variable {J J' : Measure (PlanePair p)}

theorem Sh.comp {F : PlaneRay → β} (h : Sh J J' F) {g : β → γ} (hg : Measurable g) :
    Sh J J' fun e => g (F e) := by
  obtain ⟨G, mG, h1, h2⟩ := h
  exact ⟨fun e => g (G e), hg.comp mG, h1.mono fun x hx => congrArg g hx,
    h2.mono fun x hx => congrArg g hx⟩

theorem Sh.prod {F : PlaneRay → β} {F' : PlaneRay → γ} (h : Sh J J' F) (h' : Sh J J' F') :
    Sh J J' fun e => (F e, F' e) := by
  obtain ⟨G, mG, h1, h2⟩ := h
  obtain ⟨G', mG', h1', h2'⟩ := h'
  exact ⟨fun e => (G e, G' e), mG.prodMk mG', by filter_upwards [h1, h1'] with x a b; rw [a, b],
    by filter_upwards [h2, h2'] with x a b; rw [a, b]⟩

theorem Sh.const (c : β) : Sh J J' fun _ => c :=
  ⟨fun _ => c, measurable_const, .of_forall fun _ => rfl, .of_forall fun _ => rfl⟩

theorem Sh.mul {F F' : PlaneRay → ℂ} (h : Sh J J' F) (h' : Sh J J' F') :
    Sh J J' fun e => F e * F' e := (h.prod h').comp (measurable_fst.mul measurable_snd)

theorem Sh.ofReal {F : PlaneRay → ℝ} (h : Sh J J' F) : Sh J J' fun e => (F e : ℂ) :=
  h.comp Complex.measurable_ofReal

section Law

variable (hp : p.good) (hJ : PlanePrescription p J) (hJ' : PlanePrescription p J')
include hp hJ hJ'

theorem Sh.integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {F : PlaneRay → E} (h : Sh J J' F) :
    ∫ x, F x.1 ∂J = ∫ x, F x.1 ∂J' := by
  obtain ⟨G, mG, h1, h2⟩ := h
  rw [integral_congr_ae h1, integral_congr_ae h2,
    ← integral_map (f := G) (aemeasurable_kapR hp hJ) mG.aestronglyMeasurable,
    ← integral_map (f := G) (aemeasurable_kapR hp hJ') mG.aestronglyMeasurable,
    map_kapR_eq hp hJ hJ']

theorem Sh.phv (t : ℝ) : Sh J J' (phv p t) := by
  by_cases hρ : p.ρ = 0
  · have h : ∀ {K : Measure (PlanePair p)}, PlanePrescription p K →
        ∀ᵐ x ∂K, N21_3Fin.phv p t x.1 = (kapR x.1).U t := fun hK => by
      filter_upwards [hK.2.2.1] with x he
      show rU t x.1 + p.ρ / (p.ρ + 2) * rX t x.1 = x.1.U t
      rw [hρ, zero_div, zero_mul, add_zero, rU_eq (goodRay_of_admissible he)]
    exact ⟨fun e => e.U t, (measurable_pi_apply t).comp N20_0.measurable_planeU, h hJ, h hJ'⟩
  · exact ⟨N21_3Fin.phv p t, measurable_phv p t,
      (kapR_eq hp hJ (Or.inl hρ)).mono fun x hx => by rw [hx],
      (kapR_eq hp hJ' (Or.inl hρ)).mono fun x hx => by rw [hx]⟩

omit hp in
theorem Sh.gq (t : ℝ) (f : ℂ → ℝ) : Sh J J' fun e => gq e t f := by
  obtain ⟨G, mG, hG⟩ := exists_meas_gq t f
  exact ⟨G, mG, hJ.2.2.1.mono fun x he => (hG (kapR x.1) (trOk_of (e := x.1) (gen_adm he))).symm,
    hJ'.2.2.1.mono fun x he => (hG (kapR x.1) (trOk_of (e := x.1) (gen_adm he))).symm⟩

omit hp in
theorem Sh.hq (t : ℝ) (f g : ℂ → ℝ) : Sh J J' fun e => hq e t f g := by
  obtain ⟨G, mG, hG⟩ := exists_meas_hq t f g
  exact ⟨G, mG, hJ.2.2.1.mono fun x he => (hG (kapR x.1) (trOk_of (e := x.1) (gen_adm he))).symm,
    hJ'.2.2.1.mono fun x he => (hG (kapR x.1) (trOk_of (e := x.1) (gen_adm he))).symm⟩

end Law

/-- The character of order `k` of the phase at time `t`. -/
def ep (p : Seed) (k : ℤ) (t : ℝ) (e : PlaneRay) : ℂ := cexp (I * ((k * phv p t e : ℝ) : ℂ))

theorem norm_ep (k : ℤ) (t : ℝ) (e : PlaneRay) : ‖ep p k t e‖ = 1 := norm_exp_I_mul _

theorem ep_add (j k : ℤ) (t : ℝ) (e : PlaneRay) : ep p (j + k) t e = ep p j t e * ep p k t e := by
  unfold ep; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem ep_eq (k : ℤ) (t : ℝ) (e : PlaneRay) : ep p k t e = (cis (phv p t e) : ℂ) ^ k := by
  unfold ep cis
  rw [← Complex.exp_int_mul]; congr 1; push_cast; ring

theorem Sh.ep (hp : p.good) (hJ : PlanePrescription p J) (hJ' : PlanePrescription p J') (k : ℤ)
    (t : ℝ) : Sh J J' (ep p k t) :=
  (Sh.phv hp hJ hJ' t).comp (g := fun a : ℝ => cexp (I * ((k * a : ℝ) : ℂ))) (by fun_prop)

theorem r_eq (hp : p.good) : p.r = 2 * π * dco p := by
  have hq := Real.sqrt_pos.2 hp.1
  unfold Seed.r lam dco InteractingSLE.sleLambda
  field_simp

/-- The factor of the phase character between two times. -/
def epC (p : Seed) (k : ℤ) (s u : ℝ) : ℂ :=
  ((Real.exp (-((k / dco p) ^ 2 * (u - s)) / 2) : ℝ) : ℂ) *
    cexp (I * ((-(k / dco p * (p.b * (u - s))) : ℝ) : ℂ))

theorem norm_epC_le {s u : ℝ} (hsu : s ≤ u) (k : ℤ) : ‖epC p k s u‖ ≤ 1 := by
  unfold epC
  rw [norm_mul, norm_exp_I_mul, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg (sq_nonneg ((k : ℝ) / dco p)) (sub_nonneg.2 hsu)])

theorem ep_step (hp : p.good) {e : PlaneRay} (he : e.admissible) (k : ℤ) (s u : ℝ) :
    ep p k u e = ep p k s e *
      cexp (I * ((k / dco p * (centerValue e p u - centerValue e p s) : ℝ) : ℂ)) *
        cexp (I * ((-(k / dco p * (p.b * (u - s))) : ℝ) : ℂ)) := by
  have h := phv_sub hp he s u
  rw [noiseN_eq he, noiseN_eq he] at h
  have h' : phv p u e = phv p s e + ((centerValue e p u - centerValue e p s) - p.b * (u - s)) / dco p := by
    linarith
  unfold ep
  rw [← Complex.exp_add, ← Complex.exp_add, h']
  congr 1; push_cast; ring

end IGBlueprint.Lib.N21_3Fin
