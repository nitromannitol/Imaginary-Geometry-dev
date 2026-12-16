import IGBlueprint.Seeds
import LQGMetric.Field.ExistGFF
import LQGMetric.Field.GFFLaw

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N21_2

open IGBlueprint

/-! Node 21.2, first clause (existence half): a whole-plane free field modulo `r`.
Take a whole-plane GFF of Leo's library (`LQGMetric.GFFExist.exists_wholePlaneGFF`), add an
independent constant `r U` with `U` uniform on `[0,1]` and reduce modulo `r`. Resonant
characters of mass zero are Gaussian; those of nonzero mass vanish by phase integration. -/

theorem cis_add (x y : ℝ) : cis (x + y) = cis x * cis y := by
  unfold cis
  rw [← Complex.exp_add]
  push_cast
  ring_nf

theorem cis_int (k : ℤ) : cis (2 * π * k) = 1 := by
  unfold cis
  have : ((2 * π * k : ℝ) : ℂ) * Complex.I = (k : ℂ) * (2 * π * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_int_mul_two_pi_mul_I]

theorem continuous_cis : Continuous cis := by
  unfold cis
  fun_prop

/-- The constant distribution on the plane. -/
theorem regular_const (c : ℝ) (φ : Test ⊤) : regular ⊤ (fun _ => c) φ = c * mass φ := by
  have hex : ∃ k : Fld ⊤, ∀ ψ : Test ⊤, k ψ = ∫ z, (fun _ => c) z * ψ z := by
    refine ⟨LQGMetric.addConst 0 c, fun ψ => ?_⟩
    rw [LQGMetric.GFFInv.addConst_apply, integral_const_mul]
    show (0 : LQGMetric.DistC) ψ + _ = _
    simp only [ContinuousLinearMap.zero_apply, zero_add]
    ring
  have := Classical.epsilon_spec hex φ
  unfold regular
  rw [this, integral_const_mul]
  rfl

theorem shift_apply (g : Fld ⊤) (c : ℝ) (φ : Test ⊤) : shift g c φ = g φ + c * mass φ := by
  show g φ + regular ⊤ (fun _ => c) φ = _
  rw [regular_const]

/-- Resonant characters do not see the period. -/
theorem cis_respects {r : ℝ} {φ : Test ⊤} (hφ : resonant r φ) (a b : Fld ⊤)
    (hab : fieldCongr r a b) : cis (a φ) = cis (b φ) := by
  obtain ⟨j, rfl⟩ := hab
  obtain ⟨n, hn⟩ := hφ
  rw [shift_apply]
  have : (j : ℝ) * r * mass φ = 2 * π * ((j * n : ℤ) : ℝ) := by
    push_cast
    rw [mul_assoc, hn]
    ring
  rw [this, cis_add, cis_int, mul_one]

theorem mass_unitTest : mass (unitTest ⊤) = 1 :=
  Classical.epsilon_spec (p := fun φ : Test ⊤ => mass φ = 1)
    ⟨LQGMetric.bumpTest 0 0, LQGMetric.GFFLaw.integral_bumpTest 0 0⟩

/-- The chosen representative exists for a positive period. -/
theorem rep_spec {r : ℝ} (hr : 0 < r) (x : WPField r) :
    reduceField r x.rep = x ∧ (r ≠ 0 → x.rep (unitTest ⊤) ∈ Ico 0 |r|) := by
  apply Classical.epsilon_spec (p := fun g : Fld ⊤ =>
    reduceField r g = x ∧ (r ≠ 0 → g (unitTest ⊤) ∈ Ico 0 |r|))
  obtain ⟨g0, rfl⟩ := Quot.exists_rep x
  set c := g0 (unitTest ⊤)
  refine ⟨shift g0 ((-⌊c / r⌋ : ℤ) * r), (Quot.sound ⟨_, rfl⟩).symm, fun _ => ?_⟩
  rw [shift_apply, mass_unitTest, abs_of_pos hr]
  have h1 : (⌊c / r⌋ : ℝ) ≤ c / r := Int.floor_le _
  have h2 : c / r < (⌊c / r⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have h1' : (⌊c / r⌋ : ℝ) * r ≤ c := by
    have := mul_le_mul_of_nonneg_right h1 hr.le
    rwa [div_mul_cancel₀ _ hr.ne'] at this
  have h2' : c < ((⌊c / r⌋ : ℝ) + 1) * r := by
    have := mul_lt_mul_of_pos_right h2 hr
    rwa [div_mul_cancel₀ _ hr.ne'] at this
  push_cast
  constructor <;> nlinarith

theorem character_reduce {r : ℝ} (hr : 0 < r) {φ : Test ⊤} (hφ : resonant r φ) (g : Fld ⊤) :
    (reduceField r g).character φ = cis (g φ) := by
  unfold ModField.character
  have h1 := (rep_spec hr (reduceField r g)).1
  exact congrArg (Quot.lift (fun k : Fld ⊤ => cis (k φ)) (cis_respects hφ)) h1

theorem measurable_reduce (r : ℝ) : Measurable (reduceField (U := ⊤) r) := fun _ hs => hs

theorem measurable_character {r : ℝ} (hr : 0 < r) {φ : Test ⊤} (hφ : resonant r φ) :
    Measurable fun x : WPField r => x.character φ := by
  intro B hB
  show MeasurableSet (reduceField r ⁻¹' ((fun x : WPField r => x.character φ) ⁻¹' B))
  have e : reduceField r ⁻¹' ((fun x : WPField r => x.character φ) ⁻¹' B) =
      (fun g : Fld ⊤ => cis (g φ)) ⁻¹' B := by
    ext g
    simp only [mem_preimage, character_reduce hr hφ]
  rw [e]
  exact (continuous_cis.measurable.comp (LQGMetric.GFFInv.measurable_pair φ)) hB

/-- The Gaussian character of a whole-plane GFF on a test of mass zero. -/
theorem gff_char {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → LQGMetric.DistC}
    (hh : LQGMetric.IsWholePlaneGFF h P) (φ : Test ⊤) (hm : mass φ = 0) :
    ∫ ω, cis (h ω φ) ∂P = charGaussian 0 (planeCov φ φ) := by
  let φ0 : LQGMetric.TestC0 := ⟨φ, hm⟩
  have hG : HasGaussianLaw (fun ω => h ω φ) P := hh.gaussian.hasGaussianLaw_eval φ0
  have hmeas : AEMeasurable (fun ω => h ω φ) P :=
    ((LQGMetric.GFFInv.measurable_pair φ).comp hh.measurable).aemeasurable
  have hmap := hG.map_eq_gaussianReal
  have hc : ∫ ω, h ω φ ∂P = 0 := hh.centered φ0
  have hvar : Var[fun ω => h ω φ; P] = planeCov φ φ := by
    rw [← covariance_self hmeas]
    rw [show (fun ω => h ω φ) = (fun ω => h ω φ0.1) from rfl, hh.covariance_eq φ0 φ0]
    unfold LQGMetric.logCov planeCov
    congr 1
    funext z
    congr 1
    funext w
    ring
  have e1 : ∫ ω, cis (h ω φ) ∂P = charFun (P.map fun ω => h ω φ) 1 := by
    rw [charFun_apply_real, integral_map hmeas (by fun_prop)]
    simp [cis]
  rw [e1, hmap, charFun_gaussianReal, hc]
  rw [Real.coe_toNNReal _ (variance_nonneg _ _)]
  simp only [hvar]
  unfold charGaussian
  push_cast
  ring_nf

/-- Phase integration: a nonzero resonant frequency integrates to zero over a period. -/
theorem phase_integral (n : ℤ) (hn : n ≠ 0) :
    ∫ u in Icc (0 : ℝ) 1, Complex.exp ((2 * π * n * Complex.I) * u) = 0 := by
  have hc : (2 * π * n * Complex.I : ℂ) ≠ 0 := by
    have : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp [hp, this, Complex.I_ne_zero]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    integral_exp_mul_complex hc]
  have e : (2 * π * n * Complex.I : ℂ) * ((1 : ℝ) : ℂ) = n * (2 * π * Complex.I) := by
    push_cast; ring
  rw [e, Complex.exp_int_mul_two_pi_mul_I]
  simp

/-- Existence of a whole-plane free field modulo a positive period. -/
theorem exists_isWPField {r : ℝ} (hr : 0 < r) : ∃ ν : Measure (WPField r), IsWPField ν := by
  obtain ⟨Ω, mΩ, P, h, hP, hh⟩ := LQGMetric.GFFExist.exists_wholePlaneGFF
  let μU : Measure ℝ := volume.restrict (Icc 0 1)
  haveI : IsProbabilityMeasure μU := ⟨by simp [μU]⟩
  let H : Ω × ℝ → Fld ⊤ := fun x => LQGMetric.addConst (h x.1) (r * x.2)
  have hH : Measurable H := LQGMetric.GFFInv.measurable_distC_iff.2 fun φ => by
    simp only [H, LQGMetric.GFFInv.addConst_apply]
    exact ((LQGMetric.GFFInv.measurable_pair φ).comp (hh.measurable.comp measurable_fst)).add
      (measurable_const.mul (measurable_const.mul measurable_snd))
  have hR : Measurable (reduceField r ∘ H) := (measurable_reduce r).comp hH
  haveI := hP
  refine ⟨(P.prod μU).map (reduceField r ∘ H),
    (Measure.isProbabilityMeasure_map_iff hR.aemeasurable).2 inferInstance, ?_⟩
  intro φ hφ
  rw [integral_map hR.aemeasurable (measurable_character hr hφ).aestronglyMeasurable]
  simp only [Function.comp_apply, character_reduce hr hφ, H, LQGMetric.GFFInv.addConst_apply,
    cis_add]
  rw [integral_prod_mul (f := fun ω => cis (h ω φ)) (g := fun u => cis ((∫ x, φ x) * (r * u)))]
  obtain ⟨n, hn⟩ := hφ
  split_ifs with hm
  · rw [gff_char hh φ hm]
    have hm' : (∫ x, φ x) = 0 := hm
    simp [hm', cis]
  · have hn0 : n ≠ 0 := by
      rintro rfl
      apply hm
      have : r * mass φ = 0 := by rw [hn]; simp
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd h0 hr.ne'
      · exact h0
    have e : (fun u : ℝ => cis ((∫ x, φ x) * (r * u))) =
        fun u : ℝ => Complex.exp ((2 * π * n * Complex.I) * u) := by
      funext u
      unfold cis
      congr 1
      have : (∫ x, φ x) * (r * u) = (r * mass φ) * u := by unfold mass; ring
      rw [this, hn]
      push_cast
      ring
    rw [e]
    simp only [μU]
    rw [phase_integral n hn0, mul_zero]

/-! The chosen representative is canonical and measurable (groundwork for uniqueness). -/

theorem field_ext {g k : Fld ⊤} (h : ∀ φ : Test ⊤, g φ = k φ) : g = k :=
  DFunLike.ext _ _ h

theorem shift_zero (g : Fld ⊤) : shift g 0 = g :=
  field_ext fun φ => by rw [shift_apply]; ring

theorem shift_shift (g : Fld ⊤) (a b : ℝ) : shift (shift g a) b = shift g (a + b) :=
  field_ext fun φ => by rw [shift_apply, shift_apply, shift_apply]; ring

theorem fieldCongr_equivalence (r : ℝ) : Equivalence (fieldCongr (U := ⊤) r) where
  refl g := ⟨0, by rw [Int.cast_zero, zero_mul, shift_zero]⟩
  symm := by
    rintro g k ⟨j, rfl⟩
    refine ⟨-j, ?_⟩
    rw [shift_shift]
    push_cast
    rw [show (j : ℝ) * r + -(j : ℝ) * r = 0 by ring, shift_zero]
  trans := by
    rintro g k l ⟨j, rfl⟩ ⟨i, rfl⟩
    refine ⟨j + i, ?_⟩
    rw [shift_shift]
    push_cast
    ring_nf

theorem reduce_eq_iff {r : ℝ} {g k : Fld ⊤} :
    reduceField r g = reduceField r k ↔ fieldCongr r g k :=
  ⟨fun h => (fieldCongr_equivalence r).eqvGen_iff.mp (Quot.eqvGen_exact h),
    fun h => Quot.sound h⟩

/-- The canonical lift: shift so that the unit test reads a value in `[0,r)`. -/
def canon (r : ℝ) (g : Fld ⊤) : Fld ⊤ :=
  shift g ((-⌊g (unitTest ⊤) / r⌋ : ℤ) * r)

theorem canon_mem {r : ℝ} (hr : 0 < r) (g : Fld ⊤) : canon r g (unitTest ⊤) ∈ Ico 0 r := by
  unfold canon
  set c := g (unitTest ⊤)
  rw [shift_apply, mass_unitTest]
  have h1 : (⌊c / r⌋ : ℝ) ≤ c / r := Int.floor_le _
  have h2 : c / r < (⌊c / r⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have h1' : (⌊c / r⌋ : ℝ) * r ≤ c := by
    have := mul_le_mul_of_nonneg_right h1 hr.le
    rwa [div_mul_cancel₀ _ hr.ne'] at this
  have h2' : c < ((⌊c / r⌋ : ℝ) + 1) * r := by
    have := mul_lt_mul_of_pos_right h2 hr
    rwa [div_mul_cancel₀ _ hr.ne'] at this
  push_cast
  constructor <;> nlinarith

/-- Two lifts of one class reading values in `[0,r)` on the unit test agree. -/
theorem lift_unique {r : ℝ} (hr : 0 < r) {g k : Fld ⊤} (hgk : fieldCongr r g k)
    (hg : g (unitTest ⊤) ∈ Ico 0 r) (hk : k (unitTest ⊤) ∈ Ico 0 r) : g = k := by
  obtain ⟨j, rfl⟩ := hgk
  rw [shift_apply, mass_unitTest, mul_one] at hk
  have hj1 : (j : ℝ) < 1 := by
    by_contra hc
    push_neg at hc
    nlinarith [hg.1, hk.2]
  have hj2 : (-1 : ℝ) < j := by
    by_contra hc
    push_neg at hc
    nlinarith [hg.2, hk.1]
  have hj : j = 0 := by
    have a : j < 1 := by exact_mod_cast hj1
    have b : -1 < j := by exact_mod_cast hj2
    omega
  rw [hj, Int.cast_zero, zero_mul, shift_zero]

theorem rep_reduce {r : ℝ} (hr : 0 < r) (g : Fld ⊤) : (reduceField r g).rep = canon r g := by
  have hs := rep_spec hr (reduceField r g)
  have hc : fieldCongr r (canon r g) (reduceField r g).rep := by
    apply reduce_eq_iff.mp
    rw [hs.1]
    exact (Quot.sound ⟨_, rfl⟩).symm
  have hrep := hs.2 hr.ne'
  rw [abs_of_pos hr] at hrep
  exact (lift_unique hr hc (canon_mem hr g) hrep).symm

theorem reduce_rep {r : ℝ} (hr : 0 < r) (x : WPField r) : reduceField r x.rep = x :=
  (rep_spec hr x).1

theorem measurable_canon (r : ℝ) : Measurable (canon r) := by
  refine LQGMetric.GFFInv.measurable_distC_iff.2 fun φ => ?_
  have e : (fun g : Fld ⊤ => canon r g φ) = fun g =>
      g φ + ((-⌊g (unitTest ⊤) / r⌋ : ℤ) : ℝ) * r * mass φ := by
    funext g
    unfold canon
    rw [shift_apply]
  rw [e]
  have hf : Measurable fun g : Fld ⊤ => ⌊g (unitTest ⊤) / r⌋ :=
    ((LQGMetric.GFFInv.measurable_pair _).div_const r).floor
  exact (LQGMetric.GFFInv.measurable_pair φ).add
    (((measurable_from_top.comp hf.neg).mul_const r).mul_const _)

/-- The representative map of the quotient is measurable. -/
theorem measurable_rep {r : ℝ} (hr : 0 < r) : Measurable fun x : WPField r => x.rep := by
  intro B hB
  show MeasurableSet (reduceField r ⁻¹' ((fun x : WPField r => x.rep) ⁻¹' B))
  have e : reduceField r ⁻¹' ((fun x : WPField r => x.rep) ⁻¹' B) = canon r ⁻¹' B := by
    ext g
    simp only [mem_preimage, rep_reduce hr]
  rw [e]
  exact measurable_canon r hB

/-- A law on the quotient is the reduction of its lifted law. -/
theorem map_rep_map_reduce {r : ℝ} (hr : 0 < r) (ν : Measure (WPField r)) :
    (ν.map fun x : WPField r => x.rep).map (reduceField r) = ν := by
  rw [Measure.map_map (measurable_reduce r) (measurable_rep hr)]
  have e : (reduceField r ∘ fun x : WPField r => x.rep) = id := funext (reduce_rep hr)
  rw [e, Measure.map_id]

theorem seed_r_pos {p : Seed} (hp : p.good) : 0 < p.r := by
  unfold Seed.r lam InteractingSLE.sleLambda
  have h1 : 0 < p.ρ + 2 := by linarith [hp.2]
  have h2 : 0 < Real.sqrt p.q := Real.sqrt_pos.mpr hp.1
  positivity

/-- The existence half of the first clause of node 21.2. -/
theorem exists_isWPField_seed {p : Seed} (hp : p.good) :
    ∃ ν : Measure (WPField p.r), IsWPField ν :=
  exists_isWPField (seed_r_pos hp)

end IGBlueprint.Lib.N21_2
