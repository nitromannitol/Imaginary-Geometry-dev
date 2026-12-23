import IGBlueprint.Lib.N21_2Unique
import IGBlueprint.Lib.N25_2FieldBasics
import LQGMetric.Field.StandardBorelRange

/-! # Node 21.2: laws on a quotient of fields on an arbitrary nonempty window

The canonical lift of a class modulo `r > 0` is measurable, and a finite law on
`X × ModField V r` is determined by the products of indicators on a generating pi-system of `X`
with the resonant characters. The proofs follow `N21_2` and `N21_2Unique`, which treat `V = ⊤`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N21_2Fin

open IGBlueprint LQGMetric
open N21_2 (cis_add cis_int continuous_cis chiFun continuous_chiFun proj measurable_proj
  ext_of_restrict ext_of_chi lift measurable_lift lift_coe)

variable {V : Window} {r : ℝ}

theorem fld_ext {g k : Fld V} (h : ∀ φ : Test V, g φ = k φ) : g = k :=
  ContinuousLinearMap.ext h

/-- A test of mass one inside a nonempty window. -/
theorem exists_mass_one (hV : (points V).Nonempty) : ∃ φ : Test V, mass φ = 1 := by
  obtain ⟨z, hz⟩ := hV
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 V.isOpen z hz
  let b : ContDiffBump z := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  have hsub : tsupport (b.normed volume) ⊆ points V := by
    rw [b.tsupport_normed_eq]
    exact (Metric.closedBall_subset_ball (by simp [b]; linarith)).trans hball
  let φ : Test V := ⟨b.normed volume, b.contDiff_normed, b.hasCompactSupport_normed, hsub⟩
  exact ⟨φ, b.integral_normed⟩

variable [hV : Fact (points V).Nonempty]

omit hV in
theorem mass_unitTest' (hV : (points V).Nonempty) : mass (unitTest V) = 1 :=
  Classical.epsilon_spec (p := fun φ : Test V => mass φ = 1) (exists_mass_one hV)

theorem mass_unitTest : mass (unitTest V) = 1 := mass_unitTest' hV.out

omit hV in
theorem regular_const (c : ℝ) (φ : Test V) : regular V (fun _ => c) φ = c * mass φ := by
  rw [N25_2.regular_apply (continuousOn_const.locallyIntegrableOn V.isOpen.measurableSet)]
  rw [integral_const_mul]
  rfl

omit hV in
theorem shift_apply (g : Fld V) (c : ℝ) (φ : Test V) : shift g c φ = g φ + c * mass φ := by
  show g φ + regular V (fun _ => c) φ = _
  rw [regular_const]

omit hV in
theorem shift_zero (g : Fld V) : shift g 0 = g :=
  fld_ext fun φ => by rw [shift_apply]; ring

omit hV in
theorem shift_shift (g : Fld V) (a b : ℝ) : shift (shift g a) b = shift g (a + b) :=
  fld_ext fun φ => by rw [shift_apply, shift_apply, shift_apply]; ring

omit hV in
/-- Resonant characters do not see the period. -/
theorem cis_respects {φ : Test V} (hφ : resonant r φ) (a b : Fld V)
    (hab : fieldCongr r a b) : cis (a φ) = cis (b φ) := by
  obtain ⟨j, rfl⟩ := hab
  obtain ⟨n, hn⟩ := hφ
  rw [shift_apply]
  have : (j : ℝ) * r * mass φ = 2 * π * ((j * n : ℤ) : ℝ) := by
    push_cast
    rw [mul_assoc, hn]
    ring
  rw [this, cis_add, cis_int, mul_one]

/-- The chosen representative exists for a positive period. -/
theorem rep_spec (hr : 0 < r) (x : ModField V r) :
    reduceField r x.rep = x ∧ (r ≠ 0 → x.rep (unitTest V) ∈ Ico 0 |r|) := by
  apply Classical.epsilon_spec (p := fun g : Fld V =>
    reduceField r g = x ∧ (r ≠ 0 → g (unitTest V) ∈ Ico 0 |r|))
  obtain ⟨g0, rfl⟩ := Quot.exists_rep x
  set c := g0 (unitTest V)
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

theorem character_reduce (hr : 0 < r) {φ : Test V} (hφ : resonant r φ) (g : Fld V) :
    (reduceField r g).character φ = cis (g φ) := by
  unfold ModField.character
  have h1 := (rep_spec hr (reduceField r g)).1
  exact congrArg (Quot.lift (fun k : Fld V => cis (k φ)) (cis_respects hφ)) h1

omit hV in
theorem measurable_reduce (r : ℝ) : Measurable (reduceField (U := V) r) := fun _ hs => hs

theorem measurable_character (hr : 0 < r) {φ : Test V} (hφ : resonant r φ) :
    Measurable fun x : ModField V r => x.character φ := by
  intro B hB
  show MeasurableSet (reduceField r ⁻¹' ((fun x : ModField V r => x.character φ) ⁻¹' B))
  have e : reduceField r ⁻¹' ((fun x : ModField V r => x.character φ) ⁻¹' B) =
      (fun g : Fld V => cis (g φ)) ⁻¹' B := by
    ext g
    simp only [mem_preimage, character_reduce hr hφ]
  rw [e]
  exact (continuous_cis.measurable.comp (measurable_distOn_apply φ)) hB

omit hV in
theorem fieldCongr_equivalence (r : ℝ) : Equivalence (fieldCongr (U := V) r) where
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

omit hV in
theorem reduce_eq_iff {g k : Fld V} :
    reduceField r g = reduceField r k ↔ fieldCongr r g k :=
  ⟨fun h => (fieldCongr_equivalence r).eqvGen_iff.mp (Quot.eqvGen_exact h),
    fun h => Quot.sound h⟩

/-- The canonical lift: shift so that the unit test reads a value in `[0,r)`. -/
def canon (r : ℝ) (g : Fld V) : Fld V :=
  shift g ((-⌊g (unitTest V) / r⌋ : ℤ) * r)

theorem canon_mem (hr : 0 < r) (g : Fld V) : canon r g (unitTest V) ∈ Ico 0 r := by
  unfold canon
  set c := g (unitTest V)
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
theorem lift_unique (hr : 0 < r) {g k : Fld V} (hgk : fieldCongr r g k)
    (hg : g (unitTest V) ∈ Ico 0 r) (hk : k (unitTest V) ∈ Ico 0 r) : g = k := by
  obtain ⟨j, rfl⟩ := hgk
  rw [shift_apply, mass_unitTest, mul_one] at hk
  have hj1 : (j : ℝ) < 1 := by
    by_contra hc
    push Not at hc
    nlinarith [hg.1, hk.2]
  have hj2 : (-1 : ℝ) < j := by
    by_contra hc
    push Not at hc
    nlinarith [hg.2, hk.1]
  have hj : j = 0 := by
    have a : j < 1 := by exact_mod_cast hj1
    have b : -1 < j := by exact_mod_cast hj2
    omega
  rw [hj, Int.cast_zero, zero_mul, shift_zero]

theorem rep_reduce (hr : 0 < r) (g : Fld V) : (reduceField r g).rep = canon r g := by
  have hs := rep_spec hr (reduceField r g)
  have hc : fieldCongr r (canon r g) (reduceField r g).rep := by
    apply reduce_eq_iff.mp
    rw [hs.1]
    exact (Quot.sound ⟨_, rfl⟩).symm
  have hrep := hs.2 hr.ne'
  rw [abs_of_pos hr] at hrep
  exact (lift_unique hr hc (canon_mem hr g) hrep).symm

theorem reduce_rep (hr : 0 < r) (x : ModField V r) : reduceField r x.rep = x :=
  (rep_spec hr x).1

omit hV in
theorem measurable_canon (r : ℝ) : Measurable (canon (V := V) r) := by
  refine measurable_distOn_iff.2 fun φ => ?_
  have e : (fun g : Fld V => canon r g φ) = fun g =>
      g φ + ((-⌊g (unitTest V) / r⌋ : ℤ) : ℝ) * r * mass φ := by
    funext g
    unfold canon
    rw [shift_apply]
  rw [e]
  have hf : Measurable fun g : Fld V => ⌊g (unitTest V) / r⌋ :=
    ((measurable_distOn_apply _).div_const r).floor
  exact (measurable_distOn_apply φ).add
    (((measurable_from_top.comp hf.neg).mul_const r).mul_const _)

/-- The representative map of the quotient is measurable. -/
theorem measurable_rep (hr : 0 < r) : Measurable fun x : ModField V r => x.rep := by
  intro B hB
  show MeasurableSet (reduceField r ⁻¹' ((fun x : ModField V r => x.rep) ⁻¹' B))
  have e : reduceField r ⁻¹' ((fun x : ModField V r => x.rep) ⁻¹' B) = canon r ⁻¹' B := by
    ext g
    simp only [mem_preimage, rep_reduce hr]
  rw [e]
  exact measurable_canon r hB

/-- A law on the quotient is the reduction of its lifted law. -/
theorem map_rep_map_reduce (hr : 0 < r) (ν : Measure (ModField V r)) :
    (ν.map fun x : ModField V r => x.rep).map (reduceField r) = ν := by
  rw [Measure.map_map (measurable_reduce r) (measurable_rep hr)]
  have e : (reduceField r ∘ fun x : ModField V r => x.rep) = id := funext (reduce_rep hr)
  rw [e, Measure.map_id]

end IGBlueprint.Lib.N21_2Fin
