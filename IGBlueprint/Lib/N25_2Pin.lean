import IGBlueprint.Lib.N25_2Markov
import IGBlueprint.Gauges

/-!
# Node 25.2: the plane gauges on a general window

The pins of the plane gauges (`Gauge.pin`) on a nonempty window `V`:

* `mass_unitTest`: the unit test of `V` has mass `1` (a normalized bump inside `V`);
* `shift_apply`: `shift g c φ = g φ + c · mass φ`;
* `pin_constants`: the constants pin is `φ ↦ g φ − g(unit) · mass φ`; it is measurable and does not
  see shifts (`measurable_pin_constants`, `pin_constants_shift`);
* `pin_turns`: the pin modulo `r > 0` is the canonical lift `canon r` (unit test read in `[0, r)`);
  it is measurable and does not see shifts by multiples of `r` (`measurable_pin_turns`,
  `pin_turns_shift`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N25_2Pin

open IGBlueprint LQGMetric

variable {V : Window}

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

theorem mass_unitTest (hV : (points V).Nonempty) : mass (unitTest V) = 1 :=
  Classical.epsilon_spec (p := fun φ : Test V => mass φ = 1) (exists_mass_one hV)

theorem regular_const (c : ℝ) (φ : Test V) : regular V (fun _ => c) φ = c * mass φ := by
  rw [N25_2.regular_apply (continuousOn_const.locallyIntegrableOn V.isOpen.measurableSet)]
  rw [integral_const_mul]
  rfl

theorem shift_apply (g : Fld V) (c : ℝ) (φ : Test V) : shift g c φ = g φ + c * mass φ := by
  show g φ + regular V (fun _ => c) φ = _
  rw [regular_const]

theorem shift_zero (g : Fld V) : shift g 0 = g :=
  fld_ext fun φ => by rw [shift_apply]; ring

theorem shift_shift (g : Fld V) (a b : ℝ) : shift (shift g a) b = shift g (a + b) :=
  fld_ext fun φ => by rw [shift_apply, shift_apply, shift_apply]; ring

/-! ### Constants -/

theorem pin_constants_apply (g : Fld V) (φ : Test V) :
    Gauge.constants.pin g φ = g φ - g (unitTest V) * mass φ := by
  show shift g (-g (unitTest V)) φ = _
  rw [shift_apply]; ring

theorem measurable_pin_constants : Measurable (Gauge.constants.pin : Fld V → Fld V) := by
  refine measurable_distOn_iff.2 fun φ => ?_
  have e : (fun g : Fld V => Gauge.constants.pin g φ) =
      fun g => g φ - g (unitTest V) * mass φ := funext fun g => pin_constants_apply g φ
  rw [e]
  exact (measurable_distOn_apply φ).sub ((measurable_distOn_apply _).mul_const _)

theorem pin_constants_shift (hV : (points V).Nonempty) (g : Fld V) (c : ℝ) :
    Gauge.constants.pin (shift g c) = Gauge.constants.pin g :=
  fld_ext fun φ => by
    rw [pin_constants_apply, pin_constants_apply, shift_apply, shift_apply, mass_unitTest hV]
    ring

/-! ### Turns -/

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

theorem reduce_eq_iff {r : ℝ} {g k : Fld V} :
    reduceField r g = reduceField r k ↔ fieldCongr r g k :=
  ⟨fun h => (fieldCongr_equivalence r).eqvGen_iff.mp (Quot.eqvGen_exact h),
    fun h => Quot.sound h⟩

/-- The canonical lift: shift so that the unit test reads a value in `[0,r)`. -/
def canon (r : ℝ) (g : Fld V) : Fld V :=
  shift g ((-⌊g (unitTest V) / r⌋ : ℤ) * r)

theorem canon_mem (hV : (points V).Nonempty) {r : ℝ} (hr : 0 < r) (g : Fld V) :
    canon r g (unitTest V) ∈ Ico 0 r := by
  unfold canon
  set c := g (unitTest V)
  rw [shift_apply, mass_unitTest hV]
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

theorem lift_unique (hV : (points V).Nonempty) {r : ℝ} (hr : 0 < r) {g k : Fld V}
    (hgk : fieldCongr r g k) (hg : g (unitTest V) ∈ Ico 0 r) (hk : k (unitTest V) ∈ Ico 0 r) :
    g = k := by
  obtain ⟨j, rfl⟩ := hgk
  rw [shift_apply, mass_unitTest hV, mul_one] at hk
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

theorem canon_congr (r : ℝ) (g : Fld V) : fieldCongr r g (canon r g) := ⟨_, rfl⟩

theorem rep_spec (hV : (points V).Nonempty) {r : ℝ} (hr : 0 < r) (x : ModField V r) :
    reduceField r x.rep = x ∧ (r ≠ 0 → x.rep (unitTest V) ∈ Ico 0 |r|) := by
  apply Classical.epsilon_spec (p := fun g : Fld V =>
    reduceField r g = x ∧ (r ≠ 0 → g (unitTest V) ∈ Ico 0 |r|))
  obtain ⟨g0, rfl⟩ := Quot.exists_rep x
  refine ⟨canon r g0, (Quot.sound (canon_congr r g0)).symm, fun _ => ?_⟩
  rw [abs_of_pos hr]
  exact canon_mem hV hr g0

theorem rep_reduce (hV : (points V).Nonempty) {r : ℝ} (hr : 0 < r) (g : Fld V) :
    (reduceField r g).rep = canon r g := by
  have hs := rep_spec hV hr (reduceField r g)
  have hc : fieldCongr r (canon r g) (reduceField r g).rep := by
    apply reduce_eq_iff.mp
    rw [hs.1]
    exact (Quot.sound (canon_congr r g)).symm
  have hrep := hs.2 hr.ne'
  rw [abs_of_pos hr] at hrep
  exact (lift_unique hV hr hc (canon_mem hV hr g) hrep).symm

theorem pin_turns (hV : (points V).Nonempty) {r : ℝ} (hr : 0 < r) (g : Fld V) :
    (Gauge.turns r).pin g = canon r g :=
  rep_reduce hV hr g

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

theorem measurable_pin_turns (hV : (points V).Nonempty) {r : ℝ} (hr : 0 < r) :
    Measurable ((Gauge.turns r).pin : Fld V → Fld V) := by
  have e : ((Gauge.turns r).pin : Fld V → Fld V) = canon r := funext (pin_turns hV hr)
  rw [e]
  exact measurable_canon r

theorem pin_turns_shift (hV : (points V).Nonempty) {r : ℝ} (hr : 0 < r) (g : Fld V) (j : ℤ) :
    (Gauge.turns r).pin (shift g (j * r)) = (Gauge.turns r).pin g := by
  show (reduceField r (shift g (j * r))).rep = (reduceField r g).rep
  congr 1
  exact (Quot.sound ⟨j, rfl⟩).symm

/-- Every plane gauge has a measurable pin. -/
theorem measurable_pin (hV : (points V).Nonempty) {g : Gauge} (hg : g.plane) :
    Measurable (g.pin : Fld V → Fld V) := by
  cases g with
  | absolute => exact absurd hg id
  | constants => exact measurable_pin_constants
  | turns r => exact measurable_pin_turns hV hg

end IGBlueprint.Lib.N25_2Pin
