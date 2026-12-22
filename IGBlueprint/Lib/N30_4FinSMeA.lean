import IGBlueprint.TipGraphs
import IGBlueprint.Lib.PlaneAlignment
import IGBlueprint.Lib.N29_1OpeningGap
import IGBlueprint.Lib.N42_1FinMWord

/-!
# Node 30.4, starts: the opening at a tip is a Borel function of the two angles

The opening `e.tipChart p s R` only depends on `e.U s` and `e.X s`.  When these two numbers are
measurable functions of a parameter, so are the target (one of two points), the pole, the chart,
its inverse, the word, and the values of the field correction near the tip.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N30_4FinSMe

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.PlaneTurn

/-! ### The correction and the pivot at an arbitrary angle -/

section Turn

variable (w v ρ : ℝ) (z : ℂ) (R x : ℝ)

/-- The correction depends on the starting angle by a constant. -/
theorem correction_angle (hR : 0 < R) (hz : 8 * R < z.im) (q b : ℝ) {u : ℂ} (hu : u ∈ ball (0 : ℂ) (3 * R)) :
    (before w v ρ z R x).correction q b u = (before 0 0 ρ z R 0).correction q b u +
      (chi q + (2 + ρ) / (2 * Real.sqrt q) - chi q) * w := by
  obtain ⟨⟨g, hg⟩, ⟨d, hd⟩⟩ := logsExist 0 0 ρ z R 0 hR hz
  have hB : IsPreconnected (ball (0 : ℂ) (3 * R)) := (convex_ball _ _).isPreconnected
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (3 * R) := mem_ball_self (by positivity)
  have hf : (before w v ρ z R x).f = fun u => Complex.exp (w * Complex.I) * (before 0 0 ρ z R 0).f u := by
    funext u
    rw [f_apply, f_apply, Complex.ofReal_zero, zero_mul, Complex.exp_zero]; ring
  have hdf : deriv (before w v ρ z R x).f =
      fun u => Complex.exp (w * Complex.I) * deriv (before 0 0 ρ z R 0).f u := by
    rw [hf]; funext u; exact deriv_const_mul_field _
  have hn : ‖deriv (before w v ρ z R x).f 0‖ = ‖deriv (before 0 0 ρ z R 0).f 0‖ := by
    rw [hdf]; simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hl : (before w v ρ z R x).lift u = g u + w * Complex.I := by
    refine logAt_unique hB h0 (g := fun u => g u + w * Complex.I) ⟨hg.1.add_const _, ?_, fun y hy => ?_⟩ hu
    · show g 0 + _ = _
      rw [hg.2.1]
      show ((0 : ℝ) : ℂ) * Complex.I + w * Complex.I = w * Complex.I
      simp
    · show Complex.exp (g y + w * Complex.I) = _
      rw [Complex.exp_add, hg.2.2 y hy, hf, mul_comm]
  have hdl : (before w v ρ z R x).dlift u = d u + w * Complex.I := by
    refine logAt_unique hB h0 (g := fun u => d u + w * Complex.I) ⟨hd.1.add_const _, ?_, fun y hy => ?_⟩ hu
    · show d 0 + _ = _
      rw [hd.2.1, hn]
      show (Real.log ‖deriv (before 0 0 ρ z R 0).f 0‖ : ℂ) + (((0 : ℝ) : ℂ) + π / 2) * Complex.I + w * Complex.I =
        (Real.log ‖deriv (before 0 0 ρ z R 0).f 0‖ : ℂ) + ((w : ℂ) + π / 2) * Complex.I
      push_cast; ring
    · show Complex.exp (d y + w * Complex.I) = _
      rw [Complex.exp_add, hd.2.2 y hy, hdf, mul_comm]
  have hl0 : (before 0 0 ρ z R 0).lift u = g u := logAt_unique hB h0 hg hu
  have hdl0 : (before 0 0 ρ z R 0).dlift u = d u := logAt_unique hB h0 hd hu
  have hs : ∀ w v : ℝ, (CircleWord.reciprocal w v ρ).strength q = chi q + (2 + ρ) / (2 * Real.sqrt q) := by
    intro w v; unfold CircleWord.strength; rw [total_reciprocal]
  show (CircleWord.reciprocal w v ρ).strength q * ((before w v ρ z R x).lift u).im +
      b * ((before w v ρ z R x).lift u).re - chi q * ((before w v ρ z R x).dlift u).im =
    (CircleWord.reciprocal 0 0 ρ).strength q * ((before 0 0 ρ z R 0).lift u).im +
      b * ((before 0 0 ρ z R 0).lift u).re - chi q * ((before 0 0 ρ z R 0).dlift u).im + _
  rw [hl, hdl, hl0, hdl0, hs, hs]
  have him : ∀ M : ℂ, (M + w * Complex.I).im = M.im + w := by intro M; simp
  have hre : ∀ M : ℂ, (M + w * Complex.I).re = M.re := by intro M; simp
  rw [him, him, hre]
  ring

theorem cis_add' (x y : ℝ) : cis (x + y) = cis x * cis y := by
  unfold cis; push_cast; rw [add_mul, Complex.exp_add]

/-- The pivot only depends on the target. -/
theorem pivot_eq : (before w v ρ z R x).pivot = (before 0 0 ρ z 0 0).pivot := by
  unfold Opening.pivot
  congr 1
  funext y
  refine propext (and_congr Iff.rfl ?_)
  have h1 : ∀ w v R x : ℝ, cis ((before w v ρ z R x).a.w + y) = (before w v ρ z R x).poleImage ↔
      cis y = star z / z := by
    intro w v R x
    show cis (w + y) = cis w * star z / z ↔ _
    rw [cis_add', mul_div_assoc]; exact mul_right_inj' (Complex.exp_ne_zero _)
  rw [h1, h1]

theorem gap_eq (i : Fin 1) : (CircleWord.reciprocal w v ρ).gap i = v + 2 * π - w := by
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  show v + 2 * π * ((1 : ℤ) : ℝ) - w = _
  rw [Int.cast_one, mul_one]

/-- The word of the opening: one mark, on the side given by the pivot. -/
theorem word_eq : (before w v ρ z R x).word =
    ⟨if (before w v ρ z R x).pivot < v + 2 * π - w then [(((before w v ρ z R x).inv (cis v)).re, ρ)] else [],
      if v + 2 * π - w < (before w v ρ z R x).pivot then [(((before w v ρ z R x).inv (cis v)).re, ρ)] else []⟩ := by
  have key : ∀ (P : Fin 1 → Prop) [DecidablePred P] (f : Fin 1 → ℝ × ℝ),
      ([(0 : Fin 1)].filter fun i => P i).map f = if P 0 then [f 0] else [] := by
    intro P _ f
    by_cases h : P 0 <;> simp [h, List.filter]
  have h1 := @key (fun i => (before w v ρ z R x).pivot < (CircleWord.reciprocal w v ρ).gap i)
    (fun i => Real.decidableLT _ _) fun i => ((before w v ρ z R x).location i, (CircleWord.reciprocal w v ρ).ρ i)
  have h2 := @key (fun i => (CircleWord.reciprocal w v ρ).gap i < (before w v ρ z R x).pivot)
    (fun i => Real.decidableLT _ _) fun i => ((before w v ρ z R x).location i, (CircleWord.reciprocal w v ρ).ρ i)
  simp only [gap_eq] at h1 h2
  refine (congrArg₂ Word.mk ?_ ?_ : Word.mk _ _ = _)
  · refine Eq.trans ?_ h1
    simp only [← gap_eq w v ρ 0]
    rfl
  · refine Eq.trans ?_ h2
    simp only [← gap_eq w v ρ 0]
    rfl

end Turn

/-! ### The tip chart -/

/-- The target point of the opening at the tip. -/
def tz (e : PlaneRay) (s : ℝ) : ℂ :=
  if 1 ≤ ‖cis (-e.V s) + cis (-e.U s)‖ then Complex.I else 1 + Complex.I

theorem tz_cases (e : PlaneRay) (s : ℝ) : tz e s = Complex.I ∨ tz e s = 1 + Complex.I := by
  unfold tz; split_ifs <;> simp

theorem tz_im (e : PlaneRay) (s : ℝ) : (tz e s).im = 1 := by
  rcases tz_cases e s with h | h <;> rw [h] <;> simp

theorem tz_ne (e : PlaneRay) (s : ℝ) : tz e s ≠ 0 := fun h => by
  have := tz_im e s; rw [h] at this; simp at this

/-- The anchor of the opening at the tip. -/
def tx (e : PlaneRay) (p : Seed) (s R : ℝ) : ℝ := (e.tipChart p s R).x

theorem tipChart_eq (e : PlaneRay) (p : Seed) (s R : ℝ) :
    e.tipChart p s R = before (-e.U s) (-e.V s) p.ρ (tz e s) R (tx e p s R) := rfl

theorem tx_eq (e : PlaneRay) (p : Seed) (s R : ℝ) :
    tx e p s R = if fullTurn - e.X s < (e.tipChart p s R).pivot then -7*R/4 else 7*R/4 := rfl

variable {Ω : Type} [MeasurableSpace Ω] {e : Ω → PlaneRay} {s : Ω → ℝ} (p : Seed) (R : ℝ)

section Meas

variable (hU : Measurable fun ω => (e ω).U (s ω)) (hX : Measurable fun ω => (e ω).X (s ω))
include hU hX

theorem measurable_V : Measurable fun ω => (e ω).V (s ω) := hU.add hX

omit [MeasurableSpace Ω] hU hX in
theorem measurable_cis : Measurable cis := by
  have : Continuous cis := by unfold cis; fun_prop
  exact this.measurable

omit [MeasurableSpace Ω] hU hX in
theorem tz_ite : (fun ω => tz (e ω) (s ω)) =
    fun ω => if 1 ≤ ‖cis (-(e ω).V (s ω)) + cis (-(e ω).U (s ω))‖ then Complex.I else 1 + Complex.I := rfl

theorem measurableSet_tz : MeasurableSet {ω | 1 ≤ ‖cis (-(e ω).V (s ω)) + cis (-(e ω).U (s ω))‖} :=
  measurableSet_le measurable_const ((measurable_cis.comp (measurable_V hU hX).neg).add
    (measurable_cis.comp hU.neg)).norm

/-- A function of the target is measurable. -/
theorem measurable_of_tz {β : Type} [MeasurableSpace β] (g : ℂ → β) : Measurable fun ω => g (tz (e ω) (s ω)) := by
  have h : (fun ω => g (tz (e ω) (s ω))) = fun ω =>
      if 1 ≤ ‖cis (-(e ω).V (s ω)) + cis (-(e ω).U (s ω))‖ then g Complex.I else g (1 + Complex.I) := by
    funext ω; unfold tz; split_ifs <;> rfl
  rw [h]
  exact Measurable.ite (measurableSet_tz hU hX) measurable_const measurable_const

theorem measurable_pole : Measurable fun ω => ((e ω).tipChart p (s ω) R).poleImage :=
  ((measurable_cis.comp hU.neg).mul (measurable_of_tz hU hX star)).div (measurable_of_tz hU hX id)

theorem measurable_f {u : Ω → ℂ} (hu : Measurable u) :
    Measurable fun ω => ((e ω).tipChart p (s ω) R).f (u ω) :=
  ((measurable_pole p R hU hX).mul (hu.sub (measurable_of_tz hU hX id))).div
    (hu.sub (measurable_of_tz hU hX star))

theorem measurable_inv {u : Ω → ℂ} (hu : Measurable u) :
    Measurable fun ω => ((e ω).tipChart p (s ω) R).inv (u ω) :=
  ((hu.mul (measurable_of_tz hU hX star)).sub ((measurable_pole p R hU hX).mul (measurable_of_tz hU hX id))).div
    (hu.sub (measurable_pole p R hU hX))

theorem measurable_pivot : Measurable fun ω => ((e ω).tipChart p (s ω) R).pivot := by
  have h : (fun ω => ((e ω).tipChart p (s ω) R).pivot) =
      fun ω => (before 0 0 p.ρ (tz (e ω) (s ω)) 0 0).pivot := by
    funext ω; rw [tipChart_eq, pivot_eq]
  rw [h]
  exact measurable_of_tz hU hX fun z => (before 0 0 p.ρ z 0 0).pivot

theorem measurable_tipWord : Measurable fun ω => ((e ω).tipChart p (s ω) R).word := by
  have h : (fun ω => ((e ω).tipChart p (s ω) R).word) = fun ω => Word.mk
      (if ((e ω).tipChart p (s ω) R).pivot < -(e ω).V (s ω) + 2 * π - -(e ω).U (s ω) then
        [((((e ω).tipChart p (s ω) R).inv (cis (-(e ω).V (s ω)))).re, p.ρ)] else [])
      (if -(e ω).V (s ω) + 2 * π - -(e ω).U (s ω) < ((e ω).tipChart p (s ω) R).pivot then
        [((((e ω).tipChart p (s ω) R).inv (cis (-(e ω).V (s ω)))).re, p.ρ)] else []) := by
    funext ω; rw [tipChart_eq, word_eq]
  have hg : Measurable fun ω => -(e ω).V (s ω) + 2 * π - -(e ω).U (s ω) :=
    ((measurable_V hU hX).neg.add_const _).sub hU.neg
  have hm : Measurable fun ω => [((((e ω).tipChart p (s ω) R).inv (cis (-(e ω).V (s ω)))).re, p.ρ)] :=
    N42_1Fin.measurable_cons (l := fun _ => []) ((Complex.measurable_re.comp
      (measurable_inv p R hU hX (measurable_cis.comp (measurable_V hU hX).neg))).prodMk measurable_const) measurable_const
  rw [h]
  exact N42_1Fin.measurable_word
    (Measurable.ite (measurableSet_lt (measurable_pivot p R hU hX) hg) hm measurable_const)
    (Measurable.ite (measurableSet_lt hg (measurable_pivot p R hU hX)) hm measurable_const)

theorem measurable_corr {R : ℝ} (hR : 0 < R) (hR' : 8 * R < 1) (q b : ℝ) {u : ℂ} (hu : u ∈ ball (0 : ℂ) (3 * R)) :
    Measurable fun ω => ((e ω).tipChart p (s ω) R).correction q b u := by
  have h : (fun ω => ((e ω).tipChart p (s ω) R).correction q b u) = fun ω =>
      (before 0 0 p.ρ (tz (e ω) (s ω)) R 0).correction q b u +
        (chi q + (2 + p.ρ) / (2 * Real.sqrt q) - chi q) * -(e ω).U (s ω) := by
    funext ω
    rw [tipChart_eq, correction_angle _ _ _ _ _ _ hR (by rw [tz_im]; exact hR') q b hu]
  rw [h]
  exact (measurable_of_tz hU hX fun z => (before 0 0 p.ρ z R 0).correction q b u).add (hU.neg.const_mul _)

end Meas

end IGBlueprint.Lib.N30_4FinSMe
