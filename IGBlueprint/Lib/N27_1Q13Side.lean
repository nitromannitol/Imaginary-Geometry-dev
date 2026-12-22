import IGBlueprint.Lib.N27_1FinSecant
import IGBlueprint.Lib.N27_1FinRdB
import IGBlueprint.Lib.N27_2Turn
import IGBlueprint.Lib.N29_1Secants
import IGBlueprint.Lib.N27_1FinBnk
import IGBlueprint.Meetings

/-!
# Node 27.1, piece Q13: the integer of the straight arc and the integer of the bank

`side_turn`: let `S` be a chart of a half disc which sends the real axis monotonically into the real axis, and the
open half disc to the side `d`. A lift `Θ` of the divided differences of `S` at the real point `x` is a multiple
`m` of a full turn on the later part of the arc, and in the open half disc it differs from the principal
arguments of the frozen `halfArg` by the same `m`, up to one turn on the right side.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real ComplexConjugate

namespace IGBlueprint.Lib.N27_1Q13

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Flattening (halfArg)
open IGBlueprint.Lib.N27_1Fin (shd argOf_arg argOf_diff)

theorem argOf_neg_conj {ζ : ℂ} (h : ζ ≠ 0) : ArgOf (-(star ζ).arg) ζ := by
  have h1 : star ζ ≠ 0 := star_ne_zero.2 h
  have h2 := argOf_arg h1
  refine ⟨h, ?_⟩
  have h3 : ζ = star (star ζ) := (star_star ζ).symm
  conv_lhs => rw [h3, h2.2]
  rw [star_mul', norm_star]
  congr 1
  · exact Complex.conj_ofReal _
  · unfold cis
    show conj (Complex.exp _) = _
    rw [← Complex.exp_conj]
    congr 1
    simp

theorem argOf_halfArg (d : Side) {ζ : ℂ} (h : ζ ≠ 0) : ArgOf (halfArg d ζ) ζ := by
  cases d
  · exact argOf_neg_conj h
  · exact argOf_arg h

/-- The principal argument is continuous on the closed upper half-plane without zero. -/
theorem arg_up : ContinuousOn Complex.arg {ζ : ℂ | 0 ≤ ζ.im ∧ ζ ≠ 0} := by
  rintro ζ ⟨h1, h2⟩
  by_cases h : ζ ∈ Complex.slitPlane
  · exact (Complex.continuousAt_arg h).continuousWithinAt
  · rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at h
    have h3 : ζ.re < 0 := lt_of_le_of_ne h.1 fun h4 => h2 (Complex.ext h4 h.2)
    exact (Complex.continuousWithinAt_arg_of_re_neg_of_im_zero h3 h.2).mono fun w hw => hw.1

theorem down_cont : ContinuousOn (fun ζ : ℂ => -(star ζ).arg) {ζ : ℂ | ζ.im ≤ 0 ∧ ζ ≠ 0} :=
  (arg_up.comp continuous_star.continuousOn fun ζ hζ =>
    ⟨by show 0 ≤ (conj ζ).im; rw [Complex.conj_im]; linarith [hζ.1], star_ne_zero.2 hζ.2⟩).neg

/-- The half argument is continuous on its closed half-plane without zero. -/
theorem halfArg_cont (d : Side) : ContinuousOn (halfArg d) {ζ : ℂ | 0 ≤ d.sign * ζ.im ∧ ζ ≠ 0} := by
  cases d
  · refine down_cont.mono fun ζ hζ => ⟨?_, hζ.2⟩
    have h1 : 0 ≤ (-1 : ℝ) * ζ.im := hζ.1
    linarith
  · refine arg_up.mono fun ζ hζ => ⟨?_, hζ.2⟩
    have h1 : 0 ≤ (1 : ℝ) * ζ.im := hζ.1
    linarith

/-- The half disc with one part of its real axis. -/
def flap (r : ℝ) (P : Set ℝ) : Set ℂ := {w | w ∈ shd r ∧ (w.im = 0 → w.re ∈ P)}

theorem convex_flap {r : ℝ} {P : Set ℝ} (hP : Convex ℝ P) : Convex ℝ (flap r P) := by
  rintro w ⟨⟨h1, h2⟩, h3⟩ w' ⟨⟨h1', h2'⟩, h3'⟩ a b ha hb hab
  have him : (a • w + b • w').im = a * w.im + b * w'.im := by simp
  have hre : (a • w + b • w').re = a * w.re + b * w'.re := by simp
  refine ⟨⟨?_, ?_⟩, fun h => ?_⟩
  · rw [him]; positivity
  · have := (convex_ball (0 : ℂ) r) (mem_ball_zero_iff.2 h2) (mem_ball_zero_iff.2 h2') ha hb hab
    exact mem_ball_zero_iff.1 this
  · rw [him] at h
    rw [hre]
    have e1 : 0 ≤ a * w.im := mul_nonneg ha h1
    have e2 : 0 ≤ b * w'.im := mul_nonneg hb h1'
    rcases ha.eq_or_lt with h0 | h0
    · have hb1 : b = 1 := by linarith
      subst h0; subst hb1
      have := h3' (by linarith)
      simpa using this
    · rcases hb.eq_or_lt with h4 | h4
      · have ha1 : a = 1 := by linarith
        subst h4; subst ha1
        have := h3 (by linarith)
        simpa using this
      · have e3 : a * w.im = 0 := by linarith
        have e4 : b * w'.im = 0 := by linarith
        exact hP (h3 ((mul_eq_zero.1 e3).resolve_left h0.ne')) (h3' ((mul_eq_zero.1 e4).resolve_left h4.ne')) ha hb hab

theorem ofReal_mem_shd {r y : ℝ} (hy : y ∈ Ioo (-r) r) : (y : ℂ) ∈ shd r :=
  ⟨by simp, by rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact hy⟩

variable {d : Side} {r x : ℝ} {S : ℂ → ℂ} {Θ : ℂ → ℝ}

/-- The part of the arc after the visit at `x`. -/
def after (d : Side) (x : ℝ) : Set ℝ := d.select (Ioi x) (Iio x)

/-- **The integer of the arc is the integer of the bank.** -/
theorem side_turn (hx : x ∈ Ioo (-r) r) (hSc : ContinuousOn S (shd r))
    (hΘc : ContinuousOn Θ (shd r \ {(x : ℂ)}))
    (hΘ : ∀ w ∈ shd r, w ≠ x → ArgOf (Θ w) ((S w - S x) / (w - x)))
    (hSr : ∀ y ∈ Ioo (-r) r, (S y).im = 0)
    (hSm : ∀ y ∈ Ioo (-r) r, y ∈ after d x → (S x).re < (S y).re)
    (hSs : ∀ w ∈ halfDisk r, d.sign * (S w).im < 0) :
    ∃ m : ℤ, (∀ y ∈ Ioo (-r) r, y ∈ after d x → Θ y + ((y - x : ℝ) : ℂ).arg = fullTurn * m) ∧
      ∀ w ∈ halfDisk r, Θ w + ((x : ℂ) - w).arg + ((d.select (0 : ℤ) 1 : ℤ) : ℝ) * fullTurn =
        halfArg d (-(S w - S x)) + fullTurn * m := by
  have hP : Convex ℝ (after d x) := by cases d <;> [exact convex_Ioi x; exact convex_Iio x]
  have hxP : x ∉ after d x := by cases d <;> exact lt_irrefl x
  have hne : ∀ w ∈ flap r (after d x), w ≠ x := fun w hw he => hxP <| by
    have := hw.2 (by rw [he]; exact Complex.ofReal_im x)
    rwa [he, Complex.ofReal_re] at this
  have hd : d.sign * d.sign = 1 := by cases d <;> simp [Side.sign]
  -- the two images
  have hSx := hSr x hx
  have hSn : ∀ w ∈ flap r (after d x), -(S w - S x) ≠ 0 := fun w hw h => by
    refine (hΘ w hw.1 (hne w hw)).1 ?_
    rw [neg_eq_zero.1 h, zero_div]
  have him : ∀ w ∈ flap r (after d x), 0 ≤ d.sign * (-(S w - S x)).im := fun w hw => by
    rw [Complex.neg_im, Complex.sub_im, hSx, sub_zero]
    rcases hw.1.1.eq_or_lt with h | h
    · have h1 : w = (w.re : ℂ) := Complex.ext (by simp) (by simp [← h])
      have h2 : w.re ∈ Ioo (-r) r := abs_lt.1 ((Complex.abs_re_le_norm w).trans_lt hw.1.2)
      rw [h1, hSr _ h2]; simp
    · have := hSs w ⟨h, mem_ball_zero_iff.2 hw.1.2⟩
      linarith
  -- the difference
  set D : ℂ → ℝ := fun w => Θ w + halfArg .left ((x : ℂ) - w) - halfArg d (-(S w - S x)) with hD
  have hDc : ContinuousOn D (flap r (after d x)) := by
    refine ((hΘc.mono fun w hw => ⟨hw.1, hne w hw⟩).add ?_).sub ?_
    · refine (halfArg_cont .left).comp (by fun_prop) fun w hw => ⟨?_, sub_ne_zero.2 (hne w hw).symm⟩
      show 0 ≤ (-1 : ℝ) * ((x : ℂ) - w).im
      rw [Complex.sub_im, Complex.ofReal_im]; linarith [hw.1.1]
    · exact (halfArg_cont d).comp (((hSc.mono fun w hw => hw.1).sub continuousOn_const).neg)
        fun w hw => ⟨him w hw, hSn w hw⟩
  have hDi : ∀ w ∈ flap r (after d x), ∃ n : ℤ, D w = n * fullTurn := fun w hw => by
    have h1 : (x : ℂ) - w ≠ 0 := sub_ne_zero.2 (hne w hw).symm
    have h2 := N27_2.arg_mul (hΘ w hw.1 (hne w hw)) (argOf_halfArg .left h1)
    have h3 : (S w - S x) / (w - x) * ((x : ℂ) - w) = -(S w - S x) := by
      have : w - x ≠ 0 := sub_ne_zero.2 (hne w hw)
      field_simp
      ring
    rw [h3] at h2
    exact argOf_diff h2 (argOf_halfArg d (hSn w hw))
  -- the values on the arc
  have hDy : ∀ y ∈ Ioo (-r) r, y ∈ after d x →
      Θ y + ((y - x : ℝ) : ℂ).arg = D y + ((d.select (0 : ℤ) 1 : ℤ) : ℝ) * fullTurn := fun y hy hyP => by
    have h1 : -(S y - S x) = ((-((S y).re - (S x).re) : ℝ) : ℂ) :=
      Complex.ext (by simp) (by simp [hSr y hy, hSx])
    have h2 : -((S y).re - (S x).re) < 0 := by linarith [hSm y hy hyP]
    have h3 : (x : ℂ) - y = ((x - y : ℝ) : ℂ) := by push_cast; ring
    show _ = Θ y + halfArg .left ((x : ℂ) - y) - halfArg d (-(S y - S x)) + _
    rw [h1, h3]
    cases d
    · have h4 : x < y := hyP
      have e1 : ((y - x : ℝ) : ℂ).arg = 0 := Complex.arg_ofReal_of_nonneg (by linarith)
      have e2 : halfArg .left ((x - y : ℝ) : ℂ) = -π := by
        show -(conj ((x - y : ℝ) : ℂ)).arg = -π
        rw [Complex.conj_ofReal, Complex.arg_ofReal_of_neg (by linarith)]
      have e3 : halfArg .left ((-((S y).re - (S x).re) : ℝ) : ℂ) = -π := by
        show -(conj ((-((S y).re - (S x).re) : ℝ) : ℂ)).arg = -π
        rw [Complex.conj_ofReal, Complex.arg_ofReal_of_neg h2]
      rw [e1, e2, e3]; simp [Side.select]
    · have h4 : y < x := hyP
      have e1 : ((y - x : ℝ) : ℂ).arg = π := Complex.arg_ofReal_of_neg (by linarith)
      have e2 : halfArg .left ((x - y : ℝ) : ℂ) = 0 := by
        show -(conj ((x - y : ℝ) : ℂ)).arg = 0
        rw [Complex.conj_ofReal, Complex.arg_ofReal_of_nonneg (by linarith), neg_zero]
      have e3 : halfArg .right ((-((S y).re - (S x).re) : ℝ) : ℂ) = π := Complex.arg_ofReal_of_neg h2
      rw [e1, e2, e3]; simp [Side.select, fullTurn]; ring
  -- one point of the arc
  obtain ⟨y₀, hy₀, hyP₀⟩ : ∃ y ∈ Ioo (-r) r, y ∈ after d x := by
    cases d
    · exact ⟨(x + r) / 2, ⟨by linarith [hx.1, hx.2], by linarith [hx.2]⟩, show x < (x + r) / 2 by linarith [hx.2]⟩
    · exact ⟨(x - r) / 2, ⟨by linarith [hx.1], by linarith [hx.1, hx.2]⟩, show (x - r) / 2 < x by linarith [hx.1]⟩
  have hyQ : ∀ y ∈ Ioo (-r) r, y ∈ after d x → (y : ℂ) ∈ flap r (after d x) := fun y hy hyP =>
    ⟨ofReal_mem_shd hy, fun _ => by rwa [Complex.ofReal_re]⟩
  obtain ⟨n, hn⟩ := hDi y₀ (hyQ _ hy₀ hyP₀)
  have hconst : ∀ w ∈ flap r (after d x), D w = n * fullTurn := fun w hw => by
    rw [← hn]
    exact N29_1.connected_turn_constant (convex_flap hP).isPreconnected hDc hDi hw (hyQ _ hy₀ hyP₀)
  refine ⟨n + d.select 0 1, fun y hy hyP => ?_, fun w hw => ?_⟩
  · rw [hDy y hy hyP, hconst _ (hyQ y hy hyP)]
    push_cast; ring
  · have hwi : 0 < w.im := hw.1
    have h1 : w ∈ flap r (after d x) := ⟨⟨hwi.le, mem_ball_zero_iff.1 hw.2⟩, fun h => absurd h hwi.ne'⟩
    have h2 := hconst w h1
    have h3 : halfArg .left ((x : ℂ) - w) = ((x : ℂ) - w).arg := by
      show -(conj ((x : ℂ) - w)).arg = _
      rw [Complex.arg_conj, ite_eq_right, neg_neg]
      intro h
      have := (Complex.arg_eq_pi_iff.1 h).2
      rw [Complex.sub_im, Complex.ofReal_im] at this
      linarith
    have h4 : Θ w + halfArg .left ((x : ℂ) - w) - halfArg d (-(S w - S x)) = n * fullTurn := h2
    rw [h3] at h4
    push_cast
    linarith

end IGBlueprint.Lib.N27_1Q13
