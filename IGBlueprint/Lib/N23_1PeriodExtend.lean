import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Bornology
open scoped Real

namespace IGBlueprint.Lib.N23_1

/-- The real-periodic continuation of a lifted spine segment whose
endpoints differ by one deck translation. -/
def periodExtend (f : ℝ → ℂ) (x : ℝ) : ℂ := f (Int.fract x) + (2*π*(⌊x⌋ : ℝ) : ℝ)

theorem periodExtend_on {f : ℝ → ℂ} (hf : f 1 = f 0+(2*π : ℝ)) (j : ℤ)
    {r : ℝ} (hr : r ∈ Icc 0 1) : periodExtend f ((j : ℝ)+r) = f r+(2*π*(j : ℝ) : ℝ) := by
  rcases hr.2.lt_or_eq with hlt | rfl
  · have hfloor : ⌊(j : ℝ)+r⌋ = j := Int.floor_eq_iff.2 ⟨by linarith [hr.1],by linarith⟩
    unfold periodExtend Int.fract
    rw [hfloor,show (j : ℝ)+r-(j : ℝ) = r by ring]
  · have he : (j : ℝ)+1 = ((j+1 : ℤ) : ℝ) := by push_cast; rfl
    rw [he,periodExtend,Int.fract_intCast,Int.floor_intCast,hf]
    push_cast
    ring

/-- The deck continuation is continuous, including the integer seams. -/
theorem continuous_periodExtend {f : ℝ → ℂ} (hc : ContinuousOn f (Icc 0 1))
    (hf : f 1 = f 0+(2*π : ℝ)) : Continuous (periodExtend f) := by
  let g : ℝ → ℂ := fun t => f t-(2*π*t : ℝ)
  have hg : ContinuousOn g (Icc 0 1) := hc.sub (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).continuousOn
  have h01 : g 0 = g 1 := by
    change f 0-(2*π*0 : ℝ) = f 1-(2*π*1 : ℝ)
    rw [hf,mul_zero,mul_one,Complex.ofReal_zero,sub_zero,add_sub_cancel_right]
  have he : periodExtend f = fun t => g (Int.fract t)+(2*π*t : ℝ) := by
    funext t
    unfold periodExtend g Int.fract
    push_cast
    ring
  rw [he]
  exact (hg.comp_fract'' h01).add (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))

/-- Injectivity on each half-open period and disjointness of its
translates give injectivity of the entire real spine. -/
theorem injective_periodExtend {f : ℝ → ℂ} (hi : InjOn f (Icc 0 1))
    (hsep : ∀ (j k : ℤ), j ≠ k → ∀ r ∈ Ico (0 : ℝ) 1, ∀ v ∈ Ico (0 : ℝ) 1,
      f r+(2*π*(j : ℝ) : ℝ) ≠ f v+(2*π*(k : ℝ) : ℝ)) : Function.Injective (periodExtend f) := by
  intro s t h
  have hs : Int.fract s ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg s,Int.fract_lt_one s⟩
  have ht : Int.fract t ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg t,Int.fract_lt_one t⟩
  have hk : ⌊s⌋ = ⌊t⌋ := by
    by_contra hn
    exact hsep ⌊s⌋ ⌊t⌋ hn _ hs _ ht h
  unfold periodExtend at h
  rw [hk] at h
  have hst := hi ⟨hs.1,hs.2.le⟩ ⟨ht.1,ht.2.le⟩ (add_right_cancel h)
  rw [Int.fract,Int.fract,hk] at hst
  linarith

/-- Both tails of the deck-periodic spine are unbounded. -/
theorem periodExtend_unbounded {f : ℝ → ℂ} (hf : f 1 = f 0+(2*π : ℝ)) (b : ℝ) :
    ¬ IsBounded (periodExtend f '' Iio b) ∧ ¬ IsBounded (periodExtend f '' Ioi b) := by
  have hread (j : ℤ) : periodExtend f j = f 0+(2*π*(j : ℝ) : ℝ) := by
    have h := periodExtend_on hf j (r := 0) (by norm_num)
    rwa [add_zero] at h
  have hp := Real.pi_pos
  constructor
  · intro h
    obtain ⟨M,hM⟩ := h.exists_norm_le
    obtain ⟨j,hj⟩ := exists_int_lt (min b ((-M-(f 0).re)/(2*π)))
    have hjb : (j : ℝ) < b := hj.trans_le (min_le_left _ _)
    have hjM := (lt_div_iff₀ (by positivity : 0 < 2*π)).1 (hj.trans_le (min_le_right _ _))
    have H := hM _ ⟨(j : ℝ),hjb,rfl⟩
    rw [hread] at H
    have him := (Complex.abs_re_le_norm (f 0+(2*π*(j : ℝ) : ℝ))).trans H
    rw [Complex.add_re,Complex.ofReal_re] at him
    linarith [(abs_le.1 him).1]
  · intro h
    obtain ⟨M,hM⟩ := h.exists_norm_le
    obtain ⟨j,hj⟩ := exists_int_gt (max b ((M-(f 0).re)/(2*π)))
    have hjb : b < (j : ℝ) := (le_max_left _ _).trans_lt hj
    have hjM := (div_lt_iff₀ (by positivity : 0 < 2*π)).1 ((le_max_right _ _).trans_lt hj)
    have H := hM _ ⟨(j : ℝ),hjb,rfl⟩
    rw [hread] at H
    have him := (Complex.abs_re_le_norm (f 0+(2*π*(j : ℝ) : ℝ))).trans H
    rw [Complex.add_re,Complex.ofReal_re] at him
    linarith [(abs_le.1 him).2]

end IGBlueprint.Lib.N23_1
