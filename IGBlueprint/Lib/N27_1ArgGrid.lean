import IGBlueprint.Lib.N21_3Lift
import IGBlueprint.Lib.N21_3Wrap
import IGBlueprint.Lib.N21_3ExtLog
import IGBlueprint.Lib.N29_1ArgExp
import IGBlueprint.Lib.ArcTurn

/-! Node 27.1 (board draft, igc-c2): measurable reads of continuous logarithms along radii.

`gridArg g w m` adds the principal-argument increments of `g` along the grid `τ_i = i/m` of the
segment `[0, w]`, each reduced to `[−π, π)`. It is jointly measurable whenever `g` is
(`measurable_gridArg`). If `ℓ` is a logarithm of `g` along the segment, continuous there, with
`ℓ 0 = 0`, then `gridArg g w m = Im ℓ(w)` for all large `m` (`eventually_gridArg_eq`). This is
`N21_3.eventually_sum_rep_eq` with `r = 2π`.

The intended use is the chart term. `Im Q(chart w)` is such a lift for
`g = chart·id/eˢ` (value `1` at `0`); `Im L(chart w)` likewise. So the chart term at `F z` is a
limit of measurable functions of the prefix and `z`, given the Borel chart read of
`N27_1HullRead`. The one input still stated as a hypothesis is continuity at the radius'
origin (`hℓ`), which comes from `Tendsto Q (cocompact) (𝓝 0)` and `chart → ∞` at `0`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

instance factTwoPi : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-- Grid sum of reduced principal-argument increments of `g` along `[0, w]`. -/
def gridArg (g : ℂ → ℂ) (w : ℂ) (m : ℕ) : ℝ :=
  ∑ i ∈ Finset.range m, N21_3.circRep (2 * π)
    (((Complex.arg (g ((N21_3.tgrid 0 1 m (i + 1) : ℂ) * w)) -
      Complex.arg (g ((N21_3.tgrid 0 1 m i : ℂ) * w)) : ℝ) : AddCircle (2 * π)))

theorem measurable_gridArg {X : Type*} [MeasurableSpace X] {g : X → ℂ → ℂ}
    (hg : Measurable (Function.uncurry g)) (m : ℕ) :
    Measurable (fun p : X × ℂ => gridArg (g p.1) p.2 m) := by
  unfold gridArg
  refine Finset.measurable_sum _ fun i _ => ?_
  have hpt : ∀ c : ℂ, Measurable (fun p : X × ℂ => Complex.arg (g p.1 (c * p.2))) := fun c =>
    Complex.measurable_arg.comp (hg.comp (measurable_fst.prodMk (measurable_const.mul measurable_snd)))
  exact (N21_3.measurable_circRep (2 * π)).comp
    (AddCircle.measurable_mk'.comp ((hpt (N21_3.tgrid 0 1 m (i + 1) : ℂ)).sub
      (hpt (N21_3.tgrid 0 1 m i : ℂ))))

/-- Two arguments of one value agree on the circle `ℝ/2πℤ`. -/
theorem coe_eq_of_argOf {x y : ℝ} {z : ℂ} (hx : ArgOf x z) (hy : ArgOf y z) :
    ((x - y : ℝ) : AddCircle (2 * π)) = 0 := by
  obtain ⟨n, hn⟩ := ArcTurn.argOf_sub hx hy
  rw [hn, AddCircle.coe_eq_zero_iff]
  exact ⟨n, by rw [zsmul_eq_mul]; rfl⟩

/-- **Grid sums read a continuous logarithm.** -/
theorem eventually_gridArg_eq {g ℓ : ℂ → ℂ} {w : ℂ}
    (hℓ : ContinuousOn (fun τ : ℝ => ℓ ((τ : ℂ) * w)) (Icc 0 1))
    (hexp : ∀ τ ∈ Icc (0 : ℝ) 1, Complex.exp (ℓ ((τ : ℂ) * w)) = g ((τ : ℂ) * w))
    (h0 : ℓ 0 = 0) :
    ∀ᶠ m in atTop, gridArg g w m = (ℓ w).im := by
  set L : ℝ → ℝ := fun τ => (ℓ ((τ : ℂ) * w)).im with hLdef
  have hL : ContinuousOn L (Icc 0 1) := Complex.continuous_im.comp_continuousOn hℓ
  have h := N21_3.eventually_sum_rep_eq (r := 2 * π) zero_le_one hL
  have key : ∀ τ ∈ Icc (0 : ℝ) 1,
      ((L τ - Complex.arg (g ((τ : ℂ) * w)) : ℝ) : AddCircle (2 * π)) = 0 := by
    intro τ hτ
    have h1 : ArgOf (L τ) (g ((τ : ℂ) * w)) := by
      rw [← hexp τ hτ]; exact N29_1.argOf_exp_im _
    have h2 : ArgOf (Complex.arg (g ((τ : ℂ) * w))) (g ((τ : ℂ) * w)) :=
      ⟨h1.1, by unfold cis; exact (Complex.norm_mul_exp_arg_mul_I _).symm⟩
    exact coe_eq_of_argOf h1 h2
  filter_upwards [h, eventually_gt_atTop 0] with m hm hm0
  have hmem : ∀ j ≤ m, N21_3.tgrid 0 1 m j ∈ Icc (0 : ℝ) 1 := fun j hj =>
    ⟨N21_3.tgrid_ge 0 1 zero_le_one m j, N21_3.tgrid_le 0 1 zero_le_one hj hm0⟩
  have hterm : ∀ i ∈ Finset.range m,
      N21_3.circRep (2 * π)
        (((Complex.arg (g ((N21_3.tgrid 0 1 m (i + 1) : ℂ) * w)) -
          Complex.arg (g ((N21_3.tgrid 0 1 m i : ℂ) * w)) : ℝ) : AddCircle (2 * π))) =
      N21_3.circRep (2 * π)
        (((L (N21_3.tgrid 0 1 m (i + 1)) - L (N21_3.tgrid 0 1 m i) : ℝ) : AddCircle (2 * π))) := by
    intro i hi
    have hi' : i + 1 ≤ m := Finset.mem_range.1 hi
    have hb := key _ (hmem (i + 1) hi')
    have ha := key _ (hmem i (by omega))
    congr 1
    set b := N21_3.tgrid 0 1 m (i + 1)
    set a := N21_3.tgrid 0 1 m i
    have e : L b - L a = (Complex.arg (g ((b : ℂ) * w)) - Complex.arg (g ((a : ℂ) * w))) +
        ((L b - Complex.arg (g ((b : ℂ) * w))) - (L a - Complex.arg (g ((a : ℂ) * w)))) := by ring
    have hz : (((L b - Complex.arg (g ((b : ℂ) * w))) - (L a - Complex.arg (g ((a : ℂ) * w))) : ℝ) :
        AddCircle (2 * π)) = 0 := by
      rw [AddCircle.coe_sub, hb, ha, sub_zero]
    rw [e, AddCircle.coe_add, hz, add_zero]
  unfold gridArg
  rw [Finset.sum_congr rfl hterm, hm]
  simp only [hLdef, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, h0,
    Complex.zero_im, sub_zero]

end IGBlueprint.Lib.N27_1
