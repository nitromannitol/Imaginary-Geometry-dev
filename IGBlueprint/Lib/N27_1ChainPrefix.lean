import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N5_2W
import IGBlueprint.Lib.N15_1Back
import IGBlueprint.Lib.N27_1CapStepState

/-! Node 27.1 (board draft, igc-c2): **the chain state is the ray prefix.**

`joinC_prefixTo_portion`: appending the portion of a ray between `s < t` to its prefix at `s`
gives, as a curve, exactly its prefix at `t`. The proof uses Lib curve-clock lemmas:
* `N1_1J.part0_Phi` and `N5_2.part_Phi` cut `prefixTo t` at the clock time of `e^{s−t}`. The head
  is literally `prefixTo s`; the tail is a monotone reparametrization of `portion s t`
  (`N5_2.ofFun_comp`);
* `N1_1J.join_part` rejoins them.

The pathwise side conditions are pointwise at the stops: `η s ≠ 0`, `η t ≠ 0` and `η s ≠ η t`.
The first two are in the original 23.1 (`ordinaryTo`: `η t ≠ 0` for all `t`). The third holds at
cap exits: the exit point lies on the inner edge, which avoids the opening origin
(`CapExit.zero_not_mem_edge`, `CapExit.exit_mem`). No global injectivity is assumed; in the
hitting regime the ray touches its past.

`chainState_eq_prefixTo`: hence the actual chain state at the `n`-th stop is the prefix curve at
`τ n`, for strictly increasing stops. All prefix readers (`TipReader`, `ForceReader`,
`PassiveReader`) therefore apply to the chain state itself. -/

set_option autoImplicit false
noncomputable section

open Set

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

namespace ChainPrefix

theorem pt_ne {a b : ℂ} (h : a ≠ b) : (pt a : Sph) ≠ pt b := fun hab =>
  h (OnePoint.coe_injective hab)

/-- **Prefix plus portion is the longer prefix.** -/
theorem joinC_prefixTo_portion {e : PlaneRay} (hg : e.generated) {s t : ℝ} (hst : s < t)
    (h0 : e.η s ≠ 0) (h0' : e.η t ≠ 0) (hne : e.η s ≠ e.η t) :
    N1_1J.joinC (e.prefixTo s, e.portion s t) = e.prefixTo t := by
  set F : ℝ → Sph := fun x => if x ≤ 0 then pt 0 else pt (e.η (t + Real.log x)) with hFdef
  have hF : ContinuousOn F unitInterval := PrefixState.continuousOn_prefixFun hg t
  have hc : e.prefixTo t = Curve.ofFun F := rfl
  have hUpos : 0 < Real.exp (s - t) := Real.exp_pos _
  have hU1 : Real.exp (s - t) < 1 :=
    (Real.exp_lt_exp.2 (show s - t < 0 by linarith)).trans_eq Real.exp_zero
  let U : unitInterval := ⟨Real.exp (s - t), hUpos.le, hU1.le⟩
  have hUc : (U : ℝ) = Real.exp (s - t) := rfl
  set p : RawCurve := N5_2.rawOf F with hpdef
  have hp : ∀ u : unitInterval, p u = F u := fun u => N1_2.ofFun_spec hF u
  have hFnonpos : ∀ x : ℝ, x ≤ 0 → F x = pt 0 := fun x hx => if_pos hx
  have hF0 : F 0 = pt 0 := hFnonpos 0 le_rfl
  have hFpos : ∀ x : ℝ, 0 < x → F x = pt (e.η (t + Real.log x)) := fun x hx =>
    if_neg (not_le.2 hx)
  have hFU : F U = pt (e.η s) := by
    rw [hFpos (U : ℝ) hUpos, hUc, Real.log_exp]
    congr 2
    ring
  have hF1 : F 1 = pt (e.η t) := by
    rw [hFpos 1 one_pos, Real.log_one, add_zero]
  have hpU0 : p U ≠ p 0 := by
    rw [hp, hp]
    show F U ≠ F 0
    rw [hFU, hF0]
    exact pt_ne h0
  have hL : 0 < Curve.clock p 1 := N5_2.clock_pos_of_ne p hpU0
  have hΦ0 : 0 < (N4_3Rep.Phi p U : ℝ) := by
    have h := N15_1.Phi_lt_of hL (show (0 : unitInterval) ≤ U from U.2.1) (Ne.symm hpU0)
    rw [N4_3Rep.Phi_zero p hL] at h
    exact h
  have hΦ1 : (N4_3Rep.Phi p U : ℝ) < 1 := by
    have hne1 : p U ≠ p 1 := by
      rw [hp, hp]
      show F U ≠ F 1
      rw [hFU, hF1]
      exact pt_ne hne
    have h := N15_1.Phi_lt_of hL (show U ≤ (1 : unitInterval) from U.2.2) hne1
    rw [N4_3Rep.Phi_one p hL] at h
    exact h
  -- the head is `prefixTo s`
  have hhead : (e.prefixTo t).part 0 (N4_3Rep.Phi p U) = e.prefixTo s := by
    rw [hc, N1_1J.part0_Phi hF hL U hΦ0]
    show Curve.ofFun (fun x => F (U * x)) =
      Curve.ofFun fun x => if x ≤ 0 then pt 0 else pt (e.η (s + Real.log x))
    congr 1
    funext x
    by_cases hx : x ≤ 0
    · have hUx : (U : ℝ) * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hUpos.le hx
      rw [if_pos hx]
      exact hFnonpos _ hUx
    · have hx' : 0 < x := lt_of_not_ge hx
      rw [if_neg hx, hFpos ((U : ℝ) * x) (mul_pos hUpos hx'), hUc,
        Real.log_mul hUpos.ne' hx'.ne', Real.log_exp]
      congr 2
      ring
  -- the tail is `portion s t`, reparametrized
  have htail : (e.prefixTo t).part (N4_3Rep.Phi p U) 1 = e.portion s t := by
    rw [hc, N5_2.part_Phi hF hL U hΦ1]
    set G : ℝ → Sph := fun x => F (U + (1 - U) * x) with hGdef
    have h1U : 0 < 1 - (U : ℝ) := by linarith
    have hGc : ContinuousOn G unitInterval := by
      refine hF.comp (continuousOn_const.add (continuousOn_const.mul continuousOn_id)) ?_
      intro x hx
      exact ⟨by nlinarith [hx.1, U.2.1, U.2.2], by nlinarith [hx.1, hx.2, U.2.1, U.2.2]⟩
    let φ : ℝ → ℝ := fun x => (Real.exp ((s - t) * (1 - x)) - U) / (1 - U)
    have hexp_lo : ∀ x ∈ unitInterval, (U : ℝ) ≤ Real.exp ((s - t) * (1 - x)) := fun x hx => by
      rw [hUc]
      exact Real.exp_le_exp.2 (by nlinarith [hx.1])
    have hexp_hi : ∀ x ∈ unitInterval, Real.exp ((s - t) * (1 - x)) ≤ 1 := fun x hx =>
      (Real.exp_le_exp.2 (show (s - t) * (1 - x) ≤ 0 by nlinarith [hx.2])).trans_eq Real.exp_zero
    have hmap : ∀ x ∈ unitInterval, φ x ∈ unitInterval := fun x hx =>
      ⟨div_nonneg (by linarith [hexp_lo x hx]) h1U.le,
        (div_le_one h1U).2 (by linarith [hexp_hi x hx])⟩
    have hφc : ContinuousOn φ unitInterval :=
      (((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).sub
        continuous_const).div_const _).continuousOn
    have hφm : MonotoneOn φ unitInterval := fun x _ y _ hxy =>
      div_le_div_of_nonneg_right
        (by linarith [Real.exp_le_exp.2 (show (s - t) * (1 - x) ≤ (s - t) * (1 - y) by nlinarith)])
        h1U.le
    have hφ0 : φ 0 = 0 := by
      show (Real.exp ((s - t) * (1 - 0)) - U) / (1 - U) = 0
      rw [sub_zero, mul_one, ← hUc, sub_self, zero_div]
    have hφ1 : φ 1 = 1 := by
      show (Real.exp ((s - t) * (1 - 1)) - U) / (1 - U) = 1
      rw [show (1 : ℝ) - 1 = 0 from sub_self 1, mul_zero, Real.exp_zero]
      exact div_self h1U.ne'
    have hcomp := N5_2.ofFun_comp hGc hmap hφc hφm hφ0 hφ1
    rw [← hcomp]
    refine N5_2.ofFun_congr fun x hx => ?_
    have hval : (U : ℝ) + (1 - U) * φ x = Real.exp ((s - t) * (1 - x)) := by
      show (U : ℝ) + (1 - U) * ((Real.exp ((s - t) * (1 - x)) - U) / (1 - U)) = _
      rw [mul_div_cancel₀ _ h1U.ne']
      ring
    show F (U + (1 - U) * φ x) = pt (e.η (s + (t - s) * x))
    rw [hval, hFpos _ (Real.exp_pos _), Real.log_exp]
    congr 2
    ring
  have hτ : (N4_3Rep.Phi p U : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨hΦ0, hΦ1⟩
  have hLc : 0 < N1_1.Lc (e.prefixTo t) := by
    apply N1_1.Lc_pos_of_ne
    rw [PrefixState.start_prefixTo hg t, PrefixState.finish_prefixTo hg t]
    exact pt_ne (Ne.symm h0')
  have hrun : (e.prefixTo t).run (N4_3Rep.Phi p U) ≠ (e.prefixTo t).run 1 := by
    have h1 : (e.prefixTo t).run (N4_3Rep.Phi p U) = F U := by
      rw [hc]
      exact N5_2.run_Phi hF hL U
    have h2 : (e.prefixTo t).run 1 = pt (e.η t) := PrefixState.finish_prefixTo hg t
    rw [h1, h2, hFU]
    exact pt_ne hne
  have hjoin := N1_1J.join_part (e.prefixTo t) hτ hLc hrun
  rw [hhead, htail] at hjoin
  have hfs : (e.prefixTo s).finish = (e.portion s t).start := by
    rw [← hhead, ← htail, N1_1J.part_finish, N1_1J.part_start]
  rw [N1_1J.joinC_eq_join hfs]
  exact hjoin

/-- **The actual chain state is the prefix curve at the current stop.** -/
theorem chainState_eq_prefixTo {e : PlaneRay} (hg : e.generated) {τ : ℕ → ℝ}
    (hτ : ∀ n, τ n < τ (n + 1)) (hη0 : ∀ n, e.η (τ n) ≠ 0)
    (hne : ∀ n, e.η (τ n) ≠ e.η (τ (n + 1))) :
    ∀ n, CapStepState.chainState e τ n = e.prefixTo (τ n)
  | 0 => rfl
  | n + 1 => by
    show N1_1J.joinC (CapStepState.chainState e τ n, e.portion (τ n) (τ (n + 1))) = _
    rw [chainState_eq_prefixTo hg hτ hη0 hne n]
    exact joinC_prefixTo_portion hg (hτ n) (hη0 n) (hη0 (n + 1)) (hne n)

end ChainPrefix

end IGBlueprint.Lib.N27_1
