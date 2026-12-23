import IGBlueprint.Lib.N53_3FinMeC
import IGBlueprint.Lib.N1_1LiftMeas

/-!
# Node 53.3, `MeasStep`: the lift of a path is read

`lift_sum`: a continuous logarithm of a path is a limit of finite sums of principal logarithms. `read_lift`: so a lift with a known value at the end is
read from the path.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real Classical

namespace IGBlueprint.Lib.N53_3Fin.Me

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N30_4Fin (Recovers.trans Recovers.pair)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- The times of a partition of `[a, A]`. -/
def tms (a A : ℝ) (n k : ℕ) : ℝ := a + (A - a) * ((k : ℝ) / ((n : ℝ) + 1))

/-- The sum of the logarithms of the steps. -/
def stp (γ : ℝ → Sph) (a A : ℝ) (n k : ℕ) : ℂ := Complex.log (value (γ (tms a A n (k + 1))) / value (γ (tms a A n k)))

theorem lift_sum {γ : ℝ → Sph} {L : ℝ → ℂ} {a A : ℝ} (h : a < A) (hL : ContinuousOn L (Icc a A)) (e : ∀ t ∈ Icc a A, γ t = pt (Complex.exp (L t))) :
    ∀ᶠ n : ℕ in atTop, ∑ k ∈ Finset.range (n + 1), stp γ a A n k = L A - L a := by
  have h1 := isCompact_Icc.uniformContinuousOn_of_continuous hL
  obtain ⟨δ, δ0, hδ⟩ := Metric.uniformContinuousOn_iff.1 h1 π Real.pi_pos
  have h2 : Tendsto (fun n : ℕ => (A - a) * (1 / ((n : ℝ) + 1))) atTop (𝓝 ((A - a) * 0)) := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul _
  rw [mul_zero] at h2
  filter_upwards [h2.eventually_lt_const δ0] with n hn
  have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hm : ∀ k ≤ n + 1, tms a A n k ∈ Icc a A := fun k hk => by
    have h3 : (k : ℝ) / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one hn0]; exact_mod_cast hk
    have h4 : 0 ≤ (k : ℝ) / ((n : ℝ) + 1) := by positivity
    unfold tms; constructor <;> nlinarith
  have h5 : ∀ k ∈ Finset.range (n + 1), stp γ a A n k = L (tms a A n (k + 1)) - L (tms a A n k) := fun k hk => by
    have hk' : k < n + 1 := Finset.mem_range.1 hk
    have m1 := hm k hk'.le
    have m2 := hm (k + 1) hk'
    have h6 : dist (tms a A n (k + 1)) (tms a A n k) < δ := by
      rw [Real.dist_eq]
      have : tms a A n (k + 1) - tms a A n k = (A - a) * (1 / ((n : ℝ) + 1)) := by unfold tms; push_cast; ring
      rw [this, abs_of_nonneg (mul_nonneg (by linarith) (by positivity))]; exact hn
    have h7 := hδ _ m2 _ m1 h6
    rw [dist_eq_norm] at h7
    have h8 := (Complex.abs_im_le_norm _).trans_lt h7
    unfold stp
    rw [e _ m2, e _ m1]
    show Complex.log (Complex.exp _ / Complex.exp _) = _
    rw [← Complex.exp_sub, Complex.log_exp (abs_lt.1 h8).1 (abs_lt.1 h8).2.le]
  rw [Finset.sum_congr rfl h5, Finset.sum_range_sub (fun k => L (tms a A n k))]
  have e1 : tms a A n (n + 1) = A := by unfold tms; push_cast; rw [div_self hn0.ne']; ring
  have e0 : tms a A n 0 = a := by unfold tms; simp
  rw [e1, e0]

variable {Ω R : Type} [MeasurableSpace Ω] [MeasurableSpace R] {P : Measure Ω} {X : Ω → R}

/-- **The lift of a path is read.** -/
theorem read_lift {γ : Ω → ℝ → Sph} {A : Ω → ℝ} {u : Ω → ℂ} {L : Ω → ℝ → ℂ} (hγ : Recovers P X γ) (hA : Recovers P X A) (hu : Recovers P X u)
    (hc : ∀ᵐ ω ∂P, Continuous (γ ω))
    (hL : ∀ᵐ ω ∂P, ContinuousOn (L ω) (Ioc 0 (A ω)) ∧ L ω (A ω) = u ω ∧ ∀ t ∈ Ioc 0 (A ω), γ ω t = pt (Complex.exp (L ω t))) (a : ℝ) :
    Recovers P X fun ω => if 0 < a ∧ a < A ω then L ω a else 0 := by
  have hf : Measurable fun q : ℝ × ℂ => if 0 < a ∧ a < q.1 then q.2 else 0 := by
    refine Measurable.ite ?_ measurable_snd measurable_const
    exact (MeasurableSet.const (0 < a)).inter (measurableSet_lt measurable_const measurable_fst)
  have hs : ∀ n k : ℕ, Recovers P X fun ω => stp (γ ω) a (A ω) n k := fun n k => by
    have h1 : ∀ k : ℕ, Recovers P X fun ω => γ ω (tms a (A ω) n k) := fun k => rec_eval hγ hc
      (Recovers.mp hA (f := fun A => tms a A n k) (by unfold tms; fun_prop))
    refine Recovers.mp (Recovers.pair (h1 (k + 1)) (h1 k)) (f := fun q : Sph × Sph => Complex.log (value q.1 / value q.2)) ?_
    exact Complex.measurable_log.comp ((N1_1.measurable_value.comp measurable_fst).div (N1_1.measurable_value.comp measurable_snd))
  refine rec_lim (G := fun n ω => if 0 < a ∧ a < A ω then u ω - ∑ k ∈ Finset.range (n + 1), stp (γ ω) a (A ω) n k else 0) (fun n => ?_) ?_
  · refine Recovers.mp (Recovers.pair hA (Recovers.mp (Recovers.pair hu (rec_sum (n := n + 1) hγ.1 (hs n))) (f := fun q : ℂ × ℂ => q.1 - q.2) ?_)) hf
    exact measurable_fst.sub measurable_snd
  · filter_upwards [hL] with ω ⟨h1, h2, h3⟩
    by_cases h : 0 < a ∧ a < A ω
    · simp only [h, and_self, ite_eq_left]
      refine tendsto_const_nhds.congr' ?_
      have h4 : Icc a (A ω) ⊆ Ioc 0 (A ω) := fun t ht => ⟨h.1.trans_le ht.1, ht.2⟩
      filter_upwards [lift_sum h.2 (h1.mono h4) fun t ht => h3 t (h4 ht)] with n hn
      rw [hn, h2]; ring
    · simp only [h, ite_eq_right, not_false_eq_true]; exact tendsto_const_nhds

end IGBlueprint.Lib.N53_3Fin.Me
