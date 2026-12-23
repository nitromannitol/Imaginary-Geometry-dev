import IGBlueprint.Lib.N72_3FinNulImg
import IGBlueprint.Lib.N72_3FinNulCut

/-!
# Node 72.3, `NullStep`: one cell of time

`Gc`: the integral of the derivative over the starts in `(0, M]` for which the pair of curves stays away from the ends. `cell_est`: its mean is at most
`M^(2+α+γ)`, up to a factor. The exponent is larger than two.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory QuantumZipper QuantumZipper.RS
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_3Fin

open IGBlueprint.Lib.GapPath

variable {ε η κ x M : ℝ} {w w' : ℝ → ℝ}

/-- The distance of the state from the ends. -/
def fr (ε : ℝ) (v : ℝ × ℝ × ℝ) : ℝ := min (min (v.1 - ε) (v.2.1 - ε)) (2 * π - ε - (v.1 + v.2.1))

theorem fr_cont (ε : ℝ) : Continuous (fr ε) := by unfold fr; fun_prop

theorem fr_pos {v : ℝ × ℝ × ℝ} : 0 < fr ε v ↔ v ∉ nuC ε := by
  unfold fr nuC
  rw [lt_min_iff, lt_min_iff]
  simp only [mem_ofPred_eq, not_or, not_le, sub_pos, and_assoc]

theorem nuU_cont (hε : 0 < ε) (hεπ : ε < π) (x M : ℝ) (hw : Continuous w) (hw' : Continuous w') : Continuous fun t : ℝ≥0 => (Ys ε x w t, Ys ε M w' t) :=
  ((Ys_cont hε hεπ x hw).comp_continuous NNReal.continuous_coe fun t => t.2).prodMk
    ((Ys_cont hε hεπ M hw').comp_continuous NNReal.continuous_coe fun t => t.2)

/-- `Stay`, read at rational times. -/
theorem stay_iff (hε : 0 < ε) (hεπ : ε < π) (hw : Continuous w) (hw' : Continuous w') (T : ℝ≥0) : Stay ε η x M w w' T ↔
    (∃ k : ℕ, ∀ q : ℚ, rn q ≤ T → 1 / ((k : ℝ) + 1) ≤ fr ε (nuU ε x M w w' (rn q))) ∧
      η ≤ Ys ε x w T ∧ η ≤ Ys ε M w' T ∧ Ys ε x w T + Ys ε M w' T ≤ 2 * π - η := by
  have hc : Continuous fun t : ℝ≥0 => fr ε (nuU ε x M w w' t) := by
    have h := nuU_cont hε hεπ x M hw hw'
    have h1 : Continuous fun t : ℝ≥0 => Ys ε x w t := h.fst
    have h2 : Continuous fun t : ℝ≥0 => Ys ε M w' t := h.snd
    show Continuous fun t : ℝ≥0 => min (min (Ys ε x w t - ε) (Ys ε M w' t - ε)) (2 * π - ε - (Ys ε x w t + Ys ε M w' t))
    fun_prop
  refine and_congr ⟨fun h => ?_, fun ⟨k, h⟩ t ht => ?_⟩ Iff.rfl
  · obtain ⟨k, hk⟩ := low_nat (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)) hc.continuousOn fun t ht => fr_pos.2 (h t ⟨t.2, NNReal.coe_le_coe.2 ht.2⟩)
    exact ⟨k, fun q hq => hk k le_rfl _ ⟨zero_le, hq⟩⟩
  · have hp : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    lift t to ℝ≥0 using ht.1
    refine fr_pos.1 (hp.trans_le ?_)
    rcases eq_or_ne T 0 with h0 | h0
    · have h1 : t = rn 0 := by
        have : t ≤ 0 := h0 ▸ NNReal.coe_le_coe.1 ht.2
        rw [nonpos_iff_eq_zero.1 this]; simp [rn]
      rw [h1]
      exact h 0 (by rw [← h1]; exact NNReal.coe_le_coe.1 ht.2)
    · exact icc_of_rat (P := fun t => 1 / ((k : ℝ) + 1) ≤ fr ε (nuU ε x M w w' t)) (isClosed_le continuous_const hc) (pos_iff_ne_zero.2 h0)
        (fun q _ hq => h q hq) t ⟨zero_le, NNReal.coe_le_coe.1 ht.2⟩

theorem Dl_lip (hε : 0 < ε) (hεπ : ε < π) : ∃ L : ℝ, 0 ≤ L ∧ ∀ (w : ℝ → ℝ), Continuous w → ∀ (x y : ℝ) {t : ℝ}, 0 ≤ t →
    |Dl ε x w t - Dl ε y w t| ≤ L * t * |x - y| := by
  obtain ⟨L, hL⟩ := lip_nuB hε hεπ
  refine ⟨L, L.2, fun w hw x y t ht => ?_⟩
  have hc : ∀ z, IntervalIntegrable (fun r => -(1 + gDrift 1 0 ε (Ys ε z w r) ^ 2) / 2) volume 0 t := fun z => by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ht]
    have h1 := (continuous_gDrift (a := 1) (m := 0) zero_le_one hε hεπ).comp_continuousOn ((Ys_cont hε hεπ z hw).mono (fun r hr => hr.1 : Icc 0 t ⊆ Ici 0))
    exact ((continuousOn_const.add (h1.pow 2)).neg).div_const 2
  unfold Dl
  rw [← intervalIntegral.integral_sub (hc x) (hc y), ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := L * |x - y|) fun r hr => ?_).trans (by rw [sub_zero, abs_of_nonneg ht]; exact le_of_eq (by ring))
  rw [uIoc_of_le ht] at hr
  have h1 := hL.dist_le_mul (Ys ε x w r, 0, 0) (Ys ε y w r, 0, 0)
  have h2 : dist ((Ys ε x w r, 0, 0) : ℝ × ℝ × ℝ) (Ys ε y w r, 0, 0) ≤ |x - y| := by
    rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_left (abs_nonneg _)]
    exact Ys_contr hε hεπ hw _ _ hr.1.le
  have h3 : ‖-(1 + gDrift 1 0 ε (Ys ε x w r) ^ 2) / 2 - -(1 + gDrift 1 0 ε (Ys ε y w r) ^ 2) / 2‖ ≤
      dist (nuB ε (Ys ε x w r, 0, 0)) (nuB ε (Ys ε y w r, 0, 0)) := by
    rw [← dist_eq_norm, Prod.dist_eq, Prod.dist_eq]
    exact (le_max_right _ _).trans (le_max_right _ _)
  exact h3.trans (h1.trans (mul_le_mul_of_nonneg_left h2 L.2))

/-- **The integral of the derivative over the starts.** -/
def Gc (ε η M : ℝ) (w w' : ℝ → ℝ) (T : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Ioc 0 M, {x | Stay ε η x M w w' T}.indicator (fun x => ENNReal.ofReal (Real.exp (Dl ε x w T))) x

/-- The starts. -/
def Sx (ε η M : ℝ) (w w' : ℝ → ℝ) (T : ℝ) : Set ℝ := {x ∈ Ioc 0 M | Stay ε η x M w w' T}

theorem cont_x (hε : 0 < ε) (hεπ : ε < π) (hw : Continuous w) (M : ℝ) (w' : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) : Continuous fun x => nuU ε x M w w' t := by
  have h1 : Continuous fun x => Ys ε x w t := (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]; exact Ys_contr hε hεπ hw x y ht).continuous
  obtain ⟨L, hL0, hL⟩ := Dl_lip hε hεπ
  have h2 : Continuous fun x => Dl ε x w t := (LipschitzWith.of_dist_le_mul (K := ⟨L * t, mul_nonneg hL0 ht⟩) fun x y => by
    rw [Real.dist_eq, Real.dist_eq]; exact hL w hw x y ht).continuous
  exact h1.prodMk (continuous_const.prodMk h2)

theorem meas_stay {X : Type*} [MeasurableSpace X] {ξ : X → ℝ} {u u' : X → ℝ → ℝ} (hε : 0 < ε) (hεπ : ε < π) (hu : ∀ z, Continuous (u z))
    (hu' : ∀ z, Continuous (u' z)) (h : ∀ t : ℝ≥0, Measurable fun z => nuU ε (ξ z) M (u z) (u' z) t) (T : ℝ≥0) :
    MeasurableSet {z | Stay ε η (ξ z) M (u z) (u' z) T} := by
  simp only [fun z => stay_iff (η := η) (x := ξ z) (M := M) hε hεπ (hu z) (hu' z) T]
  have h1 : Measurable fun z => Ys ε (ξ z) (u z) T := (h T).fst
  have h2 : Measurable fun z => Ys ε M (u' z) T := (h T).snd.fst
  refine MeasurableSet.inter ?_ ((measurableSet_le measurable_const h1).inter ((measurableSet_le measurable_const h2).inter
    (measurableSet_le (h1.add h2) measurable_const)))
  refine measurableSet_setOfPred.2 (Measurable.exists fun k => Measurable.forall fun q => measurable_const.imp ?_)
  exact measurableSet_setOfPred.1 (measurableSet_le measurable_const ((fr_cont ε).measurable.comp (h (rn q))))

theorem meas_Sx (hε : 0 < ε) (hεπ : ε < π) (hw : Continuous w) (hw' : Continuous w') (T : ℝ≥0) : MeasurableSet (Sx ε η M w w' T) :=
  measurableSet_Ioc.inter (meas_stay (ξ := fun x : ℝ => x) (u := fun _ => w) (u' := fun _ => w') hε hεπ (fun _ => hw) (fun _ => hw')
    (fun t => (cont_x hε hεπ hw M w' t.2).measurable) T)

/-- **The length of the image of the starts.** -/
theorem vol_Sx (hε : 0 < ε) (hεπ : ε < π) (hw : Continuous w) (hw' : Continuous w') (T : ℝ≥0) :
    volume ((fun x => Ys ε x w T) '' Sx ε η M w w' T) ≤ Gc ε η M w w' T := by
  refine (vol_img hε hεπ hw T.2 (meas_Sx hε hεπ hw hw' T) fun x hx t ht => ?_).trans ?_
  · have h := hx.2.1 t ht
    simp only [nuC, nuU, mem_ofPred_eq, not_or, not_le] at h
    exact ⟨h.1.le, by linarith [h.2.1, h.2.2]⟩
  · unfold Gc
    rw [lintegral_indicator (meas_stay (ξ := fun x : ℝ => x) (u := fun _ => w) (u' := fun _ => w') hε hεπ (fun _ => hw) (fun _ => hw')
      (fun t => (cont_x hε hεπ hw M w' t.2).measurable) T), Measure.restrict_restrict (meas_stay (ξ := fun x : ℝ => x) (u := fun _ => w)
      (u' := fun _ => w') hε hεπ (fun _ => hw) (fun _ => hw') (fun t => (cont_x hε hεπ hw M w' t.2).measurable) T), inter_comm]
    exact le_rfl

end IGBlueprint.Lib.N72_3Fin
