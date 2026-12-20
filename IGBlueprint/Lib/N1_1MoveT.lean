import IGBlueprint.Lib.N1_1Move
import IGBlueprint.Lib.N1_1TailClock

/-!
# Node 1.1, item 4a: the s-time of a move of the gap (IG.tex 306-311)

From capacity time `T`, a *move* of the gap ends when the gap leaves the factor-`2` window around
its value at `T` (`Near`). `moveT E x c T` is the s-clock spent from `T` while the gap stays in the
window (the integral of `1/X²` over `goodI`).
* `lint_tail`, **`moveT_tail`**: read on the restarted curve from `0`, the move is the move of
  the curve from the capacity `T` of the cut (the scale `α` cancels).
* `moveT_map_dilation`: the move from `0` does not see the scale.
* `forall_Icc_iff_rat`, `moveT_eq_rat`, **`measurable_moveT_sub`**: the move from a measurable
  capacity time is measurable on a set of driven curves.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N1_1

open IGBlueprint InteractingSLE InteractingSLE.Sec7.Lemma71C InteractingSLE.Sec7.PocketTraversal

/-- The gap at `r` is within a factor `2` of the gap at `T`. -/
def Near (E : Set Curve) (x : ℝ) (c : Curve) (T r : ℝ) : Prop :=
  |gapR E x c r| ≤ 2 * |gapR E x c T| ∧ |gapR E x c T| ≤ 2 * |gapR E x c r|

/-- The capacity times after `T` up to which the gap stays near its value at `T`. -/
def goodI (E : Set Curve) (x : ℝ) (c : Curve) (T : ℝ) : Set ℝ :=
  {t | T ≤ t ∧ ∀ r ∈ Icc T t, Near E x c T r}

/-- **The s-time of the move from `T`.** -/
def moveT (E : Set Curve) (x : ℝ) (c : Curve) (T : ℝ) : ℝ≥0∞ :=
  ⨆ t ∈ goodI E x c T, ∫⁻ u in Ico T t, sDen E x c u

section Tail

variable {E : Set Curve} {c d : Curve} {x T α : ℝ} (hT : 0 ≤ T) (hα : 0 < α)
  (hWd : ∀ s : ℝ, 0 ≤ s →
    WE E d s.toNNReal = shiftScale (fun r : ℝ => WE E c r.toNNReal) T α s)
include hT hα hWd

/-- The s-clock of the tail is the s-clock of the curve after `T`. -/
theorem lint_tail {S : ℝ} (hS : 0 ≤ S) :
    ∫⁻ u in Ico 0 S, sDen E ((VE E x c T.toNNReal - WE E c T.toNNReal) / α) d u =
      ∫⁻ u in Ico T (T + α ^ 2 * S), sDen E x c u := by
  have hα2 : 0 < α ^ 2 := pow_pos hα 2
  set a : ℝ := α ^ 2 with hadef
  rw [setLIntegral_congr_fun measurableSet_Ico fun t ht => sDen_tail hT hα hWd ht.1]
  have hm : Measurable fun t : ℝ => sDen E x c (T + a * t) :=
    (measurable_sDen E x c).comp (measurable_const_add T |>.comp (measurable_const_mul a))
  rw [lintegral_const_mul _ hm]
  have hmap : Measure.map (fun t : ℝ => T + a * t) volume =
      ENNReal.ofReal a⁻¹ • (volume : Measure ℝ) := by
    have e : (fun t : ℝ => T + a * t) = (fun u => T + u) ∘ fun t => a * t := rfl
    rw [e, ← Measure.map_map (measurable_const_add T) (measurable_const_mul a),
      Real.map_volume_mul_left hα2.ne', Measure.map_smul,
      Measure.IsAddLeftInvariant.map_add_left_eq_self (μ := (volume : Measure ℝ)) T,
      abs_of_pos (inv_pos.2 hα2)]
    exact (measurable_const_add T).aemeasurable
  have h := setLIntegral_map (μ := (volume : Measure ℝ)) (measurableSet_Ico (a := T)
    (b := T + a * S)) (measurable_sDen E x c) (by fun_prop : Measurable fun t : ℝ => T + a * t)
  have hpre : (fun t : ℝ => T + a * t) ⁻¹' Ico T (T + a * S) = Ico 0 S := by
    ext t
    simp only [mem_preimage, mem_Ico]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by nlinarith, by nlinarith⟩
  rw [hmap, hpre, Measure.restrict_smul, lintegral_smul_measure] at h
  rw [← h, smul_eq_mul, ← mul_assoc, ENNReal.ofReal_inv_of_pos hα2,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 hα2).ne' ENNReal.ofReal_ne_top, one_mul]

/-- **The move of the tail from `0` is the move of the curve from `T`.** -/
theorem moveT_tail :
    moveT E ((VE E x c T.toNNReal - WE E c T.toNNReal) / α) d 0 = moveT E x c T := by
  set v := (VE E x c T.toNNReal - WE E c T.toNNReal) / α with hvdef
  have hα2 : 0 < α ^ 2 := pow_pos hα 2
  have key : ∀ p q : ℝ, p / α ≤ 2 * (q / α) ↔ p ≤ 2 * q := fun p q => by
    rw [← mul_div_assoc]
    exact div_le_div_iff_of_pos_right hα
  have hnear : ∀ r, 0 ≤ r → (Near E v d 0 r ↔ Near E x c T (T + α ^ 2 * r)) := by
    intro r hr
    unfold Near
    have h0 := gapR_tail hT hα hWd (x := x) (le_refl (0 : ℝ))
    rw [mul_zero, add_zero] at h0
    rw [gapR_tail hT hα hWd hr, h0, abs_div, abs_div, abs_of_pos hα, key, key]
  have hmem : ∀ t, 0 ≤ t → (t ∈ goodI E v d 0 ↔ T + α ^ 2 * t ∈ goodI E x c T) := by
    intro t ht
    constructor
    · rintro ⟨-, h⟩
      refine ⟨by nlinarith, fun r' hr' => ?_⟩
      have hs0 : 0 ≤ (r' - T) / α ^ 2 := div_nonneg (by linarith [hr'.1]) hα2.le
      have e : T + α ^ 2 * ((r' - T) / α ^ 2) = r' := by field_simp; ring
      have h1 := (hnear _ hs0).1 (h _ ⟨hs0, by
        rw [div_le_iff₀ hα2]; nlinarith [hr'.2]⟩)
      rwa [e] at h1
    · rintro ⟨-, h⟩
      exact ⟨ht, fun r hr => (hnear r hr.1).2 (h _ ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩)⟩
  unfold moveT
  refine le_antisymm (iSup₂_le fun t ht => ?_) (iSup₂_le fun t' ht' => ?_)
  · rw [lint_tail hT hα hWd ht.1]
    exact le_iSup₂_of_le (f := fun t (_ : t ∈ goodI E x c T) => ∫⁻ u in Ico T t, sDen E x c u)
      _ ((hmem t ht.1).1 ht) le_rfl
  · have hs0 : 0 ≤ (t' - T) / α ^ 2 := div_nonneg (by linarith [ht'.1]) hα2.le
    have e : T + α ^ 2 * ((t' - T) / α ^ 2) = t' := by field_simp; ring
    have hm := (hmem _ hs0).2 (by rw [e]; exact ht')
    refine le_iSup₂_of_le (f := fun t (_ : t ∈ goodI E v d 0) => ∫⁻ u in Ico 0 t, sDen E v d u)
      _ hm ?_
    rw [lint_tail hT hα hWd hs0, e]

end Tail

section Dil

variable {E : Set Curve} {c : Curve} {k : ℝ≥0} (hk : 0 < k) (hc : c ∈ E) (hg : GoodD c)
  (hcd : c.map (dilation k) ∈ E) (hgd : GoodD (c.map (dilation k)))
include hk hc hg hcd hgd

/-- **The move from `0` does not see the scale.** -/
theorem moveT_map_dilation (x : ℝ) : moveT E (k * x) (c.map (dilation k)) 0 = moveT E x c 0 := by
  have hk2 : (0 : ℝ) < (k : ℝ) ^ 2 := by have : (0 : ℝ) < k := hk; positivity
  have hk0 : (0 : ℝ) < k := hk
  have key : ∀ p q : ℝ, (k : ℝ) * p ≤ 2 * ((k : ℝ) * q) ↔ p ≤ 2 * q := fun p q => by
    rw [mul_left_comm]
    exact mul_le_mul_iff_of_pos_left hk0
  have hnear : ∀ r, Near E (k * x) (c.map (dilation k)) 0 r ↔ Near E x c 0 (r / (k : ℝ) ^ 2) := by
    intro r
    unfold Near
    rw [gapR_map_dilation hk hc hg hcd hgd, gapR_map_dilation hk hc hg hcd hgd, zero_div,
      abs_mul, abs_mul, NNReal.abs_eq, key, key]
  have hint : ∀ t, ∫⁻ u in Ico 0 t, sDen E (k * x) (c.map (dilation k)) u =
      ∫⁻ u in Ico 0 (t / (k : ℝ) ^ 2), sDen E x c u := fun t => by
    have h := sT_map_dilation hk hc hg hcd hgd x (t / (k : ℝ) ^ 2)
    rw [mul_div_cancel₀ _ hk2.ne'] at h
    exact h
  have hmem : ∀ t, t ∈ goodI E (k * x) (c.map (dilation k)) 0 ↔
      t / (k : ℝ) ^ 2 ∈ goodI E x c 0 := by
    intro t
    constructor
    · rintro ⟨h0, h⟩
      refine ⟨div_nonneg h0 hk2.le, fun r hr => ?_⟩
      have h1 := (hnear (r * (k : ℝ) ^ 2)).1 (h _ ⟨by nlinarith [hr.1], by
        have := hr.2; rw [le_div_iff₀ hk2] at this; linarith⟩)
      rwa [mul_div_cancel_right₀ _ hk2.ne'] at h1
    · rintro ⟨h0, h⟩
      refine ⟨by rwa [le_div_iff₀ hk2, zero_mul] at h0, fun r hr => (hnear r).2 (h _ ⟨div_nonneg
        hr.1 hk2.le, div_le_div_of_nonneg_right hr.2 hk2.le⟩)⟩
  unfold moveT
  refine le_antisymm (iSup₂_le fun t ht => ?_) (iSup₂_le fun t' ht' => ?_)
  · rw [hint]
    exact le_iSup₂_of_le (f := fun t (_ : t ∈ goodI E x c 0) => ∫⁻ u in Ico 0 t, sDen E x c u)
      _ ((hmem t).1 ht) le_rfl
  · have e : t' * (k : ℝ) ^ 2 / (k : ℝ) ^ 2 = t' := mul_div_cancel_right₀ _ hk2.ne'
    refine le_iSup₂_of_le (f := fun t (_ : t ∈ goodI E (k * x) (c.map (dilation k)) 0) =>
      ∫⁻ u in Ico 0 t, sDen E (k * x) (c.map (dilation k)) u) (t' * (k : ℝ) ^ 2)
      ((hmem _).2 (by rw [e]; exact ht')) ?_
    rw [hint, e]

end Dil

/-! ### Measurability -/

/-- A closed condition holds on `[a, b]` iff it holds at `a` and at the rationals of `[a, b]`. -/
theorem forall_Icc_iff_rat {P : Set ℝ} (hP : IsClosed P) {a b : ℝ} (ha : a ∈ P) :
    (∀ r ∈ Icc a b, r ∈ P) ↔ ∀ q : ℚ, a ≤ q → (q : ℝ) ≤ b → (q : ℝ) ∈ P := by
  refine ⟨fun h q h1 h2 => h q ⟨h1, h2⟩, fun h r hr => ?_⟩
  rcases eq_or_lt_of_le hr.1 with e | hlt
  · rw [← e]; exact ha
  by_contra hn
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hP.isOpen_compl r hn
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max a (r - ε) < r from max_lt hlt (by linarith))
  refine hball (show (q : ℝ) ∈ Metric.ball r ε from ?_) (h q (le_of_lt (lt_of_le_of_lt
    (le_max_left _ _) hq1)) (hq2.le.trans hr.2))
  rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]
  linarith [le_max_right a (r - ε)]

theorem isClosed_near (E : Set Curve) (x : ℝ) (c : Curve) (T : ℝ) :
    IsClosed {r | Near E x c T r} :=
  (isClosed_le (continuous_abs.comp (continuous_gapR E x c)) continuous_const).inter
    (isClosed_le continuous_const ((continuous_abs.comp (continuous_gapR E x c)).const_mul 2))

theorem near_self (E : Set Curve) (x : ℝ) (c : Curve) (T : ℝ) : Near E x c T T :=
  ⟨by linarith [abs_nonneg (gapR E x c T)], by linarith [abs_nonneg (gapR E x c T)]⟩

theorem mem_goodI_iff {E : Set Curve} {x : ℝ} {c : Curve} {T t : ℝ} :
    t ∈ goodI E x c T ↔ T ≤ t ∧ ∀ q : ℚ, T ≤ q → (q : ℝ) ≤ t → Near E x c T q :=
  and_congr_right fun _ => forall_Icc_iff_rat (isClosed_near E x c T) (near_self E x c T)

/-- The move is read at rational times. -/
theorem moveT_eq_rat (E : Set Curve) (x : ℝ) (c : Curve) (T : ℝ) :
    moveT E x c T = ⨆ (q : ℚ) (_ : (q : ℝ) ∈ goodI E x c T), ∫⁻ u in Ico T q, sDen E x c u := by
  refine le_antisymm (iSup₂_le fun t ht => ?_) (iSup₂_le fun q hq => ?_)
  · have hU : Ico T t = ⋃ q : {q : ℚ // (q : ℝ) < t}, Ico T (q : ℝ) := by
      ext u
      simp only [mem_Ico, mem_iUnion]
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h2
        exact ⟨⟨q, hq2⟩, h1, hq1⟩
      · rintro ⟨q, h1, h2⟩
        exact ⟨h1, h2.trans q.2⟩
    have hdir : Directed (· ⊆ ·) fun q : {q : ℚ // (q : ℝ) < t} => Ico T (q : ℝ) := by
      intro q₁ q₂
      refine ⟨⟨max q₁.1 q₂.1, by push_cast; exact max_lt q₁.2 q₂.2⟩, ?_, ?_⟩ <;>
        exact Ico_subset_Ico_right (by push_cast; first | exact le_max_left _ _ |
          exact le_max_right _ _)
    rw [hU, setLIntegral_iUnion_of_directed _ hdir]
    refine iSup_le fun q => ?_
    by_cases hTq : T ≤ (q.1 : ℝ)
    · refine le_iSup₂_of_le (f := fun (q : ℚ) (_ : (q : ℝ) ∈ goodI E x c T) =>
        ∫⁻ u in Ico T q, sDen E x c u) q.1 ⟨hTq, fun r hr => ht.2 r ⟨hr.1, hr.2.trans q.2.le⟩⟩
        le_rfl
    · rw [Ico_eq_empty (by push Not at hTq; linarith), Measure.restrict_empty,
        lintegral_zero_measure]
      exact bot_le
  · exact le_iSup₂_of_le (f := fun t (_ : t ∈ goodI E x c T) => ∫⁻ u in Ico T t, sDen E x c u)
      (q : ℝ) hq le_rfl

/-- **The move from a measurable capacity time is measurable** on a set of driven curves. -/
theorem measurable_moveT_sub {E : Set Curve} (hE : MeasurableSet E)
    (hd : ∀ c ∈ E, IsDrivenCurve (cf c)) (x : ℝ) {T : E → ℝ} (hT : Measurable T) :
    Measurable fun c : E => moveT E x c.1 (T c) := by
  have hJ := measurable_gapR_joint hE hd x
  have hgT : Measurable fun c : E => gapR E x c.1 (T c) :=
    hJ.comp (f := fun c : E => (c, T c)) (measurable_id.prodMk hT)
  have hgq : ∀ q : ℝ, Measurable fun c : E => gapR E x c.1 q :=
    fun q => (measurable_gapR_at hE hd x q).comp measurable_subtype_coe
  have hnear : ∀ q : ℝ, MeasurableSet {c : E | Near E x c.1 (T c) q} := fun q => by
    have h1 : Measurable fun c : E => |gapR E x c.1 q| := continuous_abs.measurable.comp (hgq q)
    have h2 : Measurable fun c : E => |gapR E x c.1 (T c)| := continuous_abs.measurable.comp hgT
    exact (measurableSet_le h1 (h2.const_mul 2)).inter (measurableSet_le h2 (h1.const_mul 2))
  have hset : ∀ q : ℚ, MeasurableSet {c : E | (q : ℝ) ∈ goodI E x c.1 (T c)} := fun q => by
    have e := fun c : E => mem_goodI_iff (E := E) (x := x) (c := c.1) (T := T c) (t := (q : ℝ))
    simp only [e]
    refine measurableSet_setOf.2 ((measurableSet_setOf.1 (measurableSet_le hT measurable_const)).and
      (Measurable.forall fun q' => ?_))
    exact (measurableSet_setOf.1 (measurableSet_le hT measurable_const)).imp
      (measurable_const.imp (measurableSet_setOf.1 (hnear q')))
  have hden : Measurable fun p : E × ℝ => sDen E x p.1.1 p.2 :=
    (ENNReal.measurable_ofReal.comp (hJ.pow_const 2)).inv
  have hint : ∀ q : ℝ, Measurable fun c : E => ∫⁻ u in Ico (T c) q, sDen E x c.1 u := fun q => by
    have hS : MeasurableSet {p : E × ℝ | p.2 ∈ Ico (T p.1) q} :=
      (measurableSet_le (hT.comp measurable_fst) measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_const)
    have e : (fun c : E => ∫⁻ u in Ico (T c) q, sDen E x c.1 u) =
        fun c => ∫⁻ u, {p : E × ℝ | p.2 ∈ Ico (T p.1) q}.indicator
          (fun p => sDen E x p.1.1 p.2) (c, u) := by
      funext c
      rw [← lintegral_indicator measurableSet_Ico]
      rfl
    rw [e]
    exact (hden.indicator hS).lintegral_prod_right'
  classical
  simp only [moveT_eq_rat, iSup_eq_if]
  exact Measurable.iSup fun q => Measurable.ite (hset q) (hint q) measurable_const

end IGBlueprint.Lib.N1_1
