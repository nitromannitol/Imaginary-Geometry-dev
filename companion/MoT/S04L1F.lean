import MoT.S04L1E

/-!
# L1, part F: finite-dimensional laws and weak continuity
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.S04L1

/-- The product of the kernels along the times `τ`, from the front. -/
def rChain (v d : ℝ) : (n : ℕ) → ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ
  | 0, _, _, _ => 1
  | n + 1, x, τ, y => qKer v d (τ 0) x (y 0) * rChain v d n (y 0) (fun i => τ i.succ - τ 0) fun i => y i.succ

theorem rChain_eq (v d : ℝ) : ∀ (n : ℕ) (x : ℝ) (τ y : Fin (n + 1) → ℝ),
    rChain v d (n + 1) x τ y = qKer v d (τ 0) x (y 0) * ∏ i : Fin n, qKer v d (τ i.succ - τ i.castSucc) (y i.castSucc) (y i.succ)
  | 0, x, τ, y => by simp [rChain]
  | n + 1, x, τ, y => by
    rw [rChain, rChain_eq v d n, Fin.prod_univ_succ]
    simp only [sub_sub_sub_cancel_right, Fin.castSucc_zero, Fin.succ_castSucc]

theorem measurable_gKer2 (v t : ℝ) {α : Type*} [MeasurableSpace α] {f : α → ℝ} (hf : Measurable f) :
    Measurable fun a => gKer v t (f a) := (measurable_gKer v t).comp hf

theorem measurable_sFun (v d : ℝ) : Measurable (sFun v d) := by
  unfold sFun
  by_cases h : d = 0
  · simp only [h, ite_true]; exact measurable_id
  · simp only [h, ite_false]; fun_prop

theorem measurable_qKer (v d t : ℝ) : Measurable fun p : ℝ × ℝ => qKer v d t p.1 p.2 := by
  have hs := measurable_sFun v d
  unfold qKer
  refine Measurable.ite (measurable_fst (measurableSet_singleton 0)) ?_ ?_
  · unfold uHit
    exact (((measurable_snd.div_const t).mul (measurable_gKer2 v t (by fun_prop))).const_mul _).mul (hs.comp measurable_snd)
  · unfold pKill
    exact (((by fun_prop : Measurable fun p : ℝ × ℝ => Real.exp (d * (p.2 - p.1) / v - d ^ 2 * t / (2 * v))).mul
      ((measurable_gKer2 v t (by fun_prop)).sub (measurable_gKer2 v t (by fun_prop)))).mul (hs.comp measurable_snd)).div
        (hs.comp measurable_fst)

theorem measurable_rChain (v d : ℝ) : ∀ (n : ℕ) (τ : Fin n → ℝ),
    Measurable fun p : ℝ × (Fin n → ℝ) => rChain v d n p.1 τ p.2
  | 0, τ => by simp only [rChain]; exact measurable_const
  | n + 1, τ => by
    simp only [rChain]
    have h0 : Measurable fun p : ℝ × (Fin (n + 1) → ℝ) => p.2 0 := (measurable_pi_apply 0).comp measurable_snd
    have h1 : Measurable fun p : ℝ × (Fin (n + 1) → ℝ) => fun i : Fin n => p.2 i.succ :=
      measurable_pi_iff.2 fun i => (measurable_pi_apply i.succ).comp measurable_snd
    exact ((measurable_qKer v d (τ 0)).comp (measurable_fst.prodMk h0)).mul
      ((measurable_rChain v d n fun i => τ i.succ - τ 0).comp (h0.prodMk h1))

theorem measurable_rChain_right (v d : ℝ) (n : ℕ) (x : ℝ) (τ : Fin n → ℝ) :
    Measurable fun y : Fin n → ℝ => rChain v d n x τ y :=
  (measurable_rChain v d n τ).comp (measurable_const.prodMk measurable_id)

/-- The positive tuples. -/
def posT (n : ℕ) : Set (Fin n → ℝ) := {y | ∀ i, 0 < y i}

theorem measurableSet_posT (n : ℕ) : MeasurableSet (posT n) := by
  have : posT n = ⋂ i, (fun y : Fin n → ℝ => y i) ⁻¹' Ioi 0 := by ext y; simp [posT]
  rw [this]
  exact MeasurableSet.iInter fun i => measurable_pi_apply i measurableSet_Ioi

theorem lintegral_cons {n : ℕ} {f : (Fin (n + 1) → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y in posT (n + 1), f y = ∫⁻ a in Ioi (0 : ℝ), ∫⁻ y in posT n, f (Fin.cons a y : Fin (n + 1) → ℝ) := by
  have hp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
  have hg : Measurable ((posT (n + 1)).indicator f) := hf.indicator (measurableSet_posT _)
  have hc : ∀ q : ℝ × (Fin n → ℝ), (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm q =
      (Fin.cons q.1 q.2 : Fin (n + 1) → ℝ) := fun q => by
    simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
  have hm : Measurable fun q : ℝ × (Fin n → ℝ) => (posT (n + 1)).indicator f (Fin.cons q.1 q.2 : Fin (n + 1) → ℝ) := by
    have h1 := hg.comp (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm.measurable
    have h2 : ((posT (n + 1)).indicator f ∘ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm) =
        fun q : ℝ × (Fin n → ℝ) => (posT (n + 1)).indicator f (Fin.cons q.1 q.2 : Fin (n + 1) → ℝ) :=
      funext fun q => congrArg _ (hc q)
    rwa [h2] at h1
  rw [← lintegral_indicator (measurableSet_posT _), ← hp.lintegral_comp hg]
  simp only [hc]
  rw [Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable, ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun a => ?_
  by_cases ha : 0 < a
  · rw [indicator_of_mem (show a ∈ Ioi 0 from ha), ← lintegral_indicator (measurableSet_posT _)]
    refine lintegral_congr fun y => ?_
    have : (Fin.cons a y : Fin (n + 1) → ℝ) ∈ posT (n + 1) ↔ y ∈ posT n := by
      simp [posT, Fin.forall_fin_succ, ha]
    by_cases hy : y ∈ posT n
    · rw [indicator_of_mem hy, indicator_of_mem (this.2 hy)]
    · rw [indicator_of_notMem hy, indicator_of_notMem (fun h => hy (this.1 h))]
  · rw [indicator_of_notMem (show a ∉ Ioi 0 from ha)]
    refine (lintegral_congr fun y => ?_).trans lintegral_zero
    refine indicator_of_notMem (fun h => ha ?_) _
    simpa using h 0

theorem qKer_nonneg {v t : ℝ} (hv : 0 < v) (ht : 0 < t) (d : ℝ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    0 ≤ qKer v d t x y := by
  rw [qKer_eq hv ht d hx hy]
  have h1 := shc_pos (d * x / v)
  have h2 := shc_pos (d * y / v)
  have h3 := shc_pos (x * y / (v * t))
  have hpi := Real.pi_pos
  have : 0 ≤ cKer v d t x y := by unfold cKer; positivity
  positivity

/-- What is used of a family of laws on paths, indexed by the starting point: the Markov property with the kernel `q`. -/
def IsQMarkov (v d : ℝ) (I : Set ℝ) (law : ℝ → Measure HalfPath) : Prop :=
  ∀ x ∈ I, ∀ t : ℝ≥0, 0 < t → ∀ Φ : ℝ × HalfPath → ℝ≥0∞, Measurable Φ →
    ∫⁻ w, Φ (w t, shiftPath t w) ∂(law x) =
      ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (qKer v d t x y) * ∫⁻ w, Φ (y, w) ∂(law y)

theorem measurable_cons (n : ℕ) : Measurable fun p : ℝ × (Fin n → ℝ) => (Fin.cons p.1 p.2 : Fin (n + 1) → ℝ) := by
  refine measurable_pi_iff.2 fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using measurable_fst
  · have h : Measurable fun p : ℝ × (Fin n → ℝ) => p.2 j := (measurable_pi_apply j).comp measurable_snd
    simpa using h

/-- The statement on the laws at `n` times. -/
def Fdd (v d : ℝ) (I : Set ℝ) (law : ℝ → Measure HalfPath) (n : ℕ) : Prop :=
  ∀ x ∈ I, ∀ t : Fin n → ℝ≥0, StrictMono t → (∀ i, 0 < t i) → ∀ Φ : (Fin n → ℝ) → ℝ≥0∞, Measurable Φ →
    ∫⁻ w, Φ (fun i => w (t i)) ∂(law x) = ∫⁻ y in posT n, ENNReal.ofReal (rChain v d n x (fun i => t i) y) * Φ y

/-- The path at the times `t`, from the value at the first time and the path from there on. -/
def head (n : ℕ) (t : Fin (n + 1) → ℝ≥0) (p : ℝ × HalfPath) : Fin (n + 1) → ℝ :=
  Fin.cons p.1 fun i : Fin n => p.2 (t i.succ - t 0)

theorem measurable_head (n : ℕ) (t : Fin (n + 1) → ℝ≥0) : Measurable (head n t) := by
  have h : Measurable fun p : ℝ × HalfPath => fun i : Fin n => p.2 (t i.succ - t 0) :=
    measurable_pi_iff.2 fun i => (measurable_eval _).comp measurable_snd
  exact (measurable_cons n).comp (measurable_fst.prodMk h)

theorem head_eq (n : ℕ) {t : Fin (n + 1) → ℝ≥0} (ht : StrictMono t) (w : HalfPath) :
    head n t (w (t 0), shiftPath (t 0) w) = fun i => w (t i) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [head]
  · simp only [head, Fin.cons_succ, shiftPath, ContinuousMap.coe_mk]
    rw [add_tsub_cancel_of_le (ht (Fin.succ_pos j)).le]

theorem fdd_succ {v d : ℝ} (hv : 0 < v) {I : Set ℝ} {law : ℝ → Measure HalfPath} (hI : Ioi 0 ⊆ I) (hI0 : I ⊆ Ici 0)
    (hR : IsQMarkov v d I law) {n : ℕ} (ih : Fdd v d I law n) : Fdd v d I law (n + 1) := by
  intro x hx t ht ht0 Φ hΦ
  have hlt : ∀ i : Fin n, t 0 < t i.succ := fun i => ht (Fin.succ_pos i)
  have hΨ : Measurable fun p => Φ (head n t p) := hΦ.comp (measurable_head n t)
  have hr : Measurable fun y : Fin (n + 1) → ℝ => rChain v d (n + 1) x (fun i => t i) y :=
    measurable_rChain_right v d (n + 1) x _
  have h1 := hR x hx (t 0) (ht0 0) _ hΨ
  simp only [head_eq n ht] at h1
  have hF : Measurable fun y : Fin (n + 1) → ℝ => ENNReal.ofReal (rChain v d (n + 1) x (fun i => t i) y) * Φ y :=
    hr.ennreal_ofReal.mul hΦ
  rw [h1, lintegral_cons hF]
  refine setLIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  have hΦy : Measurable fun y' : Fin n → ℝ => Φ (Fin.cons y y') := hΦ.comp ((measurable_cons n).comp measurable_prodMk_left)
  have h2 := ih y (hI hy) (fun i => t i.succ - t 0)
    (fun i j hij => tsub_lt_tsub_right_of_le (hlt i).le (ht (Fin.succ_lt_succ_iff.2 hij)))
    (fun i => tsub_pos_of_lt (hlt i)) _ hΦy
  simp only [head]
  rw [h2, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun y' => ?_
  have hq := qKer_nonneg hv (NNReal.coe_pos.2 (ht0 0)) d (hI0 hx) hy
  have h3 : ∀ i : Fin n, ((t i.succ - t 0 : ℝ≥0) : ℝ) = (t i.succ : ℝ) - t 0 := fun i => NNReal.coe_sub (hlt i).le
  simp only [rChain, Fin.cons_zero, Fin.cons_succ, h3]
  rw [ENNReal.ofReal_mul hq, mul_assoc]

theorem fdd_all {v d : ℝ} (hv : 0 < v) {I : Set ℝ} {law : ℝ → Measure HalfPath} (hI : Ioi 0 ⊆ I) (hI0 : I ⊆ Ici 0)
    (hR : IsQMarkov v d I law) (hP : ∀ x ∈ I, IsProbabilityMeasure (law x)) (n : ℕ) : Fdd v d I law n := by
  induction n with
  | zero =>
    intro x hx t _ _ Φ _
    have := hP x hx
    have h0 : ∀ y : Fin 0 → ℝ, Φ y = Φ 0 := fun y => by rw [Subsingleton.elim y 0]
    have h1 : posT 0 = univ := by ext; simp [posT]
    have h2 : (volume : Measure (Fin 0 → ℝ)) univ = 1 := by
      rw [volume_pi, Measure.pi_of_empty (x := 0)]; simp
    simp [h0, h1, rChain, h2]
  | succ n ih => exact fdd_succ hv hI hI0 hR ih

/-- Two such families agree on the open half-line. -/
theorem law_unique {v d : ℝ} (hv : 0 < v) {I J : Set ℝ} {law law' : ℝ → Measure HalfPath} (hI : Ioi 0 ⊆ I) (hI0 : I ⊆ Ici 0)
    (hJ : Ioi 0 ⊆ J) (hJ0 : J ⊆ Ici 0)
    (hR : IsQMarkov v d I law) (hP : ∀ x ∈ I, IsProbabilityMeasure (law x)) (hR' : IsQMarkov v d J law')
    (hP' : ∀ x ∈ J, IsProbabilityMeasure (law' x)) {x : ℝ} (hx : x ∈ I) (hx' : x ∈ J) : law x = law' x := by
  have := hP x hx
  have := hP' x hx'
  refine ext_of_fdd fun n t ht ht0 => ?_
  have hm : Measurable fun (w : HalfPath) (i : Fin (n + 1)) => w (t i) := measurable_pi_iff.2 fun i => measurable_eval _
  have htp : ∀ i, 0 < t i := fun i => ht0.trans_le (ht.monotone (Fin.zero_le i))
  refine Measure.ext_of_lintegral _ fun Φ hΦ => ?_
  rw [lintegral_map hΦ hm, lintegral_map hΦ hm, fdd_all hv hI hI0 hR hP (n + 1) x hx t ht htp Φ hΦ,
    fdd_all hv hJ hJ0 hR' hP' (n + 1) x hx' t ht htp Φ hΦ]

theorem isQMarkov_condPosFrom {v : ℝ} (hv : 0 < v) (d : ℝ) : IsQMarkov v d (Ici 0) (condPosFrom v d) :=
  fun _ hx _ ht _ hΦ => markov' hv hx ht hΦ

theorem fdd' {v d : ℝ} (hv : 0 < v) {x : ℝ} (hx : 0 ≤ x) {n : ℕ} {t : Fin (n + 1) → ℝ≥0}
    (ht : StrictMono t) (ht0 : 0 < t 0) :
    (condPosFrom v d x).map (fun w i => w (t i)) =
      (volume.restrict {y : Fin (n + 1) → ℝ | ∀ i, 0 < y i}).withDensity fun y => ENNReal.ofReal (qChain v d x t y) := by
  have hm : Measurable fun (w : HalfPath) (i : Fin (n + 1)) => w (t i) := measurable_pi_iff.2 fun i => measurable_eval _
  have htp : ∀ i, 0 < t i := fun i => ht0.trans_le (ht.monotone (Fin.zero_le i))
  have hr : Measurable fun y : Fin (n + 1) → ℝ => rChain v d (n + 1) x (fun i => t i) y :=
    measurable_rChain_right v d (n + 1) x _
  have he : (fun y => ENNReal.ofReal (qChain v d x t y)) = fun y => ENNReal.ofReal (rChain v d (n + 1) x (fun i => t i) y) := by
    funext y; rw [rChain_eq]; rfl
  refine Measure.ext_of_lintegral _ fun Φ hΦ => ?_
  rw [lintegral_map hΦ hm, he, lintegral_withDensity_eq_lintegral_mul _ hr.ennreal_ofReal hΦ,
    fdd_all hv Ioi_subset_Ici_self subset_rfl (isQMarkov_condPosFrom hv d) (fun x _ => isProbabilityMeasure' v d x) (n + 1) x hx
      t ht htp Φ hΦ]
  rfl

end MoT.S04L1
