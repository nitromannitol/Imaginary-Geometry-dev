import IGBlueprint.Lib.N10_6FinState
import IGBlueprint.Lib.N10_6FinGrid
import IGBlueprint.Lib.N10_6FinMiss

/-!
# Node 10.6, part B: the cut at a balanced scale

`exists_stop`: under a stage law there is a valid prefix stop whose alive cuts all have a balanced
scale (`Good`), and which is missed by a complete stage with probability at most `η` more than the
probability that no time has a balanced scale.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_6Fin

open IGBlueprint IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.N4_6PrefixStop
  IGBlueprint.Lib.N1_1

local notation "I" => unitInterval

/-- The balanced pairs of gaps. -/
def GP (ε H L : ℝ) : Set (ℝ × ℝ) :=
  {p | H < p.1 + p.2 ∧ p.1 + p.2 < L ∧ ε * (p.1 + p.2) < p.2 ∧ ε * (p.1 + p.2) < p.1}

theorem isOpen_GP (ε H L : ℝ) : IsOpen (GP ε H L) := by
  have h : Continuous fun p : ℝ × ℝ => p.1 + p.2 := continuous_fst.add continuous_snd
  exact (isOpen_lt continuous_const h).inter ((isOpen_lt h continuous_const).inter
    ((isOpen_lt (continuous_const.mul h) continuous_snd).inter
      (isOpen_lt (continuous_const.mul h) continuous_fst)))

variable {b ε H L : ℝ} {w : Word}

theorem good_iff {a : Stage} (ha : a ∈ ContStage) (w : Word) (t : ℝ≥0) :
    Good a.toDrive.realDriver b ε H L t ↔ (sI w b t a).2 ∈ GP ε H L := by
  have e : (sI w b t a).2.1 + (sI w b t a).2.2 = Gb a.toDrive.realDriver b t := by
    simp only [sI, Wr_eq ha, Gb, Pb, Qb]; ring
  have e1 : (sI w b t a).2.1 = Qb a.toDrive.realDriver b t + a.toDrive.realDriver t := by
    simp only [sI, Wr_eq ha, Qb]
  have e2 : (sI w b t a).2.2 = Pb a.toDrive.realDriver b t - a.toDrive.realDriver t := by
    simp only [sI, Wr_eq ha, Pb]
  show _ ↔ _ < (sI w b t a).2.1 + (sI w b t a).2.2 ∧ (sI w b t a).2.1 + (sI w b t a).2.2 < _ ∧
    _ * ((sI w b t a).2.1 + (sI w b t a).2.2) < _ ∧
    _ * ((sI w b t a).2.1 + (sI w b t a).2.2) < _
  rw [e, e1, e2]
  exact Iff.rfl

theorem continuous_gaps (w : Word) (b : ℝ) (a : Stage) : Continuous fun t => (sI w b t a).2 := by
  have h1 : Continuous fun t : ℝ≥0 => Wr a t := (continuous_Wr a).comp NNReal.continuous_coe
  exact (((InteractingSLE.MartChar.RealFlow.continuousOn_rightImg (continuous_Wr a).neg
      b).comp_continuous NNReal.continuous_coe fun t => t.coe_nonneg).add h1).prodMk
    (((InteractingSLE.MartChar.RealFlow.continuousOn_rightImg (continuous_Wr a)
      b).comp_continuous NNReal.continuous_coe fun t => t.coe_nonneg).sub h1)

/-! ### The clock of a stage -/

/-- The clock of the segment. -/
def ck (a : Stage) (t : ℝ≥0) : ℝ := cl a t * Lc a.path

theorem Lc_seg {a : Stage} (ha : a ∈ GSt) (hl : 0 < a.life) (t : ℝ≥0) :
    Lc (a.segment t) = ck a t := by rw [seg_part ha hl, Lc_part _ (cl_mem a t)]; rfl

theorem continuous_ck (a : Stage) : Continuous (ck a) := (continuous_cl a).mul continuous_const

theorem ck_lt {a : Stage} (ha : a ∈ GSt) {s t : ℝ≥0} (hst : s < t) (ht : (t : ℝ≥0∞) < a.life) :
    ck a s < ck a t := by
  have hl : 0 < a.life := zero_le.trans_lt ht
  have hL := Lc_pos ha hl
  refine mul_lt_mul_of_pos_right (lt_of_le_of_ne (cl_mono a hst.le) fun h => ?_) hL
  have h1 : a.segment s = a.segment t := by rw [seg_part ha hl, seg_part ha hl, h]
  exact hst.ne (seg_det ha ha ((ENNReal.coe_lt_coe.2 hst).trans ht) ht h1).1

theorem pre_eq {a : Stage} (ha : a ∈ GSt) (hl : 0 < a.life) {t : ℝ≥0} {ℓ : ℝ} (h : ck a t = ℓ) :
    ℓ ≤ Lc a.path ∧ pre ℓ a.path = a.segment t := by
  have hL := Lc_pos ha hl
  refine ⟨by rw [← h]; exact mul_le_of_le_one_left hL.le (cl_mem a t).2, ?_⟩
  unfold pre
  rw [seg_part ha hl, ← h, ck, mul_div_cancel_right₀ _ hL.ne']

/-! ### The stop -/

/-- The state read off a cut at a clock level. -/
def LamL (w : Word) (b ℓ : ℝ) : Curve → StageMarkov.St w.left.length w.right.length × (ℝ × ℝ) :=
  if h : 0 < ℓ then (exists_state_factor (clockStop_valid h) w b).choose else fun _ => default

theorem LamL_spec (w : Word) (b : ℝ) {ℓ : ℝ} (h : 0 < ℓ) :
    Measurable (LamL w b ℓ) ∧ ∀ a ∈ Gd, aliveHitE (clockStop ℓ) a < a.life →
      sI w b (aliveHitE (clockStop ℓ) a).toNNReal a = LamL w b ℓ ((clockStop ℓ).cut a.path) := by
  unfold LamL
  rw [dite_eq_left h]
  exact (exists_state_factor (clockStop_valid h) w b).choose_spec

/-- The stop at the first balanced level of the grid. -/
def balStop (w : Word) (b ε H L δ : ℝ) : PrefixStop :=
  gridStop δ fun j => {c | (LamL w b (lv δ j) c).2 ∈ GP ε H L}

theorem balStop_valid (w : Word) (b ε H L : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    (balStop w b ε H L δ).Valid :=
  gridStop_valid hδ fun j => (measurable_snd.comp (LamL_spec w b (lv_pos hδ j)).1)
    (isOpen_GP ε H L).measurableSet

/-- The state at a clock level is read off the segment. -/
theorem LamL_seg (w : Word) (b : ℝ) {ℓ : ℝ} (h : 0 < ℓ) {a : Stage} (ha : a ∈ Gd) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < a.life) (hck : ck a t = ℓ) : LamL w b ℓ (a.segment t) = sI w b t a := by
  have hg := Gd.gst ha
  obtain ⟨h1, h2⟩ := pre_eq hg (zero_le.trans_lt ht) hck
  have hcut : (clockStop ℓ).cut a.path = a.segment t := by rw [clockStop_cut h1]; exact h2
  have hT := aliveHitE_eq_of_cut (clockStop_valid h) hg.1 hg.2.1 hg.2.2 ht h1 hcut.symm
  have := (LamL_spec w b h).2 a ha (by rw [hT]; exact ht)
  rw [hT, ENNReal.toNNReal_coe, hcut] at this
  exact this.symm

/-- **Cuts are at balanced scales.** -/
theorem balStop_good {δ : ℝ} (hδ : 0 < δ) {a : Stage} (ha : a ∈ Gd) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < a.life) (hp : a.path ∈ (balStop w b ε H L δ).hits)
    (hseg : a.segment t = (balStop w b ε H L δ).cut a.path) :
    0 < t ∧ (sI w b t a).2 ∈ GP ε H L := by
  have hg := Gd.gst ha
  have hl : 0 < a.life := zero_le.trans_lt ht
  obtain ⟨j, hj⟩ := exists_first hp
  have hcut : (balStop w b ε H L δ).cut a.path = pre (lv δ j) a.path := cut_first hj
  have hck : ck a t = lv δ j := by
    rw [← Lc_seg hg hl, hseg, hcut]
    unfold pre
    have hL := Lc_pos hg hl
    rw [Lc_part _ ⟨(div_pos (lv_pos hδ j) hL).le, (div_le_one hL).2 hj.1.1⟩,
      div_mul_cancel₀ _ hL.ne']
  refine ⟨pos_iff_ne_zero.2 fun h0 => ?_, ?_⟩
  · subst h0
    rw [ck, cl_zero hg hl, zero_mul] at hck
    exact (lv_pos hδ j).ne hck
  · have h1 : (LamL w b (lv δ j) (pre (lv δ j) a.path)).2 ∈ GP ε H L := hj.1.2
    rw [← hcut, ← hseg, LamL_seg w b (lv_pos hδ j) ha ht hck] at h1
    exact h1

/-- **A balanced scale at a grid level is seen by the stop.** -/
theorem balStop_hit {δ : ℝ} (hδ : 0 < δ) {a : Stage} (ha : a ∈ Gd) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < a.life) {j : ℕ} (hck : ck a t = lv δ j)
    (hgood : (sI w b t a).2 ∈ GP ε H L) : aliveHitE (balStop w b ε H L δ) a < a.life := by
  have hg := Gd.gst ha
  have hl : 0 < a.life := zero_le.trans_lt ht
  have hL := Lc_pos hg hl
  obtain ⟨h1, h2⟩ := pre_eq hg hl hck
  have hp : a.path ∈ (balStop w b ε H L δ).hits := by
    refine ⟨j, h1, ?_⟩
    show (LamL w b (lv δ j) (pre (lv δ j) a.path)).2 ∈ GP ε H L
    rw [h2, LamL_seg w b (lv_pos hδ j) ha ht hck]
    exact hgood
  obtain ⟨i, hi⟩ := exists_first hp
  have hij : i ≤ j := by
    by_contra h
    exact hi.2 j (not_le.1 h) ⟨h1, by
      show (LamL w b (lv δ j) (pre (lv δ j) a.path)).2 ∈ GP ε H L
      rw [h2, LamL_seg w b (lv_pos hδ j) ha ht hck]
      exact hgood⟩
  have hle : lv δ i / Lc a.path ≤ cl a t := by
    rw [div_le_iff₀ hL]
    exact (lv_mono hδ hij).trans hck.symm.le
  obtain ⟨s, hs, hse⟩ := exists_cl hg hl (div_pos (lv_pos hδ i) hL).le hle
  have hsl : (s : ℝ≥0∞) < a.life := (ENNReal.coe_le_coe.2 hs).trans_lt ht
  have hseg : a.segment s = (balStop w b ε H L δ).cut a.path := by
    rw [seg_part hg hl, hse]; exact (cut_first hi).symm
  rw [aliveHitE_eq_of_cut (balStop_valid w b ε H L hδ) hg.1 hg.2.1 hg.2.2 hsl hp hseg]
  exact hsl

/-- **Fine grids see every balanced scale.** -/
theorem balStop_fine {a : Stage} (ha : a ∈ Gd) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life)
    (hgood : (sI w b t a).2 ∈ GP ε H L) :
    ∀ᶠ n : ℕ in atTop, aliveHitE (balStop w b ε H L ((1 / 2 : ℝ) ^ n)) a < a.life := by
  have hg := Gd.gst ha
  have hU : IsOpen {s : ℝ≥0 | (s : ℝ≥0∞) < a.life ∧ (sI w b s a).2 ∈ GP ε H L} :=
    (isOpen_lt ENNReal.continuous_coe continuous_const).inter
      ((isOpen_GP ε H L).preimage (continuous_gaps w b a))
  obtain ⟨t₂, ht₂, hsub⟩ : ∃ t₂ > t, Icc t t₂ ⊆
      {s : ℝ≥0 | (s : ℝ≥0∞) < a.life ∧ (sI w b s a).2 ∈ GP ε H L} := by
    have h1 := mem_nhdsGE_iff_exists_Icc_subset.1 (mem_nhdsWithin_of_mem_nhds
      (hU.mem_nhds (show t ∈ _ from ⟨ht, hgood⟩)) : _ ∈ 𝓝[≥] t)
    exact h1
  have hlt := ck_lt hg ht₂ (hsub ⟨ht₂.le, le_rfl⟩).1
  have hc0 : 0 ≤ ck a t := mul_nonneg (cl_mem a t).1 (Lc_nonneg _)
  have hev : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) ^ n < ck a t₂ - ck a t :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).eventually
      (gt_mem_nhds (sub_pos.2 hlt))
  filter_upwards [hev] with n hn
  set δ : ℝ := (1 / 2 : ℝ) ^ n with hδ
  have hδ0 : 0 < δ := by positivity
  set j : ℕ := ⌊ck a t / δ⌋₊ with hj
  have h1 : ck a t < lv δ j := by
    have := Nat.lt_floor_add_one (ck a t / δ)
    rw [div_lt_iff₀ hδ0] at this
    exact this
  have h2 : lv δ j ≤ ck a t₂ := by
    have h3 : (j : ℝ) * δ ≤ ck a t := by
      have := Nat.floor_le (div_nonneg hc0 hδ0.le)
      rwa [le_div_iff₀ hδ0] at this
    unfold lv
    linarith
  obtain ⟨s, hs, hse⟩ := intermediate_value_Icc ht₂.le (continuous_ck a).continuousOn
    ⟨h1.le, h2⟩
  exact balStop_hit hδ0 ha (hsub hs).1 hse (hsub hs).2

/-! ### The probability of missing the stop -/

/-- A balanced scale at a rational time. -/
def someGood (w : Word) (b ε H L : ℝ) : Set Stage :=
  ⋃ q : {q : ℚ // 0 < q}, {a | (sI w b (q : ℝ).toNNReal a).2 ∈ GP ε H L}

theorem measurableSet_someGood (w : Word) (b ε H L : ℝ) : MeasurableSet (someGood w b ε H L) :=
  MeasurableSet.iUnion fun _ => (measurable_snd.comp (measurable_sI_at w b measurable_const))
    (isOpen_GP ε H L).measurableSet

/-- **A valid stop with balanced cuts which is rarely missed.** -/
theorem exists_stop {k : ℝ} (hk : 0 < k) (hw : w.ordered) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ S : PrefixStop, S.Valid ∧ (∀ a ∈ Gd, ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → a.path ∈ S.hits →
        a.segment t = S.cut a.path → 0 < t ∧ (sI w b t a).2 ∈ GP ε H L) ∧
      stageLaw k w {a | a.life = ⊤ ∧ ¬ aliveHitE S a < a.life} ≤
        stageLaw k w ({a | a.life = ⊤} ∩ (someGood w b ε H L)ᶜ) + η := by
  have := isProbabilityMeasure_stageLaw' hk hw
  set μ := stageLaw k w with hμ
  have hδ : ∀ n : ℕ, (0 : ℝ) < (1 / 2) ^ n := fun n => by positivity
  set S : ℕ → PrefixStop := fun n => balStop w b ε H L ((1 / 2 : ℝ) ^ n) with hS
  have hSv : ∀ n, (S n).Valid := fun n => balStop_valid w b ε H L (hδ n)
  set A : ℕ → Set Stage := fun n =>
    {a | a.life = ⊤ ∧ ¬ aliveHitE (S n) a < a.life} ∩ someGood w b ε H L with hA
  have hlm : MeasurableSet {a : Stage | a.life = ⊤} :=
    PathMeasurable.measurable_life (measurableSet_singleton _)
  have hAm : ∀ n, MeasurableSet (A n) := fun n =>
    (hlm.inter (measurableSet_lt (measurable_aliveHitE (hSv n))
      PathMeasurable.measurable_life).compl).inter (measurableSet_someGood w b ε H L)
  have hlim : Tendsto (fun n => μ (A n)) atTop (𝓝 (μ ∅)) := by
    refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop
      MeasurableSet.empty hAm ?_
    filter_upwards [ae_Gd hk hw] with a ha
    by_cases h : a.life = ⊤ ∧ a ∈ someGood w b ε H L
    · obtain ⟨hl, hs⟩ := h
      obtain ⟨q, hq⟩ := mem_iUnion.1 hs
      have := balStop_fine ha (by rw [hl]; exact ENNReal.coe_lt_top) hq
      filter_upwards [this] with n hn
      exact iff_of_false (fun h => h.1.2 hn) (notMem_empty a)
    · exact Eventually.of_forall fun n =>
        iff_of_false (fun h' => h ⟨h'.1.1, h'.2⟩) (notMem_empty a)
  rw [measure_empty] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hη)).exists
  refine ⟨S n, hSv n, fun a ha t ht hp hseg => balStop_good (hδ n) ha ht hp hseg, ?_⟩
  refine (measure_mono (t := ({a | a.life = ⊤} ∩ (someGood w b ε H L)ᶜ) ∪ A n)
    fun a ha => ?_).trans ((measure_union_le _ _).trans (add_le_add le_rfl hn.le))
  by_cases h : a ∈ someGood w b ε H L
  · exact Or.inr ⟨ha, h⟩
  · exact Or.inl ⟨ha.1, h⟩

end IGBlueprint.Lib.N10_6Fin
