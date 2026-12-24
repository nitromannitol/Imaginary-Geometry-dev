import IGBlueprint.Windows
import LQGMetric.Field.StandardBorelExt

/-!
# Windows form a standard Borel space

The σ-algebra of windows is the Effros σ-algebra of their closed complements. A window is coded by the distances from
a dense sequence to its complement.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric TopologicalSpace
open scoped NNReal ENNReal Classical

namespace IGBlueprint.PrintedIV

/-- The distances from the dense sequence to the complement of the window. -/
def windowCode (V : Window) (n : ℕ) : ℝ≥0∞ := infEDist (denseSeq ℂ n) (points V)ᶜ

lemma windowCode_lt_iff (V : Window) (n : ℕ) (r : ℝ≥0∞) :
    windowCode V n < r ↔ (eball (denseSeq ℂ n) r \ points V).Nonempty := by
  rw [windowCode, infEDist_lt_iff]
  constructor
  · rintro ⟨y, hy, h⟩
    exact ⟨y, by rwa [Metric.mem_eball, edist_comm], hy⟩
  · rintro ⟨y, h, hy⟩
    exact ⟨y, hy, by rwa [edist_comm, ← Metric.mem_eball]⟩

lemma measurable_windowCode : Measurable windowCode := by
  refine measurable_pi_iff.2 fun n => measurable_of_Iio fun r => ?_
  have e : (fun V => windowCode V n) ⁻¹' Iio r =
      {V : Window | (eball (denseSeq ℂ n) r \ points V).Nonempty} := by
    ext V
    exact windowCode_lt_iff V n r
  rw [e]
  exact MeasurableSpace.measurableSet_generateFrom ⟨_, isOpen_eball, rfl⟩

lemma windowSigma_le_comap : windowSigma ≤ MeasurableSpace.comap windowCode MeasurableSpace.pi := by
  refine MeasurableSpace.generateFrom_le ?_
  rintro _ ⟨O, hO, rfl⟩
  have e : {V : Window | (O \ points V).Nonempty} =
      ⋃ n : ℕ, ⋃ r : ℚ, ⋃ _ : eball (denseSeq ℂ n) (ENNReal.ofReal r) ⊆ O,
        {V : Window | windowCode V n < ENNReal.ofReal r} := by
    ext V
    simp only [mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨x, hxO, hxV⟩
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hO x hxO
      obtain ⟨n, hn⟩ := (denseRange_denseSeq ℂ).exists_dist_lt x (show 0 < δ / 3 by positivity)
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show δ / 3 < δ / 2 by linarith)
      have hr0 : (0 : ℝ) < r := (show (0 : ℝ) < δ / 3 by positivity).trans hr1
      refine ⟨n, r, ?_, ?_⟩
      · rw [Metric.eball_ofReal]
        intro y hy
        refine hball ?_
        rw [mem_ball] at hy ⊢
        have h1 := dist_triangle y (denseSeq ℂ n) x
        rw [dist_comm (denseSeq ℂ n) x] at h1
        linarith
      · refine (windowCode_lt_iff V n _).2 ⟨x, ?_, hxV⟩
        rw [Metric.eball_ofReal, mem_ball]
        exact hn.trans hr1
    · rintro ⟨n, r, hsub, h⟩
      obtain ⟨y, hy, hyV⟩ := (windowCode_lt_iff V n _).1 h
      exact ⟨y, hsub hy, hyV⟩
  rw [e]
  refine @MeasurableSet.iUnion _ _ (MeasurableSpace.comap windowCode MeasurableSpace.pi) _ _ fun n =>
    @MeasurableSet.iUnion _ _ (MeasurableSpace.comap windowCode MeasurableSpace.pi) _ _ fun r =>
      @MeasurableSet.iUnion _ _ (MeasurableSpace.comap windowCode MeasurableSpace.pi) _ _ fun _ => ?_
  exact ⟨{f | f n < ENNReal.ofReal r}, measurableSet_lt (measurable_pi_apply n) measurable_const, rfl⟩

lemma injective_windowCode : Function.Injective windowCode := by
  intro V W h
  have e : (fun x => infEDist x (points V)ᶜ) = fun x => infEDist x (points W)ᶜ :=
    (denseRange_denseSeq ℂ).equalizer continuous_infEDist continuous_infEDist (funext (congrFun h))
  have hc : ∀ X : Window, IsClosed (points X)ᶜ := fun X => X.isOpen.isClosed_compl
  have : (points V)ᶜ = (points W)ᶜ := by
    ext x
    rw [mem_iff_infEDist_zero_of_closed (hc V), mem_iff_infEDist_zero_of_closed (hc W), congrFun e x]
  exact SetLike.coe_injective (compl_inj_iff.1 this)

/-- The codes: either no complement, or the values of a distance function. -/
def windowCodes : Set (ℕ → ℝ≥0∞) :=
  {f | ∀ n, f n = ⊤} ∪
    {f | (∀ n, f n ≠ ⊤) ∧ (∀ n m, f n ≤ f m + edist (denseSeq ℂ n) (denseSeq ℂ m)) ∧
      ∀ n k : ℕ, ∃ m, f m < 2⁻¹ ^ k ∧ edist (denseSeq ℂ n) (denseSeq ℂ m) < f n + 2⁻¹ ^ k}

lemma measurableSet_windowCodes : MeasurableSet windowCodes := by
  have h1 : MeasurableSet {f : ℕ → ℝ≥0∞ | ∀ n, f n = ⊤} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun n => measurableSet_eq_fun (measurable_pi_apply n) measurable_const
  have h2 : MeasurableSet {f : ℕ → ℝ≥0∞ | ∀ n, f n ≠ ⊤} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun n =>
      (measurableSet_eq_fun (measurable_pi_apply n) measurable_const).compl
  have h3 : MeasurableSet {f : ℕ → ℝ≥0∞ |
      ∀ n m, f n ≤ f m + edist (denseSeq ℂ n) (denseSeq ℂ m)} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun m =>
      measurableSet_le (measurable_pi_apply n) ((measurable_pi_apply m).add_const _)
  have h4 : MeasurableSet {f : ℕ → ℝ≥0∞ | ∀ n k : ℕ, ∃ m, f m < 2⁻¹ ^ k ∧
      edist (denseSeq ℂ n) (denseSeq ℂ m) < f n + 2⁻¹ ^ k} := by
    simp only [Set.ofPred_forall, Set.ofPred_exists]
    exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun k => MeasurableSet.iUnion fun m =>
      (measurableSet_lt (measurable_pi_apply m) measurable_const).inter
        (measurableSet_lt measurable_const ((measurable_pi_apply n).add_const _))
  exact h1.union (h2.inter (h3.inter h4))

lemma windowCode_mem (V : Window) : windowCode V ∈ windowCodes := by
  rcases (points V)ᶜ.eq_empty_or_nonempty with h | h
  · exact Or.inl fun n => by rw [windowCode, h, infEDist_empty]
  refine Or.inr ⟨fun n => infEDist_ne_top h, fun n m => infEDist_le_infEDist_add_edist, fun n k => ?_⟩
  have hk : (2⁻¹ : ℝ≥0∞) ^ (k+1) ≠ 0 := pow_ne_zero _ (ENNReal.inv_ne_zero.2 (by simp))
  have h2 : (2⁻¹ : ℝ≥0∞) ^ (k+1) + 2⁻¹ ^ (k+1) = 2⁻¹ ^ k := by
    rw [pow_succ, ← mul_add, ENNReal.inv_two_add_inv_two, mul_one]
  obtain ⟨y, hy, hd⟩ := infEDist_lt_iff.1
    (ENNReal.lt_add_right (infEDist_ne_top (x := denseSeq ℂ n) h) hk)
  obtain ⟨m, hm⟩ := (denseRange_denseSeq ℂ).exists_mem_open
    (isOpen_eball (x := y) (r := 2⁻¹ ^ (k+1))) ⟨y, Metric.mem_eball_self (pos_iff_ne_zero.2 hk)⟩
  refine ⟨m, ?_, ?_⟩
  · calc windowCode V m ≤ edist (denseSeq ℂ m) y := infEDist_le_edist_of_mem hy
      _ < 2⁻¹ ^ (k+1) := hm
      _ ≤ 2⁻¹ ^ k := by rw [← h2]; exact le_self_add
  · calc edist (denseSeq ℂ n) (denseSeq ℂ m)
        ≤ edist (denseSeq ℂ n) y + edist y (denseSeq ℂ m) := edist_triangle _ _ _
      _ < (infEDist (denseSeq ℂ n) (points V)ᶜ + 2⁻¹ ^ (k+1)) + 2⁻¹ ^ (k+1) :=
          ENNReal.add_lt_add hd (show edist y (denseSeq ℂ m) < 2⁻¹ ^ (k+1) by rwa [edist_comm])
      _ = windowCode V n + 2⁻¹ ^ k := by rw [add_assoc, h2, windowCode]

lemma mem_range_of_mem_windowCodes {f : ℕ → ℝ≥0∞} (hf : f ∈ windowCodes) : f ∈ range windowCode := by
  rcases hf with htop | ⟨hfin, hlip, happ⟩
  · refine ⟨⊤, funext fun n => ?_⟩
    have : (points (⊤ : Window))ᶜ = ∅ := compl_empty_iff.2 rfl
    rw [windowCode, this, infEDist_empty, htop n]
  set F : ℂ → ℝ≥0∞ := fun x => ⨅ m, f m + edist x (denseSeq ℂ m) with hF
  have hFlip : ∀ x y, F x ≤ F y + edist x y := by
    intro x y
    simp only [hF, ENNReal.iInf_add]
    refine iInf_mono fun m => ?_
    rw [add_assoc, add_comm (edist y _)]
    gcongr
    exact edist_triangle x y _
  have hFq : ∀ n, F (denseSeq ℂ n) = f n := fun n =>
    le_antisymm (iInf_le_of_le n (by rw [edist_self, add_zero])) (le_iInf fun m => hlip n m)
  have hFc : Continuous F :=
    continuous_of_le_add_edist 1 (by simp) fun x y => by rw [one_mul]; exact hFlip x y
  set A : Set ℂ := {x | F x = 0} with hA
  have hAc : IsClosed A := isClosed_eq hFc continuous_const
  refine ⟨⟨Aᶜ, hAc.isOpen_compl⟩, funext fun n => ?_⟩
  have e : (points (⟨Aᶜ, hAc.isOpen_compl⟩ : Window))ᶜ = A := compl_compl A
  rw [windowCode, e]
  refine le_antisymm ?_ (le_infEDist.2 fun y hy => ?_)
  swap
  · have := hFlip (denseSeq ℂ n) y
    rwa [hFq, show F y = 0 from hy, zero_add] at this
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have h2 : (2⁻¹ : ℝ≥0∞) < 1 := ENNReal.inv_lt_one.2 (by norm_num)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, 5 * (2⁻¹ : ℝ≥0∞) ^ k < ε := by
    have h := ENNReal.Tendsto.const_mul (a := 5) (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one h2)
      (Or.inr (by norm_num))
    rw [mul_zero] at h
    exact (h.eventually (gt_mem_nhds (by exact_mod_cast hε))).exists
  choose next hnext1 hnext2 using happ
  set s : ℕ → ℕ := fun j => Nat.rec (next n k) (fun j i => next i (k + j + 1)) j with hs
  have hsf : ∀ j, f (s j) < 2⁻¹ ^ (k + j) := by
    intro j
    cases j with
    | zero => exact hnext1 n k
    | succ j => exact hnext1 (s j) (k + j + 1)
  have hstep : ∀ j, edist (denseSeq ℂ (s j)) (denseSeq ℂ (s (j+1))) ≤ (2 * 2⁻¹ ^ k) * 2⁻¹ ^ j := by
    intro j
    refine (hnext2 (s j) (k + j + 1)).le.trans ?_
    rw [mul_assoc, ← pow_add, two_mul]
    exact add_le_add (hsf j).le (pow_le_pow_of_le_one zero_le h2.le (by omega))
  have hC : (2 * 2⁻¹ ^ k : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top (by simp))
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_edist_le_geometric _ _ h2 hC hstep)
  have hyA : y ∈ A := by
    have hlim : Tendsto (fun j => F (denseSeq ℂ (s j))) atTop (𝓝 (F y)) := (hFc.tendsto y).comp hy
    have h0 : Tendsto (fun j => F (denseSeq ℂ (s j))) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one h2) (fun _ => zero_le) fun j => ?_
      show F _ ≤ 2⁻¹ ^ j
      rw [hFq]
      exact (hsf j).le.trans (pow_le_pow_of_le_one zero_le h2.le (by omega))
    exact tendsto_nhds_unique hlim h0
  have htail := edist_le_of_edist_le_geometric_of_tendsto₀ _ _ hstep hy
  have h4 : (2 * 2⁻¹ ^ k : ℝ≥0∞) / (1 - 2⁻¹) = 4 * 2⁻¹ ^ k := by
    rw [ENNReal.one_sub_inv_two, div_eq_mul_inv, inv_inv, mul_right_comm]
    norm_num
  calc infEDist (denseSeq ℂ n) A ≤ edist (denseSeq ℂ n) y := infEDist_le_edist_of_mem hyA
    _ ≤ edist (denseSeq ℂ n) (denseSeq ℂ (s 0)) + edist (denseSeq ℂ (s 0)) y := edist_triangle _ _ _
    _ ≤ (f n + 2⁻¹ ^ k) + 4 * 2⁻¹ ^ k := add_le_add (hnext2 n k).le (htail.trans h4.le)
    _ = f n + 5 * 2⁻¹ ^ k := by ring
    _ ≤ f n + ε := by gcongr

lemma range_windowCode : range windowCode = windowCodes :=
  Subset.antisymm (range_subset_iff.2 windowCode_mem) fun _ h => mem_range_of_mem_windowCodes h

lemma measurableEmbedding_windowCode : MeasurableEmbedding windowCode where
  injective := injective_windowCode
  measurable := measurable_windowCode
  measurableSet_image' := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := windowSigma_le_comap _ hs
    rw [image_preimage_eq_inter_range, range_windowCode]
    exact ht.inter measurableSet_windowCodes

instance standardBorelSpace_window : StandardBorelSpace Window := by
  have h : MeasurableSet (range windowCode) := range_windowCode ▸ measurableSet_windowCodes
  have := h.standardBorel
  exact LQGMetric.standardBorelSpace_of_measurableEquiv measurableEmbedding_windowCode.equivRange

end IGBlueprint.PrintedIV
