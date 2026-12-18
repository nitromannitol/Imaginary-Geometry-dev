import IGBlueprint.Laws

/-!
# Node 24.4: mixing from a generating π-system

IG.tex 10203-10209 ends with "these tests span ... hence dense in joint `L²`": factorization of
correlations on a generating class gives mixing on every pair of measurable events. This file
proves the measure-theoretic step for events:

* `mixing_of_isPiSystem`: if `T` is measurable and preserves the probability `P`, and
  `P (A ∩ T^[n]⁻¹ B) → P A · P B` for `A, B` in a π-system generating the σ-field, then the same
  holds for all measurable `A, B`. The conclusion is the body of `IGBlueprint.Mixing`
  (S24Order.lean), so `exact mixing_of_isPiSystem ...` closes `Mixing P T`.

The extension is by the π-λ theorem twice. Complements are exact. Countable disjoint unions use
the uniform bound `P (C ∩ T^[n]⁻¹ (U \ F)) ≤ P (U \ F)` (invariance), which is uniform in `n`
(`tendsto_of_approx`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N24_4

/-- **Uniform approximation.** If `a_k n → L_k`, `L_k → L` and `|a n - a_k n| ≤ e_k → 0`
uniformly in `n`, then `a n → L`. -/
theorem tendsto_of_approx {a : ℕ → ℝ} {ak : ℕ → ℕ → ℝ} {L : ℝ} {Lk : ℕ → ℝ} {e : ℕ → ℝ}
    (hk : ∀ k, Tendsto (ak k) atTop (𝓝 (Lk k))) (hL : Tendsto Lk atTop (𝓝 L))
    (he : Tendsto e atTop (𝓝 0)) (hb : ∀ k n, |a n - ak k n| ≤ e k) :
    Tendsto a atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h1 : ∀ᶠ k in atTop, e k < ε / 3 := he.eventually (gt_mem_nhds (by linarith))
  have h2 : ∀ᶠ k in atTop, dist (Lk k) L < ε / 3 :=
    (Metric.tendsto_nhds.1 hL) (ε / 3) (by linarith)
  obtain ⟨k, hk1, hk2⟩ := (h1.and h2).exists
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hk k) (ε / 3) (by linarith)
  refine ⟨N, fun n hn => ?_⟩
  have h3 := hN n hn
  rw [Real.dist_eq] at h3 hk2 ⊢
  have h4 := hb k n
  have t1 := abs_sub_le (a n) (ak k n) L
  have t2 := abs_sub_le (ak k n) (Lk k) L
  linarith

variable {Ω : Type} {m' : MeasurableSpace Ω} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : Ω → Ω}

/-- The iterates preserve `P`. -/
theorem map_iterate (hT : Measurable T) (hP : P.map T = P) (n : ℕ) : P.map (T^[n]) = P := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ, ← Measure.map_map (hT.iterate n) hT, hP, ih]

theorem real_preimage_iterate (hT : Measurable T) (hP : P.map T = P) (n : ℕ) {X : Set Ω}
    (hX : MeasurableSet X) : P.real (T^[n] ⁻¹' X) = P.real X := by
  rw [measureReal_def, measureReal_def, ← Measure.map_apply (hT.iterate n) hX,
    map_iterate hT hP n]

/-- The finite partial unions. -/
def part (f : ℕ → Set Ω) (k : ℕ) : Set Ω := ⋃ i ∈ Finset.range k, f i

theorem part_succ (f : ℕ → Set Ω) (k : ℕ) : part f (k + 1) = f k ∪ part f k := by
  unfold part
  rw [Finset.range_add_one, Finset.set_biUnion_insert]

theorem measurableSet_part {f : ℕ → Set Ω} (hf : ∀ i, MeasurableSet (f i)) (k : ℕ) :
    MeasurableSet (part f k) :=
  Finset.measurableSet_biUnion _ fun i _ => hf i

theorem disjoint_part {f : ℕ → Set Ω} (hd : Pairwise (Function.onFun Disjoint f)) (k : ℕ) :
    Disjoint (f k) (part f k) := by
  unfold part
  refine Set.disjoint_iUnion_right.2 fun i => Set.disjoint_iUnion_right.2 fun hi => ?_
  exact hd (Finset.mem_range.1 hi).ne'

theorem part_subset (f : ℕ → Set Ω) (k : ℕ) : part f k ⊆ ⋃ i, f i :=
  Set.iUnion₂_subset fun i _ => Set.subset_iUnion f i

theorem tendsto_real_part {f : ℕ → Set Ω} (hf : ∀ i, MeasurableSet (f i)) :
    Tendsto (fun k => P.real (part f k)) atTop (𝓝 (P.real (⋃ i, f i))) := by
  have hmono : Monotone (part f) := fun j k hjk =>
    Set.biUnion_subset_biUnion_left (by
      intro i hi
      exact Finset.mem_coe.2 (Finset.mem_range.2
        (lt_of_lt_of_le (Finset.mem_range.1 (Finset.mem_coe.1 hi)) hjk)))
  have hU : ⋃ k, part f k = ⋃ i, f i := by
    refine Set.Subset.antisymm (Set.iUnion_subset fun k => part_subset f k) ?_
    refine Set.iUnion_subset fun i => ?_
    intro x hx
    refine Set.mem_iUnion.2 ⟨i + 1, ?_⟩
    unfold part
    exact Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_self i))) hx
  have h := tendsto_measure_iUnion_atTop (μ := P) hmono
  rw [hU] at h
  exact (ENNReal.tendsto_toReal (measure_ne_top P _)).comp h

/-- The tail of the partial unions. -/
theorem tendsto_real_diff_part {f : ℕ → Set Ω} (hf : ∀ i, MeasurableSet (f i)) :
    Tendsto (fun k => P.real ((⋃ i, f i) \ part f k)) atTop (𝓝 0) := by
  have e : ∀ k, P.real ((⋃ i, f i) \ part f k) = P.real (⋃ i, f i) - P.real (part f k) :=
    fun k => measureReal_diff (part_subset f k) (measurableSet_part hf k)
  simp_rw [e]
  have := (tendsto_const_nhds (x := P.real (⋃ i, f i))).sub (tendsto_real_part (P := P) hf)
  simpa using this

/-- The correlation sequence. -/
def corr (P : Measure Ω) (T : Ω → Ω) (A B : Set Ω) (n : ℕ) : ℝ := P.real (A ∩ T^[n] ⁻¹' B)

/-- **Countable disjoint unions in the second slot.** -/
theorem mix_iUnion_right (hT : Measurable T) (hP : P.map T = P) {A : Set Ω}
    (hA : MeasurableSet A) {f : ℕ → Set Ω} (hd : Pairwise (Function.onFun Disjoint f))
    (hf : ∀ i, MeasurableSet (f i))
    (ih : ∀ i, Tendsto (corr P T A (f i)) atTop (𝓝 (P.real A * P.real (f i)))) :
    Tendsto (corr P T A (⋃ i, f i)) atTop (𝓝 (P.real A * P.real (⋃ i, f i))) := by
  have hpre : ∀ n (X : Set Ω), MeasurableSet X → MeasurableSet (T^[n] ⁻¹' X) :=
    fun n X hX => (hT.iterate n) hX
  have hk : ∀ k, Tendsto (corr P T A (part f k)) atTop (𝓝 (P.real A * P.real (part f k))) := by
    intro k
    induction k with
    | zero =>
      have h0 : corr P T A (part f 0) = fun _ => (0 : ℝ) := funext fun n => by simp [corr, part]
      have h1 : P.real (part f 0) = 0 := by simp [part]
      rw [h0, h1, mul_zero]
      exact tendsto_const_nhds
    | succ k ihk =>
      have hdk := disjoint_part hd k
      have e1 : ∀ n, corr P T A (part f (k + 1)) n =
          corr P T A (f k) n + corr P T A (part f k) n := by
        intro n
        simp only [corr]
        rw [part_succ, Set.preimage_union, Set.inter_union_distrib_left]
        refine measureReal_union ?_ (hA.inter (hpre n _ (measurableSet_part hf k)))
        exact (hdk.preimage _).mono Set.inter_subset_right Set.inter_subset_right
      have e2 : P.real (part f (k + 1)) = P.real (f k) + P.real (part f k) := by
        rw [part_succ]
        exact measureReal_union hdk (measurableSet_part hf k)
      rw [show corr P T A (part f (k + 1)) =
        fun n => corr P T A (f k) n + corr P T A (part f k) n from funext e1]
      rw [e2, mul_add]
      exact (ih k).add ihk
  refine tendsto_of_approx hk ((tendsto_real_part (P := P) hf).const_mul (P.real A))
    (tendsto_real_diff_part (P := P) hf) fun k n => ?_
  simp only [corr]
  have hsub : A ∩ T^[n] ⁻¹' part f k ⊆ A ∩ T^[n] ⁻¹' ⋃ i, f i :=
    Set.inter_subset_inter_right _ (Set.preimage_mono (part_subset f k))
  have hm : MeasurableSet (A ∩ T^[n] ⁻¹' part f k) :=
    hA.inter (hpre n _ (measurableSet_part hf k))
  have hdiff : P.real (A ∩ T^[n] ⁻¹' ⋃ i, f i) - P.real (A ∩ T^[n] ⁻¹' part f k) ≤
      P.real ((⋃ i, f i) \ part f k) := by
    rw [← measureReal_diff hsub hm]
    calc P.real ((A ∩ T^[n] ⁻¹' ⋃ i, f i) \ (A ∩ T^[n] ⁻¹' part f k))
        ≤ P.real (T^[n] ⁻¹' ((⋃ i, f i) \ part f k)) := by
          refine measureReal_mono ?_
          intro x hx
          exact ⟨hx.1.2, fun h => hx.2 ⟨hx.1.1, h⟩⟩
      _ = P.real ((⋃ i, f i) \ part f k) :=
          real_preimage_iterate hT hP n
            ((MeasurableSet.iUnion hf).diff (measurableSet_part hf k))
  have hle : P.real (A ∩ T^[n] ⁻¹' part f k) ≤ P.real (A ∩ T^[n] ⁻¹' ⋃ i, f i) :=
    measureReal_mono hsub
  rw [abs_of_nonneg (by linarith)]
  exact hdiff

/-- **Countable disjoint unions in the first slot.** -/
theorem mix_iUnion_left (hT : Measurable T) {B : Set Ω} (hB : MeasurableSet B)
    {f : ℕ → Set Ω} (hd : Pairwise (Function.onFun Disjoint f)) (hf : ∀ i, MeasurableSet (f i))
    (ih : ∀ i, Tendsto (corr P T (f i) B) atTop (𝓝 (P.real (f i) * P.real B))) :
    Tendsto (corr P T (⋃ i, f i) B) atTop (𝓝 (P.real (⋃ i, f i) * P.real B)) := by
  have hpre : ∀ n, MeasurableSet (T^[n] ⁻¹' B) := fun n => (hT.iterate n) hB
  have hk : ∀ k, Tendsto (corr P T (part f k) B) atTop (𝓝 (P.real (part f k) * P.real B)) := by
    intro k
    induction k with
    | zero =>
      have h0 : corr P T (part f 0) B = fun _ => (0 : ℝ) := funext fun n => by simp [corr, part]
      have h1 : P.real (part f 0) = 0 := by simp [part]
      rw [h0, h1, zero_mul]
      exact tendsto_const_nhds
    | succ k ihk =>
      have hdk := disjoint_part hd k
      have e1 : ∀ n, corr P T (part f (k + 1)) B n =
          corr P T (f k) B n + corr P T (part f k) B n := by
        intro n
        simp only [corr]
        rw [part_succ, Set.union_inter_distrib_right]
        refine measureReal_union ?_ ((measurableSet_part hf k).inter (hpre n))
        exact hdk.mono Set.inter_subset_left Set.inter_subset_left
      have e2 : P.real (part f (k + 1)) = P.real (f k) + P.real (part f k) := by
        rw [part_succ]
        exact measureReal_union hdk (measurableSet_part hf k)
      rw [show corr P T (part f (k + 1)) B =
        fun n => corr P T (f k) B n + corr P T (part f k) B n from funext e1]
      rw [e2, add_mul]
      exact (ih k).add ihk
  refine tendsto_of_approx hk ((tendsto_real_part (P := P) hf).mul_const (P.real B))
    (tendsto_real_diff_part (P := P) hf) fun k n => ?_
  simp only [corr]
  have hsub : part f k ∩ T^[n] ⁻¹' B ⊆ (⋃ i, f i) ∩ T^[n] ⁻¹' B :=
    Set.inter_subset_inter_left _ (part_subset f k)
  have hm : MeasurableSet (part f k ∩ T^[n] ⁻¹' B) := (measurableSet_part hf k).inter (hpre n)
  have hdiff : P.real ((⋃ i, f i) ∩ T^[n] ⁻¹' B) - P.real (part f k ∩ T^[n] ⁻¹' B) ≤
      P.real ((⋃ i, f i) \ part f k) := by
    rw [← measureReal_diff hsub hm]
    refine measureReal_mono ?_
    intro x hx
    exact ⟨hx.1.1, fun h => hx.2 ⟨h, hx.1.2⟩⟩
  have hle : P.real (part f k ∩ T^[n] ⁻¹' B) ≤ P.real ((⋃ i, f i) ∩ T^[n] ⁻¹' B) :=
    measureReal_mono hsub
  rw [abs_of_nonneg (by linarith)]
  exact hdiff

/-- Extend the moving event over a smaller observation sigma field. -/
theorem extend_right (hT : Measurable T) (hP : P.map T = P)
    (hle : m' ≤ m) {S : Set (Set Ω)}
    (hgen : m' = MeasurableSpace.generateFrom S) (hpi : IsPiSystem S)
    {A : Set Ω} (hAm : MeasurableSet A)
    (hmix : ∀ B ∈ S, Tendsto (corr P T A B) atTop (𝓝 (P.real A * P.real B)))
    {B : Set Ω} (hB : MeasurableSet[m'] B) : Tendsto (corr P T A B) atTop (𝓝 (P.real A * P.real B)) := by
  have hpre : ∀ n (X : Set Ω), MeasurableSet X → MeasurableSet (T^[n] ⁻¹' X) :=
    fun n X hX => (hT.iterate n) hX
  induction B, hB using MeasurableSpace.induction_on_inter (show m' = _ from hgen) hpi with
  | empty =>
    have h0 : corr P T A ∅ = fun _ => (0 : ℝ) := funext fun n => by simp [corr]
    rw [h0, measureReal_empty, mul_zero]
    exact tendsto_const_nhds
  | basic t ht => exact hmix t ht
  | compl t htm iht =>
    have htm := hle _ htm
    have e : ∀ n, corr P T A tᶜ n = P.real A - corr P T A t n := by
      intro n
      simp only [corr]
      rw [Set.preimage_compl, ← Set.diff_eq, ← measureReal_diff Set.inter_subset_left
        (hAm.inter (hpre n t htm))]
      congr 1
      ext x
      simp only [Set.mem_diff, Set.mem_inter_iff]
      tauto
    rw [show corr P T A tᶜ = fun n => P.real A - corr P T A t n from funext e]
    rw [probReal_compl_eq_one_sub htm]
    have := (tendsto_const_nhds (x := P.real A)).sub iht
    convert this using 2
    ring
  | iUnion f hfd hfm ihf => exact mix_iUnion_right hT hP hAm hfd (fun i => hle _ (hfm i)) ihf

/-- Extend the fixed event over a smaller observation sigma field. -/
theorem extend_left (hT : Measurable T) (hP : P.map T = P)
    (hle : m' ≤ m) {S : Set (Set Ω)}
    (hgen : m' = MeasurableSpace.generateFrom S) (hpi : IsPiSystem S)
    {B : Set Ω} (hB : MeasurableSet B)
    (hmix : ∀ A ∈ S, Tendsto (corr P T A B) atTop (𝓝 (P.real A * P.real B)))
    {A : Set Ω} (hA : MeasurableSet[m'] A) : Tendsto (fun n : ℕ => P.real (A ∩ (T^[n]) ⁻¹' B)) atTop (𝓝 (P.real A * P.real B)) := by
  have hpre : ∀ n (X : Set Ω), MeasurableSet X → MeasurableSet (T^[n] ⁻¹' X) :=
    fun n X hX => (hT.iterate n) hX
  induction A, hA using MeasurableSpace.induction_on_inter (show m' = _ from hgen) hpi with
  | empty =>
    simp only [Set.empty_inter, measureReal_empty, zero_mul]
    exact tendsto_const_nhds
  | basic t ht => exact hmix t ht
  | compl t htm iht =>
    have htm := hle _ htm
    have e : ∀ n, P.real (tᶜ ∩ T^[n] ⁻¹' B) = P.real B - P.real (t ∩ T^[n] ⁻¹' B) := by
      intro n
      rw [← real_preimage_iterate hT hP n hB, ← measureReal_diff Set.inter_subset_right
        (htm.inter (hpre n B hB))]
      congr 1
      ext x
      simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_diff, Set.mem_preimage]
      tauto
    simp_rw [e]
    rw [probReal_compl_eq_one_sub htm]
    have := (tendsto_const_nhds (x := P.real B)).sub iht
    convert this using 2
    ring
  | iUnion f hfd hfm ihf => exact mix_iUnion_left hT hB hfd (fun i => hle _ (hfm i)) ihf

/-- **Mixing from a generating π-system.** The conclusion is the body of `IGBlueprint.Mixing`. -/
theorem mixing_of_isPiSystem (hT : Measurable T) (hP : P.map T = P) {S : Set (Set Ω)}
    (hgen : m = MeasurableSpace.generateFrom S) (hpi : IsPiSystem S)
    (hmix : ∀ A ∈ S, ∀ B ∈ S,
      Tendsto (fun n : ℕ => P.real (A ∩ (T^[n]) ⁻¹' B)) atTop (𝓝 (P.real A * P.real B))) :
    HasLawOn P T P ∧ ∀ A B : Set Ω, MeasurableSet A → MeasurableSet B →
      Tendsto (fun n : ℕ => P.real (A ∩ (T^[n]) ⁻¹' B)) atTop (𝓝 (P.real A * P.real B)) := by
  refine ⟨⟨hT.aemeasurable, hP⟩, ?_⟩
  intro A B hA hB
  refine extend_left hT hP le_rfl hgen hpi hB (fun C hC => ?_) hA
  have hCm : MeasurableSet C := by
    rw [hgen]
    exact MeasurableSpace.measurableSet_generateFrom hC
  exact extend_right hT hP le_rfl hgen hpi hCm (hmix C hC) hB

end IGBlueprint.Lib.N24_4
