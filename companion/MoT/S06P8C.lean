import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.Basic

/-!
# 6.P8, part C: completion of a list of random length by an independent sequence (09-marks 280 to 289), abstract form

`e k` is the event that the list has a `k`-th entry, `m k` this entry. If, given the information `A` and the entries before, the `k`-th entry (where it exists) has the
law `q`, then the list, completed by an independent sequence with law `q^ℕ` from its beginning, has the law `q^ℕ` and is independent of `A`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical

namespace MoT.S06P8

variable {Ω Y F : Type*}

/-- The number of entries with index below `k`. -/
def len (e : ℕ → Set Ω) (k : ℕ) (ω : Ω) : ℕ := Nat.count (fun i => ω ∈ e i) k

/-- The completed list. -/
def comp (e : ℕ → Set Ω) (m : ℕ → Ω → F) (c : ℕ → Y → F) (k : ℕ) (p : Ω × Y) : F :=
  if p.1 ∈ e k then m k p.1 else c (k - len e k p.1) p.2

variable {e : ℕ → Set Ω} {m : ℕ → Ω → F} {c : ℕ → Y → F}

theorem count_lt (N k : ℕ) (h : N ≤ k) : Nat.count (fun i => i < N) k = N := by
  induction k, h using Nat.le_induction with
  | base => exact Nat.count_iff_forall.2 fun _ h => h
  | succ k hk ih => rw [Nat.count_succ, ih, ite_eq_right (not_lt.2 hk), add_zero]

/-- The place at which the list stops. -/
theorem exists_len (ha : Antitone e) {ω : Ω} {k : ℕ} (h : ω ∉ e k) :
    ∃ N ≤ k, (∀ i, ω ∈ e i ↔ i < N) ∧ ∀ i, N ≤ i → len e i ω = N := by
  have hex : ∃ i, ω ∉ e i := ⟨k, h⟩
  obtain ⟨N, hN, h1⟩ : ∃ N ≤ k, ∀ i, ω ∈ e i ↔ i < N := ⟨Nat.find hex, Nat.find_min' hex h, fun i =>
    ⟨fun hi => not_le.1 fun hle => Nat.find_spec hex (ha hle hi), fun hi => not_not.1 (Nat.find_min hex hi)⟩⟩
  refine ⟨N, hN, h1, fun i hi => ?_⟩
  unfold len
  have h2 : (fun i => ω ∈ e i) = fun i => i < N := funext fun i => propext (h1 i)
  convert count_lt N i hi using 1
  congr 1

variable [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace F]

theorem measurable_len (he : ∀ k, MeasurableSet (e k)) (k : ℕ) : Measurable (len e k) := by
  induction k with
  | zero =>
    have : len e 0 = fun _ => 0 := funext fun _ => Nat.count_zero _
    rw [this]; exact measurable_const
  | succ k ih =>
    have : len e (k + 1) = fun ω => len e k ω + if ω ∈ e k then 1 else 0 := funext fun ω => Nat.count_succ _ _
    rw [this]
    exact ih.add (Measurable.ite (he k) measurable_const measurable_const)

theorem measurable_comp (he : ∀ k, MeasurableSet (e k)) (hm : ∀ k, Measurable (m k)) (hc : ∀ k, Measurable (c k)) (k : ℕ) :
    Measurable (comp e m c k) := by
  have h1 : Measurable fun q : Y × ℕ => c q.2 q.1 := measurable_from_prod_countable_left fun n => hc n
  have h2 : Measurable fun p : Ω × Y => (p.2, k - len e k p.1) :=
    measurable_snd.prodMk ((measurable_from_top (f := fun n : ℕ => k - n)).comp ((measurable_len he k).comp measurable_fst))
  exact Measurable.ite (measurable_fst (he k)) ((hm k).comp measurable_fst) (h1.comp h2)

variable {P : Measure Ω} [IsProbabilityMeasure P] {R : Measure Y} [IsProbabilityMeasure R] {q : Measure F} [IsProbabilityMeasure q]

omit [IsProbabilityMeasure R] in
theorem law_range (hc : ∀ k, Measurable (c k)) (hR : R.map (fun y k => c k y) = Measure.infinitePi fun _ : ℕ => q) {B : ℕ → Set F}
    (hB : ∀ i, MeasurableSet (B i)) (n : ℕ) : R {y | ∀ j < n, c j y ∈ B j} = ∏ j ∈ Finset.range n, q (B j) := by
  have h := Measure.infinitePi_pi (μ := fun _ : ℕ => q) (s := Finset.range n) (t := B) fun i _ => hB i
  rw [← hR, Measure.map_apply (measurable_pi_iff.2 hc) (MeasurableSet.pi (Finset.countable_toSet _) fun i _ => hB i)] at h
  rw [← h]
  congr 1
  ext y
  simp

/-- One step of the induction: the next entry. -/
theorem comp_step (he : ∀ k, MeasurableSet (e k)) (ha : Antitone e) (hm : ∀ k, Measurable (m k)) (hc : ∀ k, Measurable (c k))
    (hR : R.map (fun y k => c k y) = Measure.infinitePi fun _ : ℕ => q) {A : Set Ω} (hA : MeasurableSet A) {B : ℕ → Set F}
    (hB : ∀ i, MeasurableSet (B i)) (k : ℕ)
    (hP : P (A ∩ e k ∩ {ω | ∀ i < k, m i ω ∈ B i} ∩ {ω | m k ω ∈ B k}) = P (A ∩ e k ∩ {ω | ∀ i < k, m i ω ∈ B i}) * q (B k)) :
    (P.prod R) {p | p.1 ∈ A ∧ ∀ i < k + 1, comp e m c i p ∈ B i} = (P.prod R) {p | p.1 ∈ A ∧ ∀ i < k, comp e m c i p ∈ B i} * q (B k) := by
  have hS : ∀ n, MeasurableSet {p : Ω × Y | p.1 ∈ A ∧ ∀ i < n, comp e m c i p ∈ B i} := fun n => by
    have : {p : Ω × Y | p.1 ∈ A ∧ ∀ i < n, comp e m c i p ∈ B i} = Prod.fst ⁻¹' A ∩ ⋂ i, ⋂ (_ : i < n), comp e m c i ⁻¹' B i := by
      ext p; simp
    rw [this]
    exact (measurable_fst hA).inter (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => measurable_comp he hm hc i (hB i))
  have hT : MeasurableSet (Prod.fst ⁻¹' e k : Set (Ω × Y)) := measurable_fst (he k)
  have hlt : ∀ ω ∈ e k, ∀ i ≤ k, ∀ y : Y, comp e m c i (ω, y) = m i ω := fun ω h i hi y => ite_eq_left (ha hi h)
  have hfst : ∀ S : Set Ω, MeasurableSet S → (P.prod R) (Prod.fst ⁻¹' S) = P S := fun S hSm =>
    measurePreserving_fst.measure_preimage hSm.nullMeasurableSet
  have hM : MeasurableSet {ω | ∀ i < k, m i ω ∈ B i} := by
    have : {ω | ∀ i < k, m i ω ∈ B i} = ⋂ i, ⋂ (_ : i < k), m i ⁻¹' B i := by ext p; simp
    rw [this]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => hm i (hB i)
  rw [← measure_inter_add_sdiff _ hT, ← measure_inter_add_sdiff {p : Ω × Y | p.1 ∈ A ∧ ∀ i < k, comp e m c i p ∈ B i} hT, add_mul]
  congr 1
  · have e1 : {p : Ω × Y | p.1 ∈ A ∧ ∀ i < k + 1, comp e m c i p ∈ B i} ∩ Prod.fst ⁻¹' e k =
        Prod.fst ⁻¹' (A ∩ e k ∩ {ω | ∀ i < k, m i ω ∈ B i} ∩ {ω | m k ω ∈ B k}) := by
      ext ⟨ω, y⟩
      simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨⟨⟨h1, h3⟩, fun i hi => ?_⟩, ?_⟩
        · rw [← hlt ω h3 i hi.le y]; exact h2 i (by omega)
        · rw [← hlt ω h3 k le_rfl y]; exact h2 k (by omega)
      · rintro ⟨⟨⟨h1, h3⟩, h2⟩, h4⟩
        refine ⟨⟨h1, fun i hi => ?_⟩, h3⟩
        rw [hlt ω h3 i (by omega) y]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
        · exact h2 i h
        · exact h4
    have e2 : {p : Ω × Y | p.1 ∈ A ∧ ∀ i < k, comp e m c i p ∈ B i} ∩ Prod.fst ⁻¹' e k =
        Prod.fst ⁻¹' (A ∩ e k ∩ {ω | ∀ i < k, m i ω ∈ B i}) := by
      ext ⟨ω, y⟩
      simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨⟨h1, h3⟩, fun i hi => by rw [← hlt ω h3 i hi.le y]; exact h2 i hi⟩
      · rintro ⟨⟨h1, h3⟩, h2⟩
        exact ⟨⟨h1, fun i hi => by rw [hlt ω h3 i hi.le y]; exact h2 i hi⟩, h3⟩
    have hM' : MeasurableSet (A ∩ e k ∩ {ω | ∀ i < k, m i ω ∈ B i} ∩ {ω | m k ω ∈ B k}) := ((hA.inter (he k)).inter hM).inter (hm k (hB k))
    rw [e1, e2, hfst _ hM', hfst _ ((hA.inter (he k)).inter hM), hP]
  · rw [Measure.prod_apply ((hS _).diff hT), Measure.prod_apply ((hS _).diff hT), ← lintegral_mul_const _ (measurable_measure_prodMk_left ((hS _).diff hT))]
    refine lintegral_congr fun ω => ?_
    by_cases h : ω ∈ A ∧ ω ∉ e k
    · obtain ⟨N, hN, h1, h2⟩ := exists_len ha h.2
      have key : ∀ n, N ≤ n → R (Prod.mk ω ⁻¹' ({p : Ω × Y | p.1 ∈ A ∧ ∀ i < n, comp e m c i p ∈ B i} \ Prod.fst ⁻¹' e k)) =
          if ∀ i < N, m i ω ∈ B i then ∏ j ∈ Finset.range (n - N), q (B (N + j)) else 0 := fun n hn => by
        split_ifs with hc'
        · rw [← law_range hc hR (fun j => hB (N + j)) (n - N)]
          congr 1
          ext y
          simp only [mem_preimage, mem_sdiff, mem_ofPred_eq]
          constructor
          · rintro ⟨⟨-, h3⟩, -⟩ j hj
            have h4 := h3 (N + j) (by omega)
            unfold comp at h4
            rwa [ite_eq_right (by rw [h1]; omega), h2 _ (by omega), Nat.add_sub_cancel_left] at h4
          · intro h3
            refine ⟨⟨h.1, fun i hi => ?_⟩, h.2⟩
            unfold comp
            by_cases hiN : i < N
            · rw [ite_eq_left ((h1 i).2 hiN)]; exact hc' i hiN
            · rw [ite_eq_right (by rw [h1]; exact hiN), h2 _ (by omega)]
              have := h3 (i - N) (by omega)
              rwa [Nat.add_sub_cancel' (by omega)] at this
        · refine measure_mono_null (t := ∅) (fun y hy => hc' fun i hi => ?_) measure_empty
          have := hy.1.2 i (by omega)
          unfold comp at this
          rwa [ite_eq_left ((h1 i).2 hi)] at this
      rw [key _ hN, key _ (by omega)]
      split_ifs
      · rw [show k + 1 - N = k - N + 1 by omega, Finset.prod_range_succ, Nat.add_sub_cancel' hN]
      · rw [zero_mul]
    · have : ∀ n, Prod.mk ω ⁻¹' ({p : Ω × Y | p.1 ∈ A ∧ ∀ i < n, comp e m c i p ∈ B i} \ Prod.fst ⁻¹' e k) = ∅ := fun n =>
        eq_empty_iff_forall_notMem.2 fun y hy => h ⟨hy.1.1, hy.2⟩
      rw [this, this, measure_empty, zero_mul]

/-- **Completion.** -/
theorem comp_law (he : ∀ k, MeasurableSet (e k)) (ha : Antitone e) (hm : ∀ k, Measurable (m k)) (hc : ∀ k, Measurable (c k))
    (hR : R.map (fun y k => c k y) = Measure.infinitePi fun _ : ℕ => q) {A : Set Ω} (hA : MeasurableSet A)
    (hP : ∀ (B : ℕ → Set F) (_ : ∀ i, MeasurableSet (B i)) (k : ℕ),
      P (A ∩ e k ∩ {ω | ∀ i < k, m i ω ∈ B i} ∩ {ω | m k ω ∈ B k}) = P (A ∩ e k ∩ {ω | ∀ i < k, m i ω ∈ B i}) * q (B k)) :
    ((P.prod R).restrict (Prod.fst ⁻¹' A)).map (fun p k => comp e m c k p) = P A • Measure.infinitePi fun _ : ℕ => q := by
  have hmeas : Measurable fun (p : Ω × Y) k => comp e m c k p := measurable_pi_iff.2 (measurable_comp he hm hc)
  have hbox : ∀ (B : ℕ → Set F) (_ : ∀ i, MeasurableSet (B i)) (n : ℕ),
      (P.prod R) {p | p.1 ∈ A ∧ ∀ i < n, comp e m c i p ∈ B i} = P A * ∏ i ∈ Finset.range n, q (B i) := fun B hB n => by
    induction n with
    | zero =>
      have : {p : Ω × Y | p.1 ∈ A ∧ ∀ i < 0, comp e m c i p ∈ B i} = Prod.fst ⁻¹' A := by ext p; simp
      rw [this, measurePreserving_fst.measure_preimage hA.nullMeasurableSet, Finset.range_zero, Finset.prod_empty, mul_one]
    | succ n ih => rw [comp_step he ha hm hc hR hA hB n (hP B hB n), ih, Finset.prod_range_succ, mul_assoc]
  by_cases h0 : P A = 0
  · have : (P.prod R) (Prod.fst ⁻¹' A) = 0 := by rw [measurePreserving_fst.measure_preimage hA.nullMeasurableSet, h0]
    rw [Measure.restrict_eq_zero.2 this, h0, zero_smul, Measure.map_zero]
  have key : (P A)⁻¹ • ((P.prod R).restrict (Prod.fst ⁻¹' A)).map (fun p k => comp e m c k p) = Measure.infinitePi fun _ : ℕ => q := by
    refine Measure.eq_infinitePi _ fun s t ht => ?_
    let B : ℕ → Set F := fun i => if i ∈ s then t i else univ
    have hB : ∀ i, MeasurableSet (B i) := fun i => by
      by_cases h : i ∈ s
      · simp only [B, ite_eq_left h]; exact ht i
      · simp only [B, ite_eq_right h]; exact MeasurableSet.univ
    have hs : ∀ i ∈ s, i < s.sup id + 1 := fun i hi => Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
    have h1 := hbox B hB (s.sup id + 1)
    have h2 : ∏ i ∈ Finset.range (s.sup id + 1), q (B i) = ∏ i ∈ s, q (t i) := by
      rw [← Finset.prod_subset (s₁ := s) (fun i hi => Finset.mem_range.2 (hs i hi)) fun i _ hi => by simp only [B, ite_eq_right hi]; exact measure_univ]
      exact Finset.prod_congr rfl fun i hi => by simp only [B, ite_eq_left hi]
    rw [h2] at h1
    have hSm : MeasurableSet (Set.pi (s : Set ℕ) t) := MeasurableSet.pi (Finset.countable_toSet _) fun i _ => ht i
    rw [Measure.smul_apply, Measure.map_apply hmeas hSm, Measure.restrict_apply (hmeas hSm), smul_eq_mul]
    have h3 : (fun (p : Ω × Y) k => comp e m c k p) ⁻¹' (Set.pi (s : Set ℕ) t) ∩ Prod.fst ⁻¹' A =
        {p | p.1 ∈ A ∧ ∀ i < s.sup id + 1, comp e m c i p ∈ B i} := by
      ext p
      simp only [mem_inter_iff, mem_preimage, Set.mem_pi, Finset.mem_coe, mem_ofPred_eq]
      constructor
      · rintro ⟨h4, h5⟩
        refine ⟨h5, fun i _ => ?_⟩
        by_cases h : i ∈ s
        · simp only [B, ite_eq_left h]; exact h4 i h
        · simp only [B, ite_eq_right h]; exact mem_univ _
      · rintro ⟨h5, h4⟩
        refine ⟨fun i hi => ?_, h5⟩
        have := h4 i (hs i hi)
        simpa only [B, ite_eq_left hi] using this
    rw [h3, h1, ← mul_assoc, ENNReal.inv_mul_cancel h0 (measure_ne_top _ _), one_mul]
  rw [← key, smul_smul, ENNReal.mul_inv_cancel h0 (measure_ne_top _ _), one_smul]

end MoT.S06P8
