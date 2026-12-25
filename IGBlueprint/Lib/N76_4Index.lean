import IGBlueprint.Lib.N76_4Loop
import IGBlueprint.Lib.N76_4Match
import IGBlueprint.Lib.N76_4Reverse
import IGBlueprint.Lib.N76_4Assemble

/-! Node 76.4: the beads and the shore masses of the two matched wedges, written with `D`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N76_4

open IGBlueprint.Lib.N76_4Poisson
open IGBlueprint.Lib.N76_4Rigid (sgn sgn_sgn sgn_continuous)

private theorem opp_opp (s : Side) : s.opp.opp = s := by cases s <;> rfl

private theorem sgn_opp (s : Side) (y : ℝ) : sgn s.opp y = -sgn s y := by
  cases s <;> simp [sgn, Side.opp]

/-- The side length of a marked bead has no atoms, charges open sets and is finite. -/
private theorem good_len (γ : ℝ) (B : QuantumBead) (h : B.goodMark γ) (s : Side) :
    (∀ x, B.length γ s {x} = 0) ∧ (∀ O : Set ℝ, IsOpen O → O.Nonempty → 0 < B.length γ s O) ∧
      B.length γ s univ < ⊤ := by
  have H := (h.2.2.2.2.2 s).2.2
  exact ⟨H.1.1, fun O hO hne => H.1.2 O (subset_univ _) hO hne, H.2.2⟩

/-- Matched sequences have the same masses before any time of the window. -/
private theorem sideMass_matched {γ t τ : ℝ} {D D' : BeadSequence}
    (hm : Matched γ (Ioo 0 t) D D') (hτ : τ ≤ t) (s : Side) :
    sideMass γ D' s (Ioo 0 τ) = sideMass γ D s (Ioo 0 τ) := by
  obtain ⟨e, he⟩ := hm
  have hsub : Ioo (0:ℝ) τ ⊆ Ioo 0 t := Ioo_subset_Ioo_right hτ
  have e1 : ∀ E : BeadSequence, sideMass γ E s (Ioo 0 τ)
      = ∑' k, {k | (E k).1 ∈ Ioo 0 τ}.indicator (fun k => (E k).2.length γ s univ) k := by
    intro E
    refine tsum_congr fun k => ?_
    by_cases h : (E k).1 ∈ Ioo 0 τ
    · rw [indicator_of_mem (show k ∈ {k | (E k).1 ∈ Ioo 0 τ} from h), if_pos h]
    · rw [indicator_of_notMem (show k ∉ {k | (E k).1 ∈ Ioo 0 τ} from h), if_neg h]
  have key : ∀ E : BeadSequence, Function.support
      ({k | (E k).1 ∈ Ioo 0 τ}.indicator fun k => (E k).2.length γ s univ)
        ⊆ {n | (E n).1 ∈ Ioo 0 t} := fun E =>
    support_indicator_subset.trans fun k hk => hsub hk
  rw [e1, e1, ← tsum_subtype_eq_of_support_subset (key D'),
    ← tsum_subtype_eq_of_support_subset (key D), ← e.tsum_eq]
  refine tsum_congr fun k => ?_
  have h : (e k : ℕ) ∈ {k | (D' k).1 ∈ Ioo 0 τ} ↔ (k : ℕ) ∈ {k | (D k).1 ∈ Ioo 0 τ} := by
    show (D' (e k)).1 ∈ Ioo 0 τ ↔ (D k).1 ∈ Ioo 0 τ
    rw [(he k).1]
  by_cases hk : (k : ℕ) ∈ {k | (D k).1 ∈ Ioo 0 τ}
  · rw [indicator_of_mem (h.2 hk), indicator_of_mem hk, (he k).2]
  · rw [indicator_of_notMem (mt h.1 hk), indicator_of_notMem hk]

/-- The mass up to a place of the bead `n` is the mass before its time and the mass inside it. -/
private theorem massOn_eq (γ : ℝ) (D : BeadSequence) (J K : Set ℝ) (n : ℕ) (s : Side) (x : ℝ)
    (hn : (D n).1 ∈ J) (hK : ∀ k, (D k).1 ∈ J ∧ (D k).1 < (D n).1 ↔ (D k).1 ∈ K) :
    massOn γ D J n s x = sideMass γ D s K + (D n).2.length γ s {y | sgn s y ≤ x} := by
  have key : ∀ k, (if (D k).1 ∈ J then (D k).2.length γ s
        (if k = n then {y | sgn s y ≤ x} else if (D k).1 < (D n).1 then univ else ∅) else 0)
      = (if (D k).1 ∈ K then (D k).2.length γ s univ else 0)
        + (if k = n then (D n).2.length γ s {y | sgn s y ≤ x} else 0) := by
    intro k
    by_cases hk : k = n
    · subst hk
      have h2 : (D k).1 ∉ K := fun h => lt_irrefl _ ((hK k).2 h).2
      rw [if_pos hn, if_pos rfl, if_neg h2, if_pos rfl, zero_add]
    · rw [if_neg hk, if_neg hk, add_zero]
      by_cases h1 : (D k).1 ∈ K
      · have h3 := (hK k).2 h1
        rw [if_pos h1, if_pos h3.1, if_pos h3.2]
      · rw [if_neg h1]
        split_ifs with h2 h3
        · exact absurd ((hK k).1 ⟨h2, h3⟩) h1
        · exact measure_empty
        · rfl
  have e1 : massOn γ D J n s x = ∑' k,
      ((if (D k).1 ∈ K then (D k).2.length γ s univ else 0)
        + (if k = n then (D n).2.length γ s {y | sgn s y ≤ x} else 0)) := by
    unfold massOn
    exact tsum_congr fun k => by convert key k
  rw [e1, ENNReal.tsum_add, tsum_ite_eq]
  rfl

/-- The wedge from the start: its bead at the time of `D n` has the same shore masses. -/
theorem index_start (γ T : ℝ) (D : BeadSequence)
    (htimes : InjOn (fun n => (D n).1) {n | (D n).1 ∈ Ioo 0 T})
    (hmarks : ∀ n, (D n).1 ∈ Ioo 0 T → (D n).2.goodMark γ)
    {t : ℝ} (ht : t ∈ Ioo 0 T) (D1 : BeadSequence) (hd1 : WedgeData γ D1)
    (hm1 : Matched γ (Ioo 0 t) D D1) :
    (∀ n, (D n).1 ∈ Ioo 0 t → ∃ n1, (D1 n1).1 = (D n).1 ∧ span γ D1 n1 = span γ D n ∧
      ∀ s x, massOn γ D1 (Ioi 0) n1 s x = massOn γ D (Ioo 0 T) n s x) ∧
    ∀ k1, (D1 k1).1 ∈ Ioo 0 t → ∃ k, (D k).1 ∈ Ioo 0 t ∧ (D1 k1).1 = (D k).1 := by
  have _ := htimes
  have _ := hmarks
  have _ := hd1
  have hm := hm1
  obtain ⟨e, he⟩ := hm1
  constructor
  · intro n hn
    set n1 : ℕ := (e ⟨n, hn⟩).1 with hn1
    have htime : (D1 n1).1 = (D n).1 := (he ⟨n, hn⟩).1
    have hlen : ∀ s, (D1 n1).2.length γ s = (D n).2.length γ s := (he ⟨n, hn⟩).2
    have hmass : ∀ s, sideMass γ D1 s (Ioo 0 (D1 n1).1) = sideMass γ D s (Ioo 0 (D n).1) := by
      intro s
      rw [htime]
      exact sideMass_matched hm hn.2.le s
    refine ⟨n1, htime, ?_, fun s x => ?_⟩
    · ext u
      unfold span
      simp only [mem_setOf_eq]
      exact forall_congr' fun s => by rw [hmass, hlen]
    have hnT : (D n).1 < T := lt_trans hn.2 ht.2
    rw [massOn_eq γ D1 (Ioi 0) (Ioo 0 (D1 n1).1) n1 s x
        (show 0 < (D1 n1).1 by rw [htime]; exact hn.1) (fun k => Iff.rfl),
      massOn_eq γ D (Ioo 0 T) (Ioo 0 (D n).1) n s x ⟨hn.1, hnT⟩
        (fun k => ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, lt_trans h.2 hnT⟩, h.2⟩⟩),
      hmass, hlen]
  · intro k1 hk1
    set k := e.symm ⟨k1, hk1⟩ with hk
    have h := (he k).1
    rw [hk, e.apply_symm_apply] at h
    exact ⟨k, k.2, by rw [hk]; exact h⟩

/-- The wedge from the end: its bead at the time `T - (D n).1` is the bead `n` turned, the sides
exchanged and the masses counted from the other end. -/
theorem index_end (γ T ℓ : ℝ) (D : BeadSequence)
    (htimes : InjOn (fun n => (D n).1) {n | (D n).1 ∈ Ioo 0 T})
    (hside : ∀ s, sideMass γ D s (Ioo 0 T) = ENNReal.ofReal ℓ)
    (hmarks : ∀ n, (D n).1 ∈ Ioo 0 T → (D n).2.goodMark γ)
    {t : ℝ} (ht : t ∈ Ioo 0 T) (D2 : BeadSequence) (hd2 : WedgeData γ D2)
    (hm2 : Matched γ (Ioo 0 t) (revBeads T D) D2) :
    (∀ n, (D n).1 ∈ Ioo (T - t) T → ∃ n2, (D2 n2).1 = T - (D n).1 ∧
      span γ D2 n2 = (fun u => ℓ - u) ⁻¹' span γ D n ∧
      ∀ s x, massOn γ D2 (Ioi 0) n2 s.opp (-x) =
        ENNReal.ofReal ℓ - massOn γ D (Ioo 0 T) n s x) ∧
    ∀ k2, (D2 k2).1 ∈ Ioo 0 t → ∃ k, (D k).1 ∈ Ioo (T - t) T ∧ (D2 k2).1 = T - (D k).1 := by
  have _ := hd2
  have hm := hm2
  obtain ⟨e, he⟩ := hm2
  have hmem : ∀ n, (revBeads T D n).1 ∈ Ioo 0 t ↔ (D n).1 ∈ Ioo (T - t) T := by
    intro n
    show T - (D n).1 ∈ Ioo 0 t ↔ _
    constructor
    · exact fun h => ⟨by linarith [h.2], by linarith [h.1]⟩
    · exact fun h => ⟨by linarith [h.2], by linarith [h.1]⟩
  constructor
  swap
  · intro k2 hk2
    set k := e.symm ⟨k2, hk2⟩ with hk
    have h := (he k).1
    rw [hk, e.apply_symm_apply] at h
    exact ⟨k, (hmem _).1 k.2, by rw [hk]; exact h⟩
  intro n hn
  have hnJ : (revBeads T D n).1 ∈ Ioo 0 t := (hmem n).2 hn
  set n2 : ℕ := (e ⟨n, hnJ⟩).1 with hn2
  have htime : (D2 n2).1 = T - (D n).1 := (he ⟨n, hnJ⟩).1
  have hlen : ∀ s, (D2 n2).2.length γ s = (D n).2.length γ s.opp := by
    intro s
    refine ((he ⟨n, hnJ⟩).2 s).trans ?_
    exact turnBead_length _ γ s
  have h0n : 0 < (D n).1 := lt_trans (sub_pos.2 ht.2) hn.1
  have hnJ0 : (D n).1 ∈ Ioo 0 T := ⟨h0n, hn.2⟩
  set A : Side → ℝ≥0∞ := fun s => sideMass γ D s (Ioo 0 (D n).1) with hA
  set L : Side → ℝ≥0∞ := fun s => (D n).2.length γ s univ with hL
  set B : Side → ℝ≥0∞ := fun s => sideMass γ D s (Ioo (D n).1 T) with hB
  have htot : ∀ s, ENNReal.ofReal ℓ = A s + L s + B s := by
    intro s
    have key : ∀ k, (if (D k).1 ∈ Ioo 0 T then (D k).2.length γ s univ else 0)
        = (if (D k).1 ∈ Ioo 0 (D n).1 then (D k).2.length γ s univ else 0)
          + (if k = n then L s else 0)
          + (if (D k).1 ∈ Ioo (D n).1 T then (D k).2.length γ s univ else 0) := by
      intro k
      by_cases hk : k = n
      · subst hk
        have h1 : (D k).1 ∉ Ioo 0 (D k).1 := fun h => lt_irrefl _ h.2
        have h2 : (D k).1 ∉ Ioo (D k).1 T := fun h => lt_irrefl _ h.1
        rw [if_pos hnJ0, if_neg h1, if_pos rfl, if_neg h2, zero_add, add_zero]
      rw [if_neg hk, add_zero]
      by_cases h1 : (D k).1 ∈ Ioo 0 T
      swap
      · have h2 : (D k).1 ∉ Ioo 0 (D n).1 := fun h => h1 ⟨h.1, lt_trans h.2 hn.2⟩
        have h3 : (D k).1 ∉ Ioo (D n).1 T := fun h => h1 ⟨lt_trans h0n h.1, h.2⟩
        rw [if_neg h1, if_neg h2, if_neg h3, add_zero]
      rcases lt_trichotomy (D k).1 (D n).1 with h | h | h
      · have h3 : (D k).1 ∉ Ioo (D n).1 T := fun h' => lt_asymm h h'.1
        rw [if_pos h1, if_pos ⟨h1.1, h⟩, if_neg h3, add_zero]
      · exact absurd (htimes h1 hnJ0 h) hk
      · have h3 : (D k).1 ∉ Ioo 0 (D n).1 := fun h' => lt_asymm h h'.2
        rw [if_pos h1, if_neg h3, if_pos ⟨h, h1.2⟩, zero_add]
    have e1 : sideMass γ D s (Ioo 0 T) = ∑' k,
        ((if (D k).1 ∈ Ioo 0 (D n).1 then (D k).2.length γ s univ else 0)
          + (if k = n then L s else 0)
          + (if (D k).1 ∈ Ioo (D n).1 T then (D k).2.length γ s univ else 0)) := by
      unfold sideMass
      exact tsum_congr fun k => by convert key k
    rw [← hside s, e1, ENNReal.tsum_add, ENNReal.tsum_add, tsum_ite_eq]
    congr 1
    · congr 1
      simp only [A, sideMass]
      exact tsum_congr fun k => by split_ifs <;> rfl
    · simp only [B, sideMass]
      exact tsum_congr fun k => by split_ifs <;> rfl
  have hfin : ∀ s, A s ≠ ⊤ ∧ L s ≠ ⊤ ∧ B s ≠ ⊤ := by
    intro s
    have h : A s + L s + B s ≠ ⊤ := htot s ▸ ENNReal.ofReal_ne_top
    rw [ENNReal.add_ne_top, ENNReal.add_ne_top] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  have hmass : ∀ s, sideMass γ D2 s (Ioo 0 (D2 n2).1) = B s.opp := by
    intro s
    rw [htime, sideMass_matched hm (by linarith [hn.1] : T - (D n).1 ≤ t) s]
    refine sideMass_rev γ T D s fun x => ?_
    constructor
    · exact fun h => ⟨by linarith [h.2], by linarith [h.1]⟩
    · exact fun h => ⟨by linarith [h.2], by linarith [h.1]⟩
  refine ⟨n2, htime, ?_, fun s x => ?_⟩
  · have hℓ0 : 0 ≤ ℓ := by
      by_contra h
      have h1 := htot .left
      rw [ENNReal.ofReal_of_nonpos (le_of_not_ge h)] at h1
      have h2 : L .left = 0 := (add_eq_zero.1 (add_eq_zero.1 h1.symm).1).2
      have h3 := (good_len γ _ (hmarks n hnJ0) .left).2.1 univ isOpen_univ univ_nonempty
      exact h3.ne' h2
    have hr : ∀ s, ℓ = (A s).toReal + (L s).toReal + (B s).toReal := by
      intro s
      have h := congrArg ENNReal.toReal (htot s)
      rwa [ENNReal.toReal_ofReal hℓ0,
        ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨(hfin s).1, (hfin s).2.1⟩) (hfin s).2.2,
        ENNReal.toReal_add (hfin s).1 (hfin s).2.1] at h
    have hspan : ∀ u, u ∈ span γ D2 n2 ↔ ∀ s, (B s).toReal < u ∧
        u < (B s).toReal + (L s).toReal := by
      intro u
      unfold span
      simp only [mem_setOf_eq]
      constructor
      · intro h s
        have := h s.opp
        rw [hmass, hlen, opp_opp] at this
        exact this
      · intro h s
        rw [hmass, hlen]
        exact h s.opp
    ext u
    rw [mem_preimage, hspan]
    refine forall_congr' fun s => ?_
    show _ ↔ (A s).toReal < ℓ - u ∧ ℓ - u < (A s).toReal + (L s).toReal
    have := hr s
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  · have hset : {y | sgn s.opp y ≤ -x} = {y | x ≤ sgn s y} := by
      ext y
      simp only [mem_setOf_eq, sgn_opp, neg_le_neg_iff]
    have hsum : (D n).2.length γ s {y | sgn s y ≤ x} + (D n).2.length γ s {y | x ≤ sgn s y}
        = L s := by
      have hV : MeasurableSet {y | x ≤ sgn s y} :=
        measurableSet_le measurable_const (sgn_continuous s).measurable
      have h := measure_union_add_inter (μ := (D n).2.length γ s) {y | sgn s y ≤ x} hV
      have h1 : {y | sgn s y ≤ x} ∪ {y | x ≤ sgn s y} = univ :=
        eq_univ_of_forall fun y => le_total (sgn s y) x
      have h2 : {y | sgn s y ≤ x} ∩ {y | x ≤ sgn s y} = {sgn s x} := by
        ext y
        simp only [mem_inter_iff, mem_setOf_eq, mem_singleton_iff]
        constructor
        · intro h
          rw [← le_antisymm h.1 h.2, sgn_sgn]
        · rintro rfl
          rw [sgn_sgn]
          exact ⟨le_rfl, le_rfl⟩
      rw [h1, h2, (good_len γ _ (hmarks n hnJ0) s).1, add_zero] at h
      exact h.symm
    rw [massOn_eq γ D2 (Ioi 0) (Ioo 0 (D2 n2).1) n2 s.opp (-x)
        (show 0 < (D2 n2).1 by rw [htime]; exact sub_pos.2 hn.2) (fun k => Iff.rfl),
      massOn_eq γ D (Ioo 0 T) (Ioo 0 (D n).1) n s x hnJ0
        (fun k => ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, lt_trans h.2 hn.2⟩, h.2⟩⟩),
      hmass, hlen, opp_opp, hset]
    set U := (D n).2.length γ s {y | sgn s y ≤ x} with hU
    set V := (D n).2.length γ s {y | x ≤ sgn s y} with hV
    have e1 : ENNReal.ofReal ℓ = (A s + U) + (B s + V) := by
      rw [htot s, ← hsum]
      ac_rfl
    have hfinU : A s + U ≠ ⊤ :=
      ENNReal.add_ne_top.2 ⟨(hfin s).1,
        ne_top_of_le_ne_top (hfin s).2.1 (measure_mono (subset_univ _))⟩
    rw [e1]
    exact (ENNReal.add_sub_cancel_left hfinU).symm

/-- A clock value of the overlap is the mass up to exactly one place of each shore of the bead. -/
theorem massOn_surj (γ : ℝ) (D : BeadSequence) (hd : WedgeData γ D) (n : ℕ) {u : ℝ}
    (hu : u ∈ span γ D n) (s : Side) :
    ∃ x, massOn γ D (Ioi 0) n s x = ENNReal.ofReal u := by
  obtain ⟨hat, hop, hfin⟩ := good_len γ _ (hd.marks n) s
  have hsgnm : Measurable (sgn s) := (sgn_continuous s).measurable
  set ν : Measure ℝ := ((D n).2.length γ s).map (sgn s) with hν
  have hνu : ν univ = (D n).2.length γ s univ := by
    rw [hν, Measure.map_apply hsgnm MeasurableSet.univ, preimage_univ]
  haveI : IsFiniteMeasure ν := ⟨hνu ▸ hfin⟩
  have hνat : ∀ x, ν {x} = 0 := by
    intro x
    have : sgn s ⁻¹' {x} = {sgn s x} := by
      ext y
      exact ⟨fun (h : sgn s y = x) => by rw [mem_singleton_iff, ← h, sgn_sgn],
        fun (h : y = sgn s x) => by rw [mem_preimage, h, sgn_sgn, mem_singleton_iff]⟩
    rw [hν, Measure.map_apply hsgnm (measurableSet_singleton x), this]
    exact hat _
  have hνop : ∀ O : Set ℝ, IsOpen O → O.Nonempty → 0 < ν O := by
    intro O hO ⟨x, hx⟩
    rw [hν, Measure.map_apply hsgnm hO.measurableSet]
    exact hop _ (hO.preimage (sgn_continuous s)) ⟨sgn s x, by rwa [mem_preimage, sgn_sgn]⟩
  obtain ⟨-, -, -, -, hr⟩ := Assemble.cdf_facts ν hνat hνop _ (fun _ => rfl)
  have hB : sideMass γ D s (Ioo 0 (D n).1) ≠ ⊤ := (hd.finite _ (hd.pos n) s).ne
  have h := hu s
  have hmem : u - (sideMass γ D s (Ioo 0 (D n).1)).toReal ∈ Ioo 0 (ν.real univ) := by
    have e : ν.real univ = ((D n).2.length γ s univ).toReal := by rw [Measure.real, hνu]
    exact ⟨by linarith [h.1], by rw [e]; linarith [h.2]⟩
  rw [← hr] at hmem
  obtain ⟨x, hx⟩ := hmem
  refine ⟨x, ?_⟩
  have e1 : (D n).2.length γ s {y | sgn s y ≤ x} = ν (Iic x) := by
    rw [hν, Measure.map_apply hsgnm measurableSet_Iic]
    rfl
  have hu0 : (sideMass γ D s (Ioo 0 (D n).1)).toReal ≤ u := h.1.le
  rw [massOn_eq γ D (Ioi 0) (Ioo 0 (D n).1) n s x (hd.pos n) (fun k => Iff.rfl), e1,
    ← ENNReal.ofReal_toReal hB, ← ofReal_measureReal (measure_ne_top ν (Iic x)),
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg measureReal_nonneg]
  exact congrArg ENNReal.ofReal (by rw [show ν.real (Iic x) = _ from hx, add_sub_cancel])

end IGBlueprint.Lib.N76_4
