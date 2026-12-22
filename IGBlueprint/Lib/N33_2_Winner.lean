import IGBlueprint.Lib.N33_2_Earlier
import IGBlueprint.Lib.N33_2_Survivor

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-! Node 33.2, task 03: the earliest winner is read from its own raw record. -/

namespace IGBlueprint.Lib.N33_2

theorem Winner {Ω Y : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace Y]
    (U : Window) (P : Measure Ω) [IsProbabilityMeasure P] (e : Visits Ω Y) (he : e.valid U P)
    (F : Filtration ℝ≥0 mΩ) (hf : e.usual P F) (S : Ω → ℝ≥0∞)
    (hs : IsStoppingTime F S) (hl : ∀ᵐ x ∂P, S x < e.T x) (N j : ℕ) (_hj : j < N) (D : Set Ω)
    (hd : MeasurableSet[hs.measurableSpace] D) (K : Set ℂ) (hK : IsCompact K) :
    Known P (observed (e.raw (e.cursor j)))
      {x | x ∈ D ∧ (S x < e.cursor j x ∧ e.cursor j x < e.T x ∧
       (∀ i < N, S x < e.cursor i x → e.cursor j x ≤ e.cursor i x) ∧
       (∀ i < j, e.cursor i x ≠ e.cursor j x)) ∧ K ⊆ points (e.atTime (e.cursor j) x)} := by
  have hE := Earlier U P e he F hf S hs hl j D hd
  obtain ⟨-, -, -, -, hkeep, f, hfm, hfa⟩ := he.1
  let ι := {p : ℚ × ℚ // Real.toNNReal p.1 < Real.toNNReal p.2}
  have hG : ∀ p : ι, ∃ G : Set Y, MeasurableSet G ∧ ∀ᵐ x ∂P,
      S x ≤ (Real.toNNReal p.1.1 : ℝ≥0∞) ↔ e.record (Real.toNNReal p.1.2) x ∈ G := by
    intro p
    have h1 : MeasurableSet[F (Real.toNNReal p.1.1)]
        {x | S x ≤ (Real.toNNReal p.1.1 : ℝ≥0∞)} := hs _
    obtain ⟨B, ⟨G, hGm, hGB⟩, hae⟩ := ((hf _ _).1 h1).2 _ p.2
    refine ⟨G, hGm, hae.mono fun x hx => ?_⟩
    rw [← hGB] at hx
    exact hx
  choose G hGm hGae using hG
  choose g hgm hg using fun p : ι => hkeep (Real.toNNReal p.1.2)
  obtain ⟨pair, hpair⟩ : ∃ pair : ℝ≥0∞ × Y → ℝ≥0 × Y,
      pair = fun q => (q.1.toNNReal, q.2) := ⟨_, rfl⟩
  have hpm : Measurable pair := by
    rw [hpair]
    exact (ENNReal.measurable_toNNReal.comp measurable_fst).prodMk measurable_snd
  obtain ⟨v, hv⟩ : ∃ v : ℕ → ℝ≥0∞ × Y → ℝ≥0∞, v = fun i q => (f (pair q)).2.2.2 i := ⟨_, rfl⟩
  have hvm : ∀ i, Measurable (v i) := by
    intro i
    rw [hv]
    exact (measurable_pi_apply i).comp
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (hfm.comp hpm))))
  obtain ⟨A, hA⟩ : ∃ A : Set (ℝ≥0∞ × Y), A =
      (⋂ i : ℕ, ⋂ (_ : i < N), ({q | v i q < q.1} ∩
          ⋃ p : ι, ({q | (Real.toNNReal p.1.2 : ℝ≥0∞) < v i q} ∩ (g p ∘ pair) ⁻¹' G p))ᶜ) ∩
      (⋂ i : ℕ, ⋂ (_ : i < j), {q | v i q = q.1}ᶜ) ∩
      (fun q => (f (pair q)).2.1) ⁻¹' {V : Window | K ⊆ points V} := ⟨_, rfl⟩
  have hAm : MeasurableSet A := by
    rw [hA]
    refine ((MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => ?_).inter
      (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => ?_)).inter ?_
    · refine ((measurableSet_lt (hvm i) measurable_fst).inter
        (MeasurableSet.iUnion fun p => ?_)).compl
      exact (measurableSet_lt measurable_const (hvm i)).inter
        ((hGm p).preimage ((hgm p).comp hpm))
    · exact (measurableSet_eq_fun (hvm i) measurable_fst).compl
    · exact (CompactWindow K hK).preimage
        (measurable_fst.comp (measurable_snd.comp (hfm.comp hpm)))
  have hraw : Known P (observed (e.raw (e.cursor j))) (e.raw (e.cursor j) ⁻¹' A) :=
    ⟨_, ⟨A, hAm, rfl⟩, .of_forall fun _ => Iff.rfl⟩
  refine known_ae (known_inter hE hraw) ?_
  filter_upwards [hfa, ae_all_iff.2 hGae, ae_all_iff.2 hg] with x h1 h2 h3
  have key : e.cursor j x < ⊤ → (e.raw (e.cursor j) x ∈ A ↔
      (∀ i < N, S x < e.cursor i x → e.cursor j x ≤ e.cursor i x) ∧
      (∀ i < j, e.cursor i x ≠ e.cursor j x) ∧ K ⊆ points (e.atTime (e.cursor j) x)) := by
    intro hc
    have hpr : pair (e.raw (e.cursor j) x) =
        ((e.cursor j x).toNNReal, e.record (e.cursor j x).toNNReal x) := by rw [hpair]; rfl
    have hfst : (e.raw (e.cursor j) x).1 = e.cursor j x := rfl
    have hfv := h1 (e.cursor j x).toNNReal
    have hvr : ∀ i, v i (e.raw (e.cursor j) x) =
        if e.cursor i x ≤ e.cursor j x then e.cursor i x else ⊤ := by
      intro i
      rw [hv]
      change (f (pair (e.raw (e.cursor j) x))).2.2.2 i = _
      rw [hpr, hfv]
      change Visits.revealed (e.cursor i x) (e.cursor j x).toNNReal = _
      unfold Visits.revealed
      rw [ENNReal.coe_toNNReal hc.ne]
    have hW : (f (pair (e.raw (e.cursor j) x))).2.1 = e.atTime (e.cursor j) x := by
      rw [hpr, hfv]; rfl
    have hlt : ∀ i, v i (e.raw (e.cursor j) x) < e.cursor j x ↔
        e.cursor i x < e.cursor j x := by
      intro i
      rw [hvr]
      split_ifs with h
      · exact Iff.rfl
      · exact ⟨fun h' => absurd h' (not_lt.2 le_top), fun h' => absurd h'.le h⟩
    have heq : ∀ i, v i (e.raw (e.cursor j) x) = e.cursor j x ↔
        e.cursor i x = e.cursor j x := by
      intro i
      rw [hvr]
      split_ifs with h
      · exact Iff.rfl
      · exact ⟨fun h' => absurd h' hc.ne', fun h' => absurd h'.le h⟩
    have hrec : ∀ p : ι, (Real.toNNReal p.1.2 : ℝ≥0∞) ≤ e.cursor j x →
        g p (pair (e.raw (e.cursor j) x)) = e.record (Real.toNNReal p.1.2) x := by
      intro p hp
      rw [hpr]
      refine h3 p _ ?_
      have := ENNReal.toNNReal_mono hc.ne hp
      simpa using this
    have hread : ∀ a, a ≤ e.cursor j x →
        ((∃ p : ι, (Real.toNNReal p.1.2 : ℝ≥0∞) < a ∧
          g p (pair (e.raw (e.cursor j) x)) ∈ G p) ↔ S x < a) := by
      intro a ha
      constructor
      · rintro ⟨p, hpa, hmem⟩
        rw [hrec p (hpa.le.trans ha)] at hmem
        exact lt_of_le_of_lt ((h2 p).2 hmem) (lt_trans (ENNReal.coe_lt_coe.2 p.2) hpa)
      · intro hSa
        obtain ⟨s, -, hSs, hsa⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hSa
        obtain ⟨u, -, hsu, hua⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hsa
        let p : ι := ⟨(s,u), ENNReal.coe_lt_coe.1 hsu⟩
        refine ⟨p, hua, ?_⟩
        rw [hrec p (hua.le.trans ha)]
        exact (h2 p).1 hSs.le
    rw [hA]
    simp only [mem_inter_iff, mem_iInter, mem_compl_iff, mem_setOf_eq, mem_iUnion, mem_preimage,
      Function.comp_apply, hfst, hW]
    rw [and_assoc]
    refine and_congr (forall_congr' fun i => imp_congr_right fun _ => ?_)
      (and_congr (forall_congr' fun i => imp_congr_right fun _ => not_congr (heq i)) Iff.rfl)
    rw [not_and, hlt]
    constructor
    · intro h hS
      refine not_lt.1 fun hc' => h hc' ?_
      have hv' : v i (e.raw (e.cursor j) x) = e.cursor i x := by rw [hvr, if_pos hc'.le]
      rw [hv']
      exact (hread _ hc'.le).2 hS
    · intro h hc' hex
      have hv' : v i (e.raw (e.cursor j) x) = e.cursor i x := by rw [hvr, if_pos hc'.le]
      rw [hv'] at hex
      exact absurd (h ((hread _ hc'.le).1 hex)) (not_le.2 hc')
  simp only [mem_setOf_eq, mem_inter_iff, mem_preimage]
  constructor
  · rintro ⟨hxD, ⟨hSc, hcT, hmin, htie⟩, hKc⟩
    exact ⟨⟨hxD, hSc, hcT⟩, (key (lt_of_lt_of_le hcT le_top)).2 ⟨hmin, htie, hKc⟩⟩
  · rintro ⟨⟨hxD, hSc, hcT⟩, hmem⟩
    obtain ⟨hmin, htie, hKc⟩ := (key (lt_of_lt_of_le hcT le_top)).1 hmem
    exact ⟨hxD, ⟨hSc, hcT, hmin, htie⟩, hKc⟩

end IGBlueprint.Lib.N33_2
