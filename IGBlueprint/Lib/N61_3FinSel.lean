import IGBlueprint.Lib.N61_3FinLat

/-!
# Node 61.3: the choice of the cap before the sample

`exists_sel`: for a fixed time a good measurable choice, a function of the past only, whose cap contains the path outside an event of small
probability, if some cap contains it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N61_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N61_2Fin (Pst)

variable {K : ℝ} {w : Word} {u : ℂ} {a : CircleWord} {t : ℝ≥0} {p : Pst} {n k : ℕ}

/-- An enumeration of the choices. -/
def en : ℕ → Chc := Classical.choose (exists_surjective_nat Chc)

theorem en_surj : Function.Surjective en := Classical.choose_spec (exists_surjective_nat Chc)

/-- The region of a choice. -/
def rg (c : Chc) (j : ℕ) : Set ℂ := Rg c.1 c.2 (rr c.2 j)

/-- The choice `k` is good and its region contains the regions of the first `n` good choices. -/
def Pk (a : CircleWord) (t : ℝ≥0) (n : ℕ) (p : Pst) (k : ℕ) : Prop :=
  (p ∈ Clr a t ∧ gp t p 0 < gp t p (lst a)) →
    p ∈ SS a t (Ym a t) (en k) ∧ ∀ i < n, ∀ j < n, p ∈ SS a t (Ym a t) (en i) → ∃ j', rg (en i) j ⊆ rg (en k) j'

theorem exists_pk (hn : a.data ≠ []) (n : ℕ) (p : Pst) : ∃ k, Pk a t n p k := by
  by_cases h : p ∈ Clr a t ∧ gp t p 0 < gp t p (lst a)
  swap
  · exact ⟨0, fun h1 => absurd h1 h⟩
  obtain ⟨hC, hmM⟩ := h
  have hpos := List.length_pos_of_ne_nil hn
  have hm := (hC 0 hpos).1
  have hM := (hC (lst a) (by unfold lst; omega)).2
  obtain ⟨g', hg, hg1, hg2⟩ := exists_pole hmM
  have hc : ∀ i j, p ∈ SS a t (Ym a t) (en i) → rg (en i) j = chO (en i).1 (en i).1 '' Reg (en i).2 (rr (en i).2 j) := fun i j hS =>
    (creg_compact (gap_two_pi hn hS) (SS_ok hS)).isClosed.closure_eq
  let F : Set ℂ := ⋃ i ∈ Finset.range n, ⋃ j ∈ Finset.range n, if p ∈ SS a t (Ym a t) (en i) then rg (en i) j else ∅
  have hF : IsCompact F := (Finset.range n).isCompact_biUnion fun i _ => (Finset.range n).isCompact_biUnion fun j _ => by
    split_ifs with hS
    · rw [hc i j hS]; exact creg_compact (gap_two_pi hn hS) (SS_ok hS)
    · exact isCompact_empty
  have hmem : ∀ z ∈ F, ∃ i j, p ∈ SS a t (Ym a t) (en i) ∧ z ∈ chO (en i).1 (en i).1 '' Reg (en i).2 (rr (en i).2 j) := by
    intro z hz
    simp only [F, mem_iUnion] at hz
    obtain ⟨i, -, j, -, hz⟩ := hz
    split_ifs at hz with hS
    · exact ⟨i, j, hS, hc i j hS ▸ hz⟩
    · exact absurd hz (notMem_empty _)
  obtain ⟨q, hq, j', hj'⟩ := exists_cap (β := (g' : ℝ)) hg hm hM hF (by
      intro z hz
      obtain ⟨i, j, hS, x, hx, rfl⟩ := hmem z hz
      have hg' := gap_two_pi hn hS
      rcases hx.1.eq_or_lt with h0 | h0
      · have h1 : x = ((x.re : ℝ) : ℂ) := Complex.ext rfl (by simp [← h0])
        rw [h1, chO_real hg', norm_cis]
      · exact (norm_chO hg' h0).le) (by
      intro z hz θ hθ
      obtain ⟨i, j, hS, x, hx, rfl⟩ := hmem z hz
      have hS' := hS
      obtain ⟨-, h1, h2, -⟩ := hS'
      exact arc_avoid ⟨h1, h2⟩ hm hM (SS_ok hS) (rr_lt _ _).le hx (by simpa using hθ))
  have hS := mem_SS hC hg.1 hg.2 hg1 (show gp t p 0 ≤ Ym a t p ∧ Ym a t p ≤ gp t p (lst a) by unfold Ym; constructor <;> linarith) hg2 hq
  obtain ⟨k, hk⟩ := en_surj (g', q)
  refine ⟨k, fun _ => ⟨by rw [hk]; exact hS, fun i hi j hj hSi => ⟨j', ?_⟩⟩⟩
  rw [hk]
  refine Subset.trans (fun z hz => hj' ?_) subset_closure
  simp only [F, mem_iUnion]
  exact ⟨i, Finset.mem_range.2 hi, j, Finset.mem_range.2 hj, by rw [ite_eq_left hSi]; exact hz⟩

theorem meas_pk (n k : ℕ) : MeasurableSet {p : Pst | Pk a t n p k} := by
  have h1 : MeasurableSet {p : Pst | p ∈ Clr a t ∧ gp t p 0 < gp t p (lst a)} := (meas_clr a t).inter (measurableSet_lt (meas_gp t 0) (meas_gp t _))
  have hS : ∀ i, MeasurableSet (SS a t (Ym a t) (en i)) := fun i => meas_SS meas_ym _
  have e : {p : Pst | Pk a t n p k} = {p : Pst | p ∈ Clr a t ∧ gp t p 0 < gp t p (lst a)}ᶜ ∪ (SS a t (Ym a t) (en k) ∩
      ⋂ i : ℕ, ⋂ _ : i < n, ⋂ j : ℕ, ⋂ _ : j < n, ((SS a t (Ym a t) (en i))ᶜ ∪ {_p : Pst | ∃ j', rg (en i) j ⊆ rg (en k) j'})) := by
    ext p; simp only [Pk, mem_ofPred_eq, mem_union, mem_compl_iff, mem_inter_iff, mem_iInter, imp_iff_not_or]
  rw [e]
  exact h1.compl.union ((hS k).inter (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => (hS i).compl.union (MeasurableSet.const _)))

/-- The choice number `n`. -/
def chn (hn : a.data ≠ []) (t : ℝ≥0) (n : ℕ) (p : Pst) : Chc := en (Nat.find (exists_pk (t := t) hn n p))

theorem meas_chn (hn : a.data ≠ []) (t : ℝ≥0) (n : ℕ) : Measurable (chn hn t n) :=
  (measurable_of_countable en).comp (measurable_find (exists_pk hn n) (meas_pk n))

theorem chn_spec (hn : a.data ≠ []) (n : ℕ) (h1 : p ∈ Clr a t) (h2 : gp t p 0 < gp t p (lst a)) : p ∈ SS a t (Ym a t) (chn hn t n p) ∧
    ∀ i < n, ∀ j < n, p ∈ SS a t (Ym a t) (en i) → ∃ j', rg (en i) j ⊆ rg (chn hn t n p) j' :=
  Nat.find_spec (exists_pk (t := t) hn n p) ⟨h1, h2⟩

/-- Some cap contains the path, but not the chosen one. -/
def Bad (a : CircleWord) (t : ℝ≥0) (ch : Pst → Chc) : Set (Pst × DiskPair) :=
  {x | ∃ i j, x.1 ∈ SS a t (Ym a t) (en i) ∧ x.2.1 ∈ EE a.data.length (en i).1 (en i).2 (rr (en i).2 j) ∧
    ∃ k, ch x.1 = en k ∧ ∀ j', x.2.1 ∉ EE a.data.length (en k).1 (en k).2 (rr (en k).2 j')}

theorem meas_bad {ch : Pst → Chc} (hc : Measurable ch) : MeasurableSet (Bad a t ch) := by
  have e : Bad a t ch = ⋃ i, ⋃ j, ({x | x.1 ∈ SS a t (Ym a t) (en i)} ∩ ({x | x.2.1 ∈ EE a.data.length (en i).1 (en i).2 (rr (en i).2 j)} ∩
      ⋃ k, ({x | ch x.1 = en k} ∩ ⋂ j', {x | x.2.1 ∈ EE a.data.length (en k).1 (en k).2 (rr (en k).2 j')}ᶜ))) := by
    ext x; simp [Bad]
  rw [e]
  have hE : ∀ c : Chc, ∀ j, MeasurableSet {x : Pst × DiskPair | x.2.1 ∈ EE a.data.length c.1 c.2 (rr c.2 j)} := fun c j =>
    measurable_snd.fst (meas_EE _ _ _ _)
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j => (measurable_fst (meas_SS meas_ym _)).inter ((hE _ _).inter
    (MeasurableSet.iUnion fun k => ((hc.comp measurable_fst) (measurableSet_singleton _)).inter (MeasurableSet.iInter fun j' => (hE _ _).compl)))

theorem ev_not_bad (hn : a.data ≠ []) (x : Pst × DiskPair) : ∀ᶠ n in atTop, x ∉ Bad a t (chn hn t n) := by
  by_cases h : ∃ i j, x.1 ∈ SS a t (Ym a t) (en i) ∧ x.2.1 ∈ EE a.data.length (en i).1 (en i).2 (rr (en i).2 j)
  · obtain ⟨i, j, h1, h2⟩ := h
    filter_upwards [eventually_gt_atTop (max i j)] with n hN
    rintro ⟨-, -, -, -, k, hk, h3⟩
    obtain ⟨-, h4⟩ := chn_spec hn n h1.1 (h1.2.1.trans h1.2.2.1)
    obtain ⟨j', h5⟩ := h4 i ((le_max_left _ _).trans_lt hN) j ((le_max_right _ _).trans_lt hN) h1
    rw [hk] at h5
    exact h3 j' fun m hm => h5 (h2 m hm)
  · exact Eventually.of_forall fun n hx => by
      obtain ⟨i, j, h1, h2, -⟩ := hx
      exact h ⟨i, j, h1, h2⟩

/-- **The choice before the sample.** -/
theorem exists_sel (hn : a.data ≠ []) (t : ℝ≥0) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → Pst × DiskPair}
    (hf : AEMeasurable f P) {δ : ℝ≥0∞} (hδ : 0 < δ) : ∃ ch : Pst → Chc, Measurable ch ∧ Sel a t ch ∧ P {ω | f ω ∈ Bad a t ch} ≤ δ := by
  have h0 : IsProbabilityMeasure (P.map f) := N73_1Fin.prob_map hf
  have h1 : Tendsto (fun n => (P.map f) (Bad a t (chn hn t n))) atTop (𝓝 ((P.map f) ∅)) :=
    tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure atTop (P.map f) (fun n => meas_bad (meas_chn hn t n)) fun x =>
      (ev_not_bad hn x).mono fun n hx => iff_of_false hx (notMem_empty _)
  rw [measure_empty] at h1
  obtain ⟨n, h2⟩ := (h1.eventually (ge_mem_nhds hδ)).exists
  refine ⟨chn hn t n, meas_chn hn t n, fun p h3 h4 => (chn_spec hn n h3 h4).1, ?_⟩
  rwa [Measure.map_apply_of_aemeasurable hf (meas_bad (meas_chn hn t n))] at h2

end IGBlueprint.Lib.N61_3Fin
