import IGBlueprint.Lib.N30_4FinJoiB

/-!
# Node 30.5, `RelHeld`: a stopping time on an event

`exists_hull`: the least event read from `X` which contains a given event. `exists_stop`: a time which on an event
`E` is decided by the present is almost surely on `E` equal to a time which is decided by the present everywhere.
The records are not right continuous. The time is the least of the decided times in a countable set which contains
all jumps of the probability of the hull of `E`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N30_5FinHel

open IGBlueprint IGBlueprint.Lib.N30_3FinTd

variable {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω}

/-- **The least event read from `Z` which contains `E`**, up to null sets. -/
theorem exists_hull [IsFiniteMeasure P] {Z : Ω → X} (hZ : AEMeasurable Z P) (E : Set Ω) :
    ∃ C : Set X, MeasurableSet C ∧ (∀ᵐ x ∂P, x ∈ E → Z x ∈ C) ∧
      ∀ B, MeasurableSet B → (∀ᵐ x ∂P, x ∈ E → Z x ∉ B) → ∀ᵐ x ∂P, Z x ∈ C → Z x ∉ B := by
  have hZ' : AEMeasurable Z (P.restrict E) := hZ.restrict
  set μ := P.map Z with hμ
  set ν := (P.restrict E).map Z with hν
  have key : ∀ B, MeasurableSet B → (ν B = 0 ↔ ∀ᵐ x ∂P, x ∈ E → Z x ∉ B) := fun B hB => by
    rw [hν, Measure.map_apply_of_aemeasurable hZ' hB]
    have h1 : NullMeasurableSet {x | Z x ∉ B} (P.restrict E) := hZ'.nullMeasurableSet_preimage hB.compl
    rw [← ae_restrict_iff₀ h1, ae_iff]
    simp only [not_not]; rfl
  have hac : ν ≪ μ := Measure.AbsolutelyContinuous.mk fun B hB h => by
    rw [key B hB]
    rw [hμ, Measure.map_apply_of_aemeasurable hZ hB] at h
    exact (measure_eq_zero_iff_ae_notMem.1 h).mono fun x hx _ => hx
  have hf := Measure.measurable_rnDeriv ν μ
  have hd : μ.withDensity (ν.rnDeriv μ) = ν := Measure.withDensity_rnDeriv_eq ν μ hac
  have hz : ∀ B, ν B = 0 ↔ μ ({x | ν.rnDeriv μ x ≠ 0} ∩ B) = 0 := fun B => by
    conv_lhs => rw [← hd]
    exact withDensity_apply_eq_zero hf
  have hC : MeasurableSet {x | ν.rnDeriv μ x ≠ 0} := (hf (measurableSet_singleton 0)).compl
  refine ⟨{x | ν.rnDeriv μ x ≠ 0}, hC, ?_, fun B hB h => ?_⟩
  · have h1 : ν {x | ν.rnDeriv μ x ≠ 0}ᶜ = 0 := (hz _).2 (by simp)
    exact ((key _ hC.compl).1 h1).mono fun x hx hE => not_not.1 (hx hE)
  · have h1 := (hz B).1 ((key B hB).2 h)
    rw [hμ, Measure.map_apply_of_aemeasurable hZ (hC.inter hB)] at h1
    exact (measure_eq_zero_iff_ae_notMem.1 h1).mono fun x hx h2 h3 => hx ⟨h2, h3⟩

theorem rd_union {Z : Ω → X} {A B : Set Ω} (h : Rd P Z A) (h' : Rd P Z B) : Rd P Z (A ∪ B) :=
  (h.compl.inter h'.compl).compl.congr (ae_of_all _ fun x => by simp [or_iff_not_imp_left])

theorem rd_iInter {ι : Type} [Countable ι] {Z : Ω → X} {A : ι → Set Ω} (h : ∀ i, Rd P Z (A i)) :
    Rd P Z (⋂ i, A i) :=
  (Rd.iUnion fun i => (h i).compl).compl.congr (ae_of_all _ fun x => by simp)

theorem ereal_le_of_rat {a b : EReal} (h : ∀ q : ℚ, b < ((q : ℝ) : EReal) → a ≤ ((q : ℝ) : EReal)) : a ≤ b := by
  by_contra hlt
  obtain ⟨q, h1, h2⟩ := EReal.lt_iff_exists_rat_btwn.1 (not_le.1 hlt)
  exact absurd (h q h1) (not_le.2 h2)

/-- **A time decided by the present on an event** is equal there to a time decided by the present. -/
theorem exists_stop [IsFiniteMeasure P] {Z : ℝ → Ω → X} (hZ : ∀ t, AEMeasurable (Z t) P)
    (hm : ∀ s t, s ≤ t → ∀ A, Rd P (Z s) A → Rd P (Z t) A) (E : Set Ω) (τ : Ω → EReal) (B : ℝ → Set Ω)
    (hB : ∀ t, Rd P (Z t) (B t)) (hE : ∀ t : ℝ, ∀ᵐ x ∂P, x ∈ E → (x ∈ B t ↔ τ x ≤ t))
    (h0 : ∀ᵐ x ∂P, x ∈ E → ⊥ < τ x) :
    ∃ T : Ω → EReal, (∀ t : ℝ, Rd P (Z t) {x | T x ≤ t}) ∧ (∀ᵐ x ∂P, x ∈ E → T x = τ x) ∧ ∀ᵐ x ∂P, ⊥ < T x := by
  -- the hulls
  have hH : ∀ t, ∃ H : Set Ω, Rd P (Z t) H ∧ (∀ᵐ x ∂P, x ∈ E → x ∈ H) ∧
      ∀ S, Rd P (Z t) S → (∀ᵐ x ∂P, x ∈ E → x ∉ S) → ∀ᵐ x ∂P, x ∈ H → x ∉ S := fun t => by
    obtain ⟨C, hC, h1, h2⟩ := exists_hull (hZ t) E
    refine ⟨Z t ⁻¹' C, Rd.pre hC, h1, fun S ⟨D, hD, hDe⟩ hS => ?_⟩
    have h3 := h2 D hD (by filter_upwards [hDe, hS] with x h4 h5 h6 using fun h7 => h5 h6 (h4.2 h7))
    filter_upwards [h3, hDe] with x h4 h5 h6 h7 using h4 h6 (h5.1 h7)
  choose H hHr hHE hK using hH
  have hmono : ∀ s t, s ≤ t → ∀ᵐ x ∂P, x ∈ H t → x ∈ H s := fun s t hst => by
    filter_upwards [hK t (H s)ᶜ (hm s t hst _ (hHr s).compl) ((hHE s).mono fun x hx h => not_not.2 (hx h))]
      with x hx h using not_not.1 (hx h)
  have hnull : ∀ t, NullMeasurableSet (H t) P := fun t => (hHr t).null (hZ t)
  let u : ℝ → ℝ≥0∞ := fun t => P (H t)
  have hu : Antitone u := fun s t hst => measure_mono_ae (hmono s t hst)
  let D : Set ℝ := {t | ¬ ContinuousAt u t} ∪ range (Rat.cast : ℚ → ℝ)
  have hD : D.Countable := hu.countable_not_continuousAt.union (countable_range _)
  have hDc : Countable D := hD.to_subtype
  have hDq : ∀ q : ℚ, (q : ℝ) ∈ D := fun q => Or.inr ⟨q, rfl⟩
  let A : ℝ → Set Ω := fun t => B t ∩ H t
  have hA : ∀ t, Rd P (Z t) (A t) := fun t => (hB t).inter (hHr t)
  let T : Ω → EReal := fun x => ⨅ s : D, ⨅ _ : x ∈ A s, ((s : ℝ) : EReal)
  have hTle : ∀ x (s : D), x ∈ A s → T x ≤ ((s : ℝ) : EReal) := fun x s h => (iInf_le _ s).trans (iInf_le _ h)
  have hTlt : ∀ x c, T x < c ↔ ∃ s : D, x ∈ A s ∧ ((s : ℝ) : EReal) < c := fun x c => by
    simp only [T, iInf_lt_iff, exists_prop]
  have hTr : ∀ q : ℝ, Rd P (Z q) {x | T x < q} := fun q => by
    refine (Rd.iUnion fun s : {s : D // (s : ℝ) < q} => hm _ _ s.2.le _ (hA s.1)).congr (ae_of_all _ fun x => ?_)
    show _ ↔ T x < q
    rw [hTlt, mem_iUnion]
    exact ⟨fun ⟨s, hs⟩ => ⟨s.1, hs, EReal.coe_lt_coe_iff.2 s.2⟩, fun ⟨s, hs, hq⟩ => ⟨⟨s, EReal.coe_lt_coe_iff.1 hq⟩, hs⟩⟩
  -- on `E` it is the given time
  have hTE : ∀ᵐ x ∂P, x ∈ E → T x = τ x := by
    filter_upwards [ae_all_iff.2 fun s : D => hE s, ae_all_iff.2 fun s : D => hHE s] with x h1 h2 hx
    refine le_antisymm (ereal_le_of_rat fun q hq => hTle x ⟨q, hDq q⟩ ⟨(h1 ⟨q, hDq q⟩ hx).2 hq.le, h2 _ hx⟩) ?_
    exact le_iInf fun s => le_iInf fun hs => (h1 s hx).1 hs.1
  refine ⟨T, fun t => ?_, hTE, ?_⟩
  · -- decided by the present
    have e1 : ∀ᵐ x ∂P, T x ≤ t → (∃ s : D, (s : ℝ) ≤ t ∧ x ∈ A s) ∨ x ∈ A t := by
      have h1 : ∀ s₀ : {s : D // t < (s : ℝ)}, ∀ᵐ x ∂P, x ∈ H s₀.1 →
          x ∉ (⋂ q : {q : ℚ // t < q ∧ (q : ℝ) < s₀.1}, {x | T x < ((q : ℚ) : ℝ)}) ∩ (A t)ᶜ := fun s₀ => by
        refine hK _ _ ((rd_iInter fun q => hm _ _ q.2.2.le _ (hTr _)).inter (hm _ _ s₀.2.le _ (hA t)).compl) ?_
        filter_upwards [hTE, hE t, hHE t] with x h2 h3 h4 hx ⟨h5, h6⟩
        refine h6 ⟨(h3 hx).2 (ereal_le_of_rat fun q hq => ?_), h4 hx⟩
        by_cases hq' : (q : ℝ) < s₀.1
        · have h7 := mem_iInter.1 h5 ⟨q, EReal.coe_lt_coe_iff.1 hq, hq'⟩
          rw [← h2 hx]; exact le_of_lt h7
        · obtain ⟨q', h8, h9⟩ := exists_rat_btwn s₀.2
          have h7 := mem_iInter.1 h5 ⟨q', h8, h9⟩
          rw [← h2 hx]
          exact (le_of_lt h7).trans (EReal.coe_le_coe_iff.2 (h9.le.trans (not_lt.1 hq')))
      filter_upwards [ae_all_iff.2 h1] with x h2 hx
      by_contra hc
      rw [not_or, not_exists] at hc
      obtain ⟨s₀, h3, -⟩ := (hTlt x ⊤).1 (hx.trans_lt (EReal.coe_lt_top t))
      have h4 : t < (s₀ : ℝ) := not_le.1 fun h => hc.1 s₀ ⟨h, h3⟩
      exact h2 ⟨s₀, h4⟩ h3.2 ⟨mem_iInter.2 fun q => hx.trans_lt (EReal.coe_lt_coe_iff.2 q.2.1), hc.2⟩
    have e2 : ∀ᵐ x ∂P, x ∈ A t → T x ≤ t := by
      by_cases ht : t ∈ D
      · exact ae_of_all _ fun x hx => hTle x ⟨t, ht⟩ hx
      have hct : ContinuousAt u t := not_not.1 fun h => ht (Or.inl h)
      let N : Set Ω := H t ∩ ⋂ q : {q : ℚ // t < q}, (H q)ᶜ
      have hNq : ∀ s, t < s → u s + P N ≤ u t := fun s hs => by
        obtain ⟨q, h1, h2⟩ := exists_rat_btwn hs
        refine (add_le_add_left (hu h2.le) _).trans ?_
        have h3 : Disjoint (H q) N := disjoint_right.2 fun x hx => mem_iInter.1 hx.2 ⟨q, h1⟩
        have h4 : P (H q ∪ N) = P (H q) + P N := measure_union₀' (hnull q) h3.aedisjoint
        show P (H q) + P N ≤ P (H t)
        rw [← h4]
        refine measure_mono_ae ?_
        filter_upwards [hmono t q h1.le] with x hx h5
        exact h5.elim hx fun h => h.1
      have hN : P N = 0 := by
        have h1 : Tendsto (fun s => u s + P N) (𝓝[>] t) (𝓝 (u t + P N)) :=
          (hct.tendsto.mono_left nhdsWithin_le_nhds).add_const _
        have h2 : u t + P N ≤ u t := le_of_tendsto h1 (eventually_mem_nhdsWithin.mono fun s hs => hNq s hs)
        have h3 : u t ≠ ⊤ := measure_ne_top _ _
        by_contra h4
        exact absurd h2 (not_le.2 (ENNReal.lt_add_right h3 h4))
      have h5 : ∀ q : {q : ℚ // t < q}, ∀ᵐ x ∂P, x ∈ H q → x ∉ A t ∩ (B q)ᶜ := fun q => by
        refine hK _ _ ((hm _ _ q.2.le _ (hA t)).inter (hB q).compl) ?_
        filter_upwards [hE t, hE q] with x h6 h7 hx ⟨h8, h9⟩
        exact h9 ((h7 hx).2 (((h6 hx).1 h8.1).trans (EReal.coe_le_coe_iff.2 q.2.le)))
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN, ae_all_iff.2 h5, ae_all_iff.2 fun q : ℚ =>
        ae_all_iff.2 fun q' : {q' : ℚ // q' ≤ q} => hmono q' q (by exact_mod_cast q'.2)] with x h6 h7 h8 hx
      have h9 : ∃ q : {q : ℚ // t < q}, x ∈ H q := by
        by_contra hc
        rw [not_exists] at hc
        exact h6 ⟨hx.2, mem_iInter.2 hc⟩
      obtain ⟨q, hq⟩ := h9
      refine ereal_le_of_rat fun q' hq' => ?_
      have g1 : t < ((min q'  q : ℚ) : ℝ) := by
        rw [Rat.cast_min]; exact lt_min (EReal.coe_lt_coe_iff.1 hq') q.2
      have g2 := h8 q ⟨min q' q, min_le_right _ _⟩ hq
      have g3 : x ∈ B ((min q' q : ℚ) : ℝ) := not_not.1 fun h => h7 ⟨_, g1⟩ g2 ⟨hx, h⟩
      exact (hTle x ⟨_, hDq (min q' q)⟩ ⟨g3, g2⟩).trans (EReal.coe_le_coe_iff.2 (Rat.cast_le.2 (min_le_left _ _)))
    refine (rd_union (Rd.iUnion fun s : {s : D // (s : ℝ) ≤ t} => hm _ _ s.2 _ (hA s.1)) (hA t)).congr ?_
    filter_upwards [e1, e2] with x h1 h2
    show _ ↔ T x ≤ t
    rw [mem_union, mem_iUnion]
    constructor
    · rintro (⟨s, hs⟩ | h)
      · exact (hTle x s.1 hs).trans (EReal.coe_le_coe_iff.2 s.2)
      · exact h2 h
    · intro h
      exact (h1 h).imp (fun ⟨s, h3, h4⟩ => ⟨⟨s, h3⟩, h4⟩) id
  · -- it is not `⊥`
    have h1 : ∀ s₀ : D, ∀ᵐ x ∂P, x ∈ H s₀ → x ∉ ⋂ q : {q : ℚ // (q : ℝ) < s₀}, {x | T x < ((q : ℚ) : ℝ)} := fun s₀ => by
      refine hK _ _ (rd_iInter fun q => hm _ _ q.2.le _ (hTr _)) ?_
      filter_upwards [hTE, h0] with x h2 h3 hx h4
      obtain ⟨q, h5, h6⟩ := EReal.lt_iff_exists_rat_btwn.1 (lt_min (h3 hx) (EReal.bot_lt_coe (s₀ : ℝ)))
      have h7 := mem_iInter.1 h4 ⟨q, EReal.coe_lt_coe_iff.1 (h6.trans_le (min_le_right _ _))⟩
      have h8 : T x < ((q : ℝ) : EReal) := h7
      rw [h2 hx] at h8
      exact absurd (h6.trans_le (min_le_left _ _)) (not_lt.2 h8.le)
    filter_upwards [ae_all_iff.2 h1] with x h2
    refine bot_lt_iff_ne_bot.2 fun h => ?_
    obtain ⟨s₀, h3, -⟩ := (hTlt x ⊤).1 (h ▸ bot_lt_top)
    exact h2 s₀ h3.2 (mem_iInter.2 fun q => by show T x < _; rw [h]; exact EReal.bot_lt_coe _)

end IGBlueprint.Lib.N30_5FinHel
