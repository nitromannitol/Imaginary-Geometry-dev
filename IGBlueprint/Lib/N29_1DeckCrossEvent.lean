import IGBlueprint.Lib.N29_1DeckCrossCount
import IGBlueprint.Lib.N29_1RationalTransfer

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N29_1
open IGBlueprint N29_2

/-- Translating each of the two lifted paths by a possibly different whole turn
simply reindexes the reference decks. -/
theorem deck_side_shift {f b F B : ℝ → ℂ} (hf : ProperLine f) (hF : ProperLine F)
    (w : ℂ) (a d : ℤ) (c : ℝ)
    (hF' : ∀ t, F t = deck a (f (t+c)+w))
    (hB' : ∀ t, B t = deck d (b (t+c)+w)) (i : ℤ) (t : ℝ) :
    (B t ∈ upSet (deck i ∘ F) ↔ b (t+c) ∈ upSet (deck (i+a-d) ∘ f)) ∧
    (B t ∈ downSet (deck i ∘ F) ↔ b (t+c) ∈ downSet (deck (i+a-d) ∘ f)) := by
  let v := w+(fullTurn : ℂ)*d*Complex.I
  have he (s : ℝ) : deck i (F s) = deck (i+a-d) (f (s+c))+v := by
    rw [hF']
    simp [deck,v]
    push_cast
    ring
  have hR : range (deck i ∘ F) = (fun z => z+v) '' range (deck (i+a-d) ∘ f) := by
    ext z
    constructor
    · rintro ⟨s,rfl⟩
      exact ⟨deck (i+a-d) (f (s+c)),mem_range_self (s+c),(he s).symm⟩
    · rintro ⟨_,⟨s,rfl⟩,rfl⟩
      refine ⟨s-c,?_⟩
      change deck i (F (s-c)) = _
      rw [he,sub_add_cancel]
      rfl
  have hB'' : B t = b (t+c)+v := by rw [hB']; simp [deck,v]; ring
  rw [hB'']
  exact sides_translate (properLine_deck hf _) (properLine_deck hF _) hR _

/-- The event of crossing some deck does not depend on the separate
whole-turn choices of the two lifted paths. -/
theorem deckTransition_shift {f b F B : ℝ → ℂ} (hf : ProperLine f) (hF : ProperLine F)
    (w : ℂ) (a d : ℤ) (c : ℝ)
    (hF' : ∀ t, F t = deck a (f (t+c)+w))
    (hB' : ∀ t, B t = deck d (b (t+c)+w)) (e : Side) (s t : ℝ) :
    DeckTransition e F B s t ↔ DeckTransition e f b (s+c) (t+c) := by
  constructor
  · rintro ⟨i,u,v,hs,huv,ht,h1,h2⟩
    have hU := deck_side_shift hf hF w a d c hF' hB' i u
    have hV := deck_side_shift hf hF w a d c hF' hB' i v
    refine ⟨i+a-d,u+c,v+c,by linarith,by linarith,by linarith,?_,?_⟩
    · cases e <;> exact (by first | exact hU.1.mp h1 | exact hU.2.mp h1)
    · cases e <;> exact (by first | exact hV.1.mp h2 | exact hV.2.mp h2)
  · rintro ⟨i,u,v,hs,huv,ht,h1,h2⟩
    let j := i-a+d
    have hj : j+a-d = i := by dsimp [j]; omega
    have hU := deck_side_shift hf hF w a d c hF' hB' j (u-c)
    have hV := deck_side_shift hf hF w a d c hF' hB' j (v-c)
    rw [hj,sub_add_cancel] at hU hV
    refine ⟨j,u-c,v-c,by linarith,by linarith,by linarith,?_,?_⟩
    · cases e <;> exact (by first | exact hU.1.mpr h1 | exact hU.2.mpr h1)
    · cases e <;> exact (by first | exact hV.1.mpr h2 | exact hV.2.mpr h2)

/-- Strict side visits in an open interval can be detected at rational times. -/
theorem deckTransition_iff_rational {f b : ℝ → ℂ} (hf : ProperLine f) (hb : Continuous b)
    (e : Side) (s t : ℝ) :
    DeckTransition e f b s t ↔ ∃ i : ℤ, ∃ u v : ℚ,
      s < (u : ℝ) ∧ u < v ∧ (v : ℝ) < t ∧
      b u ∈ e.select (upSet (deck i ∘ f)) (downSet (deck i ∘ f)) ∧
      b v ∈ e.opp.select (upSet (deck i ∘ f)) (downSet (deck i ∘ f)) := by
  constructor
  · rintro ⟨i,u,v,hu,huv,hv,h1,h2⟩
    let k := (u+v)/2
    let S := e.select (upSet (deck i ∘ f)) (downSet (deck i ∘ f))
    let T := e.opp.select (upSet (deck i ∘ f)) (downSet (deck i ∘ f))
    have hS : IsOpen S := by cases e <;> exact (by first | exact (properLine_deck hf i).sides.1 | exact (properLine_deck hf i).sides.2.1)
    have hT : IsOpen T := by cases e <;> exact (by first | exact (properLine_deck hf i).sides.1 | exact (properLine_deck hf i).sides.2.1)
    obtain ⟨q,hq,hqs,hqk⟩ := Rat.denseRange_cast.exists_mem_open
      ((hS.preimage hb).inter (isOpen_Ioo (a := s) (b := k))) ⟨u,h1,hu,by dsimp [k]; linarith⟩
    obtain ⟨r,hr,hrk,hrt⟩ := Rat.denseRange_cast.exists_mem_open
      ((hT.preimage hb).inter (isOpen_Ioo (a := k) (b := t))) ⟨v,h2,by dsimp [k]; linarith,hv⟩
    exact ⟨i,q,r,hqs,by exact_mod_cast hqk.trans hrk,hrt,hq,hr⟩
  · rintro ⟨i,u,v,hu,huv,hv,h1,h2⟩
    exact ⟨i,u,v,hu,by exact_mod_cast huv,hv,h1,h2⟩

/-- Borel representatives for the crossing events and the bounded extreme-deck
conditions, using only evaluations of the two continuous lines. -/
theorem exists_measurable_deckTransition {Ω : Type} [MeasurableSpace Ω]
    {f b : Ω → ℝ → ℂ} (hf : ∀ q : ℚ, Measurable fun ω => f ω q)
    (hb : ∀ q : ℚ, Measurable fun ω => b ω q) (e : Side) (s t : ℝ) :
    ∃ E : Set Ω, MeasurableSet E ∧ ∀ ω, ProperLine (f ω) → Continuous (b ω) →
      (ω ∈ E ↔ DeckTransition e (f ω) (b ω) s t) := by
  choose U hUm hU using fun i : ℤ => fun q : ℚ =>
    exists_measurableSet_mem_upSet' (fun q' => (hf q').add measurable_const) (hb q)
      (f := fun ω => deck i ∘ f ω)
  choose D hDm hD using fun i : ℤ => fun q : ℚ =>
    exists_measurableSet_mem_downSet (fun q' => (hf q').add measurable_const) (hb q)
      (f := fun ω => deck i ∘ f ω)
  let E := ⋃ i : ℤ, ⋃ qr : {qr : ℚ × ℚ // s < (qr.1 : ℝ) ∧ qr.1 < qr.2 ∧ (qr.2 : ℝ) < t},
      e.select (U i qr.1.1) (D i qr.1.1) ∩ e.opp.select (U i qr.1.2) (D i qr.1.2)
  refine ⟨E,MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun qr => ?_,?_⟩
  · cases e <;> exact (by first | exact (hUm i _).inter (hDm i _) | exact (hDm i _).inter (hUm i _))
  · intro ω hfw hbw
    rw [deckTransition_iff_rational hfw hbw]
    constructor
    · intro he
      obtain ⟨i,hi⟩ := mem_iUnion.1 he
      obtain ⟨qr,hqr⟩ := mem_iUnion.1 hi
      have hfi := properLine_deck hfw i
      refine ⟨i,qr.1.1,qr.1.2,qr.2.1,qr.2.2.1,qr.2.2.2,?_,?_⟩
      · cases e <;> exact (by first | exact (hU i _ ω hfi).1 hqr.1 | exact (hD i _ ω hfi).1 hqr.1)
      · cases e <;> exact (by first | exact (hU i _ ω hfi).1 hqr.2 | exact (hD i _ ω hfi).1 hqr.2)
    · rintro ⟨i,u,v,hu,huv,hv,h1,h2⟩
      have hfi := properLine_deck hfw i
      refine mem_iUnion.2 ⟨i,mem_iUnion.2 ⟨⟨(u,v),hu,huv,hv⟩,?_,?_⟩⟩
      · cases e <;> exact (by first | exact (hU i _ ω hfi).2 h1 | exact (hD i _ ω hfi).2 h1)
      · cases e <;> exact (by first | exact (hU i _ ω hfi).2 h2 | exact (hD i _ ω hfi).2 h2)

end IGBlueprint.Lib.N29_1
