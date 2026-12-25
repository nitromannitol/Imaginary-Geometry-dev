import MoT.SrfFan

/-! # Piece 15.O1: an almost sure property of the curve holds in all beads -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S15O1

/-- A property of the entry, if there is one, is measurable. -/
theorem measurableSet_all {X : Type} [MeasurableSpace X] {A : Set X} (hA : MeasurableSet A) :
    MeasurableSet {o : Option X | ∀ x, o = some x → x ∈ A} := by
  have e : {o : Option X | ∀ x, o = some x → x ∈ A} = {none} ∪ some '' A := by
    ext o; cases o <;> simp
  rw [e]
  exact (MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)).union
    (MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨A, hA, rfl⟩))

/-- Adding a second variable to an entry is measurable. -/
theorem measurable_option_pair {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] :
    Measurable fun p : Option X × Y => p.1.map fun x => (x, p.2) := by
  let g : Option X → X ⊕ Unit := fun o => o.elim (Sum.inr ()) Sum.inl
  have hg : Measurable g := by
    intro B hB
    have e : g ⁻¹' B = {o : Option X | ∀ x, o = some x → x ∈ Sum.inl ⁻¹' B} ∩
        {o | o = none → Sum.inr () ∈ B} := by
      ext o; cases o <;> simp [g]
    rw [e]
    refine (measurableSet_all (measurable_inl hB)).inter ?_
    by_cases h : Sum.inr () ∈ B
    · simp only [h, implies_true, ofPred_true, MeasurableSet.univ]
    · have : {o : Option X | o = none → Sum.inr () ∈ B} = {none}ᶜ := by ext o; simp [h]
      rw [this]
      exact (MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)).compl
  let f : (X × Y) ⊕ (Unit × Y) → Option (X × Y) := Sum.elim some fun _ => none
  have hf : Measurable f := measurable_some.sumElim measurable_const
  have e : (fun p : Option X × Y => p.1.map fun x => (x, p.2)) =
      f ∘ (MeasurableEquiv.sumProdDistrib X Unit Y) ∘ fun p => (g p.1, p.2) := by
    funext ⟨o, y⟩; cases o <;> rfl
  rw [e]
  exact hf.comp ((MeasurableEquiv.sumProdDistrib X Unit Y).measurable.comp ((hg.comp measurable_fst).prodMk measurable_snd))

theorem measurable_attach {U : Window} {n : ℕ} : Measurable (attach (U := U) (n := n)) := by
  refine measurable_pi_iff.2 fun i => ?_
  have h1 : Measurable fun q : (ℝ × Fld U) × (Fin n → Curve) => (q.1.1, q.1.2, q.2) := by fun_prop
  have h2 : Measurable fun p : RawChain (Fld U) × (ℕ → Fin n → Curve) => (p.1 i, p.2 i) := by fun_prop
  have e : (fun p : RawChain (Fld U) × (ℕ → Fin n → Curve) => attach p i) =
      Option.map (fun q : (ℝ × Fld U) × (Fin n → Curve) => (q.1.1, q.1.2, q.2)) ∘
        (fun p : Option (ℝ × Fld U) × (Fin n → Curve) => p.1.map fun x => (x, p.2)) ∘ fun p => (p.1 i, p.2 i) := by
    funext p
    simp only [attach, Function.comp_apply, Option.map_map]
    rfl
  rw [e]
  exact (measurable_option_map h1).comp (measurable_option_pair.comp h2)

/-- **All beads at once.** A measurable property which holds almost surely for the curves holds almost surely in all beads. -/
theorem ae_beads {γ W : ℝ} {n : ℕ} {μ : Measure (Fin n → Curve)} {G : Set (Fin n → Curve)} (hG : MeasurableSet G)
    (h : ∀ᵐ c ∂asProb μ, c ∈ G) :
    ∀ᵐ r ∂rawDecorated γ W μ, ∀ i l h c, r i = some (l, h, c) → c ∈ G := by
  have h1 : ∀ᵐ r ∂rawDecorated γ W μ, ∀ i, ∀ x, r i = some x → x ∈ {x : ℝ × Dec hWin n | x.2.2 ∈ G} := by
    have hA : MeasurableSet {x : ℝ × Dec hWin n | x.2.2 ∈ G} := (measurable_snd.comp measurable_snd) hG
    refine ae_all_iff.2 fun i => (ae_map_iff measurable_attach.aemeasurable
      ((measurableSet_all hA).preimage (measurable_pi_apply i))).2 ?_
    have h2 : ∀ᵐ c ∂Measure.infinitePi fun _ : ℕ => asProb μ, c i ∈ G :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ => asProb μ) i).quasiMeasurePreserving.ae h
    have h3 : ∀ᵐ p ∂(rawWedge γ W).prod (Measure.infinitePi fun _ : ℕ => asProb μ), p.2 i ∈ G :=
      Measure.quasiMeasurePreserving_snd.ae h2
    filter_upwards [h3] with p hp x hx
    obtain ⟨q, -, rfl⟩ := Option.map_eq_some_iff.1 hx
    exact hp
  filter_upwards [h1] with r hr i l h c hx
  exact hr i _ hx

/-- The same for one curve. -/
theorem ae_oneCurve {μ : Measure Curve} {G : Set Curve} (hG : MeasurableSet G) (h : ∀ᵐ c ∂μ, c ∈ G) :
    ∀ᵐ c ∂oneCurve μ, c 0 ∈ G :=
  (ae_map_iff (measurable_pi_iff.2 fun _ => measurable_id).aemeasurable (hG.preimage (measurable_pi_apply 0))).2 h

end MoT.S15O1
