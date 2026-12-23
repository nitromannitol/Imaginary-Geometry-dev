import IGBlueprint.Lib.N69_2FinGapInt

/-!
# Node 69.2, `GapStep`: the record of a copy with its walks

`vee K w u i`: the record of the landing and the two walks of the copy `i`, on the event of a regular landing. `given_res`: a conditional law given such a record
is one on the event. **`vee_good`**: given `vee`, the fields in the cells between the walks have the laws of their words.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2FinLaw (GoodAt wks Into)
open IGBlueprint.Lib.N47_2Fin (tipPlan)

attribute [-instance] curveTopology

section Res

variable {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} [IsFiniteMeasure P] {E : Set Ω} {F : Ω → X} {V : Ω → Bool × X} {κ : Bool × X → Measure Ω}

/-- **A conditional law given a record which knows the event `E` is one on the event.** -/
theorem given_res (h : Given P V id κ) (hE : NullMeasurableSet E P) (hF : AEMeasurable F (P.restrict E)) (h1 : ∀ g ∈ E, V g = (true, F g))
    (h0 : ∀ g ∉ E, (V g).1 = false) : Given (P.restrict E) F id fun x => κ (true, x) := by
  have hm : Measurable (Prod.mk true : X → Bool × X) := measurable_prodMk_left
  have hV : ∀ᵐ g ∂P.restrict E, V g = (true, F g) := (ae_restrict_iff'₀ hE).2 (ae_of_all _ h1)
  have hac' : ((P.restrict E).map F).map (Prod.mk true) ≪ P.map V := by
    rw [AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hF, Measure.map_congr (show Prod.mk true ∘ F =ᵐ[P.restrict E] V from hV.mono fun g hg => hg.symm)]
    refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
    rw [Measure.map_apply_of_aemeasurable h.1 hs] at h0
    rw [Measure.map_apply_of_aemeasurable h.1.restrict hs]
    exact le_antisymm ((Measure.restrict_le_self _).trans h0.le) bot_le
  refine ⟨hF, aemeasurable_id, (h.2.2.1.mono_ac hac').comp_measurable hm, ae_of_ae_map hm.aemeasurable (hac'.ae_le h.2.2.2.1), fun A C hA hC => ?_⟩
  have hB : MeasurableSet (({true} : Set Bool) ×ˢ A) := (measurableSet_singleton true).prod hA
  have h5 := h.2.2.2.2 _ C hB hC
  have hFA : NullMeasurableSet (F ⁻¹' A) (P.restrict E) := hF.nullMeasurableSet_preimage hA
  have e1 : V ⁻¹' (({true} : Set Bool) ×ˢ A) = F ⁻¹' A ∩ E := by
    ext g
    constructor
    · rintro ⟨a1, a2⟩
      have hg : g ∈ E := by
        by_contra hn
        have := h0 g hn
        rw [show (V g).1 = true from a1] at this; exact absurd this (by simp)
      rw [h1 g hg] at a2
      exact ⟨a2, hg⟩
    · rintro ⟨a1, a2⟩
      show V g ∈ ({true} : Set Bool) ×ˢ A
      rw [h1 g a2]; exact ⟨rfl, a1⟩
  have e2 : {g | V g ∈ ({true} : Set Bool) ×ˢ A ∧ id g ∈ C} = {g | F g ∈ A ∧ id g ∈ C} ∩ E := by
    ext g
    have := congrArg (g ∈ ·) e1
    simp only [mem_preimage, mem_inter_iff, eq_iff_iff] at this
    show V g ∈ _ ∧ _ ↔ _
    rw [this]; exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
  rw [e2, e1] at h5
  rw [Measure.restrict_apply₀' hE, h5, Measure.restrict_restrict₀ hFA]
  refine lintegral_congr_ae ?_
  have h6 := ae_restrict_of_ae (μ := P.restrict E) (s := F ⁻¹' A) hV
  rw [Measure.restrict_restrict₀ hFA] at h6
  filter_upwards [h6] with g hg
  rw [hg]

omit [IsFiniteMeasure P] in
/-- The record is measurable. -/
theorem res_meas (hE : NullMeasurableSet E P) (hF : AEMeasurable F (P.restrict E)) {x₀ : X} [DecidablePred (· ∈ E)] :
    AEMeasurable (fun g => if g ∈ E then (true, F g) else (false, x₀)) P := by
  classical
  obtain ⟨E', -, hE', he⟩ := hE.exists_measurable_superset_ae_eq
  refine ⟨fun g => if g ∈ E' then (true, hF.mk F g) else (false, x₀), Measurable.ite hE' (measurable_const.prodMk hF.measurable_mk) measurable_const, ?_⟩
  filter_upwards [he.mem_iff, (ae_restrict_iff'₀ hE).1 hF.ae_eq_mk] with g a1 a2
  by_cases hg : g ∈ E
  · rw [ite_eq_left hg, ite_eq_left (a1.2 hg), a2 hg]
  · rw [ite_eq_right hg, ite_eq_right fun h => hg (a1.1 h)]

end Res

variable {K : ℝ} {w : Word} {u : ℂ}

/-- The type of the records. -/
abbrev Rec := (Curve × ℤ × ℝ) × (Curve × Curve)

/-- The data of the copy `i`, with the walks and the field. -/
abbrev stC (K : ℝ) (w : Word) (u : ℂ) (i : ℕ) (g : HField) : Steps := stp (low K w u g) (cpyN (low K w u g) i)
abbrev fdC (K : ℝ) (w : Word) (u : ℂ) (i : ℕ) (g : HField) : HField := ofV (low K w u g) (cpyN (low K w u g) i)
abbrev wkC (K : ℝ) (w : Word) (u : ℂ) (i : ℕ) (g : HField) : Curve × Curve := wks K (stC K w u i g) (fdC K w u i g)

/-- The record of the landing and the walks of the copy, on the event of a regular landing. -/
def vee (K : ℝ) (w : Word) (u : ℂ) (i : ℕ) (g : HField) : Bool × Rec :=
  open Classical in if g ∈ Reg K w u then (true, ((low K w u g).record, wkC K w u i g)) else (false, ((Curve.const pole, 0, 0), (Curve.const pole, Curve.const pole)))

theorem vee_in {i : ℕ} {g : HField} (hg : g ∈ Reg K w u) : vee K w u i g = (true, ((low K w u g).record, wkC K w u i g)) := ite_eq_left hg
theorem vee_out {i : ℕ} {g : HField} (hg : g ∉ Reg K w u) : (vee K w u i g).1 = false := by unfold vee; rw [ite_eq_right hg]

/-- Fields with the same record have the same data of the copy. -/
theorem stC_same {i : ℕ} {g g' : HField} (h : (low K w u g).record = (low K w u g').record) :
    stC K w u i g = stC K w u i g' ∧ cpyN (low K w u g) i = cpyN (low K w u g') i := by
  have hs : SameRecord.sameSetting (low K w u g) (low K w u g') := ⟨rfl, rfl, rfl, h⟩
  have e : cpyN (low K w u g) i = cpyN (low K w u g') i := by unfold cpyN; rw [SameRecord.index_eq hs]
  exact ⟨by unfold stC; rw [e, stp_same hs], e⟩

/-- **The cells of the copy, given its record.** -/
theorem vee_good (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (i : ℕ) : AEMeasurable (vee K w u i) (w.field K) ∧ NullMeasurableSet (Reg K w u) (w.field K) ∧
    AEMeasurable (fdC K w u i) ((w.field K).restrict (Reg K w u)) ∧ AEMeasurable (wkC K w u i) ((w.field K).restrict (Reg K w u)) ∧
    ∀ κ, Given (w.field K) (vee K w u i) id κ → ∀ᵐ g ∂w.field K, g ∈ Reg K w u →
      Into (wkC K w u i g).1 (wkC K w u i g).2 ∧
      GoodAt K ((stC K w u i g).word (dual K) 0 0, 0) (wkC K w u i g).1 (wkC K w u i g).2 ((κ (vee K w u i g)).map (fdC K w u i)) := by
  classical
  have hprob : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  obtain ⟨h1, h2, κ₀, h3⟩ := low_rdm hK hu (w := w) i
  have hsl : ∀ᵐ g ∂(w.field K).restrict (Reg K w u), N62_7Fin.Slit (low K w u g).stem (low K w u g).z (low K w u g).x (low K w u g).port (low K w u g).seam :=
    h2.mono fun g h => h.slit
  have hθ : ∀ g, (low K w u g).θ = Side.right.θ := fun g => by show Side.right.θ + π - π = _; ring
  have hG : ∀ᵐ g ∂(w.field K).restrict (Reg K w u), (stC K w u i g).permits (dual K) tipPlan := hsl.mono fun g h =>
    stp_permits hK rfl (hθ g) h (min_le_right _ _) (gap_ne h.mid) (low_window hK hw g)
  have hH : ∀ᵐ g ∂(w.field K).restrict (Reg K w u), Hgh K (stC K w u i g) := hsl.mono fun g h =>
    stp_hgh hK rfl (hθ g) h (gap_ne h.mid) (low_window hK hw g)
  have hW : AEMeasurable (wkC K w u i) ((w.field K).restrict (Reg K w u)) := h3.wks_aem hK.1 hG
  have hF : AEMeasurable (fun g => ((low K w u g).record, wkC K w u i g)) ((w.field K).restrict (Reg K w u)) := h3.given.1.prodMk hW
  have hI := h3.into hK.1 hG hH
  let ψ : Curve × ℤ × ℝ → Word := fun r => if h : ∃ g, (low K w u g).record = r then (stC K w u i h.choose).word (dual K) 0 0 else ⟨[], []⟩
  have hψ : ∀ g, (stC K w u i g).word (dual K) 0 0 = ψ ((low K w u g).record) := fun g => by
    have h : ∃ g', (low K w u g').record = (low K w u g).record := ⟨g, rfl⟩
    show _ = dite _ _ _
    rw [dite_eq_left h, (stC_same h.choose_spec).1]
  have hne : Nonempty (Curve × ℤ × ℝ) := ⟨(Curve.const pole, 0, 0)⟩
  refine ⟨res_meas (x₀ := ((Curve.const pole, 0, 0), (Curve.const pole, Curve.const pole))) h1 hF, h1, h3.fld, hW, fun κ hκ => ?_⟩
  have h4 := given_res hκ h1 hF (fun g hg => vee_in hg) fun g hg => vee_out hg
  have h5 := h3.good hK.1 hG (ae_of_all _ hψ) (κ' := fun x => κ (true, x)) h4
  filter_upwards [(ae_restrict_iff'₀ h1).1 h5, (ae_restrict_iff'₀ h1).1 hI] with g a1 a2 hg
  refine ⟨a2 hg, ?_⟩
  rw [vee_in hg]
  exact a1 hg

/-- The field of the copy is measurable on the fibres. -/
theorem fdC_fib (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (i : ℕ) {A : Type} [MeasurableSpace A] {Z : HField → A} {κ : A → Measure HField}
    (h : Given (w.field K) Z id κ) : ∀ᵐ g ∂w.field K, (∀ᵐ g' ∂κ (Z g), g' ∈ Reg K w u) → AEMeasurable (fdC K w u i) (κ (Z g)) := by
  have hprob : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  obtain ⟨-, h1, h2, -⟩ := vee_good hK hw hu i
  filter_upwards [given_fib h ((ae_restrict_iff'₀ h1).1 h2.ae_eq_mk)] with g a1 a2
  exact ⟨_, h2.measurable_mk, by filter_upwards [a1, a2] with g' b1 b2 using b1 b2⟩

end IGBlueprint.Lib.N69_2Fin
