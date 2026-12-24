import IGBlueprint.Lib.N11_4TrimChoiceMeas

/-! # Node 11.4: the part `TrimFit` of `GeomStep`

A Borel set which holds the trimmed records of all chords, and on which every good curve satisfies `TrimFit`. -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology Metric TopologicalSpace
open scoped NNReal ENNReal Real

noncomputable section

namespace IGBlueprint.Lib.N11_4
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg IGBlueprint.Lib.N11_4F
  IGBlueprint.Lib.N11_4BorelChart

namespace Choice
open ChoiceMeas

local instance : BorelSpace Sph := ⟨rfl⟩
local instance : MetricSpace Sph := CurveBorel.sphMetric

theorem mem_dil_exp_iff (a : ℝ) (X : Set Sph) (p : Sph) :
    p ∈ dilation (Real.exp a) '' X ↔ dilation (Real.exp (-a)) p ∈ X := by
  have e : ∀ (b : ℝ) (q : Sph), dilation (Real.exp (-b)) (dilation (Real.exp b) q) = q ∧
      dilation (Real.exp b) (dilation (Real.exp (-b)) q) = q := fun b q => by
    induction q using OnePoint.rec with
    | infty => exact ⟨rfl, rfl⟩
    | coe w =>
      constructor
      · show ((((Real.exp (-b) : ℂ) * ((Real.exp b : ℂ) * w) : ℂ)) : Sph) = (w : Sph)
        rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
          Complex.ofReal_one, one_mul]
      · show ((((Real.exp b : ℂ) * ((Real.exp (-b) : ℂ) * w) : ℂ)) : Sph) = (w : Sph)
        rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
          Complex.ofReal_one, one_mul]
  constructor
  · rintro ⟨q, hq, rfl⟩
    rwa [(e a q).1]
  · exact fun h => ⟨_, h, (e a p).2⟩

/-- A line of a valid box is closed. -/
private theorem box_line_closed {B : EndBox} (hB : B.valid) : IsClosed B.v := by
  have hf : IsCompact EndBox.frame := by
    have e : EndBox.frame = Set.Icc (-4 : ℝ) 5 ×ℂ Set.Icc (-4) 4 := by
      ext z
      rw [EndBox.frame, Complex.mem_reProdIm, mem_setOf_eq, abs_le]
      rfl
    rw [e]
    exact isCompact_Icc.reProdIm isCompact_Icc
  have h : IsCompact {z ∈ EndBox.frame | z.re = 0} :=
    hf.inter_right (isClosed_eq Complex.continuous_re continuous_const)
  exact (h.image_of_continuousOn (hB.1.mono fun z hz => hz.1)).isClosed

theorem measurableSet_onGates {J : Junction} {κ : Shape} (h : FlankBoxes J κ) (c₀ : Curve) (D₀ : ℝ) (t : Side)
    {α : Type} [MeasurableSpace α] {D : α → ℝ} {c : α → Curve} (hD : Measurable D) (hc : Measurable c) :
    MeasurableSet {z | OnGates J κ c₀ D₀ (D z) t (c z)} := by
  unfold OnGates
  cases e : J.flank κ t with
  | none => simp
  | some P =>
    have hB := h t P e
    have m : MeasurableSet {z | cutPoint J.e (c z) ∈ P.X.gate J.e (D z + P.off)} := by
      have eq : {z | cutPoint J.e (c z) ∈ P.X.gate J.e (D z + P.off)} =
          (fun z => dilation (Real.exp (-(J.e.sign * (D z + P.off)))) (cutPoint J.e (c z))) ⁻¹' P.X.B.v := by
        ext z
        exact mem_dil_exp_iff _ _ _
      rw [eq]
      exact (measurable_dil ((hD.add_const _).const_mul _).neg ((measurable_cutPoint J.e).comp hc))
        (box_line_closed hB).measurableSet
    have eq : {z : α | ∀ Q, some P = some Q →
          (c₀.cutTo J.e (cutOf J κ t D₀)).finish ∈ Q.X.gate J.e (D₀ + Q.off) ∧
            cutPoint J.e (c z) ∈ Q.X.gate J.e (D z + Q.off)} =
        {_z : α | (c₀.cutTo J.e (cutOf J κ t D₀)).finish ∈ P.X.gate J.e (D₀ + P.off)} ∩
          {z | cutPoint J.e (c z) ∈ P.X.gate J.e (D z + P.off)} := by
      ext z
      simp only [Option.some.injEq, mem_inter_iff, mem_ofPred_eq, forall_eq']
    rw [eq]
    exact (MeasurableSet.const _).inter m

theorem hits_closing {J : Junction} {κ : Shape} (h : FlankBoxes J κ) (c₀ : Curve) (D₀ : ℝ) (t : Side)
    {α : Type} [MeasurableSpace α] {D : α → ℝ} {c : α → Curve} (hD : Measurable D) (hc : Measurable c) :
    Hits fun z => closing J κ c₀ D₀ (D z) t (c z) := fun V hV => by
  have m := measurableSet_closing_meets h c₀ D₀ t (α := α) (s := fun _ => 0) (D := D) (c := c)
    measurable_const hD hc hV
  simpa only [image_dil_zero] using m

/-- **The part `TrimFit` of `GeomStep`.** -/
theorem fitStep (κ : Shape) : Every κ fun J₀ J₁ r₀ r₁ ρ N₀ B₀ _ W _ x₀ =>
    ∃ G : Set MidRec, MeasurableSet G ∧
      (∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x → trim J₀ J₁ κ x ∈ G) ∧
      ∀ z ∈ G, ∀ R : Curve, Good J₀ J₁ κ x₀ W R z → TrimFit J₀ J₁ κ x₀ R z := by
  intro J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ st _ _ _
  have hB : (J₀.box κ).F.box.valid := (box_valid st.ends.ok₀ st.allows₀).1
  have h₀ : FlankBoxes J₀ κ := flankBoxes st.ends.ok₀ κ
  have h₁ : FlankBoxes J₁ κ := flankBoxes st.ends.ok₁ κ
  have mD : Measurable fun z : MidRec => z.1.1 := measurable_fst.comp measurable_fst
  have mD' : Measurable fun z : MidRec => z.1.2 := measurable_snd.comp measurable_fst
  have mc : ∀ t, Measurable fun z : MidRec => z.2.1 t := fun t =>
    (measurable_pi_apply t).comp (measurable_fst.comp measurable_snd)
  have mP : Measurable fun z : MidRec => z.2.2 := measurable_snd.comp measurable_snd
  let G : Set MidRec := {z | (∀ t, OnGates J₀ κ (x₀.c t) x₀.D₀ z.1.1 t (z.2.1 t)) ∧
    (∀ t, OnGates J₁ κ (x₀.c t) x₀.D₁ z.1.2 t (z.2.1 t)) ∧
    (∀ t, (flankSet J₀ J₁ κ x₀ z t ∩ halfᶜ).Nonempty) ∧ z.2.2.start ∈ (J₀.box κ).F.box.v}
  have wall : ∀ t, MeasurableSet {z : MidRec | (flankSet J₀ J₁ κ x₀ z t ∩ halfᶜ).Nonempty} := by
    intro t
    have HF : Hits fun z : MidRec => flankSet J₀ J₁ κ x₀ z t :=
      (Hits.union (fun V hV => mc t (measurableSet_trace_meets hV)) (hits_closing h₀ _ _ t mD (mc t))).union
        (hits_closing h₁ _ _ t mD' (mc t))
    have cF : ∀ z : MidRec, IsClosed (flankSet J₀ J₁ κ x₀ z t) := fun z =>
      (((isCompact_trace _).union (isCompact_closing h₀ _ _ _ _ _)).union
        (isCompact_closing h₁ _ _ _ _ _)).isClosed
    have m := measurableSet_inter_closed HF HF cF cF
      (N17_2Far.isOpen_half : IsOpen (half : Set Sph)).isClosed_compl
    simpa only [inter_self] using m
  have mG : MeasurableSet G := by
    have e : G = (⋂ t, {z : MidRec | OnGates J₀ κ (x₀.c t) x₀.D₀ z.1.1 t (z.2.1 t)}) ∩
        (⋂ t, {z : MidRec | OnGates J₁ κ (x₀.c t) x₀.D₁ z.1.2 t (z.2.1 t)}) ∩
        (⋂ t, {z : MidRec | (flankSet J₀ J₁ κ x₀ z t ∩ halfᶜ).Nonempty}) ∩
        (fun z : MidRec => z.2.2.start) ⁻¹' (J₀.box κ).F.box.v := by
      ext z
      simp only [G, mem_inter_iff, mem_iInter, mem_preimage, mem_ofPred_eq, and_assoc]
    have : Countable Side := by
      have : Finite Side := inferInstance
      infer_instance
    rw [e]
    refine MeasurableSet.inter (MeasurableSet.inter (MeasurableSet.inter ?_ ?_) (.iInter wall)) ?_
    · exact .iInter fun t => measurableSet_onGates h₀ _ _ t mD (mc t)
    · exact .iInter fun t => measurableSet_onGates h₁ _ _ t mD' (mc t)
    · exact (N1_1.measurable_start.comp mP) (box_line_closed hB).measurableSet
  refine ⟨G, mG, fun x hx hs => ?_, fun z hz R g => ?_⟩
  · have p := trim_fit_parts st.ends (κ := κ) (x := x) (x₀ := x₀) (fun t => (hs t).1) (fun t => (st.simple t).1)
      hx.flanks₀ hx.flanks₁ st.base.flanks₀ st.base.flanks₁
    refine ⟨p.1, p.2.1, p.2.2, ?_⟩
    have v := (box_data st.ends.ok₀ st.allows₀).1.valid
    exact (v.2.2.2.2.2.2.2.1 _ hx.front.2.2.1).2.1
  · have hj : R.finish ∈ (J₀.box κ).F.box.v := by
      obtain ⟨w, hw, e⟩ := g.joinR
      exact ⟨w, ⟨hw.1, hw.2.1⟩, e⟩
    exact ⟨hz.1, hz.2.1, hz.2.2.1, g.first, hj, hz.2.2.2⟩

end Choice
end IGBlueprint.Lib.N11_4
