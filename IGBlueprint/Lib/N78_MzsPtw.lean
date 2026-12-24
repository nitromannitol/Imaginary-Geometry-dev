import IGBlueprint.Lib.N78_MzpBck

/-!
# Node 78.1, `cx_cond`: a null event of the trials is null for almost every pair

`PointStep`: `N78_Mzp.LawGe` with the kernel `Θ` kept: for almost every pair the law of the lines of the field on `F` is at most `Θ x`, and the integral of `Θ` is at most the
law of the trials. **`null_pairs`**: so an event of (record, four curves) which almost no trial meets is met, for almost every pair, by almost no field with `F`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mzs
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N78_Mxv
open IGBlueprint.Lib.N78_Mzi (FCond FSet)
open IGBlueprint.Lib.N78_Mzp (Back TrisL)

attribute [-instance] IGBlueprint.curveTopology

/-- **`N78_Mzp.LawGe`, pair by pair.** -/
def PointStep : Prop := ∀ (F : FCond) (L₁ L₂ : Bool → Set (ℂ × Ray)), (∀ n, MeasurableSet (L₁ n)) → (∀ n, MeasurableSet (L₂ n)) → Back F L₁ L₂ →
  ∀ (p : PairParameters) (P : Measure DirectedPair), p.good → OrderedResampling p P →
  ∀ (e : Exp) (κ : Kernel DirectedPair (Ray × Ray)), IsMarkovKernel κ → (∀ᵐ x ∂P, κ x = (auxLaw p e x false).prod (auxLaw p e x true)) →
  ∀ (j : Bool) (sm sh : ℂ), e.side false ≠ e.side true → (∀ i, e.seed i ≠ 0) → Complex.exp sm = e.seed (!j) → Complex.exp sh = e.seed j →
    NullMeasurableSet (TrisL e j sm sh L₁ L₂) (P ⊗ₘ κ) ∧ ∃ Θ : Kernel DirectedPair Four, IsFiniteKernel Θ ∧
      (∀ᵐ x ∂P.restrict {x | Same (pr x j) sm sh},
        (((movingWord p j).field p.q).restrict (FSet F p j (near e j (!j)) sm sh (pr x j))).map (two p j (near e j (!j)) sm sh (pr x j)) ≤ Θ x) ∧
      ∀ Φ : (Curve × (ℕ → Curve)) × Four → ℝ≥0∞, Measurable Φ →
        ∫⁻ x in {x | Same (pr x j) sm sh}, ∫⁻ t, Φ (rec j sm x, t) ∂Θ x ∂P ≤ ∫⁻ z in TrisL e j sm sh L₁ L₂, Φ (val e j sm sh z.1 z.2) ∂(P ⊗ₘ κ)

variable {p : PairParameters} {P : Measure DirectedPair} {e : Exp} {j : Bool} {sm sh : ℂ}

/-- **Null for the trials, null for almost every pair.** -/
theorem null_pairs (hPt : PointStep) {F : FCond} {L₁ L₂ : Bool → Set (ℂ × Ray)} (hL₁ : ∀ n, MeasurableSet (L₁ n)) (hL₂ : ∀ n, MeasurableSet (L₂ n)) (hF : Back F L₁ L₂)
    (hp : p.good) (hP : OrderedResampling p P) {κ : Kernel DirectedPair (Ray × Ray)} [hκm : IsMarkovKernel κ]
    (hκ : ∀ᵐ x ∂P, κ x = (auxLaw p e x false).prod (auxLaw p e x true)) (hs : e.side false ≠ e.side true) (hz : ∀ i, e.seed i ≠ 0)
    (h1 : Complex.exp sm = e.seed (!j)) (h2 : Complex.exp sh = e.seed j) {Ψ : (Curve × (ℕ → Curve)) × Four → ℝ≥0∞} (hΨ : Measurable Ψ)
    (h0 : ∫⁻ z in TrisL e j sm sh L₁ L₂, Ψ (val e j sm sh z.1 z.2) ∂(P ⊗ₘ κ) = 0) :
    ∀ᵐ x ∂P.restrict {x | Same (pr x j) sm sh}, ∀ᵐ h ∂(movingWord p j).field p.q, h ∈ FSet F p j (near e j (!j)) sm sh (pr x j) →
      Ψ (rec j sm x, two p j (near e j (!j)) sm sh (pr x j) h) = 0 := by
  have := hP.1
  have := N56_3Fin.borel_curve
  set n := near e j (!j) with hn
  have hN : NullMeasurableSet {x : DirectedPair | Same (pr x j) sm sh} P := null_same hP j sm sh
  obtain ⟨-, Θ, hΘ, a1, a2⟩ := hPt F L₁ L₂ hL₁ hL₂ hF p P hp hP e κ hκm hκ j sm sh hs hz h1 h2
  have b0 := le_antisymm ((a2 Ψ hΨ).trans h0.le) zero_le
  have hm : AEMeasurable (fun x => ∫⁻ t, Ψ (rec j sm x, t) ∂Θ x) (P.restrict {x | Same (pr x j) sm sh}) := by
    have hR : AEMeasurable (rec j sm) (P.restrict {x | Same (pr x j) sm sh}) := (rec_aem hP j sm).mono_measure Measure.restrict_le_self
    refine ⟨fun x => ∫⁻ t, Ψ (hR.mk _ x, t) ∂Θ x, ?_, hR.ae_eq_mk.mono fun x hx => by dsimp only; rw [hx]⟩
    exact Measurable.lintegral_kernel_prod_right' (κ := Θ) (f := fun z : DirectedPair × Four => Ψ (hR.mk _ z.1, z.2))
      (hΨ.comp ((hR.measurable_mk.comp measurable_fst).prodMk measurable_snd))
  have b1 := (lintegral_eq_zero_iff' hm).1 b0
  filter_upwards [b1, a1, ae_restrict_mem₀ hN, ae_restrict_of_ae (ae_of_ae_map (measurable_sj j).aemeasurable (good_sj hP j))] with x c1 c2 hx hg
  obtain ⟨g1, g2, g3⟩ := (same_iff (show orderedLifts (heldLift (pr x j)) _ _ from hg)).1 hx
  have hT := (field_law hp j n g1 g2 g3).1
  have hFs : NullMeasurableSet (FSet F p j n sm sh (pr x j)) ((movingWord p j).field p.q) :=
    hF.meas p hp j n _ _ (N78_Mof.gap_spec g1).2.1 (N78_Mof.gap_spec g2).2.1
  have hs : Measurable fun t => Ψ (rec j sm x, t) := hΨ.comp measurable_prodMk_left
  have d1 := (lintegral_eq_zero_iff hs).1 c1
  have d2 := (Measure.absolutelyContinuous_of_le c2).ae_le d1
  have d3 := ae_of_ae_map (hT.mono_measure Measure.restrict_le_self) d2
  exact (ae_restrict_iff'₀ hFs).1 d3

end IGBlueprint.Lib.N78_Mzs
