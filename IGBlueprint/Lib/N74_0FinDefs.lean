import IGBlueprint.Lib.N77_2FinEnd
import IGBlueprint.Lib.N77_1FinDefs

/-!
# Node 74.0: the steps

* `MarginalStep`: both rays of the canonical pair have the law of the stationary trace.
* `EndsStep`: for a lifted curve the inverted reversal exchanges the two winding numbers of the ends.
* `ConjStep`: complex conjugation changes the sign of the drift of the stationary trace.
* `assembly`: with `Fibre` (77.0; only its clauses 1 and 3 are used) these give the statement. The exchanged pair has the two conditional
  laws by the reversal step of 77.2, and it has the same ends as the canonical pair. So the uniqueness in 77.0 identifies the two laws.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N74_0Fin
open IGBlueprint IGBlueprint.Lib.N77_2Fin
open IGBlueprint.Lib.N77_1Fin (Fibre fixedEnds')

/-- The words of the statement. -/
def Goal : Prop :=
  ∀ (p : PairParameters), p.good → ∀ β : ℝ,
    let M := canonicalPair p β
    let P := wpTrace p.q p.ρ (-β/Real.sqrt p.q)
    Coupling M P P ∧ M.map swapReversed = M ∧
      P.map conjugateCurve = wpTrace p.q p.ρ (β/Real.sqrt p.q)

def MarginalStep : Prop :=
  ∀ (p : PairParameters), p.good → ∀ β : ℝ,
    Coupling (canonicalPair p β) (wpTrace p.q p.ρ (-β/Real.sqrt p.q)) (wpTrace p.q p.ρ (-β/Real.sqrt p.q))

def EndsStep : Prop :=
  ∀ (p : PairParameters) (A : Curve) (a : Passage), a.lifts A → ∀ j₀ j₁ : ℝ,
    A.windingEnds p j₀ j₁ → (invertedReverse A).windingEnds p j₁ j₀

def ConjStep : Prop :=
  ∀ q ρ μ : ℝ, 0 < q → q < 4 → -2 < ρ → (wpTrace q ρ μ).map conjugateCurve = wpTrace q ρ (-μ)

theorem swap_swap (p : PairParameters) : p.swap.swap = p := by
  cases p
  simp [PairParameters.swap]

/-- A disintegration does not see an equivalence of the sample space. -/
theorem cond_swap {P : Measure DirectedPair} {F G : DirectedPair → Curve} {R : Curve → Measure Curve → Prop}
    (hF : Measurable F) (hG : Measurable G) (h : Conditional P (F ∘ Prod.swap) (G ∘ Prod.swap) R) : Conditional (P.map Prod.swap) F G R := by
  obtain ⟨K,⟨-,-,h3,h4,h5⟩,h6⟩ := h
  have hs : Measurable (Prod.swap : DirectedPair → DirectedPair) := measurable_swap
  have e : (P.map Prod.swap).map F = P.map (F ∘ Prod.swap) := Measure.map_map hF hs
  refine ⟨K,⟨hF.aemeasurable,hG.aemeasurable,e ▸ h3,e ▸ h4,fun S T hS hT => ?_⟩,e ▸ h6⟩
  have m1 : MeasurableSet {ω | F ω ∈ S ∧ G ω ∈ T} := (hF hS).inter (hG hT)
  rw [Measure.map_apply hs m1,Measure.restrict_map hs (hF hS)]
  refine (h5 S T hS hT).trans ?_
  exact (lintegral_map_equiv (fun ω => K (F ω) T) (MeasurableEquiv.prodComm (α := Curve) (β := Curve))).symm

/-- **The exchanged pair has the two conditional laws.** -/
theorem resampling_swap {p : PairParameters} {P : Measure DirectedPair} (hp : p.good) (h : OrderedResampling' p P) :
    OrderedResampling' p (P.map swapReversed) := by
  obtain ⟨h1,h2,h3,h4⟩ := resampling_rev hp h
  have hs : Measurable (Prod.swap : DirectedPair → DirectedPair) := measurable_swap
  have e : P.map swapReversed = (P.map directedReverse).map Prod.swap := (Measure.map_map hs meas_dir).symm
  rw [swap_swap] at h4
  rw [e]
  refine ⟨(Measure.isProbabilityMeasure_map_iff hs.aemeasurable).2 h1,?_,cond_swap measurable_fst measurable_snd h4,cond_swap measurable_snd measurable_fst h3⟩
  rw [show (P.map directedReverse).map Prod.swap = (P.map directedReverse).map (MeasurableEquiv.prodComm (α := Curve) (β := Curve)) from rfl,
    (MeasurableEquiv.prodComm (α := Curve) (β := Curve)).measurableEmbedding.ae_map_iff]
  filter_upwards [h2] with x hx using ⟨hx.2,hx.1⟩

theorem meas_swapReversed : Measurable swapReversed := (meas_inv.comp measurable_snd).prodMk (meas_inv.comp measurable_fst)

/-- **The exchanged pair has the exchanged ends.** -/
theorem fixed_swap (hE : EndsStep) {p : PairParameters} {P : Measure DirectedPair} {j₀ j₁ : ℝ} (hp : p.good) (h : fixedEnds' p (j₀,j₁) P) :
    fixedEnds' p (j₁,j₀) (P.map swapReversed) := by
  refine ⟨resampling_swap hp h.1,?_⟩
  let S : DirectedPair ≃ᵐ DirectedPair :=
    { toFun := swapReversed, invFun := swapReversed, left_inv := fun x => Prod.ext (inv_invol x.1) (inv_invol x.2),
      right_inv := fun x => Prod.ext (inv_invol x.1) (inv_invol x.2), measurable_toFun := meas_swapReversed,
      measurable_invFun := meas_swapReversed }
  rw [show P.map swapReversed = P.map S from rfl,S.measurableEmbedding.ae_map_iff]
  filter_upwards [h.2,ae_ordered h.1.2.2.1,ae_ordered h.1.2.2.2] with x hx ⟨B,hB⟩ ⟨C,hC⟩
  exact ⟨hE p _ _ hC.1 _ _ hx.2,hE p _ _ hB.1 _ _ hx.1⟩

/-- **The assembly.** -/
theorem assembly (h0 : Fibre) (hM : MarginalStep) (hE : EndsStep) (hC : ConjStep) : Goal := by
  intro p hp β
  obtain ⟨h1,-,h3⟩ := h0 p hp
  have hρ : -2 < p.ρ := by
    have hl : 0 < lam p.q := N14_1.lam_pos' hp.1.1
    have h4 : 0 < (p.r-p.d)/lam p.q := div_pos (by linarith [hp.2.2]) hl
    have h5 : 0 < p.d/lam p.q := div_pos hp.2.1 hl
    show -2 < ((p.r-p.d)/lam p.q-2)+(p.d/lam p.q-2)+2
    linarith
  refine ⟨hM p hp β,h1 (β,β) _ _ (fixed_swap hE hp (h3 β)) (h3 β),?_⟩
  rw [hC _ _ _ hp.1.1 hp.1.2 hρ,neg_div,neg_neg]

end IGBlueprint.Lib.N74_0Fin
