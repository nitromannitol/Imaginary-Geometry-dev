import IGBlueprint.Lib.N4_5CompletedCompact

/-! The full field in an individual good pocket, obtained from the
common countable tests of the conditional kernel. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
namespace IGBlueprint.Lib.N4_5CompletedField

open IGBlueprint IGBlueprint.Lib.N4_5J IGBlueprint.Lib.N4_5K IGBlueprint.Lib.N4_5ZR
open LQGMetric (IsZBGFFProcess)

/-- The covariance domain splits off the actual component. The
normalized chart field has its original boundary data. -/
theorem pocket_field_of_char {k : ℝ} {w : Word} {c : Curve} {p : Pocket}
    (hp : p.ofChord c) {m : ℂ → ℝ} (hm : PointMean k w p m)
    {μ : Measure HField} [IsProbabilityMeasure μ]
    (hchar : ∀ s j, ob s ⊆ points p.dom →
      ∫ u, Complex.exp (Complex.I * (u (ψt s j) : ℂ)) ∂μ =
        gCF (offTr c) m (ψt s j)) :
    InteractingSLE.IsGFFWithBoundaryData μ (p.inPocket k)
      (p.pocketHeights w k) (p.changes w) := by
  have hdom : p.dom ≤ offTr c := pocket_sub_offTr hp
  have hsplit : IsOpen ((offTr c : Set ℂ) \ points p.dom) :=
    isOpen_diff_comp (offTr c).isOpen hp.2.2.2.1
  have hint : LocallyIntegrableOn m (points p.dom) :=
    (N4_5PointMean.continuousOn_pointMean hp hm).locallyIntegrableOn p.dom.isOpen.measurableSet
  have hG : IsZBGFFProcess p.dom (offProc p.dom m) μ :=
    zbgff_of_char (U := offTr c) (W := p.dom) (offTr_sub c) hdom hsplit hint hchar
  have hUH : p.dom ≤ hWin := fun z hz => offTr_sub c (hdom hz)
  have hdU : (pc p).dom ≤ p.dom := by
    intro z hz
    first
      | exact (Set.ext_iff.1 (coe_pc_dom hp) z).1 hz
      | (change z ∈ ((pc p).dom : Set ℂ) at hz
         change z ∈ (p.dom : Set ℂ)
         rwa [coe_pc_dom hp] at hz)
  have hsplit' : IsOpen ((p.dom : Set ℂ) \ (pc p).dom) := by
    rw [coe_pc_dom hp]
    change IsOpen ((p.dom : Set ℂ) \ p.dom)
    rw [Set.sdiff_self]
    exact isOpen_empty
  refine ⟨?_, fun u₀ hu₀ => ?_⟩
  · have hc := pc_conformal hp
    have e : p.inPocket k = InteractingSLE.Chart.chartTransport hc 1 0 (-chi k) :=
      funext fun h => pullAdd_eq_pchart hc (pocket_facts hp).2.2.1
        (pocket_facts hp).2.2.2.2 (chi k) h
    rw [e]
    exact InteractingSLE.Chart.measurable_chartTransport hc 1 0 (-chi k)
  · have hc := pc_conformal hp
    have hz := zbgff_pull hc hdU hsplit' hG
    convert hz using 2 with φ
    funext h
    rw [inPocket_eq, pull_apply hc (pocket_facts hp).2.2.1 (pocket_facts hp).2.2.2.2
      hdU hUH (chi k) m h φ, pocketMean_of_point hp hm u₀ hu₀ φ]
    ring

end IGBlueprint.Lib.N4_5CompletedField

#print axioms IGBlueprint.Lib.N4_5CompletedField.pocket_field_of_char
