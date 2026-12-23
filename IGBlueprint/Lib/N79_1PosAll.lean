import IGBlueprint.Lib.Steps79
import IGBlueprint.Lib.N79_1PosPts
import IGBlueprint.Lib.N18_1FinChr

/-!
# Step 1a of 79.1: the assembly

`both_graphs`: with positive probability, bounded below by the two reference probabilities, both lines are graphs which land in their
bands. `crossing_positive_of`: hence the result.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Pos

open IGBlueprint
open IGBlueprint.Lib.N80_3Fin (RibbonFits)

/-- The probability that the reference chord stays in its band and lands. -/
def chance (p : PairParameters) (I : AnnularCut) (m : Bool → ℝ) (η : ℝ) (j : Bool) (T : Tube) : ℝ≥0∞ :=
  paired p.q T.word {x | Lands I m η j (T.path I m η j x.1)}

/-- A measurable event of fields on which both lines are graphs and land in their bands. Its probability is bounded below by the
two reference probabilities and the constant `C` of `FieldStep`. Node 80.3 can use it too. -/
theorem both_graphs {p : PairParameters} {I : AnnularCut} {m : Bool → ℝ} {η : ℝ} (hId : IdentStep) (hp : p.good) (hI : I.marked)
    (hs : I.separated) (hm : I.outer.matched p) (hL : LinesExist p I) (hη : 0 < η) (hR : RibbonFits I m η) {T : Bool → Tube}
    (hT : ∀ j, (T j).fits p I m η j) {C : ℝ≥0} (hmeas : Measurable (bothRead p I m η))
    (hC : ∀ S, MeasurableSet S → (((paired p.q (T false).word).prod (paired p.q (T true).word)) (tubesRead p I m η T ⁻¹' S)) ^ 2 ≤
      C * I.gaussian p (bothRead p I m η ⁻¹' S)) :
    ∃ G : Set (Fld I.window), MeasurableSet G ∧
      (chance p I m η false (T false) * chance p I m η true (T true)) ^ 2 ≤ C * I.gaussian p G ∧
      ∀ᵐ h ∂I.gaussian p, h ∈ G → ∃ A B, Lands I m η false A ∧ I.graphAt p h false A ∧ Lands I m η true B ∧ I.graphAt p h true B := by
  have hprob : ∀ j, IsProbabilityMeasure (paired p.q (T j).word) := fun j =>
    N18_1Fin.isProb_paired hp.1.1 (hT j).2.2.2.1.1
  have := hprob false
  have := hprob true
  obtain ⟨E₀, hE₀, h₀, g₀⟩ := hId p I m η hp hI hs hm hL hη hR false (T false) (hT false)
  obtain ⟨E₁, hE₁, h₁, g₁⟩ := hId p I m η hp hI hs hm hL hη hR true (T true) (hT true)
  refine ⟨bothRead p I m η ⁻¹' (E₀ ×ˢ E₁), hmeas (hE₀.prod hE₁), ?_, ?_⟩
  · refine le_trans (le_of_eq ?_) (hC _ (hE₀.prod hE₁))
    have e : tubesRead p I m η T ⁻¹' (E₀ ×ˢ E₁) =
        {x | (T false).read p (bandWin I m η false) x.2 ∈ E₀} ×ˢ {x | (T true).read p (bandWin I m η true) x.2 ∈ E₁} := rfl
    rw [e, Measure.prod_prod]
    congr 2
    · exact measure_congr (h₀.mono fun x hx => propext hx.symm)
    · exact measure_congr (h₁.mono fun x hx => propext hx.symm)
  · filter_upwards [g₀, g₁] with h a₀ a₁ hG
    obtain ⟨A, hA, hA'⟩ := a₀ hG.1
    obtain ⟨B, hB, hB'⟩ := a₁ hG.2
    exact ⟨A, B, hA, hA', hB, hB'⟩

/-- If a line has a graph, the experiment gives it. -/
theorem lineOrConst_eq {p : PairParameters} {I : AnnularCut} {h : Fld I.window} {s : Bool} {A G : Curve}
    (hu : ∀ s A B, I.graphAt p h s A → I.graphAt p h s B → A = B) (hA : I.lineOrConst p h s A) (hG : I.graphAt p h s G) : A = G := by
  rcases hA with hA | ⟨-, hA⟩
  · exact hu s A G hA hG
  · exact absurd hG (hA G)

/-- The match for one cut, with an explicit bound (the form `Sure` of 80.3). The last two hypotheses are clauses of `linesGiven`. -/
theorem sure_of {p : PairParameters} {I : AnnularCut} {m : Bool → ℝ} {η : ℝ} (hId : IdentStep) (hTop : TopStep) (hp : p.good)
    (hI : I.marked) (hs : I.separated) (hm : I.outer.matched p) (hη : 0 < η) (hR : RibbonFits I m η) {T : Bool → Tube}
    (hT : ∀ j, (T j).fits p I m η j) {C : ℝ≥0} (hmeas : Measurable (bothRead p I m η))
    (hC : ∀ S, MeasurableSet S → (((paired p.q (T false).word).prod (paired p.q (T true).word)) (tubesRead p I m η T ⁻¹' S)) ^ 2 ≤
      C * I.gaussian p (bothRead p I m η ⁻¹' S)) (hL : I.linesGiven p) :
    N80_3Fin.Sure p I ((chance p I m η false (T false) * chance p I m η true (T true)) ^ 2 / C) := by
  obtain ⟨hexp, hlin, -, -, huni, -⟩ := hL
  obtain ⟨G, hGm, hG, hg⟩ := both_graphs hId hp hI hs hm hlin hη hR hT hmeas hC
  refine ⟨G, hGm, ENNReal.div_le_of_le_mul' hG, ?_⟩
  filter_upwards [hg, hexp.2, huni] with h h1 h2 h3 hGh
  obtain ⟨A, B, hA, hA', hB', hB''⟩ := h1 hGh
  rw [show I.experiment p h = (A, B) from Prod.ext (lineOrConst_eq h3 h2.1 hA') (lineOrConst_eq h3 h2.2 hB'')]
  exact hTop I m η hI hs hη hR A B hA'.1 hB''.1 hA hB'

/-- **Step 1a of 79.1 from its parts.** -/
theorem crossing_positive_of (hB : BandsStep) (hTu : TubeStep) (hF : FieldStep) (hId : IdentStep) (hLa : LandStep) (hTop : TopStep)
    (p : PairParameters) (hp : p.good) (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p)
    (I : AnnularCut) (hI : I.marked) (hs : I.separated) (hm : I.outer.matched p) : 0 < I.successProbability p := by
  obtain ⟨m, η, hη, hR⟩ := hB p I hI hs hm
  choose T hT using hTu p I m η hp hI hs hm hη hR
  obtain ⟨C, hC⟩ := hF p hp I.outer hI.1 hm I.modulus I.modulus |I.driver| η m hI.2.2.2.1 le_rfl hη
  obtain ⟨hmeas, hC⟩ := hC I hI hs rfl ⟨le_rfl, le_rfl⟩ le_rfl hR T hT
  obtain ⟨G, -, hG, hg⟩ := sure_of hId hTop hp hI hs hm hη hR hT hmeas (fun S hS => (hC S hS).1) (hL I hI hs)
  refine lt_of_lt_of_le (lt_of_lt_of_le ?_ hG) (measure_mono_ae hg)
  refine ENNReal.div_pos (pow_ne_zero 2 (mul_ne_zero ?_ ?_)) ENNReal.coe_ne_top
  · exact hLa p I m η hp hI hs hm hη hR false (T false) (hT false)
  · exact hLa p I m η hp hI hs hm hη hR true (T true) (hT true)

end IGBlueprint.Lib.N79_1Pos
