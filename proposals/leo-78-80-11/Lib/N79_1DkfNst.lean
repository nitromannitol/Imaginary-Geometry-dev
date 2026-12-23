import IGBlueprint.Lib.N79_1DkfNstC
import IGBlueprint.Lib.N78_ReadAngle
import IGBlueprint.Lib.N79_1CmnInnPts

/-!
# Node 79.1: two lines of one path for the same field are nested

The proof of `lines_nested` is taken over from the other group (`tasks/79.1/QLinesRoot.lean`, branch `team/s4`, commit 1416ab96, lines 5665 to 5685); its lemmas stand in
`N79_1DkfNstA`, `N79_1DkfNstB`, `N79_1DkfNstC`, `N78_ReadAngle` and `GaLines79`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter

namespace IGBlueprint.Lib.N79_1Dkf
open IGBlueprint.AnnularCut IGBlueprint.QLines

/-- What the nesting needs holds for almost every field. -/
theorem nestInput (p : PairParameters) (I : AnnularCut) (hp : p.good) (hI : I.marked) (s : Bool) :
    ∀ᵐ h ∂I.gaussian p, I.NestInput p h s := by
  have hmean := physicalMean_harmonic p hI
  obtain ⟨-, -, him, -, -, hturn, hper⟩ := cut_lift hI
  have hcl := cut_lift hI
  have hshift : ∀ w ∈ I.openStrip, I.diskLift (deck 1 w) = deck 1 (I.diskLift w) := by
    intro w hw
    have h := hcl.2.1 w hw
    simpa [deck, fullTurn] using h
  have hturnper : ∀ w ∈ I.openStrip, I.diskTurn (deck 1 w) = I.diskTurn w := by
    intro w hw
    have h := hper w hw
    simpa [deck, fullTurn] using h
  have hangle := I.angle_of_harmonic p him hturn
  have hray := IGBlueprint.AnnularCut.rayFacts_of_marked p I hI hmean hangle
  have hread := I.read_of_lift p hI (IGBlueprint.AnnularCut.exists_harmonicCylinder p hI) hshift hturnper
  have hedge := IGBlueprint.AnnularCut.edgeFacts_of_marked p I hI hray hread
    (IGBlueprint.AnnularCut.regularMean_bounded p hI) (IGBlueprint.AnnularCut.regularMean_bank p hI)
  filter_upwards [IGBlueprint.AnnularCut.rays_ae p I s hp hray, IGBlueprint.AnnularCut.lines_ae_of_facts p I hp hedge s] with h h2 h134
  exact ⟨h134.1, h2, h134.2.1, h134.2.2⟩

/-- **Two lines of one path are nested**: `lines_nested` of `GaLines79`, proved. -/
theorem linesNested : N79_1CmnInn.NestedLines := fun p I hp hI _ s =>
  (nestInput p I hp hI s).mono fun _ hn _ _ hA hB => IGBlueprint.AnnularCut.lineBefore_nested hn hA hB

example : type_of% @QLines.lines_nested := linesNested

/-- Almost surely every path has at most one graph. -/
theorem graphsUnique (p : PairParameters) (I : AnnularCut) (hp : p.good) (hI : I.marked) :
    ∀ᵐ h ∂I.gaussian p, ∀ s A B, I.graphAt p h s A → I.graphAt p h s B → A = B :=
  (ae_all_iff.2 fun s => nestInput p I hp hI s).mono fun _ hn s _ _ hA hB => IGBlueprint.AnnularCut.graphAt_unique (hn s) hA hB

end IGBlueprint.Lib.N79_1Dkf
