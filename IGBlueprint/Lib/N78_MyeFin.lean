import IGBlueprint.Lib.N78_MyeTop
import IGBlueprint.Lib.N78_MyeGoo
import IGBlueprint.Lib.N78_MxaRun
import IGBlueprint.Lib.N78_MxpBAsm
import IGBlueprint.Lib.N78_MuaEnd
import IGBlueprint.Lib.N78_MycTop
import IGBlueprint.Lib.N78_MybEnd
import IGBlueprint.Lib.N78_MybLnd
import IGBlueprint.Lib.N78_Myi
import IGBlueprint.Lib.N78_Myd
import IGBlueprint.Lib.N78_MygEnd
import IGBlueprint.Lib.N78_MyjEnd
import IGBlueprint.Lib.N78_MuePoc
import IGBlueprint.Lib.N78_MueFit
import IGBlueprint.Lib.N78_MyfTop
import IGBlueprint.Lib.N78_MykTop

/-!
# Node 78.1, the root of `means_exist`: everything put in which is proved

`leaves_of`: the leaves of the root from the parts which are open. `SeenSuccess` and `PairSuccess` are proved (`N78_Muc.seenSuccess`, `E3.pair_success`);
they are put in in `N78_MyeEnd`, since their files cannot be loaded beside `N78_MkvTxt` before the rename `cutTurn`.

`RecStep` is proved for the words of `HeldTurn` with the third alternative (N78_MhdDef): `N78_Mue.recStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mye

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib.N78_Mhd IGBlueprint.Lib.N78_Mxa

/-- The pair value is harmonic, in both descriptions. -/
theorem harmStep : N78_Mue.HarmStep := fun p hp I hI X o _ j => by
  obtain ⟨h1, h2⟩ := Root782.ordered_no_pole _ _ o
  cases j
  · exact N78_Mua.pair_harmonic_end hp I hI X o h1 h2
  · exact N78_Mua.pair_harmonic_second_end hp I hI X o h1 h2

/-- The shared parts of the readings, from the one which is open. -/
theorem shared (hR : N78_Mue.RecStep) : N78_Mue.Shared where
  low := N78_Mxs.sideLowerStep
  clean := fun _ _ _ _ _ => N78_Mua.cleanBank _ _
  record := hR
  cover := N78_Myk.coverStep
  chart := N78_Mue.chartFitStep
  pocket := N78_Mue.pocketFitStep
  wall := N78_Myj.flowWallStep

/-- **The symmetry of the pair value on the tests**, from the open parts. -/
theorem pairSymm (hG : CrossLaw) (hF : HeldFree) (h3 : N78_Mue.MoveSideStep) (hR : N78_Mue.RecStep) : PairSymmTests :=
  tests_of_parts (bareSample_of N78_Myc.runHeld N78_Myd.bareMeas hG hF) harmStep (N78_Myf.heldSide (shared hR)) h3 (N78_Myg.bankStep_of (shared hR) N78_Myi.growStep)
    (N78_Myg.edgeStep_of (shared hR) N78_Myi.growStep) N78_Myi.growStep N78_MxpB.pairMeas N78_Myb.pairMeasurableSecond

/-- The two moving laws of the trial without field, as in `N78_Mxa.held_diff_of'`. -/
theorem movingLaw_plain (hG : CrossLaw) (hF : HeldFree) {p : PairParameters} {P : Measure DirectedPair} (hp : p.good) (hP : OrderedResampling p P)
    {u : ℝ} (hu : SingleTips P u) {δ : Decor} (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) {J : Measure DirectedPair} (hJ : J = P) {e : Exp}
    (S : Source p J e) (D : ℝ) (j : Bool) : ∃ ρ κ, MovingLaw p (S.R (plain δ) u D) j ρ κ := by
  have hm' : ∀ e, Measurable (plain δ e) := hm
  have ht' : TrueData p P (plain δ) := ht
  have hf : Measurable (plain δ).field := measurable_const
  have hae : AEMeasurable (S.trial (plain δ) u D) S.μ := trial_measurable p P J hp hP u hu hJ e S (plain δ) hm' hf D
  have hR : IsFiniteMeasure (S.R (plain δ) u D) := by unfold Source.R; infer_instance
  obtain ⟨ρ0, κ, hρ, hκ, hκm, hlaw, hflow⟩ := hG p P hp hP u hu (plain δ) hm' hf ht' J hJ e S D hae j
  obtain ⟨h, hh, ha, hfree⟩ := hF p P hp hP u hu (plain δ) hm' hf ht' J hJ e S D hae j
  obtain ⟨ρ, h'⟩ := movingLaw_of_cross p (S.R (plain δ) u D) j ρ0 κ hκ hκm hlaw hflow h hh ha hfree
  exact ⟨ρ, κ, h'⟩

/-- **The words of `held_diff`**, from the symmetry on the tests. -/
theorem heldDiff (hG : CrossLaw) (hF : HeldFree) (hsym : PairSymmTests) (hS : SeenSuccess) : HeldDiff := by
  intro p P hp hP u hu δ hm ht J hJ e S D j
  exact N78_MxpB.held_diff_tests hsym N78_Myc.matchAe hS p P hp hP u hu δ hm ht J hJ e S D
    (fun j => movingLaw_plain hG hF hp hP hu hm ht hJ S D j) j

/-- **The leaves of the root**, from the open parts and the two facts about a success. -/
theorem leaves_of (hS : SeenSuccess) (hPS : PairSuccess) (hG : CrossLaw) (hF : HeldFree) (h3 : N78_Mue.MoveSideStep)
    (hR : N78_Mue.RecStep) (hE : EdgeChamber) : Leaves where
  cross := hG
  free := hF
  seen := hS
  success := hPS
  diff := heldDiff hG hF (pairSymm hG hF h3 hR) hS
  symm := pairSymm hG hF h3 hR
  matched := N78_Myc.matchAe
  second := N78_Myb.pairMeasurableSecond
  landed := N78_Myb.landedMeas
  goodPairs := goodPairsMeas
  edge := hE

/-- **The words of `means_exist`** of the other group (`Lib/N78_1MeansFlow.lean`, `Lib/N78_1PiecesGlue.lean`, team/w3), all arguments bound. -/
def MeansExist : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair)
    (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ),
    ∃ (m : Bool → Held → ℂ → ℝ) (mP : AnnularCut × DirectedPair → ℂ → ℝ) (G : Bool → Set Held)
      (GP : Set (AnnularCut × DirectedPair)),
      (∀ j, MeasurableSet (G j)) ∧ MeasurableSet GP ∧
      (∀ j, ∀ z ∈ G j, FieldData (heldDomain z) (m j z)) ∧ (∀ w ∈ GP, FieldData (pairDomain w) (mP w)) ∧
      (∀ j, Measurable fun z => regular ⊤ (m j z)) ∧ Measurable (fun w => regular ⊤ (mP w)) ∧
      (∀ φ : PlaneTest, Measurable fun z => greenCov (heldDomain z) φ φ) ∧
      (∀ φ : PlaneTest, Measurable fun w => greenCov (if w ∈ GP then pairDomain w else ∅) φ φ) ∧
      ∀ (Mf : Word → Set Sph → Curve → ℂ → ℝ),
        (∀ w S, w.ready → IsClosed S → StoppedMean p.q w S (Mf w S)) →
      ∀ (J : Measure DirectedPair), (J = P) → ∀ (e : Exp) (S : Source p J e) (D : ℝ),
        AEMeasurable (S.trial δ u D) S.μ → ∀ j : Bool,
          (∀ᵐ y ∂(onSuccess (S.R δ u D)).map (heldOf j), y ∈ G j ∧ y.1 = y.2.1.outer ∧ y.2.1.marked ∧
            y.2.1.takesRight p {w | y.2.1.logPoint w ∈ y.2.1.region \ y.2.2.trace}
              (fun w => m j y (value (y.2.1.logPoint w)) - AnnularCut.γ p * (y.2.1.diskLift w).im -
                chi p.q * y.2.1.diskTurn w)) ∧
          ∀ (ρ : Measure Seen) (κ : AnnularCut × Curve → Measure Curve), MovingLaw p (S.R δ u D) j ρ κ →
            ∀ᵐ z ∂ρ, 0 < κ (z.1, z.2.2) (Tests z.1 z.2.2 (!j)) →
              (z.1.outer, z.1, z.2.1) ∈ G j ∧
              (∀ᵐ B ∂κ (z.1, z.2.2), (z.1, pairAt j z.2.2 B) ∈ GP) ∧
              ∀ (C : Cells p.q (heldDomain (z.1.outer, z.1, z.2.1))
                  (fun B => pairDomain (z.1, pairAt j z.2.2 B)) (κ (z.1, z.2.2))) (ch : C.ι → Chamber),
                Canon z.1 p z.2.2 (!j) C ch →
                  (∀ᵐ B ∂κ (z.1, z.2.2), (∀ i, ∀ᵐ x ∂volume.restrict (C.U i),
                      mP (z.1, pairAt j z.2.2 B) x = m j (z.1.outer, z.1, z.2.1) x +
                        (Mf (C.w i) (C.S i) (C.X i B) (C.g i x) - (C.w i).mean p.q (C.g i x))) ∧
                    ∀ᵐ x ∂(volume : Measure ℂ), x ∉ ⋃ i, C.U i →
                      mP (z.1, pairAt j z.2.2 B) x = m j (z.1.outer, z.1, z.2.1) x) ∧
                  LocallyIntegrable (m j (z.1.outer, z.1, z.2.1)) ∧
                  ∀ᵐ B ∂κ (z.1, z.2.2), LocallyIntegrable (mP (z.1, pairAt j z.2.2 B))

/-- **`means_exist`** from the open parts and the two facts about a success. -/
theorem means_exist_of_success (hS : SeenSuccess) (hPS : PairSuccess) (hG : CrossLaw) (hF : HeldFree) 
    (h3 : N78_Mue.MoveSideStep) (hR : N78_Mue.RecStep) (hE : EdgeChamber) : MeansExist :=
  fun p P hp hP u hu δ hm ht => means_exist_of_flow (leaves_of hS hPS hG hF h3 hR hE) p P hp hP u hu δ hm ht

end IGBlueprint.Lib.N78_Mye
