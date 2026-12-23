import IGBlueprint.S63GraphsData
import IGBlueprint.S62CornerData
import IGBlueprint.S57RootedData
import IGBlueprint.S50ProperData
import IGBlueprint.CoverKernelsData
import IGBlueprint.Lib.N56_9FinDefs
import IGBlueprint.Lib.N51_1FinDefs
import IGBlueprint.Lib.N47_2FinDefs

/-!
# Node 57.2: the statement, and the steps

`rootedComponents` asks for `earlyBanks` (cuts at small times). The definitions below are those of the statement.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N57_2Fin

open IGBlueprint IGBlueprint.Lib
export IGBlueprint.RoundCell (tracesGap)
export IGBlueprint (coverGraphs properProduct earlyBanks rootBanks rootPhysical rootedComponents onFusion)
export IGBlueprint.Fusion (inRoot)
export IGBlueprint (radialTarget interiorTarget interiorGraph)
export IGBlueprint (targetBranch)
export IGBlueprint.Lib.N36_2Fin (Open35_3)
export IGBlueprint (rootBranch)
export IGBlueprint (jointGraph)
export IGBlueprint.Lib.N56_9Fin (radialPath fullLift properShape geometricBanks liftedGeometry)

section Rep

/-- **57.2**. -/
def Statement : Prop := ∀ (K : ℝ) (_hK : narrow K),
    (∀ s : Side, ∀ u ∈ H, rootedComponents K s u ∧
      (s.rootWord K).branching K) ∧
    ∀ w : Word, w.branching K → ∀ u ∈ H,
      onFusion K w u (fun s h =>
        rootedComponents K s Complex.I ∧
        (rootBanks K s Complex.I h).occupiedAt (-Complex.I⁻¹)
          (fullLift K (s.rootWord K) (-Complex.I⁻¹) (rootSigned K 0 h)))

/-- **The part of 50.2 which is used**: its first clause,. -/
def Used50_2 : Prop := ∀ (K : ℝ) (u : ℂ), narrow K → u ∈ H → earlyBanks K .bare u

end Rep

/-! ### The two halves -/

/-- **The banks of the rooted branch.** -/
def EarlyStep : Prop := Open35_3 → Used50_2 → ∀ (K : ℝ) (s : Side), narrow K → ∀ v ∈ H, earlyBanks K (s.rootWord K) v

/-- **The projection of the lift is the branch**, and the signed field has the law of the word. -/
def ProjStep : Prop := Open35_3 → ∀ (K : ℝ) (s : Side), narrow K → (s.rootWord K).branching K ∧ ∀ u ∈ H,
  HasLawOn (s.rootLaw K) (rootSigned K 0) ((s.rootWord K).field K) ∧
  ∀ᵐ g ∂s.rootLaw K,
    ((fullLift K (s.rootWord K) (-u⁻¹) (rootSigned K 0 g)).map (coverIn (-u⁻¹))).map (rootMap 0) = rootBranch K s 0 (pt u) g

/-- **After the full fusion** the branch is the rooted branch of the unsigned field. -/
def InRootStep : Prop := Open35_3 → ∀ K w, narrow K → w.branching K → ∀ u ∈ H, ∀ᵐ g ∂w.field K, inRoot (fusedAt K w g u)

/-- **The unsigned field given the code of the fusion.** -/
def FuseStep : Prop := Open35_3 → ∀ K w, narrow K → w.branching K → ∀ u ∈ H, ∀ R : Side → HField → Prop,
  (∀ s, ∀ᵐ h ∂s.rootLaw K, R s h) → (∀ᵐ g ∂w.field K, inRoot (fusedAt K w g u)) → onFusion K w u R

theorem statement_of (h1 : EarlyStep) (h2 : ProjStep) (h3 : InRootStep) (h4 : FuseStep) (h35 : Open35_3) (h50 : Used50_2) : Statement := by
  intro K hK
  have hv : ∀ u ∈ H, -u⁻¹ ∈ H := fun u hu => by
    show 0 < (-u⁻¹).im
    rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
    exact div_pos hu (Complex.normSq_pos.2 fun h => by rw [h] at hu; exact lt_irrefl (0:ℝ) hu)
  have hR : ∀ s : Side, ∀ u ∈ H, rootedComponents K s u := fun s u hu => by
    obtain ⟨-, h⟩ := h2 h35 K s hK
    obtain ⟨hl, ha⟩ := h u hu
    exact ⟨h1 h35 h50 K s hK _ (hv u hu), hl, ha.mono fun g hg => ⟨hg, fun t => rfl⟩⟩
  have hI : Complex.I ∈ H := by show (0:ℝ) < Complex.I.im; simp
  refine ⟨fun s u hu => ⟨hR s u hu, (h2 h35 K s hK).1⟩, fun w hw u hu => ?_⟩
  refine h4 h35 K w hK hw u hu _ (fun s => ?_) (h3 h35 K w hK hw u hu)
  obtain ⟨hE, hL, -⟩ := hR s Complex.I hI
  have h5 : ∀ᵐ g ∂(s.rootLaw K).map (rootSigned K 0),
      properShape K (s.rootWord K) (-Complex.I⁻¹) g (geometricBanks K (s.rootWord K) (-Complex.I⁻¹) g) := by
    rw [hL.2]; exact hE.1.2.2.mono fun g hg => hg.1
  filter_upwards [ae_of_ae_map hL.1 h5] with h hh
  exact ⟨hR s Complex.I hI, hh.2.2.2.2⟩

end IGBlueprint.Lib.N57_2Fin
