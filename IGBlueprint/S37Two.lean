import IGBlueprint.S37TwoData
import IGBlueprint.Lib.N37_1Fin
import IGBlueprint.Lib.N37_2Fin

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 37.1. The origin is the conical source after translation. -/
theorem n37_1 (p : Seed) (U : Window) (m : ℂ → ℝ) (hk : flowing p.q)
    (hp : p.good) (hu : properData U m) :
    ∀ᵐ x ∂maximal p U m, Ray.escapes U 0 x.1 := by
  exact Lib.N37_1Fin.n37_1 p U m hk hp hu

variable {p : Seed} {U : Window} {Ω : Type} [MeasurableSpace Ω]

namespace ConeSample

variable (d : ConeSample p U Ω)

end ConeSample

/-- 37.2. The second bank is recoverable from the stopped
geometry and the real first bank, even with a marked first history
in the stopping rule. -/
theorem n37_2 (d : ConeSample p U Ω) (m : ℂ → ℝ) (P : Measure Ω)
    (hd : d.valid P m) (S : Ω → RayCut) (hs : d.stop P S) :
    Recovers P (d.Z S) (fun x => (S x).sample (d.second x)) ∧
    ∃ M : Ω → Fld U, Recovers P (d.Z S) M ∧
      GreenGiven P (readSigma P (d.Z S)) d.h M (points ∘ d.remains S) ∧
      ∀ᵐ x ∂P, HarmonicDist (M x) (points (d.remains S x)) ∧
        ∀ t, S x = .cut t → d.free x t → d.tip S x t (M x) := by
  have he : Lib.N37_2Fin.ZC d S = d.Z S := by
    funext x
    unfold Lib.N37_2Fin.ZC Lib.N37_2Fin.pastC ConeSample.Z
    split_ifs with h
    · simp only [ConeSample.past, h, ite_true]
    · rfl
  rw [← he]
  exact Lib.N37_2Fin.n37_2_corrected d m P hd S hs

end IGBlueprint
