import IGBlueprint.Lib.N27_5SelectedMean
import IGBlueprint.Lib.N27_5SurveyFiber

/-! The original sample lies in one conull carrier for the actual
past, observed mean, bank assertions and full conditional field law
of every fixed two-label survey. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical
open LQGMetric InteractingSLE.GFF

namespace IGBlueprint.Lib.N27_5SurveyMeanCarrier
open N27_5SurveyFiber N27_5UnionCode

variable {Ω : Type} [MeasurableSpace Ω] {b : Background}
variable {n : ℕ} [NeZero n] {P : Measure Ω} {k : ℝ} {z : Fin n→ℂ} {θ : Fin n→ℝ}
variable {h : Ω→Fld b.U} {γ : Ω→Fin n→Ray} {q : Fin n→ℝ} {N : Fin n→ℕ} {Good : Ω→Prop}

/-- The original mean and conditional law on the actual survivor
are read together at the original sample's past. -/
def GoodField (S : Survey (b:=b) P k z θ h γ q N Good) (x : Ω) : Prop :=
  S.past x=(encode (report (b:=b) z γ q N x),S.mean x) ∧
  S.domain (S.past x)=survivor (b:=b) z γ q N x ∧
  BankGood (b:=b) k z θ γ q N S.mean S.individualMean x ∧ Good x ∧
  let B := survivor (b:=b) z γ q N x
  B≤b.U ∧ ∃ m : ℂ→ℝ,Harmonic (points B) m ∧ Represents (S.mean x) (points B) m ∧
    (S.K (S.past x)).map (restrictDist B∘h)=gffLaw B m

theorem ae_goodField (S : Survey (b:=b) P k z θ h γ q N Good) :
    ∀ᵐ x∂P,GoodField S x := by
  have hField := ae_of_ae_map S.past_measurable.aemeasurable S.fieldLaw
  filter_upwards [S.actual,hField] with x hA hF
  change S.domain (S.past x)≤b.U ∧
    ∃ m : ℂ→ℝ,Harmonic (points (S.domain (S.past x))) m ∧
      Represents (S.past x).2 (points (S.domain (S.past x))) m ∧
      (S.K (S.past x)).map (restrictDist (S.domain (S.past x))∘h)=gffLaw (S.domain (S.past x)) m at hF
  rw [hA.2.1,show (S.past x).2=S.mean x from congrArg Prod.snd hA.1] at hF
  exact ⟨hA.1,hA.2.1,hA.2.2.1,hA.2.2.2,hF⟩

/-- Countable simultaneous carrier, with the very same conditional
kernel of each earlier-record survey. -/
theorem ae_all_goodField {z : ℕ→ℂ} {θ : ℕ→ℝ} {γ : Ω→ℕ→Ray}
    (S : (i : PairIndex)→Survey (b:=b) P k (z∘i.labels.val) (θ∘i.labels.val) h
      (fun x l=>γ x (i.labels.val l)) (fun l=>(i.clocks l:ℝ)) i.levels Good) :
    ∀ᵐ x∂P,∀ i,GoodField (S i) x :=
  ae_all_iff.2 fun i=>ae_goodField (S i)

end IGBlueprint.Lib.N27_5SurveyMeanCarrier

#print axioms IGBlueprint.Lib.N27_5SurveyMeanCarrier.ae_goodField
#print axioms IGBlueprint.Lib.N27_5SurveyMeanCarrier.ae_all_goodField
