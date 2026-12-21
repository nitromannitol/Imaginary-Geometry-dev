import IGBlueprint.Lib.N27_5UnionFiber
import IGBlueprint.Lib.N27_5FamilyRestrict

/-! The fixed two-label survey retains the grounded and union means,
the individual recorded bank identities, and the single conditional
law of the actual full field. All of this uses the same original
array experiment and its original sample code. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical N25Bank
open LQGMetric InteractingSLE.GFF

namespace IGBlueprint.Lib.N27_5SurveyFiber
open N22_1 N20_0 N27_5ClippedSchedule N27_5CommonMeans N27_5CommonBankMeans
open N27_5BankCharts N27_5BankEligibility N27_5UnionCode N27_5UnionFiber
open N27_5FamilyRestrict

variable {Ω : Type} [MeasurableSpace Ω]
variable {b : Background}
variable {n : ℕ} [NeZero n]

def report (z : Fin n→ℂ) (γ : Ω→Fin n→Ray) (q : Fin n→ℝ) (N : Fin n→ℕ) (x : Ω) :=
  Schedule.record b.U z (γ x) (schedule b.U z (γ x) q N) .all

def survivor (z : Fin n→ℂ) (γ : Ω→Fin n→Ray) (q : Fin n→ℝ) (N : Fin n→ℕ) (x : Ω) :=
  Schedule.outside b.U z (γ x) (schedule b.U z (γ x) q N)

def individualRecord (z : Fin n→ℂ) (γ : Ω→Fin n→Ray) (q : Fin n→ℝ) (N : Fin n→ℕ)
    (i : Fin n) (x : Ω) :=
  (clipTime b.U z (γ x) q N i,(γ x i (N i)).absolute (clipTime b.U z (γ x) q N i))

/-- The actual bank identities at every fixed eligible individual
opening, with the other prefix avoidance tested only afterwards. -/
def BankGood (k : ℝ) (z : Fin n→ℂ) (θ : Fin n→ℝ) (γ : Ω→Fin n→Ray)
    (q : Fin n→ℝ) (N : Fin n→ℕ) (M : Ω→Fld b.U)
    (M₀ : (i : Fin n)→Ω→Fld (around b.U (z i))) (x : Ω) : Prop :=
  let p := Seed.flow k 0 0
  let R := individualRecord (b:=b) z γ q N
  (∀ i,(γ x i (N i)).grounded p (fun w=>b.m (w+z i)+θ i*p.σ)
    (clipTime b.U z (γ x) q N i) (M₀ i x)) ∧
  ∀ (i : Fin n) (α : ℚ) (a : ℕ) (j : ℚ×ℚ×ℚ),
    let back := pullAdd b.U (invFunOn (fun w=>w+z i) (points (around b.U (z i))))
      (fun _=>-(θ i*p.σ))
    let f := actual (R i x).2 (q i) (z i) α
    buffer j⊆points b.U→(R i x).1=q i→MapsTo f (halfDisk (radius a)) (buffer j)→
    MapsTo f (halfDisk (radius a)) (points (survivor (b:=b) z γ q N x))→
    ∀ u∈Ioo 0 (radius a),OddAcrossHyp[u,hvalue (M x-back (M₀ i x))∘f]

/-- The actual selected mean, coded past, conditional field law and
all the original graph/geometry assertions are retained together. -/
structure Survey (P : Measure Ω) (k : ℝ) (z : Fin n→ℂ) (θ : Fin n→ℝ)
    (h : Ω→Fld b.U) (γ : Ω→Fin n→Ray) (q : Fin n→ℝ) (N : Fin n→ℕ) (Good : Ω→Prop) where
  mean : Ω→Fld b.U
  individualMean : (i : Fin n)→Ω→Fld (around b.U (z i))
  meanLaw : GermMean b P h (report (b:=b) z γ q N) (survivor (b:=b) z γ q N) mean
  recovers : Recovers P (report (b:=b) z γ q N) (survivor (b:=b) z γ q N)
  past : Ω→RecordCode n×Fld b.U
  domain : RecordCode n×Fld b.U→Window
  K : Kernel (RecordCode n×Fld b.U) Ω
  markov : IsMarkovKernel K
  past_measurable : Measurable past
  domain_measurable : Measurable domain
  actual : ∀ᵐ x∂P, past x=(encode (report (b:=b) z γ q N x),mean x) ∧
    domain (past x)=survivor (b:=b) z γ q N x ∧
    BankGood (b:=b) k z θ γ q N mean individualMean x ∧ Good x
  disintegration : P.map (fun x=>(past x,x))=(P.map past) ⊗ₘ K
  fieldLaw : ∀ᵐ y∂P.map past,domain y≤b.U ∧
    ∃ m : ℂ→ℝ,Harmonic (points (domain y)) m ∧ Represents y.2 (points (domain y)) m ∧
      (K y).map (restrictDist (domain y)∘h)=gffLaw (domain y) m
  original_in_fiber : ∀ᵐ y∂P.map past,∀ᵐ x∂K y,past x=y ∧
    (past x=(encode (report (b:=b) z γ q N x),mean x) ∧
    domain (past x)=survivor (b:=b) z γ q N x ∧
    BankGood (b:=b) k z θ γ q N mean individualMean x ∧ Good x)

/-- Disintegrate the very same bank-mean survey, retaining every
original full-measure graph assertion in its fibers. -/
theorem exists_survey {C : Type} [MeasurableSpace C] [StandardBorelSpace C] [Nonempty C]
    (P : Measure Ω) (E : Ω→C) (D : C→Ω) (hE : Measurable E) (hD : Measurable D)
    (hDE : D∘E=ᵐ[P] id) (hb : b.U≠⊤) (hAbs : b.gauge=.absolute) (hU : ZBAdmissible b.U)
    (k : ℝ) (z : Fin n→ℂ) (θ : Fin n→ℝ) (h : Ω→Fld b.U) (hh : Measurable h)
    (γ : Ω→Fin n→Ray) (hγ : Measurable γ) (hf : OrdinaryFamily b k P z θ h γ)
    (hPD : ∀ i,properData (around b.U (z i))
      (fun w=>b.m (w+z i)+θ i*(Seed.flow k 0 0).σ))
    (q : Fin n→ℝ) (N : Fin n→ℕ) {Good : Ω→Prop} (hGood : ∀ᵐ x∂P,Good x) :
    Nonempty (Survey (b:=b) P k z θ h γ q N Good) := by
  letI : IsProbabilityMeasure P := hf.2.2.1
  let p := Seed.flow k 0 0
  have hp : p.good := by
    refine ⟨hf.1.1,?_⟩
    simp only [p,Seed.flow,mul_zero,zero_div,add_zero]
    linarith [hf.1.2]
  obtain ⟨M,M₀,hMean,hRec,hGround,hBank⟩ := simultaneous_bank_means hb hAbs k z θ h γ hγ hf hPD q N
  have hGeom (i : Fin n) := sample_geometry hb hp (hf.2.2.2.2.1 i) (hPD i)
  have hC : ∀ᵐ x∂P,decode (encode (report (b:=b) z γ q N x))=report (b:=b) z γ q N x := by
    filter_upwards [ae_all_iff.2 hGeom] with x hx
    exact decode_encode_clipped hb z (γ x) q N (fun i l=>(hx i).2 l |>.1)
  have hSub : ∀ᵐ x∂P,survivor (b:=b) z γ q N x≤b.U := ae_of_all _ fun x=>
    interior_subset.trans diff_subset
  obtain ⟨Y,L,K,hK,hYm,hLm,hActual,hLaw,hField⟩ := union_conditional_law E D hE hD hDE
    hAbs hU hh hRec hC hSub hMean
  letI := hK
  have hAll : ∀ᵐ x∂P,Y x=(encode (report (b:=b) z γ q N x),M x) ∧
      L (Y x)=survivor (b:=b) z γ q N x ∧ BankGood (b:=b) k z θ γ q N M M₀ x ∧ Good x := by
    filter_upwards [hActual,hGround,hBank,hGood] with x hA hG hB hGd
    exact ⟨hA.1,hA.2,⟨hG,hB⟩,hGd⟩
  have hFiber := ae_fiber_of_coded hYm K hLaw (Good:=fun _ x=>
    Y x=(encode (report (b:=b) z γ q N x),M x) ∧ L (Y x)=survivor (b:=b) z γ q N x ∧
    BankGood (b:=b) k z θ γ q N M M₀ x ∧ Good x) hAll
  exact ⟨⟨M,M₀,hMean,hRec,Y,L,K,hK,hYm,hLm,hAll,hLaw,hField,hFiber⟩⟩

/-- All ordered distinct two-label surveys and all rational cuts and
compact exit levels form one countable family. -/
structure PairIndex where
  labels : {e : Fin 2→ℕ // Function.Injective e}
  clocks : Fin 2→ℚ
  levels : Fin 2→ℕ

instance : Countable PairIndex := by
  apply Function.Injective.countable (f:=fun i=> (i.labels,i.clocks,i.levels))
  intro i j h
  cases i
  cases j
  simp_all

/-- The fixed pair surveys are on the original probability, field and
array, and there is one conull event for all their observed bank data. -/
theorem exists_all_pairs {C : Type} [MeasurableSpace C] [StandardBorelSpace C] [Nonempty C]
    (P : Measure Ω) (E : Ω→C) (D : C→Ω) (hE : Measurable E) (hD : Measurable D)
    (hDE : D∘E=ᵐ[P] id) (hb : b.U≠⊤) (hAbs : b.gauge=.absolute) (hU : ZBAdmissible b.U)
    (k : ℝ) (z : ℕ→ℂ) (θ : ℕ→ℝ) (h : Ω→Fld b.U) (hh : Measurable h)
    (γ : Ω→ℕ→Ray) (hγ : Measurable γ) (hf : OrdinaryFamily b k P z θ h γ)
    (hPD : ∀ i,properData (around b.U (z i))
      (fun w=>b.m (w+z i)+θ i*(Seed.flow k 0 0).σ))
    {Good : Ω→Prop} (hGood : ∀ᵐ x∂P,Good x) :
    ∃ S : (i : PairIndex)→Survey (b:=b) P k (z∘i.labels.val) (θ∘i.labels.val) h
        (fun x l=>γ x (i.labels.val l)) (fun l=>(i.clocks l:ℝ)) i.levels Good,
      ∀ᵐ x∂P,∀ i, (S i).past x =
        (encode (report (b:=b) (z∘i.labels.val) (fun y l=>γ y (i.labels.val l))
          (fun l=>(i.clocks l:ℝ)) i.levels x),(S i).mean x) ∧
        (S i).domain ((S i).past x) = survivor (b:=b) (z∘i.labels.val)
          (fun y l=>γ y (i.labels.val l)) (fun l=>(i.clocks l:ℝ)) i.levels x ∧
        BankGood (b:=b) k (z∘i.labels.val) (θ∘i.labels.val) (fun y l=>γ y (i.labels.val l))
          (fun l=>(i.clocks l:ℝ)) i.levels (S i).mean (S i).individualMean x ∧ Good x := by
  have hSurvey (i : PairIndex) := exists_survey P E D hE hD hDE hb hAbs hU k
    (z∘i.labels.val) (θ∘i.labels.val) h hh (fun x l=>γ x (i.labels.val l))
    (measurable_pi_iff.2 fun l=>(measurable_pi_apply (i.labels.val l)).comp hγ)
    (ordinaryFamily_reindex hf i.labels.val i.labels.property) (fun l=>hPD (i.labels.val l))
    (fun l=>(i.clocks l:ℝ)) i.levels hGood
  let S (i : PairIndex) := Classical.choice (hSurvey i)
  exact ⟨S,ae_all_iff.2 fun i=>(S i).actual⟩

end IGBlueprint.Lib.N27_5SurveyFiber

#print axioms IGBlueprint.Lib.N27_5SurveyFiber.exists_survey
#print axioms IGBlueprint.Lib.N27_5SurveyFiber.exists_all_pairs
