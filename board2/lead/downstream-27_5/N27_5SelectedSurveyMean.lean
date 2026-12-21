import IGBlueprint.Lib.N27_5SurveyMeanCarrier
import IGBlueprint.Lib.N27_5SelectedSurvey

/-! Instantiate the genuine selected cuts in the one countable
original survey family. Its actual common harmonic representative,
its full conditional field law and its local reference gate word
are retained simultaneously. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical
open LQGMetric InteractingSLE.GFF

namespace IGBlueprint.Lib.N27_5SelectedSurveyMean
open N27_5SelectedGeometry N27_5SelectedSurvey N27_5SurveyFiber N27_5SurveyMeanCarrier
open N27_5SelectedMean N27_5SelectedOpenings N27_5SelectedTransitions
open N27_5RecordedBankRead N27_5LiveHistory N27_5SampleLiveLog N27_5PhysicalOpening
open N27_5GatePairAccess N27_5GateNormalization N27_5ClippedSchedule N27_5PhysicalPhase

variable {Ω : Type} [MeasurableSpace Ω] {b : Background} {P : Measure Ω}
variable {k : ℝ} {z : ℕ→ℂ} {θ : ℕ→ℝ} {h : Ω→Fld b.U} {γ : Ω→ℕ→Ray} {Good : Ω→Prop}

abbrev Surveys :=
  (i : PairIndex)→Survey (b:=b) P k (z∘i.labels.val) (θ∘i.labels.val) h
    (fun x l=>γ x (i.labels.val l)) (fun l=>(i.clocks l:ℝ)) i.levels Good

/-- On the actual original sample, the selected pair has a fixed
survey index, actual common field representative and conditional law
at that very survey's past, and the calibrated common word. -/
theorem exists_selected_mean
    (S : Surveys (b:=b) (P:=P) (k:=k) (z:=z) (θ:=θ) (h:=h) (γ:=γ) (Good:=Good))
    (hW : b.U≠⊤) (hk : flowing k) (x : Ω)
    (hAll : ∀ i,GoodField (S i) x)
    (hP : ∀ i,properData (around b.U (z i)) (fun w=>b.m (w+z i)+θ i*(Seed.flow k 0 0).σ))
    (hEx : ∀ i,Exhausts (around b.U (z i)) (exhauster (around b.U (z i))))
    (hCons : ∀ i,Ray.consistent (exhauster (around b.U (z i))) (γ x i))
    (hc : ∀ i n,Continuous (γ x i n).η)
    (h0 : ∀ i n,Tendsto (γ x i n).η atBot (𝓝 0))
    (hAdm : ∀ i n,(γ x i n).admissibleTo (Ray.endTime (around b.U (z i)) (γ x i) n))
    (hL : ∀ i,LiveLogGood (around b.U (z i)) (γ x i))
    (hH : ∀ i,LiveHistoryGood (around b.U (z i)) (γ x i))
    (hGeo : ∀ i n,(γ x i n).geometricTo (Ray.endTime (around b.U (z i)) (γ x i) n))
    {a d : Passage} {J L : Set ℕ} {r R s t v V : ℝ} {c : ℂ} {ρ : ℝ}
    (g : Selected a d (fun i=>Passage.ray b.U (z i) (γ x i) k (θ i)) k r R s t v V c ρ J L)
    (hRoom : ball c ρ⊆points b.U)
    (A₁ : ActualOpening b.U (z g.i) (γ x g.i) k (θ g.i) g.cutA.q g.cutA.stop g.domain)
    (A₂ : ActualOpening b.U (z g.j) (γ x g.j) k (θ g.j) g.cutB.q g.cutB.stop g.domain)
    {F G : ℂ→ℂ} (hF : IsConformalBijection F D g.domain)
    (T : PairTransition F G
      (physical (Ray.atClock (around b.U (z g.i)) (γ x g.i) g.cutA.q) g.cutA.q (z g.i) A₁.opening.o)
      (physical (Ray.atClock (around b.U (z g.j)) (γ x g.j) g.cutB.q) g.cutB.q (z g.j) A₂.opening.o)
      (3*A₁.opening.o.R) (3*A₂.opening.o.R)) :
    ∃ j : PairIndex,j.labels.val 0=g.i ∧ j.labels.val 1=g.j ∧ j.clocks 0=g.cutA.q ∧ j.clocks 1=g.cutB.q ∧
      (∀ i,(j.clocks i:ℝ)<Ray.endTime (around b.U (z (j.labels.val i))) (γ x (j.labels.val i)) (j.levels i)) ∧
      let B := survivor (b:=b) (z∘j.labels.val) (fun y l=>γ y (j.labels.val l)) (fun l=>(j.clocks l:ℝ)) j.levels x
      g.domain⊆points B ∧ (S j).domain ((S j).past x)=B ∧
      ∃ m : ℂ→ℝ,Harmonic (points B) m ∧ Represents ((S j).mean x) (points B) m ∧
        ((S j).K ((S j).past x)).map (restrictDist B∘h)=gffLaw B m ∧
        Nonempty (Matched ⟨g.domain,domain_open g⟩ (F∘diskChart T.pole T.u T.v) m k (θ g.i) (θ g.j) T.T₁ T.T₂
          (ownPhase (Ray.atClock (around b.U (z g.i)) (γ x g.i) g.cutA.q) g.cutA.q A₁.opening.o)
          (ownPhase (Ray.atClock (around b.U (z g.j)) (γ x g.j) g.cutB.q) g.cutB.q A₂.opening.o)) := by
  obtain ⟨j,hj₀,hj₁,hq₀,hq₁,hCut,hSB⟩ := exists_eligible_survey k z (γ x) θ hL hH g hRoom
  let Z := z∘j.labels.val
  let Θ := θ∘j.labels.val
  let Γ (y : Ω) (l : Fin 2) := γ y (j.labels.val l)
  let q (l : Fin 2) : ℝ := j.clocks l
  let B := survivor (b:=b) Z Γ q j.levels x
  obtain ⟨hPast,hDom,hBank,hGood,hBW,m,hm,hRep,hLaw⟩ := hAll j
  have hB : points B=points b.U\\((Passage.ray b.U (z g.i) (γ x g.i) k (θ g.i)).earlier g.cutA.q ∪
      (Passage.ray b.U (z g.j) (γ x g.j) k (θ g.j)).earlier g.cutB.q) := by
    change points (Schedule.outside b.U Z (Γ x) (schedule b.U Z (Γ x) q j.levels))=_
    rw [outside_eq_two_histories k Z (Γ x) Θ q j.levels
      (fun i=>hL (j.labels.val i)) (fun i=>hH (j.labels.val i)) (fun i=>(hCut i).le)]
    simp [Z,Θ,Γ,q,hj₀,hj₁,hq₀,hq₁]
  have hRec (i : Fin 2) := recorded_of_survey k Z Θ Γ q j.levels (S j).mean (S j).individualMean x
    hBank i (hEx (j.labels.val i)) (hCons (j.labels.val i)) (hc (j.labels.val i)) (h0 (j.labels.val i))
    (hAdm (j.labels.val i) (j.levels i)) (hCut i).le
  have hFirst : ∃ M₁ : Fld (around b.U (z g.i)),Nonempty
      (Recorded b.U (Ray.atClock (around b.U (z g.i)) (γ x g.i) g.cutA.q) g.cutA.q (z g.i) k (θ g.i)
        (fun w=>b.m (w+z g.i)+θ g.i*(Seed.flow k 0 0).σ) M₁ ((S j).mean x) B) := by
    have h : ∃ M₁ : Fld (around b.U (Z 0)),Nonempty
        (Recorded b.U (Ray.atClock (around b.U (Z 0)) (Γ x 0) (q 0)) (q 0) (Z 0) k (Θ 0)
          (fun w=>b.m (w+Z 0)+Θ 0*(Seed.flow k 0 0).σ) M₁ ((S j).mean x) B) :=
      ⟨(S j).individualMean 0 x,⟨hRec 0⟩⟩
    simpa only [Z,Θ,Γ,q,Function.comp_apply,hj₀,hq₀] using h
  have hSecond : ∃ M₂ : Fld (around b.U (z g.j)),Nonempty
      (Recorded b.U (Ray.atClock (around b.U (z g.j)) (γ x g.j) g.cutB.q) g.cutB.q (z g.j) k (θ g.j)
        (fun w=>b.m (w+z g.j)+θ g.j*(Seed.flow k 0 0).σ) M₂ ((S j).mean x) B) := by
    have h : ∃ M₂ : Fld (around b.U (Z 1)),Nonempty
        (Recorded b.U (Ray.atClock (around b.U (Z 1)) (Γ x 1) (q 1)) (q 1) (Z 1) k (Θ 1)
          (fun w=>b.m (w+Z 1)+Θ 1*(Seed.flow k 0 0).σ) M₂ ((S j).mean x) B) :=
      ⟨(S j).individualMean 1 x,⟨hRec 1⟩⟩
    simpa only [Z,Θ,Γ,q,Function.comp_apply,hj₁,hq₁] using h
  obtain ⟨M₁,⟨R₁⟩⟩ := hFirst
  obtain ⟨M₂,⟨R₂⟩⟩ := hSecond
  exact ⟨j,hj₀,hj₁,hq₀,hq₁,hCut,hSB,hDom,m,hm,hRep,hLaw,
    from_records hW hk z (γ x) θ hL hH hGeo g A₁ A₂ (hP g.i) (hP g.j) R₁ R₂ hRoom hSB hB hm hRep hF T⟩

end IGBlueprint.Lib.N27_5SelectedSurveyMean

#print axioms IGBlueprint.Lib.N27_5SelectedSurveyMean.exists_selected_mean
