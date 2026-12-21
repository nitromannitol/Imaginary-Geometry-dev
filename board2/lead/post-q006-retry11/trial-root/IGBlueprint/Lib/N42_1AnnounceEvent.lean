import IGBlueprint.Lib.N42_1ActiveWordRead

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory LQGMetric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1ActiveClosedLaw

open InteractingSLE InteractingSLE.Exist InteractingSLE.Exist.StagedLaw
open InteractingSLE.Restart InteractingSLE.Theorem14 InteractingSLE.Theorem14.GW2KM2
open N42_1LaunchClosedLaw N42_1Announced N42_1RegularDriver N42_1RecordField

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {w : Word} {X : Ω→Stage}

/-- The announcing sequence for the actual regular driver reads the
same physical stopped event and the exact two terminal flags. -/
theorem exists_announced_event (r : RecordedDrive w X) (hX : Measurable X)
    (hreg : ∀ᵐ ω∂P,N2_3.Regular w (X ω) ∧ 0<(X ω).life)
    {test : Stage→ℝ≥0∞} (htest : Measurable test)
    (hT : IsStoppingTime (driveInfo P w X r) (test ∘ X))
    {E : Ω→(ℝ≥0→ℝ)×ℝ≥0∞} (hEl : ∀ ω,(E ω).2=(X ω).life)
    {G' : Filtration ℝ≥0 mΩ} (hFil : G'=driveInfo P w X r)
    (hT' : IsStoppingTime G' (test ∘ X)) {s : ℕ→Ω→ℝ≥0}
    (hs : Coupling.IsAnnouncingSeq G' P (fun ω=>(E ω).2) s)
    (hsup : ∀ᵐ ω∂P,(⨆ n,(stopSeqR (test ∘ X) s n ω:ℝ≥0∞))=min (test (X ω)) (E ω).2) :
    let σ := fun ω=>min (test (X ω)) (X ω).life
    ∃ R : Ω→Event, Measurable[annSigmaR hT' hs.1] R ∧
      (∀ ω,N42_1StageCode.encode (stage (R ω))=(R ω).1) ∧
      (∀ᵐ ω∂P,stage (R ω)=(if σ ω=⊤ then X ω else RootData.stopped (X ω) (σ ω).toNNReal) ∧
        (R ω).2.1=decide ((X ω).life≤test (X ω)) ∧ (R ω).2.2=decide (test (X ω)≤(X ω).life)) ∧
      (∀ n,∀ᵐ ω∂P,(stopSeqR (test ∘ X) s n ω:ℝ≥0∞)<(X ω).life) ∧
      (∀ᵐ ω∂P,Tendsto (fun n=>(stopSeqR (test ∘ X) s n ω:ℝ≥0∞)) atTop (𝓝 (σ ω))) := by
  let T := test ∘ X
  let σ := fun ω=>min (T ω) (X ω).life
  let τ (n : ℕ) (ω : Ω) : ℝ≥0∞ := stopSeqR T s n ω
  have ht (n : ℕ) : IsStoppingTime (driveInfo P w X r) (τ n) := by
    rw [←hFil]
    exact isStoppingTime_stopSeqR hT' hs.1 n
  have hτm : Monotone τ := by
    intro n m hnm ω
    rw [show τ n ω=min (T ω) (s n ω:ℝ≥0∞) from coe_stopSeqR _ _ _ _,
      show τ m ω=min (T ω) (s m ω:ℝ≥0∞) from coe_stopSeqR _ _ _ _]
    exact min_le_min_left _ (ENNReal.coe_le_coe.2 (hs.2.1 ω hnm))
  have hτζ (n : ℕ) : ∀ᵐ ω ∂P, τ n ω<(X ω).life := by
    filter_upwards [hs.2.2.1 n] with ω hω
    rw [show τ n ω=min (T ω) (s n ω:ℝ≥0∞) from coe_stopSeqR _ _ _ _,←hEl]
    exact (min_le_right _ _).trans_lt hω
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n=>τ n ω) atTop (𝓝 (σ ω)) := by
    filter_upwards [hsup] with ω hω
    have he : (⨆ n,τ n ω)=σ ω := by simpa only [τ,σ,T,Function.comp_apply,hEl] using hω
    rw [←he]
    exact tendsto_atTop_iSup (fun n m hnm=>hτm hnm ω)
  have hflag : ∀ᵐ ω ∂P, (∀ n, τ n ω<test (X ω)) ↔ (X ω).life≤test (X ω) := by
    filter_upwards [hs.2.2.2,ae_all_iff.2 hτζ] with ω hco hlt
    constructor
    · intro hall
      by_contra hn
      have hlt' : T ω<(E ω).2 := by rw [hEl]; exact lt_of_not_ge hn
      have hfin : T ω≠⊤ := ne_top_of_lt hlt'
      obtain ⟨n,hn⟩ := hco (T ω).toNNReal (by rwa [ENNReal.coe_toNNReal hfin])
      have he : τ n ω=T ω := by
        rw [show τ n ω=min (T ω) (s n ω:ℝ≥0∞) from coe_stopSeqR _ _ _ _,min_eq_left]
        rw [←ENNReal.coe_toNNReal hfin]
        exact ENNReal.coe_le_coe.2 hn
      exact (hall n).ne he
    · intro h n
      exact (hlt n).trans_le h
  let G := annSigmaR hT' hs.1
  letI := mΩ
  have hG : G=⨆ n,(ht n).measurableSpace := by
    change (⨆ n,(isStoppingTime_stopSeqR hT' hs.1 n).measurableSpace)=_
    congr 1
    funext n
    exact Exist.measurableSpace_congr hFil (isStoppingTime_stopSeqR hT' hs.1 n) (ht n)
  obtain ⟨R,hR,hcan,hread⟩ := exists_event_read r hX hreg htest hT ht hτm hlim hflag
  have hRG : Measurable[G] R := hG.symm ▸ hR
  exact ⟨R,hRG,hcan,hread,hτζ,hlim⟩

end IGBlueprint.Lib.N42_1ActiveClosedLaw

#print axioms IGBlueprint.Lib.N42_1ActiveClosedLaw.exists_announced_event
