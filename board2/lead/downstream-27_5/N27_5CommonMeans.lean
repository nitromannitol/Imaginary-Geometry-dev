import IGBlueprint.Lib.N27_5UnionMean
import IGBlueprint.Lib.N27_5EligibleBank

/-! On every fixed finite proper ordinary survey, the individual
means and the union mean exist on the very same experiment. This is
the input needed for the two exposed-bank comparisons before a
random pair of reference cuts is selected. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical N25Bank

namespace IGBlueprint.Lib.N27_5CommonMeans
open N22_1 N20_0 N27_5ClippedSchedule N27_5IndividualMean N27_5UnionMean

variable {n : ℕ} [NeZero n]

/-- Exact single-label compact geometry on the original proper
ordinary experiment, through its maximal joint marginal. -/
theorem sample_geometry {Ω : Type} [MeasurableSpace Ω] {b : Background} {p : Seed}
    {P : Measure Ω} {z : ℂ} {θ : ℝ} {h : Ω→Fld b.U} {γ : Ω→Ray}
    (hb : b.U≠⊤) (hp : p.good) (hs : RaySample b p P z θ h γ)
    (hPD : properData (around b.U z) (fun w=>b.m (w+z)+θ*p.σ)) :
    ∀ᵐ x∂P,Ray.consistent (exhauster (around b.U z)) (γ x) ∧
      ∀ l,γ x l∈planeCont ∧ (γ x l).admissibleTo (Ray.endTime (around b.U z) (γ x) l) := by
  let V := around b.U z
  let m (w : ℂ) := b.m (w+z)+θ*p.σ
  have h22 := n22_1 p V m hp hPD
  have hEx : Exhausts V (exhauster V) := Classical.epsilon_spec h22.2.1
  have hMax : Maximal p V m (exhauster V) (maximal p V m) :=
    Classical.epsilon_spec (h22.2.2.1 _ hEx).exists
  have hLaw : HasLawOn P (fun x=>(γ x,moveField V z (θ*p.σ) (h x))) (maximal p V m) := by
    simpa [hb,RaySample,V,m] using hs.2.2
  have hCons := ae_of_ae_map hLaw.1 (hLaw.2.symm ▸ hMax.2.1)
  have hEach (l : ℕ) : ∀ᵐ x∂P,γ x l∈planeCont ∧
      (γ x l).admissibleTo (Ray.endTime V (γ x) l) := by
    let J := exitJoint p m (exhauster V l) V
    have hJ : ExitPrescription p m (exhauster V l) J :=
      Classical.epsilon_spec (h22.1 _ (hEx.1 l).1).1.exists
    have hj := (exit_continuous hJ).and (hJ.2.1.mono fun _ hx=>hx.2.1)
    have hJm := hMax.2.2 l
    have h' := ae_of_ae_map hJm.1 (hJm.2.symm ▸ hj)
    exact ae_of_ae_map hLaw.1 (hLaw.2.symm ▸ h')
  exact hCons.and (ae_all_iff.2 hEach)

/-- Every actual individual cut is taken in the same field, and its
measurable record algebra is contained in the actual common union
germ. The original centered grounded mean is retained as a witness.
There is no further assumption about the future avoidance event. -/
theorem simultaneous_means {Ω : Type} [mΩ : MeasurableSpace Ω] {b : Background}
    {P : Measure Ω} (hb : b.U≠⊤) (hAbs : b.gauge=.absolute)
    (k : ℝ) (z : Fin n→ℂ) (θ : Fin n→ℝ)
    (h : Ω→Fld b.U) (γ : Ω→Fin n→Ray) (hγ : Measurable γ)
    (hf : OrdinaryFamily b k P z θ h γ)
    (hPD : ∀ i,properData (around b.U (z i))
      (fun w=>b.m (w+z i)+θ i*(Seed.flow k 0 0).σ))
    (q : Fin n→ℝ) (N : Fin n→ℕ) :
    let p := Seed.flow k 0 0
    let s := fun x=>schedule b.U z (γ x) q N
    let Z := fun x=>Schedule.record b.U z (γ x) (s x) .all
    let B := fun x=>Schedule.outside b.U z (γ x) (s x)
    let R (i : Fin n) (x : Ω) := (clipTime b.U z (γ x) q N i,
      (γ x i (N i)).absolute (clipTime b.U z (γ x) q N i))
    let A (i : Fin n) := N27_5IndividualWindow.read b.U (z i)∘R i
    let G := germ b P h Z B
    ∃ M : Ω→Fld b.U,∃ M₀ : (i : Fin n)→Ω→Fld (around b.U (z i)),
      GermMean b P h Z B M ∧ Recovers P Z B ∧ G≤mΩ ∧
      ∀ i,
        let back := pullAdd b.U (invFunOn (fun w=>w+z i) (points (around b.U (z i))))
          (fun _=>-(θ i*p.σ))
        AEMeasurable (R i) P ∧ readSigma P (R i)≤G ∧
          SplitMean b P (readSigma P (R i)) h (A i) (back∘M₀ i) ∧
          (∀ᵐ x∂P,B x≤A i x ∧ A i x≤b.U) ∧
          ∀ᵐ x∂P,(γ x i (N i)).grounded p (fun w=>b.m (w+z i)+θ i*p.σ)
            (clipTime b.U z (γ x) q N i) (M₀ i x) ∧
            points (A i x)=points b.U\(fun w=>w+z i) ''
              (γ x i (N i)).trace (clipTime b.U z (γ x) q N i) := by
  intro p s Z B R A G
  have hp : p.good := by
    refine ⟨hf.1.1,?_⟩
    simp only [p,Seed.flow,mul_zero,zero_div,add_zero]
    linarith [hf.1.2]
  letI : IsProbabilityMeasure P := hf.2.2.1
  have hh := hf.2.2.2.1.1
  have hSample (i : Fin n) : RaySample b p P (z i) (θ i) h (fun x=>γ x i) := hf.2.2.2.2.1 i
  have hGeom (i : Fin n) := sample_geometry hb hp (hSample i) (hPD i)
  have hCont : ∀ᵐ x∂P,∀ i l,γ x i l∈planeCont :=
    (ae_all_iff.2 hGeom).mono fun _ hx i l=>(hx i).2 l |>.1
  have hCons : ∀ᵐ x∂P,∀ i,Ray.consistent (exhauster (around b.U (z i))) (γ x i) :=
    (ae_all_iff.2 hGeom).mono fun _ hx i=>(hx i).1
  obtain ⟨M,hZ,hB,hM⟩ := clipped_union_split hb k z θ h γ hγ hf hCont hCons q N
  have hGa : G≤mΩ := (iInf_le _ 0).trans (N21_3.readSigma_le P _)
  have hInd (i : Fin n) := individual_mean_of_sample hb hAbs hp hh (hSample i) (hPD i) (q i) (N i)
  choose M₀ hInd using hInd
  refine ⟨M,M₀,hM,hB,hGa,?_⟩
  intro i
  obtain ⟨hR,hSplit,hGround⟩ := hInd i
  have hLe := individual_read_le_germ hb z γ q N h B hZ i
  refine ⟨hR,hLe,hSplit,?_,hGround⟩
  have hEx := Classical.epsilon_spec (n22_1 p _ _ hp (hPD i)).2.1
  filter_upwards [hGeom i,hGround] with x hx hA
  have hη (l : ℕ) := (hx.2 l).1.1.2
  have h0 (l : ℕ) := (hx.2 l).2.1.1
  have ht : clipTime b.U z (γ x) q N i≤Ray.endTime (around b.U (z i)) (γ x i) (N i) :=
    min_le_right _ _
  have hg := N30_1PastGeometry.geometricTo_mono (hx.2 (N i)).2.1 ht
  have hClosed := N21_3.isClosed_trace _ _ hg.1 hg.2.2.1
  refine ⟨union_survivor_le z (γ x) q N i hEx hx.1 hη h0 hClosed,?_⟩
  exact hA.2 ▸ sdiff_subset

end IGBlueprint.Lib.N27_5CommonMeans

#print axioms IGBlueprint.Lib.N27_5CommonMeans.sample_geometry
#print axioms IGBlueprint.Lib.N27_5CommonMeans.simultaneous_means
