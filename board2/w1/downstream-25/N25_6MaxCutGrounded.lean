import IGBlueprint.Lib.N25_6ExitGroundedKernel

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N22_1

/-- The full conditional maximal law retains the same grounded
conditional field as its base compact exit level. The equality of the
field marginal is in the actual absolute-prefix history. -/
theorem maximal_cut_grounded {U : Window} {m : ℂ→ℝ} {p : Seed}
    (hU : properData U m) {P : Measure (MaxPair U)} [IsProbabilityMeasure P]
    (hMax : Maximal p U m (exhauster U) P)
    (n : ℕ) (s : ℝ)
    (hPres : ExitPrescription p m (exhauster U n) (exitJoint p m (exhauster U n) U))
    {K : Kernel (ℝ×PlaneRay) (MaxPair U)} [IsMarkovKernel K]
    (hK : Given P (fun x=>levelCut U s n x.1) id K) :
    let R := fun x : MaxPair U=>levelCut U s n x.1
    ∀ᵐ y∂P.map R,∃ M : Fld U,y.2.grounded p m y.1 M∧
      points (cutResidual U y)=points U\y.2.trace y.1∧
      ∀ g : ℂ→ℝ,Harmonic (points (cutResidual U y)) g→
        Represents M (points (cutResidual U y)) g→
        ((K y).map Prod.snd).map (restrictField (cutResidual U y))=gffLaw (cutResidual U y) g := by
  intro R
  let V:=exhauster U n
  let J:=exitJoint p m V U
  letI : IsProbabilityMeasure J:=hPres.1.1
  let τ (e:PlaneRay):=min s (e.exitTime V)
  let S (x:ExitPair U):=(τ x.1,x.1.absolute (τ x.1))
  let T:=maxLevelRead (U:=U) n
  have hT : P.map T=J:=(hMax.2.2 n).2
  have hCont:=exit_continuous hPres
  have hRay : ∀ᵐ e∂J.map Prod.fst,e∈planeCont∧e.stoppedAt V :=
    ae_ray_of_pair hCont (hCont.and (hPres.2.1.mono fun _ h=>h.1))
  have hτ : exitStop V J τ:=⟨exit_clock_recordStop hRay s,ae_of_all _ fun _=>min_le_right _ _⟩
  have hTr : ∀ᵐ x∂J,IsClosed (x.1.trace (τ x.1)) := by
    filter_upwards [hPres.2.1,hτ.2] with x hx ht
    have hg:=hx.2.1.1
    exact N21_3.isClosed_trace x.1 (τ x.1) hg.1
      (hg.2.2.1.mono (Iic_subset_Iic.2 ht))
  obtain ⟨L,hL,hLG,hProperty⟩:=exit_cut_grounded_kernel hU hPres hτ hTr
  letI := hL
  have hLG' : Given (P.map T) S Prod.snd L:=hT.symm ▸ hLG
  have hPull : Given P R Prod.snd L := by
    simpa only [R,S,T,maxLevelRead,levelCut,Function.comp_def] using
      given_pullback (measurable_maxLevelRead n).aemeasurable L hLG'
  have hRead := conditional_read_eq hK hPull
  have hMap : P.map R=J.map S := by
    change P.map (S∘T)=_
    rw [←AEMeasurable.map_map_of_aemeasurable hLG'.1 (measurable_maxLevelRead n).aemeasurable,hT]
  rw [←hMap] at hProperty
  filter_upwards [hRead,hProperty] with y hy hx
  obtain ⟨M,hM,hA,hProp⟩:=hx
  exact ⟨M,hM,hA,fun g hg hr=>by rw [hy.2];exact hProp g hg hr⟩

end IGBlueprint.Lib.N25_6
