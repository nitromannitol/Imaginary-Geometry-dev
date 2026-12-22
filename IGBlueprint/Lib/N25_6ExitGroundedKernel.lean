import IGBlueprint.Lib.N25_6GroundedFieldRestriction
import IGBlueprint.Lib.N25_6MaxCutTests
import IGBlueprint.Lib.N22_1GroundClip

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N22_1 LQGMetric

def cutResidual (U : Window) (y : ℝ×PlaneRay) : Window :=
  win (points U\y.2.trace y.1)

/-- At the actual marked exit cut, the conditional field on the
surviving window is the proper GFF of any harmonic representative
of its actual grounded mean. This property is simultaneous in all
tests and expressed on the actual history marginal. -/
theorem exit_cut_grounded_kernel {U V : Window} {m : ℂ→ℝ} {p : Seed}
    (hU : properData U m) {J : Measure (ExitPair U)} (hJ : ExitPrescription p m V J)
    {τ : PlaneRay→ℝ} (hτ : exitStop V J τ)
    (hTrace : ∀ᵐ x∂J,IsClosed (x.1.trace (τ x.1))) :
    let R := fun x : ExitPair U=>(τ x.1,x.1.absolute (τ x.1))
    ∃ K : Kernel (ℝ×PlaneRay) (Fld U),∃ _ : IsMarkovKernel K,
      Given J R Prod.snd K∧
      ∀ᵐ y∂J.map R,∃ M : Fld U,
        y.2.grounded p m y.1 M∧points (cutResidual U y)=points U\y.2.trace y.1∧
        ∀ g : ℂ→ℝ,Harmonic (points (cutResidual U y)) g→
          Represents M (points (cutResidual U y)) g→
          (K y).map (restrictField (cutResidual U y))=gffLaw (cutResidual U y) g := by
  intro R
  letI : IsProbabilityMeasure J:=hJ.1.1
  obtain ⟨M,hM,hGreen⟩:=hJ.2.2 τ hτ
  have hc:=exit_continuous hJ
  have ht : AEMeasurable (fun x:ExitPair U=>τ x.1) J :=
    hτ.1.1.comp_aemeasurable measurable_fst.aemeasurable
  have hR : AEMeasurable R J :=
    ht.prodMk (aemeasurable_absolute measurable_fst hc ht)
  let K:=condDistrib Prod.snd R J
  have hGiven : Given J R Prod.snd K:=given_condDistrib hR measurable_snd.aemeasurable
  let A (x:ExitPair U):=cutResidual U (R x)
  have hAU : ∀ᵐ x∂J,A x≤U:=ae_of_all _ fun _=>interior_subset.trans sdiff_subset
  have hAeq : ∀ᵐ x∂J,points (A x)=points U\x.1.trace (τ x.1) := by
    filter_upwards [hTrace] with x hx
    dsimp [A,cutResidual,R]
    rw [trace_absolute,min_self,show points (win (points U\x.1.trace (τ x.1)))=
      interior (points U\x.1.trace (τ x.1)) from rfl]
    exact (U.isOpen.sdiff hx).interior_eq
  have hGreen' : GreenGiven J (readSigma J R) Prod.snd M (fun x=>points (A x)) := by
    refine ⟨hGreen.1,hGreen.2.1,?_⟩
    intro φ
    exact (hGreen.2.2 φ).trans (hAeq.mono fun x hx=>by simp only [hx])
  have hChar := grounded_kernel_chars hU.1.2 hGiven hAU hGreen'
  have hRcont : ∀ᵐ x∂J,(R x).2∈planeCont := by
    filter_upwards [hc] with x hx
    exact ⟨⟨hx.1.1.comp (continuous_const.min continuous_id),hx.1.2.comp (continuous_const.min continuous_id)⟩,
      hx.2.comp (continuous_const.min continuous_id)⟩
  have hProperty : ∀ᵐ x∂J,∃ M' : Fld U,
      (R x).2.grounded p m (R x).1 M'∧points (cutResidual U (R x))=points U\(R x).2.trace (R x).1∧
      ∀ g : ℂ→ℝ,Harmonic (points (cutResidual U (R x))) g→
        Represents M' (points (cutResidual U (R x))) g→
        (K (R x)).map (restrictField (cutResidual U (R x)))=gffLaw (cutResidual U (R x)) g := by
    filter_upwards [hM,hChar,hAeq,hAU,hJ.2.1,hτ.2,hc] with x hx hχ hA hsub hGeo hτx hc'
    have hg:=hGeo.2.1.1
    have hτgeo := N30_1PastGeometry.geometricTo_absolute hg hτx
    refine ⟨M x,?_,?_,?_⟩
    · exact grounded_absolute le_rfl p m (M x) hg.1
        (hg.2.2.1.mono (Iic_subset_Iic.2 hτx)) hx
    · change points (A x)=points U\(x.1.absolute (τ x.1)).trace (τ x.1)
      rw [trace_absolute,min_self];exact hA
    · intro g hg hRep
      exact grounded_character_restriction hU.1.2 hsub hg hRep hχ
  have hC : AEMeasurable (historyCode∘R) J:=measurable_historyCode.comp_aemeasurable hR
  have hDecode : ∀ᵐ x∂J,historyDecode (historyCode (R x))=R x :=
    hRcont.mono fun _ hx=>historyDecode_code hx
  have hCodeProperty : ∀ᵐ c∂J.map (historyCode∘R),∃ M' : Fld U,
      (historyDecode c).2.grounded p m (historyDecode c).1 M'∧
      points (cutResidual U (historyDecode c))=points U\(historyDecode c).2.trace (historyDecode c).1∧
      ∀ g : ℂ→ℝ,Harmonic (points (cutResidual U (historyDecode c))) g→
        Represents M' (points (cutResidual U (historyDecode c))) g→
        (K (historyDecode c)).map (restrictField (cutResidual U (historyDecode c)))=
          gffLaw (cutResidual U (historyDecode c)) g := by
    apply ae_read_of_plane_pair hc hC
    filter_upwards [hProperty,hDecode] with x hx he
    have he' : historyDecode (historyCode (R x))=R x := he
    exact Eq.subst (motive := fun y => ∃ M' : Fld U,
      y.2.grounded p m y.1 M'∧points (cutResidual U y)=points U\y.2.trace y.1∧
      ∀ g : ℂ→ℝ,Harmonic (points (cutResidual U y)) g→
        Represents M' (points (cutResidual U y)) g→
        (K y).map (restrictField (cutResidual U y))=gffLaw (cutResidual U y) g) he'.symm hx
  rw [←AEMeasurable.map_map_of_aemeasurable measurable_historyCode.aemeasurable hR] at hCodeProperty
  have hHistoryCont : ∀ᵐ y∂J.map R,y.2∈planeCont := by
    -- The continuity predicate is measurable in the actual plane-record observation.
    exact (ae_map_iff hR (measurable_snd measurableSet_planeCont)).2 hRcont
  refine ⟨K,inferInstance,hGiven,?_⟩
  filter_upwards [ae_of_ae_map measurable_historyCode.aemeasurable hCodeProperty,hHistoryCont] with y hy hc'
  have h := historyDecode_code hc'
  rw [h] at hy; exact hy

end IGBlueprint.Lib.N25_6
