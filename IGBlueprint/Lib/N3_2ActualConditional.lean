import IGBlueprint.Lib.N3_2ActualHolder
import IGBlueprint.Lib.GivenOutput
import IGBlueprint.Lib.N5_3UniformGraph
import IGBlueprint.Lib.N5_4GraphLaw
import IGBlueprint.Lib.N5_3MarkedPasted
import IGBlueprint.Lib.N5_3PassivePolarity
import IGBlueprint.Lib.N1_1Cond

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical

namespace IGBlueprint.Lib.N3_2
open IGBlueprint N5_3

/-- The actual conditional pocket-field reads determine the conditional holder
law of the globally realized second flow line. -/
theorem conditional_holder_of_actual_reads {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k d b : ℝ} (hk : ordinary k)
    {w v : Word} (hw : w.legal) (hv : v.legal) (hd : DiffBy k d w v)
    {s : Side} (hb : -2<b) (hsep : s.sign*lam k-d= -s.sign*lam k*(1+b))
    {H : Ω→HField} {L R : Ω→Curve} {K : Curve→Measure HField}
    (hK : Given P L H K) (hR : PathOf k v P (fun ω=>shift (H ω) (-d)) R)
    (hL : HasLawOn P L (chordal k w))
    (hP : ∀ᵐ c ∂P.map L,PocketFields k w c (K c))
    (hPaste : ∀ᵐ ω ∂P,Pasted (L ω) (R ω) s)
    (hF : ∀ᵐ c ∂P.map L,∀ i : SideDisks s c,secondPocketPath k d b w (sideRepresentative i)=ᵐ[K c]
        fun h=>(sideRepresentative i).branch (graphPath k v (shift h (-d)))) :
    Conditional P L R (HolderLaw k v s b) := by
  let f := fun h : HField=>graphPath k v (shift h (-d))
  have hf : Measurable f := (N5_4.fieldGraph_graphPath hk.1 hv.1).1.comp
    (show Measurable (fun H : HField=>shift H (-d)) from N25_2.measurable_add_fld _)
  have he : f ∘ H =ᵐ[P] R := by
    have hG := (N5_4.fieldGraph_graphPath hk.1 hv.1).2
    rw [←hR.2] at hG
    exact ae_of_ae_map hR.1 hG
  have hgood := ae_ordinary_holder hk hw s
  rw [←hL.2] at hgood
  have hjoint : ∀ᵐ ω ∂P, ((L ω).Simple ∧ halfChord (L ω)) ∧ SideThin s (L ω) ∧
      Pasted (L ω) (f (H ω)) s := by
    filter_upwards [ae_of_ae_map hL.1 hgood,hPaste,he] with ω hgood hPaste he
    change f (H ω)=R ω at he
    exact ⟨hgood.1,hgood.2,he.symm ▸ hPaste⟩
  let E : Set (Curve × HField) := {z | (z.1.Simple ∧ halfChord z.1) ∧ SideThin s z.1 ∧ Pasted z.1 (f z.2) s}
  have hEm : MeasurableSet E := (measurable_fst.prodMk (hf.comp measurable_snd)) (measurable_ordinary_pasted s)
  obtain ⟨κ,hκ,hκK,hκlaw⟩ := N1_1.map_pair_eq_compProd hK
  letI := hκ
  have hE : ∀ᵐ z ∂(P.map L) ⊗ₘ κ,z∈E := by
    rw [←hκlaw]
    exact (ae_map_iff (p:=fun z=>z∈E) (hK.1.prodMk hK.2.1) hEm).2 hjoint
  have hE' := (Measure.ae_compProd_iff (p:=fun z=>z∈E) hEm).1 hE
  refine ⟨fun c=>(K c).map f, RMk.given_congr (N29_2.given_comp_output hK hf) (EventuallyEq.rfl) he,?_⟩
  filter_upwards [hgood,hP,hF,hK.2.2.2.1,hκK,hE'] with c hgood hP hread hcP hκeq hE
  letI : IsProbabilityMeasure (K c) := hcP
  have hY : ∀ᵐ h ∂K c,Pasted c (f h) s := by
    rw [←hκeq]
    exact hE.mono fun h hh=>hh.2.2
  exact (holder_of_actual_representative_reads hk hw hv hd hgood.1 hgood.2 hb hsep hP hY hread).choose_spec.2.2

end IGBlueprint.Lib.N3_2
