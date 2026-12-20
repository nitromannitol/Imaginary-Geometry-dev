import IGBlueprint.Lib.N3_2ActualConditional
import IGBlueprint.Lib.N3_2ActualRectangle

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal

namespace IGBlueprint.Lib.N3_2
open IGBlueprint N5_3

/-- A conditional actual branch with the paired field law agrees with the
unique graph of the shifted pocket field. -/
theorem actual_read_of_pathOf {k d b : ℝ} (hk : 0<k)
    {w : Word} {p : Pocket} (hw : (secondPocketWord k d b w p).ordered)
    {P : Measure HField} {Y : HField→Curve}
    (h : PathOf k (secondPocketWord k d b w p) P (fun H=>p.inPocket k (shift H (-d)))
      (fun H=>p.branch (Y H))) :
    secondPocketPath k d b w p =ᵐ[P] fun H=>p.branch (Y H) := by
  have hG := (N5_4.fieldGraph_graphPath hk hw).2
  rw [←h.2] at hG
  exact ae_of_ae_map h.1 hG

/-- The actual conditional relative branch's paired field laws, for one
representative of each component, give the full conditional holder law. -/
theorem conditional_holder_of_actual_branch_paths {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k d b : ℝ} (hk : ordinary k)
    {w v : Word} (hw : w.legal) (hv : v.legal) (hd : DiffBy k d w v)
    {s : Side} (hb : -2<b) (hsep : s.sign*lam k-d= -s.sign*lam k*(1+b))
    {H : Ω→HField} {L R : Ω→Curve} {K : Curve→Measure HField}
    (hK : Given P L H K) (hR : PathOf k v P (fun ω=>shift (H ω) (-d)) R)
    (hL : HasLawOn P L (chordal k w))
    (hP : ∀ᵐ c ∂P.map L,PocketFields k w c (K c))
    (hPaste : ∀ᵐ ω ∂P,Pasted (L ω) (R ω) s)
    (hF : ∀ᵐ c ∂P.map L,∀ i : SideDisks s c,
      PathOf k (secondPocketWord k d b w (sideRepresentative i)) (K c)
        (fun H=>(sideRepresentative i).inPocket k (shift H (-d)))
        (fun H=>(sideRepresentative i).branch (graphPath k v (shift H (-d))))) :
    Conditional P L R (HolderLaw k v s b) := by
  apply conditional_holder_of_actual_reads hk hw hv hd hb hsep hK hR hL hP hPaste
  filter_upwards [hF,hP,hK.2.2.2.1] with c hF hP hprob i
  letI : IsProbabilityMeasure (K c) := hprob
  obtain ⟨hp,hs,-⟩ := side_rep_info i
  have hleg := (shifted_pocket_fieldLaw_fixed hk.1 hw hv hd hp hb (by rw [hs]; exact hsep) hP).1
  exact actual_read_of_pathOf hk.1 hleg.1 (hF i)

end IGBlueprint.Lib.N3_2
