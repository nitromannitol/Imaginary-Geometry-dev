import IGBlueprint.Lib.N28_2ProperKernelLocality
import IGBlueprint.Lib.N22_1AbsoluteExitExistence

set_option autoImplicit false
noncomputable section

open Set MeasureTheory ProbabilityTheory

namespace IGBlueprint.Lib.N28_2
open IGBlueprint IGBlueprint.Lib N22_1 N21_2 N20_0 N25_2 LQGMetric InteractingSLE.GFF

/-- Enlarge the ambient background of a fixed interior seam. All
geometric data and retained windows are literally identical; the
supported plateaus remain valid in the larger domain. -/
def extend_exit_seam {U U' O : Window} {K : Set ℂ} (G : ExitSeamSetup U O K) (hU : U≤U') :
    ExitSeamSetup U' O K where
  r := G.r
  pos := G.pos
  I := G.I
  J := G.J
  B := G.B
  C := G.C
  W := G.W
  Xne := G.Xne
  Yne := G.Yne
  XB := G.XB
  YC := G.YC
  BC := G.BC
  BCbounded := G.BCbounded
  BCne := G.BCne
  AW := G.AW
  WO := G.WO
  WU := ⟨G.WU.1,G.WU.2.trans hU⟩
  KA := G.KA
  BW := G.BW
  CW := G.CW
  KB := G.KB
  KC := G.KC
  ψ := G.ψ
  θ := G.θ
  ψplateau := ⟨G.ψplateau.1,G.ψplateau.2.1,G.ψplateau.2.2.1.trans hU,G.ψplateau.2.2.2⟩
  ψone := G.ψone
  θplateau := ⟨G.θplateau.1,G.θplateau.2.1,G.θplateau.2.2.1.trans hU,G.θplateau.2.2.2⟩
  θsupport := G.θsupport

/-- The actual absolute marked compact exit of an ordinary helper
has a single conditional path code on any common buffered local
window, independently of its two ambient Greenian backgrounds and
harmonic means. Exterior fields do not enter that kernel. -/
theorem common_local_exit_kernel {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω→PlaneField} (hh : IsNormalizedWPGFF h P)
    {p : Seed} {U U' V O : Window} {m m' : ℂ→ℝ}
    (hU : properData U m) (hU' : properData U' m')
    (hV : exitWindow V U) (hV' : exitWindow V U') (hVO : insideCompactly V O)
    (hOU : O≤U) (hOU' : O≤U') {J : Measure (ExitPair U)} {J' : Measure (ExitPair U')}
    (hJ : ExitPrescription p m V J) (hJ' : ExitPrescription p m' V J')
    (hUnique : ∀ S S' : Measure (PlaneRay×PlaneField),AbsoluteExitLaw p V S → AbsoluteExitLaw p V S' →
      S.map Prod.snd=(P.prod volume).map (model 1 h) → S'.map Prod.snd=(P.prod volume).map (model 1 h) → S=S') :
    ∃ A : Window,insideCompactly A O ∧ closure (points V)⊆points A ∧
      ∃ K : Kernel (Fld A) PlaneCode,∃ _ : IsMarkovKernel K,
        Given J Prod.snd (fun x=>encodePlane x.1) (K.comap (restrictDist A) (measurable_restrictDist _)) ∧
        Given J' Prod.snd (fun x=>encodePlane x.1) (K.comap (restrictDist A) (measurable_restrictDist _)) := by
  obtain ⟨G⟩ := exists_exit_seam_setup (U:=O) (O:=O) hVO.1 ⟨0,subset_closure hV.1⟩ hVO.2 le_rfl
  let G₁ := extend_exit_seam G hOU
  let G₂ := extend_exit_seam G hOU'
  have hA₁ : G₁.A=G.A := rfl
  have hA₂ : G₂.A=G.A := rfl
  obtain ⟨K,hK,hK₁,hK₂⟩ := common_proper_retained_kernel hh hU hU' hV hV' G₁ G₂ hA₁ hA₂ hJ hJ' hUnique
  letI := hK
  refine ⟨G.A,G.AO,G.KA,K,hK,?_ ,?_⟩
  · exact proper_full_kernel_locality hh hU hV G₁ hJ K hK₁
  · exact proper_full_kernel_locality hh hU' hV' G₂ hJ' K hK₂

/-- One retained path kernel is fixed *before* the containing domain
and harmonic mean are selected. This is the local-kernel statement
needed after conditioning on a conic receiver's marked record. -/
theorem universal_compact_exit_kernel {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω→PlaneField} (hh : IsNormalizedWPGFF h P) {p : Seed} (hp : p.good)
    {V O : Window} (hVO : exitWindow V O)
    (hUnique : ∀ S S' : Measure (PlaneRay×PlaneField),AbsoluteExitLaw p V S → AbsoluteExitLaw p V S' →
      S.map Prod.snd=(P.prod volume).map (model 1 h) → S'.map Prod.snd=(P.prod volume).map (model 1 h) → S=S') :
    ∃ A : Window,insideCompactly A O ∧ closure (points V)⊆points A ∧
      ∃ K : Kernel (Fld A) PlaneCode,∃ _ : IsMarkovKernel K,
        ∀ (U : Window) (m : ℂ→ℝ),properData U m → O≤U → exitWindow V U →
          ∀ J : Measure (ExitPair U),ExitPrescription p m V J →
            Given J (fun x=>restrictDist A x.2) (fun x=>encodePlane x.1) K ∧
              Given J Prod.snd (fun x=>encodePlane x.1) (K.comap (restrictDist A) (measurable_restrictDist _)) := by
  obtain ⟨G⟩ := exists_exit_seam_setup (U:=O) (O:=O) hVO.2.2.1 ⟨0,subset_closure hVO.1⟩ hVO.2.2.2 le_rfl
  obtain ⟨S,hS,hSfield⟩ := exists_absolute_exit p hp hVO hh.1
  let μ := S.map (fun x=>(restrictDist G.A x.2,encodePlane x.1))
  have hAne : (points G.A).Nonempty := G.A_nonempty ⟨0,subset_closure hVO.1⟩
  have hμMap : μ.map Prod.fst=((P.prod volume).map (model 1 h)).map (restrictDist G.A) := by
    rw [Measure.map_map measurable_fst (((measurable_restrictDist _).comp measurable_snd).prodMk
      (measurable_encodePlane.comp measurable_fst))]
    change S.map (restrictDist G.A∘Prod.snd)=_
    rw [←Measure.map_map (measurable_restrictDist _) measurable_snd,hSfield]
  letI : SigmaFinite (μ.map Prod.fst) := hμMap.symm ▸ sigmaFinite_local_unpinned hh.1.measurable hAne
  obtain ⟨K,hK,hKjoint⟩ := exists_retained_kernel μ
  letI := hK
  refine ⟨G.A,G.AO,G.KA,K,hK,?_⟩
  intro U m hU hOU hVU J hJ
  let G' := extend_exit_seam G hOU
  have hA : G'.A=G.A := rfl
  obtain ⟨S',hS',hSfield',d,hd,hRet⟩ := proper_retained_code_tilt hh hU hVU G' hA hJ
  rw [←hUnique S S' hS hS' hSfield hSfield'] at hRet
  letI := hJ.1.1
  have h := given_retained_tilt μ K hKjoint J _ _ ((measurable_restrictDist _).comp measurable_snd)
    (measurable_encodePlane.comp measurable_fst) d hd hRet
  exact ⟨h,proper_full_kernel_locality hh hU hVU G' hJ K h⟩

end IGBlueprint.Lib.N28_2
