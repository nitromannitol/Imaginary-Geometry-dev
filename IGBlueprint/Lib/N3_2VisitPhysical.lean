import IGBlueprint.Lib.N3_2BranchDriven
import IGBlueprint.Lib.N15_1Cover
import InteractingSLE.Spec.Supplement.SB4RTrTopo
import InteractingSLE.Spec.Sec7.Lemma71LClock

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N3_2
open IGBlueprint InteractingSLE InteractingSLE.Supp9B
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- The entire charted branch has a continuous increasing clock in the
actual physical neighbor's parameter. Every interior visit to the pocket
is represented by this clock. -/
theorem actual_branch_physical_clock {R : ℝ≥0→ℂ} (hR : IsProperCurve R)
    {c y : Curve} (hc : c.Simple) (hy : y=completedTrace R ⊤)
    {p : Pocket} (hp : p.ofChord c) (hPaste : Pasted c y p.side) :
    ∃ T : ℝ≥0→ℝ≥0,Continuous T ∧ StrictMono T ∧
      (∀ u : ℝ≥0,p.chart (pt (properParam (p.branch y) u))=pt (R (T u))) ∧
      (∀ t : ℝ≥0,R t∈p.dom → ∃ u : ℝ≥0,T u=t) := by
  let B := p.branch y
  have hY : y=N15_1.chordOf hR := hy.trans (completedTrace_eq_properChord hR)
  have hfollow := hPaste.2.2.2.1 p hp rfl
  obtain ⟨hBs,hB0,hB1,hBsub,himage⟩ := N6_6Branch.branch_geometry hp hPaste.2.1 hfollow
  have hB : B.Simple ∧ halfChord B := ⟨hBs,hB0,hB1,hBsub⟩
  obtain ⟨hBP,hBstart⟩ := properParam_proper hB
  let X : ℝ≥0→Sph := fun u=>p.chart (pt (properParam B u))
  have hXsub (u : ℝ≥0) : X u∈(y.between p.entry p.exit).trace := by
    rw [←himage]
    exact mem_image_of_mem _ (by rw [properParam_pt hB]; exact N9_8.run_mem_trace _ _)
  have hXne (u : ℝ≥0) : X u≠pole := by
    intro he
    obtain ⟨v,hv,he'⟩ := (N15_1.trace_between_iff hfollow.1 (X u)).1 (hXsub u)
    have hvI : v∈unitInterval := ⟨(N17_2Step.firstTime_spec hfollow.1.1).1.1.trans hv.1,
      hv.2.trans (N17_2Step.firstTime_spec hfollow.1.2.1).1.2⟩
    have hYend : y.run 1=pole := hPaste.1.2.1
    have hv1 : v=1 := hPaste.2.1 hvI unitInterval.one_mem (he'.trans (he.trans hYend.symm))
    have hlast : y.firstTime {p.exit}=1 := le_antisymm (N17_2Step.firstTime_spec hfollow.1.2.1).1.2 (by simpa only [hv1] using hv.2)
    have hexit : p.exit=pole := by rw [←(N17_2Step.firstTime_spec hfollow.1.2.1).2,hlast,hYend]
    have hpt : pt (properParam B u)=pole := hp.2.2.2.2.1.2 (hBsub (by rw [properParam_pt hB]; exact N9_8.run_mem_trace _ _)) N17_2Chart.pole_mem (he.trans hexit.symm)
    exact OnePoint.coe_ne_infty _ hpt
  have hXc : Continuous X := hp.2.2.2.2.1.1.1.2.comp_continuous (N1_1.continuous_pt.comp hBP.1) (fun u=>hBsub (by rw [properParam_pt hB]; exact N9_8.run_mem_trace _ _))
  let Z : ℝ≥0→ℂ := value ∘ X
  have hZpt (u : ℝ≥0) : pt (Z u)=X u := N17_2Chart.pt_value (hXne u)
  have hZc : Continuous Z := continuous_iff_continuousAt.2 fun u=>(N4_5.continuousAt_value (hXne u)).comp hXc.continuousAt
  have hZR (u : ℝ≥0) : Z u∈range R := by
    have hm := hXsub u
    rw [←hZpt u] at hm
    obtain ⟨v,hv,hve⟩ := (N15_1.trace_between_iff hfollow.1 _).1 hm
    have hvI : v∈unitInterval := ⟨(N17_2Step.firstTime_spec hfollow.1.1).1.1.trans hv.1,hv.2.trans (N17_2Step.firstTime_spec hfollow.1.2.1).1.2⟩
    have he : Z u∈y.finiteTrace := by
      change pt (Z u)∈y.trace
      rw [←hve]
      exact N9_8.run_mem_trace y v
    rw [hY,N15_1.chordOf_finiteTrace hR] at he
    exact he
  let E := (Theorem14.SB.Lf.isClosedEmbedding_of_isProperCurve hR).isEmbedding.toHomeomorph
  let T : ℝ≥0→ℝ≥0 := fun u=>E.symm ⟨Z u,hZR u⟩
  have hRT (u : ℝ≥0) : R (T u)=Z u := congrArg Subtype.val (E.apply_symm_apply ⟨Z u,hZR u⟩)
  have hTc : Continuous T := E.symm.continuous.comp (hZc.subtype_mk hZR)
  have hTi : Function.Injective T := by
    intro u v he
    have hXeq : X u=X v := by rw [←hZpt u,←hZpt v,←hRT u,←hRT v,he]
    have hpt (t : ℝ≥0) : pt (properParam B t)∈closure half := hBsub (by rw [properParam_pt hB]; exact N9_8.run_mem_trace _ _)
    exact hBP.2.1 (OnePoint.coe_injective (hp.2.2.2.2.1.2 (hpt u) (hpt v) hXeq))
  have hentry : X 0=p.entry := by simp [X,hBstart,Pocket.entry]
  have hmin (u : ℝ≥0) : T 0≤T u := by
    obtain ⟨v,hv,he⟩ := (N15_1.trace_between_iff hfollow.1 _).1 (hXsub u)
    have hvI : v∈unitInterval := ⟨(N17_2Step.firstTime_spec hfollow.1.1).1.1.trans hv.1,hv.2.trans (N17_2Step.firstTime_spec hfollow.1.2.1).1.2⟩
    have hpre : y.precedes (X 0) (X u) := by
      rw [hentry,←he]
      exact ⟨hfollow.1.1,N9_8.run_mem_trace y v,by rw [N15_1.firstTime_run hPaste.2.1 hvI]; exact hv.1⟩
    rw [←hZpt 0,←hZpt u,←hRT 0,←hRT u,hY] at hpre
    exact (N15_1.chord_precedes_pt hR _ _).1 hpre
  have hTm : StrictMono T := by
    intro u v huv
    have hv0 : 0<v := zero_le.trans_lt huv
    have hmono := ContinuousOn.strictMonoOn_of_injOn_Icc (show (0:ℝ≥0)≤v from zero_le) (hmin v) hTc.continuousOn hTi.injOn
    exact hmono ⟨zero_le,huv.le⟩ ⟨zero_le,le_rfl⟩ huv
  refine ⟨T,hTc,hTm,fun u=>by rw [hRT,hZpt],?_⟩
  intro t ht
  have hmem : pt (R t)∈y.trace := by rw [hY]; exact N15_1.pt_mem_chord hR t
  have hdom : pt (R t)∈onSphere p.dom := ⟨R t,ht,rfl⟩
  have hl := N6_6Region.pasted_local hp hc hPaste ⟨hmem,Or.inl hdom⟩
  rw [←himage] at hl
  obtain ⟨w,hw,hwe⟩ := hl
  have hwn : w≠pole := by
    intro he
    have he' : p.exit∈onSphere p.dom := by rw [Pocket.exit,←he, hwe]; exact hdom
    apply (N6_6Region.dom_in hp he').2
    rw [Pocket.exit,hp.2.2.2.2.1.1.2.2]
    exact N9_8.run_mem_trace c _
  have hwpt := N17_2Chart.pt_value hwn
  have hR' : value w∈range (properParam B) := by
    have hBtr : B=N15_1.chordOf hBP := (properParam_completedTrace hB).symm.trans (completedTrace_eq_properChord hBP)
    have : value w∈B.finiteTrace := by change pt (value w)∈B.trace; rw [hwpt]; exact hw
    rw [hBtr,N15_1.chordOf_finiteTrace hBP] at this
    exact this
  obtain ⟨u,hu⟩ := hR'
  refine ⟨u,hR.2.1 ?_⟩
  apply OnePoint.coe_injective
  change pt (R (T u))=pt (R t)
  rw [hRT,hZpt,show X u=p.chart (pt (properParam B u)) from rfl,hu,hwpt,hwe]

/-- The physical clock supplies the native visit-clock hypothesis of the
relative-capacity stopping rule. Its dense visits use the absence of real
intervals in the actual normalized branch. -/
theorem actual_branch_visit_clock_with_image {L R : ℝ≥0→ℂ} (hL : IsProperCurve L) (hR : IsProperCurve R)
    (hNo : Sec7.Lemma71I.NoCommonArc L R) {c y : Curve} (hc : c.Simple ∧ halfChord c)
    (hcL : c=completedTrace L ⊤) (hyR : y=completedTrace R ⊤)
    {p : Pocket} (hp : p.ofChord c) (hPaste : Pasted c y p.side) (hthin : N5_3.SideThin p.side y) :
    ∃ κ : ℝ→ℝ,Sec7.Lemma71L.IsVisitClock p.dom (fun z=>value (InverseOn p.chart (closure half) (pt z))) R
      (fun u=>properParam (p.branch y) u.toNNReal) κ ∧
    (∀ u : ℝ,p.chart (pt (properParam (p.branch y) u.toNNReal))=pt (R (κ u).toNNReal)) := by
  obtain ⟨T,hTc,hTm,hT,hcov⟩ := actual_branch_physical_clock hR hc.1 hyR hp hPaste
  let B := p.branch y
  let κ : ℝ→ℝ := fun u=>T u.toNNReal
  let Γ : ℝ→ℂ := fun u=>properParam B u.toNNReal
  have hfollow := hPaste.2.2.2.1 p hp rfl
  obtain ⟨hBs,hB0,hB1,hBsub,-⟩ := N6_6Branch.branch_geometry hp hPaste.2.1 hfollow
  have hB : B.Simple ∧ halfChord B := ⟨hBs,hB0,hB1,hBsub⟩
  obtain ⟨hBP,_⟩ := properParam_proper hB
  have hpt (u : ℝ) : pt (Γ u)∈closure half := hBsub (by rw [show pt (Γ u)=B.run (N1_2.psi u.toNNReal) from properParam_pt hB _]; exact N9_8.run_mem_trace _ _)
  have hchart (u : ℝ) : p.chart (pt (Γ u))=pt (R (κ u).toNNReal) := by
    simp only [κ,Real.toNNReal_coe]
    exact hT u.toNNReal
  have hchartC (u : ℝ) : pt (R (κ u).toNNReal)∈closure (onSphere p.dom) := by
    rw [←hchart,←N6_6Branch.closed_image hp]
    exact mem_image_of_mem _ (hpt u)
  have hpos (u : ℝ) (hu : 0<(Γ u).im) : R (κ u).toNNReal∈p.dom := by
    have hm : pt (Γ u)∈half := N1_1.pt_mem_half_iff.2 hu
    have hi : p.chart (pt (Γ u))∈onSphere p.dom := by rw [←N9_8.image_half hp]; exact mem_image_of_mem _ hm
    rw [hchart] at hi
    obtain ⟨z,hz,he⟩ := hi
    exact (OnePoint.coe_injective he) ▸ hz
  refine ⟨κ,⟨(NNReal.continuous_coe.comp (hTc.comp continuous_real_toNNReal)).continuousOn,?_,(T _).2,?_,?_,?_⟩,hchart⟩
  · intro u hu v hv huv
    have he : u.toNNReal<v.toNNReal := by exact_mod_cast (show (u.toNNReal:ℝ)<(v.toNNReal:ℝ) by rwa [Real.coe_toNNReal _ hu,Real.coe_toNNReal _ hv])
    exact_mod_cast hTm he
  · intro u hu
    have h₁ : Tendsto pt (𝓝[p.dom] (R (κ u).toNNReal)) (𝓝[closure (onSphere p.dom)] (pt (R (κ u).toNNReal))) :=
      N1_1.continuous_pt.continuousWithinAt.tendsto_nhdsWithin (fun z hz=>subset_closure ⟨z,hz,rfl⟩)
    have h₂ := ((N6_6Branch.inverse_continuous hp) _ (hchartC u)).tendsto.comp h₁
    have he : InverseOn p.chart (closure half) (pt (R (κ u).toNNReal))=pt (Γ u) := by
      rw [←hchart,N6_6Branch.inverse_at hp (hpt u)]
    rw [he] at h₂
    have h := (N1_1.continuousAt_value (Γ u)).tendsto.comp h₂
    change Tendsto (fun z=>value (InverseOn p.chart (closure half) (pt z))) (𝓝[p.dom] (R (κ u).toNNReal)) (𝓝 (Γ u)) at h
    exact h
  · intro t ht
    obtain ⟨u,he⟩ := hcov t ht
    exact ⟨u,u.2,by simpa [κ] using congrArg (fun v : ℝ≥0=>(v:ℝ)) he⟩
  · intro u₁ u₂ hu hlt
    by_contra hn
    have hzero : Ioo u₁ u₂⊆{t∈Ici (0:ℝ) | 0<t ∧ (properParam B t.toNNReal).im=0} := by
      intro v hv
      have hpv : 0<v := hu.trans_lt hv.1
      have hneg : ¬ 0<(Γ v).im := fun h=>hn ⟨v,hv,hpos v h⟩
      exact ⟨hpv.le,hpv,le_antisymm (le_of_not_gt hneg) (hBP.2.2.1 _)⟩
    have hi := interior_maximal hzero isOpen_Ioo
    rw [branch_real_time_interior_empty hL hR hNo hc hPaste.2.1 hcL hyR hp hfollow hthin] at hi
    exact (nonempty_Ioo.mpr hlt).not_subset_empty hi

/-- The native visit-clock hypothesis for the actual normalized branch. -/
theorem actual_branch_visit_clock {L R : ℝ≥0→ℂ} (hL : IsProperCurve L) (hR : IsProperCurve R)
    (hNo : Sec7.Lemma71I.NoCommonArc L R) {c y : Curve} (hc : c.Simple ∧ halfChord c)
    (hcL : c=completedTrace L ⊤) (hyR : y=completedTrace R ⊤)
    {p : Pocket} (hp : p.ofChord c) (hPaste : Pasted c y p.side) (hthin : N5_3.SideThin p.side y) :
    ∃ κ : ℝ→ℝ,Sec7.Lemma71L.IsVisitClock p.dom (fun z=>value (InverseOn p.chart (closure half) (pt z))) R
      (fun u=>properParam (p.branch y) u.toNNReal) κ := by
  obtain ⟨κ,hκ,-⟩ := actual_branch_visit_clock_with_image hL hR hNo hc hcL hyR hp hPaste hthin
  exact ⟨κ,hκ⟩

end IGBlueprint.Lib.N3_2
