import IGBlueprint.Lib.N3_2ContactArc
import IGBlueprint.Lib.N5_3GapEnds
import IGBlueprint.Lib.N5_2ClockRead
import IGBlueprint.Lib.N4_5ZE
import IGBlueprint.Lib.N19_2Geo

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N3_2
open IGBlueprint InteractingSLE InteractingSLE.Supp9B N5_3

/-- Every interior point of a normalized holder bank has a finite
physical image, even when the completed holder ends at infinity. -/
theorem interior_bank_finite {c : Curve} (hc : c.Simple ∧ halfChord c) {p : Pocket}
    (hp : p.ofChord c) {x : ℝ} (hx : x∈p.side.opp.ray) : p.chart (realPt x)≠pole := by
  have hm : p.chart (realPt x)∈(p.arc c).openTrace := by
    rw [←hp.2.2.2.2.2.2.2.1]
    exact mem_image_of_mem _ (N9_8.mem_physicalRay.2 hx)
  rw [Pocket.arc,N4_5B.openTrace_part hc.1 hp.1 hp.2.1 hp.2.2.1] at hm
  obtain ⟨u,hu,he⟩ := hm
  intro hfin
  have ht0 : 0≤p.first+(p.last-p.first)*u := by nlinarith [hp.1,hp.2.1,hu.1]
  have ht1 : p.first+(p.last-p.first)*u<1 := by nlinarith [hp.2.1,hp.2.2.1,hu.2]
  exact ht1.ne (hc.1 ⟨ht0,ht1.le⟩ (by norm_num : (1:ℝ)∈unitInterval)
    (he.trans (hfin.trans hc.2.2.1.symm)))

/-- No nondegenerate normalized real interval lies on a charted branch:
base contacts would contradict thinness, and bank contacts would give a
connected common arc of the two actual physical paths. -/
theorem branch_shore_interval_excluded {L R : ℝ≥0→ℂ} (hL : IsProperCurve L)
    (hR : IsProperCurve R) (hNo : Sec7.Lemma71I.NoCommonArc L R)
    {c y : Curve} (hc : c.Simple ∧ halfChord c) (hy : y.Simple)
    (hcL : c=completedTrace L ⊤) (hyR : y=completedTrace R ⊤)
    {p : Pocket} (hp : p.ofChord c) (hf : p.follows y)
    (hthin : SideThin p.side y) {s : Side} {a b : ℝ} (hab : a<b)
    (hs : Icc a b⊆s.ray) : ¬ ∀ x∈Icc a b,realPt x∈(p.branch y).trace := by
  intro hsub
  let F : ℝ→ℂ := fun x=>value (p.chart (realPt x))
  have hchart : ContinuousOn (fun x=>p.chart (realPt x)) (Icc a b) :=
    hp.2.2.2.2.1.1.1.2.comp N19_2.continuous_realPt.continuousOn
      (fun x hx=>N9_8.realPt_mem_closure_half x)
  have hfin (x : ℝ) (hx : x∈Icc a b) : p.chart (realPt x)≠pole := by
    by_cases h : s=p.side
    · have he := (N4_5ZE.base_pt hp (h ▸ hs hx)).1
      rw [he]
      exact OnePoint.coe_ne_infty _
    · have he : s=p.side.opp := by cases s <;> cases hps : p.side <;> simp_all [Side.opp]
      exact interior_bank_finite hc hp (he ▸ hs hx)
  have hF : ContinuousOn F (Icc a b) := by
    intro x hx
    exact (N4_5.continuousAt_value (hfin x hx)).comp_continuousWithinAt (g:=value) (f:=fun x=>p.chart (realPt x)) (hchart x hx)
  have hpt (x : ℝ) (hx : x∈Icc a b) : pt (F x)=p.chart (realPt x) :=
    N17_2Chart.pt_value (hfin x hx)
  have hinj : InjOn F (Icc a b) := by
    intro x hx z hz he
    apply N4_5D.realPt_inj
    apply hp.2.2.2.2.1.2 (N9_8.realPt_mem_closure_half _) (N9_8.realPt_mem_closure_half _)
    rw [←hpt x hx,←hpt z hz,he]
  have hY (x : ℝ) (hx : x∈Icc a b) : pt (F x)∈y.trace := by
    rw [hpt x hx]
    apply pasted_branch_subset hf
    rw [←(N6_6Branch.branch_geometry hp hy hf).2.2.2.2]
    exact mem_image_of_mem _ (hsub x hx)
  by_cases h : s=p.side
  · let G := fun x=>(F x).re
    have hg (x : ℝ) (hx : x∈Icc a b) : realPt (G x)=pt (F x) ∧ G x∈p.side.ray := by
      obtain ⟨he,hr⟩ := N4_5ZE.base_pt hp (h ▸ hs hx)
      have hF' : F x=(N4_5ZE.hR p x:ℂ) := OnePoint.coe_injective ((hpt x hx).trans he)
      simp [G,hF',realPt,hr]
    have hS := real_connected_subsingleton hthin
      (isPreconnected_Icc.image G (Complex.continuous_re.comp_continuousOn hF))
      (show G '' Icc a b⊆p.side.ray by rintro _ ⟨x,hx,rfl⟩; exact (hg x hx).2)
      (fun z hz=>by obtain ⟨x,hx,rfl⟩ := hz; rw [(hg x hx).1]; exact hY x hx)
    have he := hS (mem_image_of_mem G (left_mem_Icc.2 hab.le))
      (mem_image_of_mem G (right_mem_Icc.2 hab.le))
    exact hab.ne (hinj (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le)
      (OnePoint.coe_injective ((hg a (left_mem_Icc.2 hab.le)).1.symm.trans
        ((congrArg realPt he).trans (hg b (right_mem_Icc.2 hab.le)).1))))
  · have he : s=p.side.opp := by cases s <;> cases hps : p.side <;> simp_all [Side.opp]
    have hreg (Z : ℝ≥0→ℂ) (hZ : IsProperCurve Z) : N5_2.Regular Z ⊤ :=
      ⟨hZ.1.continuousOn,fun _=>N1_1.tendsto_pole_of_norm hZ.2.2.2⟩
    have hCL : c.finiteTrace=range L := by rw [hcL,N5_2.finiteTrace_completed (hreg L hL)]; simp
    have hYR : y.finiteTrace=range R := by rw [hyR,N5_2.finiteTrace_completed (hreg R hR)]; simp
    have hSL : F '' Icc a b⊆range L := by
      rintro _ ⟨x,hx,rfl⟩
      rw [←hCL]
      change pt (F x)∈c.trace
      rw [hpt x hx]
      obtain ⟨t,ht,ht'⟩ := chart_bank_clock hc.1 hp
        (subset_closure (N9_8.mem_physicalRay.2 (he ▸ hs hx)))
      rw [ht']
      exact N9_8.run_mem_trace _ _
    have hSR : F '' Icc a b⊆range R := by
      rintro _ ⟨x,hx,rfl⟩
      rw [←hYR]
      exact hY x hx
    have hS := common_connected_subsingleton hL hNo (isPreconnected_Icc.image F hF) hSL hSR
    exact hab.ne (hinj (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le)
      (hS (mem_image_of_mem F (left_mem_Icc.2 hab.le)) (mem_image_of_mem F (right_mem_Icc.2 hab.le))))

end IGBlueprint.Lib.N3_2
