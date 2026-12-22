import IGBlueprint.Lib.N24_3PhysicalLiftHistory
import IGBlueprint.Lib.N24_3UnmarkedImage
import IGBlueprint.Lib.N24_3ImageGeometry
import IGBlueprint.Lib.N24_3MarkedPathCausal

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open TopologicalSpace (NonemptyCompacts)
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib N21_3 N23_1 N20_0
attribute [local instance] N21_3.ncSigma N21_3.ncBorel

/-- Actual Borel marked-image construction from the two normalized
hull reads, physical log-capacity clock and prescribed absolute
inverse argument. Its output has genuine target radial generation
through the mapped cutoff, with precisely the physical image path. -/
theorem exists_actual_marked_image {c : InteriorChart} (hc : c.good)
    (W : ℂ≃ₜℂ) (hW0 : W 0=0)
    {O : Set ℂ} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOU : O⊆points c.U) (hOconn : IsPreconnected (pt '' O)ᶜ)
    (hWF : EqOn W c.f O) :
    ∃ θ : PlaneRay×ℝ→ℝ,Measurable θ ∧
      (∀ e s,e∈planeCont→ GoodCond e→(hullNC e s).map W W.continuous∈ExteriorHull→
        θ (e,s)=hullCapacity ((hullNC e s).map W W.continuous)) ∧
      ∃ B : (NonemptyCompacts ℂ×NonemptyCompacts ℂ)× ℂ→ℝ,Measurable B ∧
        ∀ (e : PlaneRay) (T : ℝ),e∈planeCont→ GoodCond e→ e.geometricTo T→
        e.trace T⊆O→
        let y := markedTransport W θ B (e,T)
        ∃ σ : ℝ≃oℝ, (∀ s≤T,σ s=θ (e,s)) ∧
          (∀ s≤T,σ s=hullCapacity ((hullNC e s).map W W.continuous)) ∧
          (∀ u,y.η u=W (e.η (min T (σ.symm u)))) ∧
          y∈planeCont ∧ rawMarkedTransport W θ B (e,T)∈planeCont ∧ y.geometricTo (σ T) ∧ y.absolute (σ T)=y ∧
          ∃ A C : ℝ→ℂ→ℂ,PhysicalChartHistory e y T σ W c O A C ∧
            (∀ s≤T,(y.U (σ s),y.X (σ s))=
              imageMark (fun x=>x+closedArgument
                (relativeArgument e y s (σ s) W (totalChartArgument c) (A s)) (cis x)) (e.U s) (e.X s)) ∧
            ∀ s≤T,A s (cis ((e.inward s).W 0))=cis (-y.U (σ s)) := by
  obtain ⟨θ,hθm,hθe⟩ := exists_joint_image_capacity W
  obtain ⟨B,hBm,hBe⟩ := exists_actual_boundary_read W (measurable_totalChartArgument hc)
  refine ⟨θ,hθm,hθe,B,hBm,?_⟩
  intro e T hec heg hgeo hTO y
  have he := goodRay_of_goodCond heg
  have hKO (s : ℝ) (hs : s≤T) : e.trace s⊆O :=
    (insert_subset_insert (image_mono (Iic_subset_Iic.2 hs))).trans hTO
  have hExt (s : ℝ) (hs : s≤T) :=
    image_hull_exterior he (N30_1PastGeometry.geometricTo_mono hgeo hs) W hW0
  have hθ (s : ℝ) (hs : s≤T) := hθe e s hec heg (hExt s hs)
  obtain ⟨σ,hσ,hclock,hunmarked⟩ := actual_unmarked_image hec heg hgeo W hW0 hθ
  let y₀ : PlaneRay := ⟨fun _=>0,fun _=>0,fun u=>W (e.η (min T (σ.symm u)))⟩
  obtain ⟨hη,hη₀,htrace,hrec⟩ := hunmarked (fun _=>0) (fun _=>0)
  obtain ⟨A,C,hAC⟩ := exists_physical_chart_history hgeo hη hη₀ hrec hc W htrace hO hOU hKO hWF
  have hOV : W '' O⊆points c.V := by
    rintro z ⟨x,hx,rfl⟩
    rw [hWF hx]
    exact (chart_bijections hc).1.2.mapsTo (hOU hx)
  have ha : ContinuousOn (totalChartArgument c) (W '' O) :=
    (hc.2.2.2.2.2.2.1.mono hOV).congr (fun z hz=>totalChartArgument_eq c (hOV hz))
  have harg (x : ℂ) (hx : x∈O) := chart_argument_inverse_deriv hc (hOU hx)
  let b (p : ℝ× ℂ) := closedArgument
    (relativeArgument e y₀ p.1 (σ p.1) W (totalChartArgument c) (A p.1)) p.2
  have hb : ContinuousOn b (Iic T×ˢsphere (0:ℂ) 1) :=
    actual_joint_absolute_argument hgeo hη.continuousOn hη₀ hrec σ.continuous.continuousOn
      (fun s hs=>σ.monotone hs) W (fun s hs=>(htrace s hs).symm)
      hO hOc hOconn hKO (hc.2.2.2.1.mono hOU) hWF ha harg
      (fun s hs=>(hAC.bijA s hs).mapsTo) hAC.chart
  let ell (s : ℝ) (x : ℝ) := x+b (s,cis x)
  have hLift (s : ℝ) (hs : s≤T) := physical_chart_lift_history hc hO hOU hWF hAC hgeo hrec s hs
  have hRead (s : ℝ) (hs : s≤T) (q : ℂ) (hq : ‖q‖=1) :
      B ((hullNC e s,(hullNC e s).map W W.continuous),q)=b (s,q) := by
    let K := hullNC e s
    have hKs : (K:Set ℂ)=e.trace s := by
      rw [coe_hullNC he,(compact_trace_of_continuous_prefix he.2 hgeo.2.2.1 hs).isClosed.closure_eq]
    have hK : K∈ExteriorHull := by
      have h := image_hull_exterior he (N30_1PastGeometry.geometricTo_mono hgeo hs) (Homeomorph.refl ℂ) rfl
      have hEq : K.map (Homeomorph.refl ℂ) (Homeomorph.refl ℂ).continuous=K := by
        apply NonemptyCompacts.ext
        simp
      rwa [hEq] at h
    let L := K.map W W.continuous
    have hL : L∈ExteriorHull := hExt s hs
    have hLt : (L:Set ℂ)=y₀.trace (σ s) := by rw [NonemptyCompacts.coe_map,hKs,htrace s hs]
    obtain ⟨r,hr,hr1,hAd,hAi,hAn,hclear⟩ := hAC.collar s hs
    exact hBe e y₀ s (σ s) K L hK hL hKs hLt ((hgeo.2.2.2 s hs).2.1).1
      (hrec _ (σ.monotone hs)) (A s) (hAC.bijA s hs).mapsTo (hAC.chart s hs)
      r hr hr1 hAd hAi hAn O hO c.f (hc.2.2.2.1.mono hOU) hWF ha harg hclear q hq
  have hMarks (s : ℝ) (hs : s≤T) :
      markedImageRead W B (e,s)=imageMark (ell s) (e.U s) (e.X s) := by
    unfold markedImageRead
    rw [jointHullRead_eq hec heg,planeContinuous,if_pos hec]
    simp only [imageMark,ell]
    rw [hRead s hs _ (norm_cis _),hRead s hs _ (norm_cis _)]
  have hmcont : ContinuousOn (fun s=>markedImageRead W B (e,s)) (Iic T) :=
    (jointly_continuous_image_marks hb hgeo.2.1 hec.2.continuousOn).congr (fun s hs=>hMarks s hs)
  have htime : Continuous (cutSourceTime θ (e,T)) := by
    have heq : cutSourceTime θ (e,T)=fun u=>min T (σ.symm u) := funext hclock
    rw [heq];exact continuous_const.min σ.symm.continuous
  have hM := continuousOn_univ.1 (hmcont.comp htime.continuousOn
    (fun u _=>by
      show cutSourceTime θ (e,T) u≤T
      rw [hclock];exact min_le_left _ _))
  have hrawη : (rawMarkedTransport W θ B (e,T)).η=y₀.η := by
    funext u
    simp [rawMarkedTransport,y₀,planeContinuous,hec,hclock]
  have hrawc : rawMarkedTransport W θ B (e,T)∈planeCont := by
    refine ⟨⟨continuous_fst.comp hM,?_⟩,continuous_snd.comp hM⟩
    rw [hrawη];exact hη
  have hyraw : y=rawMarkedTransport W θ B (e,T) := markedTransport_eq hrawc
  have hyη : y.η=y₀.η := by rw [hyraw,hrawη]
  have hyc : y∈planeCont := hyraw.symm ▸ hrawc
  have hytr (u : ℝ) : y.trace u=y₀.trace u := by simp [PlaneRay.trace,hyη]
  have hyinv (u : ℝ) : y.inv u=y₀.inv u := by simp [PlaneRay.inv,hytr]
  have hyMarks (s : ℝ) (hs : s≤T) :
      (y.U (σ s),y.X (σ s))=imageMark (ell s) (e.U s) (e.X s) := by
    rw [hyraw]
    change markedImageRead W B (e,cutSourceTime θ (e,T) (σ s))=_
    rw [hclock,σ.symm_apply_apply,min_eq_right hs,hMarks s hs]
  have hAC' : PhysicalChartHistory e y T σ W c O A C := by
    refine ⟨hAC.contA,hAC.contB,hAC.bijA,hAC.bijB,hAC.inv,?_,?_,hAC.unit,?_⟩
    · intro s hs z hz;rw [hyinv];exact hAC.chart s hs z hz
    · intro s hs z hz;rw [hyinv];exact hAC.reverseChart s hs z hz
    · intro s hs;simpa only [hyinv] using hAC.collar s hs
  have htip (s : ℝ) (hs : s≤T) :
      A s (cis ((e.inward s).W 0))=cis (-y.U (σ s)) := by
    have h := (actual_image_mark_spec (U:=e.U s) (hLift s hs).2.1 (hLift s hs).2.2.2
      (hLift s hs).2.2.1 (hgeo.2.2.2 s hs).1).1
    rw [←hyMarks s hs] at h
    simpa [PlaneRay.inward,PlaneRay.w,N29_1.cis_neg_fracTurn] using h
  have hgap (u : ℝ) (hu : u≤σ T) : y.X u∈Icc 0 fullTurn := by
    let s := σ.symm u
    have hs : s≤T := by change σ.symm u≤T;rw [←σ.symm_apply_apply T];exact σ.symm.monotone hu
    have h := (actual_image_mark_spec (U:=e.U s) (hLift s hs).2.1 (hLift s hs).2.2.2
      (hLift s hs).2.2.1 (hgeo.2.2.2 s hs).1).2
    rw [←hyMarks s hs,show σ s=u from σ.apply_symm_apply u] at h
    exact h
  have hData : PhysicalRayChartData e y T (σ T) σ W.onePointCongr A C := by
    refine ⟨hgeo,hyc.1.2.continuousOn,hyη.symm ▸ hη₀,?_,hyc.1.1,rfl,rfl,?_,?_,
      hAC'.bijA,hAC'.bijB,hAC'.contA,hAC'.contB,hAC'.inv,hAC'.chart,htip,hgap⟩
    · intro u hu;rw [hytr,hyinv];exact hrec u hu
    · intro s hs
      rw [PlaneRay.domain,PlaneRay.domain,hytr,htrace s hs]
      exact unboundedComp_chart_image (W:=W) (f:=W) (fun _ _=>rfl)
    · intro s hs
      rw [hyη]
      change pt (W (e.η s))=pt (W (e.η (min T (σ.symm (σ s)))))
      rw [σ.symm_apply_apply,min_eq_right hs]
  have hyabs : y.absolute (σ T)=y := by
    rw [hyraw]
    have hclip (u : ℝ) : cutSourceTime θ (e,T) (min (σ T) u)=cutSourceTime θ (e,T) u := by
      rw [hclock,hclock]
      by_cases hu : u≤σ T
      · rw [min_eq_right hu]
      · have hu' : T≤σ.symm u := by rw [←σ.symm_apply_apply T];exact σ.symm.monotone (le_of_not_ge hu)
        rw [min_eq_left (le_of_not_ge hu),σ.symm_apply_apply,min_self,min_eq_left hu']
    unfold PlaneRay.absolute rawMarkedTransport
    congr 1 <;> funext u <;> simp only [Function.comp_apply,hclip u]
  refine ⟨σ,hσ,fun s hs=>(hσ s hs).trans (hθ s hs),fun u=>by rw [hyη],hyc,hrawc,hData.geometric_image,hyabs,A,C,hAC',?_,htip⟩
  intro s hs
  have key (a a' : PlaneRay) (h : a.η=a'.η) : extQ a=extQ a' ∧ extL a=extL a' := by
    obtain ⟨_,_,η⟩ := a
    obtain ⟨_,_,η'⟩ := a'
    change η=η' at h
    subst h
    exact ⟨rfl,rfl⟩
  have hrel : relativeArgument e y=relativeArgument e y₀ := by
    funext s t W' a' A' w
    simp only [relativeArgument,(key y y₀ hyη).1,(key y y₀ hyη).2]
  rw [hrel]
  exact hyMarks s hs

end IGBlueprint.Lib.N24_3
