import IGBlueprint.Lib.N28_2VariableTransportAssembly
import IGBlueprint.Lib.N28_2VariableImageHull
import IGBlueprint.Lib.N24_3ActualMarkedImage

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open TopologicalSpace (NonemptyCompacts)

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N21_3 N20_0 N21_2 N23_1 N24_3
attribute [local instance] N21_3.ncSigma N21_3.ncBorel

/-- The fixed-chart marked image of the actual compact physical
prefix has one jointly Borel version for record-dependent charts.
The topological extension can be chosen separately on each good
fiber: only its values on the local physical prefix and analytic
collar enter this read. -/
theorem exists_actual_variable_marked_image {X : Type*} [MeasurableSpace X]
    (f : X×ℂ→ℂ) (a : X×ℂ→ℝ) (hf : Measurable f) (ha : Measurable a) :
    ∃ R : X×(PlaneRay×ℝ)→PlaneCode,Measurable R ∧
      ∀ x (c : InteriorChart), c.good → ∀ W : ℂ≃ₜℂ,W 0=0 →
        ∀ O : Set ℂ,IsOpen O → IsCompact (closure O) → O⊆points c.U →
          IsPreconnected (pt '' O)ᶜ → EqOn W c.f O →
          EqOn (fun z=>f (x,z)) W O →
          EqOn (fun z=>a (x,z)) (totalChartArgument c) (W '' O) →
          ∀ e T,e∈planeCont → GoodCond e → e.geometricTo T → e.trace T⊆O →
            let y := decodePlane (R (x,e,T))
            ∃ σ : ℝ≃oℝ,
              (∀ u,y.η u=W (e.η (min T (σ.symm u)))) ∧
              y∈planeCont ∧ y.geometricTo (σ T) ∧ y.absolute (σ T)=y ∧
              ∃ A C : ℝ→ℂ→ℂ,PhysicalChartHistory e y T σ W c O A C ∧
                ∀ s≤T,(y.U (σ s),y.X (σ s))=
                  imageMark (fun v=>v+closedArgument
                    (relativeArgument e y s (σ s) W (totalChartArgument c) (A s)) (cis v))
                    (e.U s) (e.X s) := by
  obtain ⟨H,hH,hHe⟩ := exists_variable_image_hull f hf
  obtain ⟨cap,hCap,hCapEq⟩ := exists_measurable_hullCapacity
  obtain ⟨F,I,Q,L,hF,hI,hQ,hL,hReads⟩ := exists_marked_hull_reads
  obtain ⟨B,hB,hBe⟩ := exists_variable_boundary_read f a hf ha F I Q L hF hI hQ hL
  let K (z : X×(PlaneRay×ℝ)) := jointHullRead z.2
  have hK : Measurable K := measurable_jointHullRead.comp measurable_snd
  let θ := cap∘H
  obtain ⟨R,hR,hRe⟩ := exists_variable_transport f hf K H hK hH B hB θ (hCap.comp hH)
  refine ⟨R,hR,?_⟩
  intro x c hc W hW0 O hO hOc hOU hOconn hWF hfW haW e T he hg hgeo hEO y
  obtain ⟨θ₀,hθ₀,B₀,hB₀,hActual⟩ := exists_actual_marked_image hc W hW0 hO hOc hOU hOconn hWF
  let y₀ := markedTransport W θ₀ B₀ (e,T)
  obtain ⟨σ,hσ,hη,hy,hyGeo,hStop,A,C,hHistory,hMark⟩ := hActual e T he hg hgeo hEO
  have hSub (s : ℝ) (hs : s≤T) : e.trace s⊆O :=
    (insert_subset_insert (image_mono (Iic_subset_Iic.2 hs))).trans hEO
  have hAt (s : ℝ) (hs : s≤T) : y₀.η (σ s)=W (e.η s) := by
    rw [hη,σ.symm_apply_apply,min_eq_right hs]
  have hTrace (s : ℝ) (hs : s≤T) : y₀.trace (σ s)=W '' e.trace s := by
    rw [PlaneRay.trace,PlaneRay.trace,image_insert,hW0,image_image]
    ext z
    simp only [mem_insert_iff,mem_image,mem_Iic,Function.comp_apply]
    constructor
    · rintro (rfl|⟨u,hu,rfl⟩)
      · exact Or.inl rfl
      · have h := σ.symm.monotone hu
        have hle : σ.symm u≤s := by simpa using h
        exact Or.inr ⟨σ.symm u,hle,by rw [←hAt _ (hle.trans hs),σ.apply_symm_apply]⟩
    · rintro (rfl|⟨u,hu,rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨σ u,σ.monotone hu,hAt u (hu.trans hs)⟩
  have hGood := goodRay_of_goodCond hg
  have hGoodY : GoodRay y₀ := ⟨hy.1.2,hyGeo.1⟩
  have hHull (s : ℝ) (hs : s≤T) : H (x,e,s)=(hullNC e s).map W W.continuous :=
    hHe x e s he hGood W hW0 (hfW.mono (hSub s hs))
  have hHullSrc (s : ℝ) (hs : s≤T) : (K (x,e,s):Set ℂ)=e.trace s := by
    rw [show K (x,e,s)=hullNC e s from jointHullRead_eq he hg s,coe_hullNC hGood,
      (compact_trace_of_continuous_prefix hgeo.1 hgeo.2.2.1 hs).isClosed.closure_eq]
  have hHullTgt (s : ℝ) (hs : s≤T) : (H (x,e,s):Set ℂ)=y₀.trace (σ s) := by
    rw [hHull s hs,NonemptyCompacts.coe_map,coe_hullNC hGood,
      (compact_trace_of_continuous_prefix hgeo.1 hgeo.2.2.1 hs).isClosed.closure_eq,hTrace s hs]
  have hEx (s : ℝ) (hs : s≤T) : H (x,e,s)∈ExteriorHull := by
    rw [hHull s hs]
    exact image_hull_exterior hGood (N30_1PastGeometry.geometricTo_mono hgeo hs) W hW0
  have hSrcEx (s : ℝ) (hs : s≤T) : K (x,e,s)∈ExteriorHull := by
    rw [show K (x,e,s)=hullNC e s from jointHullRead_eq he hg s]
    have h := image_hull_exterior hGood (N30_1PastGeometry.geometricTo_mono hgeo hs)
      (Homeomorph.refl ℂ) rfl
    have hId : (hullNC e s).map (Homeomorph.refl ℂ) (Homeomorph.refl ℂ).continuous=hullNC e s := by
      apply NonemptyCompacts.ext
      simp
    rwa [hId] at h
  have hθeq (s : ℝ) (hs : s≤T) : θ (x,e,s)=σ s := by
    rw [show θ (x,e,s)=cap (H (x,e,s)) from rfl,hCapEq (hEx s hs)]
    exact capacity_eq_of_exterior_eq (hEx s hs).1 (zero_mem_trace y₀ (σ s))
      (reciprocal_hullChart (hEx s hs)) ((hyGeo.2.2.2 (σ s) (σ.monotone hs)).2.1).1
      (by rw [hHullTgt s hs])
  have hArg (s : ℝ) (hs : s≤T) (q : ℂ) (hq : ‖q‖=1) :
      B (x,(K (x,e,s),H (x,e,s)),q)=
        closedArgument (relativeArgument e y₀ s (σ s) W (totalChartArgument c) (A s)) q := by
    let K₀ := K (x,e,s)
    let K₁ := H (x,e,s)
    let b := relativeArgument e y₀ s (σ s) W (totalChartArgument c) (A s)
    have hRec := ((hgeo.2.2.2 s hs).2.1).1
    have hRec' := ((hyGeo.2.2.2 (σ s) (σ.monotone hs)).2.1).1
    obtain ⟨r,hr,hr1,hAd,hAi,hAn,hclear⟩ := hHistory.collar s hs
    let V := {z : ℂ|r<‖z‖ ∧ ‖z‖<r⁻¹}
    have hV : IsOpen V := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    have hqV : q∈V := by change r<‖q‖ ∧ ‖q‖<r⁻¹;rw [hq];exact ⟨hr1,(one_lt_inv₀ hr).2 hr1⟩
    have hOV : W '' O⊆points c.V := by
      rintro z ⟨u,hu,rfl⟩
      rw [hWF hu]
      exact (chart_bijections hc).1.2.mapsTo (hOU hu)
    have hAc : ContinuousOn (totalChartArgument c) (W '' O) :=
      (hc.2.2.2.2.2.2.1.mono hOV).congr (fun z hz=>totalChartArgument_eq c (hOV hz))
    have harg (u : ℂ) (hu : u∈O) := chart_argument_inverse_deriv hc (hOU hu)
    obtain ⟨hb,hbarg⟩ := relative_argument_collar_spec hRec hRec' W hO
      (hc.2.2.2.1.mono hOU) hWF hAc harg (hHistory.bijA s hs).mapsTo
      (hHistory.chart s hs) hr hr1 hAd hAi hclear
    have hdn (z : ℂ) (hz : z∈V) : deriv (reflectedTransition (A s)) z≠0 :=
      QuantumZipper.CA.deriv_ne_zero_of_injOn hV hAd hAi hz
    have hzn (z : ℂ) (hz : z∈V) : z≠0 := norm_pos_iff.1 (hr.trans hz.1)
    let P := fun z=>((reflectedTransition (A s) z/z)^2)/deriv (reflectedTransition (A s)) z
    have hP : DifferentiableOn ℂ P V :=
      ((hAd.div differentiableOn_id hzn).pow 2).div (hAd.deriv hV) hdn
    have hPn (z : ℂ) (hz : z∈V) : P z≠0 :=
      div_ne_zero (pow_ne_zero _ (div_ne_zero (hAn z hz) (hzn z hz))) (hdn z hz)
    have hbc := (closedArgument_spec hV hP hPn hb hbarg).1
    have ht := N20_2.tendsto_rseq q
    have hSeq : ∀ᶠ n in atTop,N20_2.rseq q n∈D∩V :=
      (ht.eventually (hV.mem_nhds hqV)).mono fun n hn=>⟨N20_2.rseq_mem hq n,hn⟩
    have hlim := (hbc q ⟨N20_2.mem_closure_D hq,hqV⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨ht,hSeq.mono fun n hn=>⟨subset_closure hn.1,hn.2⟩⟩)
    apply hBe x K₀ K₁ q (closedArgument b q)
    apply hlim.congr'
    filter_upwards [hSeq] with n hn
    let w := N20_2.rseq q n
    have hw : w∈(puncDisc:Set ℂ) := ⟨hn.1,hzn w hn.2⟩
    have hAw0 : A s w≠0 := by
      intro he0
      have h := hHistory.chart s hs w hw.1
      rw [he0,hRec'.2.1] at h
      have hp : e.inv s (pt w)=pole := W.onePointCongr.injective (h.symm.trans (by simp))
      exact hw.2 (OnePoint.coe_injective (hRec.1.1.2.2.1.injOn
        (mem_image_of_mem pt hw.1) (mem_image_of_mem pt (mem_ball_self one_pos)) (hp.trans hRec.2.1.symm)))
    have hAw : A s w∈(puncDisc:Set ℂ) := ⟨(hHistory.bijA s hs).mapsTo hw.1,hAw0⟩
    have hphys : chart (y₀.inv (σ s)) (A s w)=W (chart (e.inv s) w) := by
      apply OnePoint.coe_injective
      rw [←chart_spec hRec' hAw,hHistory.chart s hs w hw.1,chart_spec hRec hw]
      rfl
    have hIn : chart (e.inv s) w∈O := by
      obtain ⟨z,hz,heq⟩ := hclear w hn
      have h := chart_spec hRec hw
      rw [←heq] at h
      exact (OnePoint.coe_injective h) ▸ hz
    obtain ⟨hFw,_,hQw,hLw⟩ := hReads e s K₀ (hSrcEx s hs) (hHullSrc s hs) hRec w hw.1
    obtain ⟨hFv,hIv,hQv,hLv⟩ := hReads y₀ (σ s) K₁ (hEx s hs) (hHullTgt s hs) hRec' (A s w) hAw.1
    have hY : f (x,(F (K₀,w))⁻¹)=W (chart (e.inv s) w) := by
      rw [hFw,recipChart_eq hRec hw,inv_inv,hfW hIn]
    have hInv : I (K₁,(f (x,(F (K₀,w))⁻¹))⁻¹)=A s w := by
      rw [hY,←hphys,←recipChart_eq hRec' hAw,←hFv,hIv]
    simp only [closedArgument,if_pos hw.1,b,relativeArgument,hY,hInv,hQw,hLw,hQv,hLv,
      haW (mem_image_of_mem W hIn)]
  have hMark' (s : ℝ) (hs : s≤T) :
      let ell := fun v=>v+B (x,(K (x,e,s),H (x,e,s)),cis v)
      y₀.U (σ s)=-ell (-e.U s) ∧
        y₀.X (σ s)=ell (-e.U s)-ell (-e.U s-e.X s) := by
    have h := hMark s hs
    rw [imageMark] at h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    simpa only [hArg s hs _ (norm_cis _)] using And.intro h₁ h₂
  have hη' (u : ℝ) : y₀.η u=f (x,e.η (min T (σ.symm u))) := by
    rw [hη,hfW (hEO (Or.inr ⟨_,min_le_left _ _,rfl⟩))]
  have hY : y=y₀ := hRe x e T σ y₀ he hy hθeq hStop hη' hMark'
  exact hY.symm ▸ ⟨σ,hη,hy,hyGeo,hStop,A,C,hHistory,hMark⟩

end IGBlueprint.Lib.N28_2
