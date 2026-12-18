import IGBlueprint.Lib.N30_1ExteriorNormalization
import IGBlueprint.Lib.N30_1DiskCutGeometry
import IGBlueprint.Lib.N30_1ChartBankTransport

/-! A single block incident to an inner boundary circle is the same
disk problem after scaled inversion. The pole is included among the
closed obstacles and the actual regular bank is transported back by
the local ambient inverse extension. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open InteractingSLE.Foundations.ThetaCurve

namespace IGBlueprint.Lib.N30_1ExteriorCutGeometry

open N30_1ExteriorNormalization

/-- Closed-exterior blocks with arbitrary repeated circle contacts
have finitely many bad physical bank values in every further-cut
face, away from the other closed obstacles. -/
theorem exists_regular_exterior_banks {w : ℝ → ℂ} (hwc : ContinuousOn w (Icc 0 1))
    (hwi : InjOn w (Icc 0 1)) {a : ℂ} {R : ℝ} (hR : 0 < R)
    (hwV : arc w ⊆ (ball a R)ᶜ) {T A : Set ℂ}
    (hT : IsClosed T) (hA : IsComp (((closedBall a R)ᶜ \ arc w) \ T) A) :
    ∃ E : Set ℂ, E.Finite ∧
      ∀ p ∈ frontier A ∩ arc w, p ∉ E → p ∉ T →
        ∀ {P : Set ℂ} {f : ℂ → ℂ} {x : ℂ},
          circularDomain P → x ∈ frontier P → ContinuousOn f P →
          ContinuousWithinAt f P x → MapsTo f P A → f x = p →
          ∃ G : ℂ ≃ₜ ℂ, G 0 = p ∧
            MapsTo (G ∘ Complex.ofReal) (Icc (-1) 1) (arcInt w) ∧
            G '' (H ∩ D) ⊆ A ∧ ∀ᶠ z in 𝓝[P] x, f z ∈ G '' (H ∩ D) := by
  let e := normal a hR
  let V := ((closedBall a R)ᶜ \ arc w) \ T
  let w' := e ∘ w
  let T' := {0} ∪ e '' T
  let A' := e '' A
  have hWne : arc w ⊆ ({a} : Set ℂ)ᶜ :=
    fun z hz he => hwV hz ((mem_singleton_iff.1 he).symm ▸ mem_ball_self hR)
  have hWmap : MapsTo w (Icc 0 1) ({a} : Set ℂ)ᶜ :=
    fun z hz => hWne (mem_image_of_mem w hz)
  have hwc' : ContinuousOn w' (Icc 0 1) := (continuousOn_normal a hR).comp hwc hWmap
  have hwi' : InjOn w' (Icc 0 1) := fun _ ht _ hs he => hwi ht hs (e.injective he)
  have hwD' : arc w' ⊆ closedBall (0 : ℂ) 1 := by
    rintro _ ⟨t,ht,rfl⟩
    exact (mapsTo_closed_exterior a hR (hwV (mem_image_of_mem w ht))).1
  have hwEq : arc w' = e '' arc w := (image_image e w _).symm
  have hT' : IsClosed T' := isClosed_pole_union_image a hR hT
  have hVne : V ⊆ ({a} : Set ℂ)ᶜ := fun z hz he =>
    hz.1.1 ((mem_singleton_iff.1 he).symm ▸ mem_closedBall_self hR.le)
  have heV0 : e '' V ⊆ ({0} : Set ℂ)ᶜ := by
    rintro _ ⟨z,hz,rfl⟩
    exact (mapsTo_closed_exterior a hR (fun h => hz.1.1 (ball_subset_closedBall h))).2
  have heV : e '' V = (D \ arc w') \ T' := by
    unfold V T'
    rw [image_sdiff e.injective,image_sdiff e.injective,show e '' (closedBall a R)ᶜ = D \ {0}
      from image_exterior a hR,← hwEq]
    ext z
    simp only [Set.mem_sdiff,mem_union]
    tauto
  have hA' : IsComp ((D \ arc w') \ T') A' := by
    rw [← heV]
    exact isComp_image_equiv hA e ((continuousOn_normal a hR).mono hVne)
      ((continuousOn_normal_symm a hR).mono heV0)
  have hA'o : IsOpen A' := (SphereTopology.isRegion_of_isComp
    ((isOpen_ball.sdiff (isCompact_Icc.image_of_continuousOn hwc').isClosed).sdiff hT') hA').1
  have hA'D : A' ⊆ D := (SphereTopology.isComp_subset hA').trans (sdiff_subset.trans sdiff_subset)
  have hAne : A ⊆ ({a} : Set ℂ)ᶜ := (SphereTopology.isComp_subset hA).trans hVne
  have hmapA : MapsTo e A A' := mapsTo_image _ _
  have hinvA : MapsTo e.symm A' A := by
    rintro _ ⟨z,hz,rfl⟩
    rwa [e.symm_apply_apply]
  obtain ⟨E',hE',hbanks⟩ := N30_1DiskCutGeometry.exists_regular_banks_after_closed_cut hwc' hwi' hwD' hT' hA'
  refine ⟨e.symm '' E',hE'.image _,fun p hp hpE hpT P f x hP hx hf hfx hfA hxp => ?_⟩
  have hpa : p ∈ ({a} : Set ℂ)ᶜ := hWne hp.2
  have hpC : ContinuousAt e p := (continuousOn_normal a hR p hpa).continuousAt
    (isOpen_compl_singleton.mem_nhds hpa)
  have hpA' : e p ∈ frontier A' := by
    refine hA'o.frontier_eq.symm ▸ ⟨hpC.continuousWithinAt.mem_closure_image
      (frontier_subset_closure hp.1),?_⟩
    rintro ⟨z,hz,he⟩
    exact (SphereTopology.isComp_subset hA (e.injective he ▸ hz)).1.2 hp.2
  have hpw' : e p ∈ arc w' := hwEq.symm ▸ mem_image_of_mem e hp.2
  have hpE' : e p ∉ E' := fun h => hpE ⟨e p,h,e.symm_apply_apply p⟩
  have hp0 : e p ≠ 0 := (mapsTo_closed_exterior a hR (hwV hp.2)).2
  have hpT' : e p ∉ T' := by
    rintro (h | ⟨z,hz,he⟩)
    · exact hp0 h
    · exact hpT (e.injective he ▸ hz)
  have hfc' : ContinuousOn (e ∘ f) P := (continuousOn_normal a hR).comp hf (hfA.mono_right hAne)
  have hfx' : ContinuousWithinAt (e ∘ f) P x := (hxp.symm ▸ hpC).comp_continuousWithinAt hfx
  obtain ⟨G,hG0,hGd,hGs,hGapp⟩ := hbanks (e p) ⟨hpA',hpw'⟩ hpE' hpT'
    hP hx hfc' hfx' (hmapA.comp hfA) (congrArg e hxp)
  obtain ⟨W,r,hr,hW,hW0⟩ := exists_local_inverse_extension a hR hp0
  have huD : arc w' ⊆ closure D := by
    rw [show closure D = closedBall (0 : ℂ) 1 from closure_ball _ one_ne_zero]
    exact hwD'
  have heq : EqOn (e.symm ∘ w') w (Icc 0 1) := fun _ _ => e.symm_apply_apply _
  have hdiam : G '' (Complex.ofReal '' Ioo (-1) 1) ⊆ arcInt w' := by
    rintro _ ⟨_,⟨u,hu,rfl⟩,rfl⟩
    exact hGd (Ioo_subset_Icc_self hu)
  have hlim : Tendsto (e ∘ f) (𝓝[P] x) (𝓝 (e p)) := (congrArg e hxp) ▸ hfx'.tendsto
  obtain ⟨J,hJ0,hJd,hJs,hJapp⟩ := N30_1ChartBankTransport.exists_transported_bank hA'D
    hinvA huD heq hr (hW.mono inter_subset_left)
    (hW0.trans ((e.symm_apply_apply p).trans hxp.symm)) G hG0
    hdiam hGs hlim (fun _ _ => e.symm_apply_apply _) hGapp
  exact ⟨J,hJ0.trans hxp,hJd,hJs,hJapp⟩

end IGBlueprint.Lib.N30_1ExteriorCutGeometry
