import IGBlueprint.Lib.N5_4PreparedCorridor
import IGBlueprint.Lib.N4_6

/-! A proper cap within the launch collar of the prepared corridor
has two valid, matched actual launches in the same coordinates. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N5_4

theorem chart_launch_valid {e : ℝ} {w : Word} {N : Nest}
    (hN : N.valid) (hw : w.ready)
    {F : SphereMap} {a : ℂ → ℝ}
    (hFc : ContinuousOn F (closure half)) (hFi : InjOn F (closure half))
    (hF0 : F (pt 0) = pt 0) (hm : MapsTo F half half)
    (hfp : pole ∉ F '' closure half)
    (hd : DifferentiableOn ℂ (localCoord F) H) (ha : Lift H (localCoord F) a)
    (hflat : N.outer.flat ⊆ Ioo (-e) e)
    (hreal : ∀ t ∈ Ioo (-e) e, F (realPt t) = realPt (localCoord F t).re)
    (hmono : StrictMonoOn (fun t : ℝ => (localCoord F t).re) (Ioo (-e) e)) :
    (⟨w,F,a⟩ : Launch).valid N := by
  have hsub := N4_1.inside_le_hWin hN.2.2.1
  have hH : onSphere N.outer.inside ⊆ half := image_mono hsub
  have hcl := closure_mono hH
  refine ⟨hw,hF0,hFc.mono hcl,hFi.mono hcl,hm.mono hH subset_rfl,
    fun h => hfp ((image_mono hcl) h),hd.mono hsub,
    ⟨ha.1.mono hsub,fun z hz => ha.2 z (hsub hz)⟩,hmono.mono hflat,?_⟩
  exact fun t ht => hreal t (hflat ht)

theorem valid_matched_corridor_launch {k e : ℝ} {w v : Word} {N : Nest}
    (hN : N.valid) (hw : w.ready) (hv : v.ready)
    {F : SphereMap} {a : ℂ → ℝ}
    (hFc : ContinuousOn F (closure half)) (hFi : InjOn F (closure half))
    (hF0 : F (pt 0) = pt 0) (hm : MapsTo F half half)
    (hfp : pole ∉ F '' closure half)
    (hd : DifferentiableOn ℂ (localCoord F) H) (ha : Lift H (localCoord F) a)
    (hflat : N.outer.flat ⊆ Ioo (-e) e)
    (hreal : ∀ t ∈ Ioo (-e) e, F (realPt t) = realPt (localCoord F t).re)
    (hmono : StrictMonoOn (fun t : ℝ => (localCoord F t).re) (Ioo (-e) e))
    (harg : ∀ t ∈ Ioo (-e) e, Tendsto a (𝓝[H] (t : ℂ)) (𝓝 0))
    (hmatch : ∀ t ∈ Ioo (-e) e, t ≠ 0 →
      (localCoord F t).re ∉ w.marks ∧ t ∉ v.marks ∧
      w.heights k (localCoord F t).re = v.heights k t) :
    let A : Launch := ⟨w,F,a⟩
    let B := N4_6.idLaunch v
    A.valid N ∧ B.valid N ∧ A.matchesOn N k B := by
  intro A B
  have hsub := N4_1.inside_le_hWin hN.2.2.1
  have hH : onSphere N.outer.inside ⊆ half := image_mono hsub
  have hcl := closure_mono hH
  have hwall (t : ℝ) : A.wall t = (localCoord F t).re := rfl
  have hA : A.valid N :=
    chart_launch_valid hN hw hFc hFi hF0 hm hfp hd ha hflat hreal hmono
  refine ⟨hA,N4_6.idLaunch_valid hN hv,?_⟩
  intro t ht
  have hte := hflat (Ioo_subset_Icc_self ht)
  have hBwall : B.wall t = t := rfl
  have ha' : Tendsto A.arg (𝓝[points N.outer.inside] (t : ℂ)) (𝓝 0) :=
    (harg _ hte).mono_left (nhdsWithin_mono _ hsub)
  refine ⟨?_,⟨0,ha',tendsto_const_nhds⟩,?_⟩
  · rw [hwall,hBwall]
    by_cases h0 : t = 0
    · subst t
      have hf0 : (localCoord F (0:ℝ)).re = 0 := congrArg (Complex.re ∘ value) hF0
      rw [hf0]
      simp [Word.marks,InteractingSLE.forceJumpSet]
    · obtain ⟨hw0,hv0,-⟩ := hmatch t hte h0
      exact ⟨fun h => (hw0 h).elim,fun h => (hv0 h).elim⟩
  · rw [hwall,hBwall]
    intro hn
    have ht0 : t ≠ 0 := by
      intro h
      subst t
      have hf0 : (localCoord F (0:ℝ)).re = 0 := congrArg (Complex.re ∘ value) hF0
      exact hn (hf0.symm ▸ (by simp [Word.marks,InteractingSLE.forceJumpSet] : 0 ∈ w.marks))
    exact (hmatch t hte ht0).2.2

end IGBlueprint.Lib.N5_4
