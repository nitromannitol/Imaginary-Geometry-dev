import IGBlueprint.Lib.N3_2OneSeedIntervalGeometry
import InteractingSLE.Spec.ZhanGT4.DualSeedFusedTranslate

set_option autoImplicit false
noncomputable section
open Complex Set Filter Topology Metric
namespace IGBlueprint.Lib.N3_2
open InteractingSLE InteractingSLE.ZhanGT4 QuantumZipper

/-- The second seed is an actual alive access in the first image
chain. Its own-chart value and derivative agree with the unshifted
first image flow, with precisely the translation used for the driver. -/
theorem second_seed_access_value_deriv {W₁ W₂ a W' : ℝ→ℝ} {bt Wt : ℝ→ℝ→ℝ}
    {S T y v ρ : ℝ}
    (hs : OwnData W₁ (fwdHull W₂ y) (frzChart W₂ y) S a W')
    (ht : ∀ x∈Icc (0:ℝ) S,OwnData (fun u=>W₂ u-W₂ 0)
      (fwdHull (fun u=>W₁ u-W₂ 0) x) (frzChart (fun u=>W₁ u-W₂ 0) x) T (bt x) (Wt x))
    (hy : y∈Icc (0:ℝ) T) (hρ : 0<ρ)
    (hclear : ∀ x∈Icc (0:ℝ) S,
      Disjoint (ball ((v-W₂ 0:ℝ):ℂ) ρ)
        ((fun z=>fwdMap (fun u=>W₂ u-W₂ 0) y z+((W₂ y-W₂ 0:ℝ):ℂ)) ''
          fwdHull (fun u=>W₁ u-W₂ 0) x)) :
    ∃ q,IsForwardSol W' (v:ℂ) (a S) q ∧
      ∀ x∈Icc (0:ℝ) S,
        (ownExt (fun u=>W₂ u-W₂ 0) (Wt x) (bt x)
          (frzChart (fun u=>W₁ u-W₂ 0) x) y (v-W₂ 0)).re=frzImg W' a v x-W₂ 0 ∧
        (deriv (ownExt (fun u=>W₂ u-W₂ 0) (Wt x) (bt x)
          (frzChart (fun u=>W₁ u-W₂ 0) x) y) (v-W₂ 0)).re=frzImgD W' a v x := by
  let c := W₂ 0
  have hS : S∈Icc (0:ℝ) S := ⟨hs.pos.le,le_rfl⟩
  have hcl : Disjoint (ball (v:ℂ) ρ) ((fun z=>fwdMap W₂ y z+W₂ y) '' fwdHull W₁ S) := by
    refine Set.disjoint_left.2 fun z hz hzK=>?_ 
    apply Set.disjoint_left.1 (hclear S hS) (z-c)
    · rw [mem_ball,dist_eq_norm] at hz ⊢
      convert hz using 2
      push_cast;ring
    · rw [image_fwdMap_sub_const W₁ W₂ c S y]
      exact ⟨z,hzK,by push_cast;ring⟩
  obtain ⟨q,hq⟩ := OwnData.exists_transposed_sol_of_clear hs.toImgData hρ hcl
  refine ⟨q,hq,fun x hx=>?_⟩
  have hax := hs.toImgData.mapsTo_clock_Icc hx
  have haS := (hs.toImgData.mapsTo_clock_Icc hS).1
  have hR0 := isMapOut_fwdMap_gen hs.contW' hax.1
  rw [hs.img x hx] at hR0
  have hR := isMapOut_add_const hR0 (-c)
  rw [←image_fwdMap_sub_const] at hR
  have hfun : (fun w : ℂ=>fwdMap W' (a x) (w-((-c:ℝ):ℂ))+W' (a x)+((-c:ℝ):ℂ)) =
      fun z=>fwdMap W' (a x) (z+c)+(W' (a x)-c:ℝ) := by funext z;push_cast;ring
  simp only [hfun] at hR
  obtain ⟨δ,hδ,hlow,-⟩ := exists_aliveDisc_self hq haS
  have hd := differentiableOn_fwdMap_aliveDisc hs.contW' hq hδ hlow hax
  have hRd : DifferentiableOn ℂ (fun z : ℂ=>fwdMap W' (a x) (z+c)+(W' (a x)-c:ℝ))
      (ball ((v-c:ℝ):ℂ) (aliveRad (a S) δ)) := by
    refine (hd.comp (differentiableOn_id.add_const _) fun z hz=>?_).add_const _
    rw [mem_ball,dist_eq_norm] at hz ⊢
    convert hz using 2
    simp only [id_eq];push_cast;ring
  obtain ⟨ε,hε,he⟩ := (ht x hx).eqOn_ownExt_at_clear_of_isMapOut hy hρ (hclear x hx) hR (aliveRad_pos hδ) hRd
  have hval := congrArg Complex.re (he (mem_ball_self hε))
  have hder := congrArg Complex.re (iterate_deriv_eq_of_eqOn_ball hε he 1)
  constructor
  · simpa only [frzImg,c,ofReal_sub,sub_add_cancel,add_re,ofReal_re] using hval
  · rw [iterate_deriv_comp_add_const] at hder
    simpa only [Nat.zero_add,Function.iterate_one,frzImgD,c,ofReal_sub,sub_add_cancel] using hder

end IGBlueprint.Lib.N3_2
