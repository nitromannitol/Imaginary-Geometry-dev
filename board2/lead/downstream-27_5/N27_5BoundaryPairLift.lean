import IGBlueprint.Lib.N27_5AccessSecantLimit

/-! Extend the divided-difference lift to distinct genuine access pairs
by their interior limits. This only asks for the actual access values,
so it allows other prime ends to share physical images. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N27_5BoundaryPairLift
open N27_5LogExterior N27_5AccessSecantLimit N27_5PastSecants

/-- A fixed access and any distinct second access with distinct log
images have a genuine joint interior limit of the normalized lift. -/
theorem pair_limit {e : PlaneRay} {s : ℝ} (hf : reciprocalDisk (e.trace s) s (e.inv s))
    {L : ℂ→ℂ→ℝ} (hL : PairLift RightHalf (Psi e s) L)
    (hLc : ContinuousOn (Function.uncurry L) (RightHalf×ˢ RightHalf))
    (hDiag : ∀ z∈RightHalf,L z z=phase e s z)
    {x y v w : ℂ} (hx : x∈closure RightHalf) (hy : y∈closure RightHalf)
    (hxy : x≠y) (hvw : v≠w)
    (hxt : Tendsto (Psi e s) (𝓝[RightHalf] x) (𝓝 v))
    (hyt : Tendsto (Psi e s) (𝓝[RightHalf] y) (𝓝 w)) :
    ∃ B : ℝ,ArgOf B ((w-v)/(y-x)) ∧
      Tendsto (Function.uncurry L) (𝓝[RightHalf×ˢ RightHalf] (x,y)) (𝓝 B) := by
  let D := RightHalf×ˢ RightHalf
  let f (p : ℂ×ℂ) := dslope (Psi e s) p.1 p.2
  have hD := convex_rightHalf.prod convex_rightHalf
  have hc := N27_5GateLift.continuousOn_dslope_pair isOpen_rightHalf convex_rightHalf (differentiableOn_Psi hf)
  have harg (p : ℂ×ℂ) (hp : p∈D) : ArgOf (L p.1 p.2) (f p) := by
    by_cases he : p.1=p.2
    · change ArgOf (L p.1 p.2) (dslope (Psi e s) p.1 p.2)
      rw [he,hDiag _ hp.2,dslope_same]
      exact (phase_lift hf).2 _ hp.2
    · have h := (hL.2 p.1 hp.1 p.2 hp.2 he).1
      simpa [f,dslope_of_ne _ he.symm,slope_def_field] using h
  have hfst : Tendsto Prod.fst (𝓝[D] (x,y)) (𝓝[RightHalf] x) := by
    rw [show D=RightHalf×ˢ RightHalf from rfl,nhdsWithin_prod_eq]
    exact tendsto_fst
  have hsnd : Tendsto Prod.snd (𝓝[D] (x,y)) (𝓝[RightHalf] y) := by
    rw [show D=RightHalf×ˢ RightHalf from rfl,nhdsWithin_prod_eq]
    exact tendsto_snd
  have hn := (hyt.comp hsnd).sub (hxt.comp hfst)
  have hd : Tendsto (fun p : ℂ×ℂ=>p.2-p.1) (𝓝[D] (x,y)) (𝓝 (y-x)) :=
    (continuous_snd.sub continuous_fst).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hft : Tendsto f (𝓝[D] (x,y)) (𝓝 ((w-v)/(y-x))) := by
    refine (hn.div hd (sub_ne_zero.2 hxy.symm)).congr' ?_
    filter_upwards [nhdsWithin_le_nhds ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hxy)] with p hp
    simp [f,dslope_of_ne _ hp.symm,slope_def_field]
  have hcl : (x,y)∈closure D := by rw [show D=RightHalf×ˢ RightHalf from rfl,closure_prod_eq];exact ⟨hx,hy⟩
  exact exists_arg_limit_of_tendsto hD hc hLc harg hcl
    (div_ne_zero (sub_ne_zero.2 hvw.symm) (sub_ne_zero.2 hxy.symm)) hft

/-- When only the first access is on the boundary, the real extended
pair lift is continuous in the full surviving log half-plane. -/
theorem continuous_first_access_lift {e : PlaneRay} {s : ℝ}
    (hf : reciprocalDisk (e.trace s) s (e.inv s)) {L : ℂ→ℂ→ℝ}
    (hL : PairLift RightHalf (Psi e s) L)
    (hLc : ContinuousOn (Function.uncurry L) (RightHalf×ˢ RightHalf))
    (hDiag : ∀ z∈RightHalf,L z z=phase e s z)
    {x v : ℂ} (hx : x.re=0) (hxt : Tendsto (Psi e s) (𝓝[RightHalf] x) (𝓝 v))
    (havoid : ∀ y∈RightHalf,Psi e s y≠v) :
    let B (y : ℂ) := extendFrom (RightHalf×ˢ RightHalf) (Function.uncurry L) (x,y)
    ContinuousOn B RightHalf ∧ ∀ y∈RightHalf,ArgOf (B y) ((Psi e s y-v)/(y-x)) := by
  let D := RightHalf×ˢ RightHalf
  let S := {x}×ˢ RightHalf
  have hxcl := right_boundary_mem_closure hx
  have hsub : S⊆closure D := by
    rw [show D=RightHalf×ˢ RightHalf from rfl,closure_prod_eq]
    rintro ⟨a,b⟩ ⟨ha,hb⟩
    exact ⟨(mem_singleton_iff.1 ha).symm ▸ hxcl,subset_closure hb⟩
  have hlim (y : ℂ) (hy : y∈RightHalf) := pair_limit hf hL hLc hDiag hxcl (subset_closure hy)
    (fun he=>by have h : 0<y.re := hy;rw [←he,hx] at h;exact lt_irrefl _ h)
    (Ne.symm (havoid y hy)) hxt
    ((differentiableOn_Psi hf y hy).continuousWithinAt.tendsto)
  have hc : ContinuousOn (extendFrom D (Function.uncurry L)) S := by
    apply continuousOn_extendFrom hsub
    rintro ⟨a,b⟩ ⟨ha,hb⟩
    have he : a=x := mem_singleton_iff.1 ha
    subst a
    obtain ⟨B,hB,hBt⟩ := hlim b hb
    exact ⟨B,hBt⟩
  refine ⟨hc.comp (continuous_const.prodMk continuous_id).continuousOn (fun y hy=>⟨mem_singleton x,hy⟩),?_⟩
  intro y hy
  obtain ⟨B,hB,hBt⟩ := hlim y hy
  change ArgOf (extendFrom D (Function.uncurry L) (x,y)) _
  rw [extendFrom_eq (hsub ⟨mem_singleton x,hy⟩) hBt]
  exact hB

/-- A right endpoint far enough to the right of the entire past is
principally calibrated for every earlier clock, by the already fixed
negative-end normalization. -/
theorem past_right_principal {e : PlaneRay} {s : ℝ} {ell : ℝ→ℂ}
    {A : ℝ→ℂ→ℝ} (hc : ContinuousOn ell (Iic s))
    (hAc : ContinuousOn (Function.uncurry A) (Iic s×ˢ RightHalf))
    (hA : ∀ u≤s,∀ w∈RightHalf,ArgOf (A u w) (Psi e s w-ell u))
    (hn : ∀ w∈RightHalf,∀ᶠ u in atBot,A u w=Complex.arg (Psi e s w-ell u))
    {w : ℂ} (hw : w∈RightHalf) (hRight : ∀ u≤s,(ell u).re<(Psi e s w).re) :
    ∀ u≤s,A u w=Complex.arg (Psi e s w-ell u) := by
  have hq : ContinuousOn (fun u=>Psi e s w-ell u) (Iic s) := continuousOn_const.sub hc
  have hAc' := hAc.comp (continuous_id.prodMk continuous_const).continuousOn (fun u hu=>⟨hu,hw⟩)
  have hargC := Complex.continuousOn_arg.comp hq (fun u hu=>Or.inl (by rw [Complex.sub_re];exact sub_pos.2 (hRight u hu)))
  obtain ⟨u,hu,he⟩ := ((eventually_le_atBot s).and (hn w hw)).exists
  have heq := N5_3LiftBase.arg_lifts_eqOn isPreconnected_Iic hAc' hargC
    (fun u hu=>hA u hu w hw) (fun u hu=>N4_2.argOf_arg (hA u hu w hw).1)
    (show u∈Iic s from hu) he
  exact fun t ht=>heq ht

end IGBlueprint.Lib.N27_5BoundaryPairLift

#print axioms IGBlueprint.Lib.N27_5BoundaryPairLift.pair_limit
#print axioms IGBlueprint.Lib.N27_5BoundaryPairLift.continuous_first_access_lift
#print axioms IGBlueprint.Lib.N27_5BoundaryPairLift.past_right_principal
