import IGBlueprint.Lib.N27_5AccessCalibration

/-! The two distinct actual boundary accesses determine the literal
carried secant to a later cut. The extended divided-difference lift
retains the real branch previously normalized at right infinity. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
open scoped Real

namespace IGBlueprint.Lib.N27_5OldBankSecant
open N27_5LogExterior N27_5BoundaryPairLift N27_5AccessSecantLimit

/-- The mixed boundary/interior extension itself approaches the same
joint access-pair limit at a second genuine access. -/
theorem first_access_lift_tendsto_second_full {e : PlaneRay} {s : ℝ}
    (hf : reciprocalDisk (e.trace s) s (e.inv s)) {L : ℂ→ℂ→ℝ}
    (hL : PairLift RightHalf (Psi e s) L)
    (hLc : ContinuousOn (Function.uncurry L) (RightHalf×ˢ RightHalf))
    (hDiag : ∀ z∈RightHalf,L z z=phase e s z)
    {x y v w : ℂ} (hx : x.re=0) (hy : y.re=0) (hxy : x≠y) (hvw : v≠w)
    (hxt : Tendsto (Psi e s) (𝓝[RightHalf] x) (𝓝 v))
    (hyt : Tendsto (Psi e s) (𝓝[RightHalf] y) (𝓝 w))
    (havoid : ∀ z∈RightHalf,Psi e s z≠v) :
    ∃ B : ℝ,ArgOf B ((w-v)/(y-x)) ∧
      Tendsto (fun z=>extendFrom (RightHalf×ˢ RightHalf) (Function.uncurry L) (x,z))
        (𝓝[RightHalf] y) (𝓝 B) ∧
      Tendsto (Function.uncurry L) (𝓝[RightHalf×ˢ RightHalf] (x,y)) (𝓝 B) := by
  let D := RightHalf×ˢ RightHalf
  let S := {x}×ˢ (RightHalf∪{y})
  have hxcl := right_boundary_mem_closure hx
  have hycl := right_boundary_mem_closure hy
  have hsub : S⊆closure D := by
    rw [show D=RightHalf×ˢ RightHalf from rfl,closure_prod_eq]
    rintro ⟨a,b⟩ ⟨ha,hb⟩
    have ha' : a=x := mem_singleton_iff.1 ha
    subst a
    refine ⟨hxcl,?_⟩
    rcases hb with hb|hb
    · exact subset_closure hb
    · have hb' : b=y := mem_singleton_iff.1 hb
      subst b
      exact hycl
  obtain ⟨B,hB,hBt⟩ := pair_limit hf hL hLc hDiag hxcl hycl hxy hvw hxt hyt
  have hExt : ContinuousOn (extendFrom D (Function.uncurry L)) S := by
    apply continuousOn_extendFrom hsub
    rintro ⟨a,b⟩ ⟨ha,hb⟩
    have ha' : a=x := mem_singleton_iff.1 ha
    subst a
    rcases hb with hb|hb
    · have hne : x≠b := fun he=>by have hp : 0<b.re:=hb;rw [←he,hx] at hp;exact lt_irrefl _ hp
      obtain ⟨C,hC,hCt⟩ := pair_limit hf hL hLc hDiag hxcl (subset_closure hb) hne (havoid b hb).symm hxt
        ((differentiableOn_Psi hf b hb).continuousWithinAt.tendsto)
      exact ⟨C,hCt⟩
    · have hb' : b=y := mem_singleton_iff.1 hb
      subst b
      exact ⟨B,hBt⟩
  have hxyS : (x,y)∈S := ⟨mem_singleton x,Or.inr (mem_singleton y)⟩
  have hp : Tendsto (fun z : ℂ=>(x,z)) (𝓝[RightHalf] y) (𝓝[S] (x,y)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(continuous_const.prodMk continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
    exact self_mem_nhdsWithin.mono (fun z hz=>⟨mem_singleton x,Or.inl hz⟩)
  have h := (hExt _ hxyS).tendsto.comp hp
  rw [extendFrom_eq (hsub hxyS) hBt] at h
  exact ⟨B,hB,h,hBt⟩

/-- The mixed extension limit is the limit of the same normalized pair. -/
theorem first_access_lift_tendsto_second {e : PlaneRay} {s : ℝ}
    (hf : reciprocalDisk (e.trace s) s (e.inv s)) {L : ℂ→ℂ→ℝ}
    (hL : PairLift RightHalf (Psi e s) L)
    (hLc : ContinuousOn (Function.uncurry L) (RightHalf×ˢ RightHalf))
    (hDiag : ∀ z∈RightHalf,L z z=phase e s z)
    {x y v w : ℂ} (hx : x.re=0) (hy : y.re=0) (hxy : x≠y) (hvw : v≠w)
    (hxt : Tendsto (Psi e s) (𝓝[RightHalf] x) (𝓝 v))
    (hyt : Tendsto (Psi e s) (𝓝[RightHalf] y) (𝓝 w))
    (havoid : ∀ z∈RightHalf,Psi e s z≠v) :
    ∃ B : ℝ,ArgOf B ((w-v)/(y-x)) ∧
      Tendsto (fun z=>extendFrom (RightHalf×ˢ RightHalf) (Function.uncurry L) (x,z))
        (𝓝[RightHalf] y) (𝓝 B) := by
  obtain ⟨B,hB,hBt,_⟩ := first_access_lift_tendsto_second_full hf hL hLc hDiag hx hy hxy hvw hxt hyt havoid
  exact ⟨B,hB,hBt⟩

/-- The actual past secant at the second visit equals the principal
secant between the two distinct imaginary-axis accesses plus the
literal normalized divided-difference argument between them. -/
theorem old_bank_secant_full {e : PlaneRay} {s : ℝ}
    (hf : reciprocalDisk (e.trace s) s (e.inv s)) {L : ℂ→ℂ→ℝ}
    (hL : PairLift RightHalf (Psi e s) L)
    (hLc : ContinuousOn (Function.uncurry L) (RightHalf×ˢ RightHalf))
    (hDiag : ∀ z∈RightHalf,L z z=phase e s z)
    {x y v w : ℂ} (hx : x.re=0) (hy : y.re=0) (hxy : x≠y) (hvw : v≠w)
    (hxt : Tendsto (Psi e s) (𝓝[RightHalf] x) (𝓝 v))
    (hyt : Tendsto (Psi e s) (𝓝[RightHalf] y) (𝓝 w))
    (havoid : ∀ z∈RightHalf,Psi e s z≠v)
    {A : ℂ→ℝ} {a : ℝ}
    (hA : ∀ z∈RightHalf,A z=Complex.arg (z-x)+extendFrom (RightHalf×ˢ RightHalf) (Function.uncurry L) (x,z))
    (hat : Tendsto A (𝓝[RightHalf] y) (𝓝 a)) :
    ∃ B : ℝ,ArgOf B ((w-v)/(y-x)) ∧
      Tendsto (fun z=>extendFrom (RightHalf×ˢ RightHalf) (Function.uncurry L) (x,z))
        (𝓝[RightHalf] y) (𝓝 B) ∧ a=Complex.arg (y-x)+B ∧
      Tendsto (Function.uncurry L) (𝓝[RightHalf×ˢ RightHalf] (x,y)) (𝓝 B) := by
  obtain ⟨B,hB,hBt,hJoint⟩ := first_access_lift_tendsto_second_full hf hL hLc hDiag hx hy hxy hvw hxt hyt havoid
  have him : (y-x).im≠0 := by
    intro he
    apply hxy
    apply Complex.ext
    · rw [hx,hy]
    · have hh : y.im-x.im=0 := he
      linarith
  have harg := (Complex.continuousAt_arg (show y-x∈slitPlane from Or.inr him)).tendsto.comp
    ((continuous_id.sub continuous_const).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=RightHalf) (a:=y)))
  have ht := harg.add hBt
  have ht' := ht.congr' (self_mem_nhdsWithin.mono (fun z hz=>(hA z hz).symm))
  haveI : NeBot (𝓝[RightHalf] y) := mem_closure_iff_nhdsWithin_neBot.1 (right_boundary_mem_closure hy)
  exact ⟨B,hB,hBt,tendsto_nhds_unique hat ht',hJoint⟩

end IGBlueprint.Lib.N27_5OldBankSecant

#print axioms IGBlueprint.Lib.N27_5OldBankSecant.first_access_lift_tendsto_second_full
#print axioms IGBlueprint.Lib.N27_5OldBankSecant.first_access_lift_tendsto_second
#print axioms IGBlueprint.Lib.N27_5OldBankSecant.old_bank_secant_full
