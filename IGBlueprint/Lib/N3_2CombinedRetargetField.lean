import IGBlueprint.Lib.N3_2CombinedRetargetDrift
import IGBlueprint.Lib.N3_2ProtectedImageBoxes
import IGBlueprint.Lib.N3_2FrozenRawLogField

set_option autoImplicit false
noncomputable section
open Set Topology
namespace IGBlueprint.Lib.N3_2
open InteractingSLE.ZhanGT4

/-- The actual evolving Möbius map of a regular own-map field.
The time derivative retains all three time-dependent real coefficients. -/
def combinedRetargetField (F : FrozenLogField) (α β O α' β' O' : ℝ→ℝ) : FrozenLogField :=
  let d t x := O t-F.val t x
  ⟨fun t x=>β t+α t/d t x,
   fun t x=>α t*F.dx t x/d t x^2,
   fun t x=>α t*F.dxx t x/d t x^2+2*α t*(F.dx t x)^2/d t x^3,
   fun t x=>α t*F.dxxx t x/d t x^2+6*α t*F.dx t x*F.dxx t x/d t x^3+
      6*α t*(F.dx t x)^3/d t x^4,
   fun t x=>β' t+α' t/d t x-α t*(O' t-F.dt t x)/d t x^2⟩

/-- The chain rule for the literal retargeted real chart on the
same protected box as its original own-map field. -/
theorem combined_retarget_field_box {F : FrozenLogField} {b c y ρ K L : ℝ}
    (hF : IsLogField F.val F.dx F.dxx F.dxxx F.dt b c y ρ K)
    {α β O α' β' O' : ℝ→ℝ}
    (hα : ContinuousOn α (Icc b c)) (hβ : ContinuousOn β (Icc b c)) (hO : ContinuousOn O (Icc b c))
    (hα' : ContinuousOn α' (Icc b c)) (hβ' : ContinuousOn β' (Icc b c)) (hO' : ContinuousOn O' (Icc b c))
    (hdα : ∀ t∈Icc b c,HasDerivWithinAt α (α' t) (Icc b c) t)
    (hdβ : ∀ t∈Icc b c,HasDerivWithinAt β (β' t) (Icc b c) t)
    (hdO : ∀ t∈Icc b c,HasDerivWithinAt O (O' t) (Icc b c) t)
    (hgap : ∀ t∈Icc b c,∀ x,|x-y|<3*ρ→O t-F.val t x≠0) (hL : 0≤L)
    (hbound : let H := combinedRetargetField F α β O α' β' O'
      ∀ t∈Icc b c,∀ x,|x-y|<3*ρ→|H.val t x|≤L ∧ |H.dx t x|≤L ∧
        |H.dxx t x|≤L ∧ |H.dxxx t x|≤L ∧ |H.dt t x|≤L) :
    let H := combinedRetargetField F α β O α' β' O'
    IsLogField H.val H.dx H.dxx H.dxxx H.dt b c y ρ L := by
  intro H
  let d t x := O t-F.val t x
  let V := Icc b c×ˢ{x : ℝ| |x-y|<3*ρ}
  have hd : ContinuousOn (fun p : ℝ×ℝ=>d p.1 p.2) V :=
    (hO.comp continuousOn_fst fun _ hp=>hp.1).sub hF.cont
  have hdn (p : ℝ×ℝ) (hp : p∈V) : d p.1 p.2≠0 := hgap p.1 hp.1 p.2 hp.2
  have hαc := hα.comp (s:=V) continuousOn_fst (fun _ hp=>hp.1)
  have hβc := hβ.comp (s:=V) continuousOn_fst (fun _ hp=>hp.1)
  have hαc' := hα'.comp (s:=V) continuousOn_fst (fun _ hp=>hp.1)
  have hβc' := hβ'.comp (s:=V) continuousOn_fst (fun _ hp=>hp.1)
  have hOc' := hO'.comp (s:=V) continuousOn_fst (fun _ hp=>hp.1)
  have hd_pow (n : ℕ) (p : ℝ×ℝ) (hp : p∈V) : d p.1 p.2^n≠0 := pow_ne_zero _ (hdn p hp)
  refine ⟨hF.pos,hL,?_,?_,?_,?_,?_,?_,?_,?_,hbound⟩
  · intro t ht x hx
    have hdx := (hasDerivAt_const x (O t)).sub (hF.dx t ht x hx)
    have h := (hasDerivAt_const x (β t)).add ((hasDerivAt_const x (α t)).div hdx (hgap t ht x hx))
    apply h.congr_deriv
    dsimp [H,combinedRetargetField,d]
    field_simp [hgap t ht x hx];ring
  · intro t ht x hx
    have hdx := (hasDerivAt_const x (O t)).sub (hF.dx t ht x hx)
    have h := ((hF.dxx t ht x hx).const_mul (α t)).div (hdx.pow 2) (pow_ne_zero 2 (hgap t ht x hx))
    apply h.congr_deriv
    dsimp [H,combinedRetargetField,d]
    field_simp [hgap t ht x hx];ring
  · intro t ht x hx
    have hdx := (hasDerivAt_const x (O t)).sub (hF.dx t ht x hx)
    have h₁ := ((hF.dxxx t ht x hx).const_mul (α t)).div (hdx.pow 2) (pow_ne_zero 2 (hgap t ht x hx))
    have h₂ := (((hF.dxx t ht x hx).pow 2).const_mul (2*α t)).div (hdx.pow 3) (pow_ne_zero 3 (hgap t ht x hx))
    apply (h₁.add h₂).congr_deriv
    dsimp [H,combinedRetargetField,d]
    field_simp [hgap t ht x hx];ring
  · intro t ht x hx
    have hdt := (hdO t ht).sub (hF.dt t ht x hx)
    apply ((hdβ t ht).add ((hdα t ht).div hdt (hgap t ht x hx))).congr_deriv
    dsimp [H,combinedRetargetField,d]
    field_simp [hgap t ht x hx];ring
  · exact hβc.add (hαc.div hd hdn)
  · exact (hαc.mul hF.contX).div (hd.pow 2) (hd_pow 2)
  · exact ((hαc.mul hF.contXX).div (hd.pow 2) (hd_pow 2)).add
      (((continuousOn_const.mul hαc).mul (hF.contX.pow 2)).div (hd.pow 3) (hd_pow 3))
  · exact (hβc'.add (hαc'.div hd hdn)).sub
      ((hαc.mul (hOc'.sub hF.contT)).div (hd.pow 2) (hd_pow 2))

end IGBlueprint.Lib.N3_2
