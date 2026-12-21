import IGBlueprint.Lib.N3_2ActualTargetInverse
import InteractingSLE.Spec.Supplement.GW2LaterMeas

set_option autoImplicit false
noncomputable section
open Set Topology MeasureTheory Complex
open scoped NNReal
namespace IGBlueprint.Lib.N3_2
open QuantumZipper QuantumZipper.RS InteractingSLE

/-- The inverse of the initial target-normalized frozen chart is
jointly Borel in the frozen driver's record and upper-half-plane
point. Its Möbius inverse is centered at the actual frozen tip. -/
def frozenNormalizedInverse {Y : Type} (p : ℝ) (w : ℝ≥0→Y→ℝ)
    (α : Y→ℝ) (u : ℝ≥0) (y : Y) (z : ℂ) : ℂ :=
  fwdMapInv (fun t : ℝ=>w t.toNNReal y) u (-(α y:ℂ)/(z+1))+(p:ℂ)

theorem measurable_frozenNormalizedInverse_on_H {Y : Type} [MeasurableSpace Y] {p : ℝ}
    {w : ℝ≥0→Y→ℝ} (hwm : ∀ t,Measurable (w t)) (hwc : ∀ y,Continuous (w · y))
    (hw0 : ∀ y,w 0 y=0) {α : Y→ℝ} (hαm : Measurable α) (hα : ∀ y,0<α y) (u : ℝ≥0) :
    Measurable (fun q : Y×{z : ℂ // z∈H}=>frozenNormalizedInverse p w α u q.1 q.2) := by
  let Z (a : Y×{z : ℂ // z∈H}) := -(α a.1:ℂ)/((a.2:ℂ)+1)
  have hZm : Measurable Z :=
    (Complex.continuous_ofReal.measurable.comp (hαm.comp measurable_fst)).neg.div
      ((measurable_subtype_coe.comp measurable_snd).add_const 1)
  have hZH (a : Y×{z : ℂ // z∈H}) : Z a∈H := by
    have hi : 0<(a.2:ℂ).im := a.2.2
    have hne : (a.2:ℂ)+1≠0 := by
      intro he
      have h := congrArg Complex.im he
      simp at h
      exact hi.ne' h
    have hn := Complex.normSq_pos.2 hne
    show 0<(Z a).im
    dsimp [Z]
    simp only [div_im,neg_im,ofReal_im,neg_zero,neg_re,ofReal_re,add_im,Complex.one_im,add_zero]
    have he : 0*((a.2:ℂ)+1).re/Complex.normSq ((a.2:ℂ)+1)-
        (-α a.1)*(a.2:ℂ).im/Complex.normSq ((a.2:ℂ)+1)=α a.1*(a.2:ℂ).im/Complex.normSq ((a.2:ℂ)+1) := by ring
    rw [he]
    positivity
  exact (Theorem14.GW2Later.measurable_fwdMapInv_of_continuous
    (B:=fun t (a : Y×{z : ℂ // z∈H})=>w t a.1)
    (fun t=>(hwm t).comp measurable_fst) (fun a=>hwc a.1) (fun a=>hw0 a.1)
    u.coe_nonneg hZm hZH).add_const _

/-- The inverse-chart embedding preserves the frozen record, so its
unique inverse gives a joint Borel forward normalized chart on the
genuine physical surviving domain. -/
theorem exists_borel_frozenNormalizedForward {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y]
    {p : ℝ} {w : ℝ≥0→Y→ℝ} (hwm : ∀ t,Measurable (w t)) (hwc : ∀ y,Continuous (w · y))
    (hw0 : ∀ y,w 0 y=0) {α : Y→ℝ} (hαm : Measurable α) (hα : ∀ y,0<α y) (u : ℝ≥0) :
    ∃ F : Y×ℂ→ℂ,Measurable F ∧ (∀ y,F (y,0)=0) ∧
      ∀ y z,z∈H→frozenNormalizedInverse p w α u y z≠0→
        F (y,frozenNormalizedInverse p w α u y z)=z := by
  let E (q : Y×{z : ℂ // z∈H}) := (q.1,frozenNormalizedInverse p w α u q.1 q.2)
  have hEm := measurable_fst.prodMk (measurable_frozenNormalizedInverse_on_H (p:=p) hwm hwc hw0 hαm hα u)
  have hInj : Function.Injective E := by
    rintro ⟨y,z⟩ ⟨y',z'⟩ he
    have hy : y=y' := congrArg Prod.fst he
    subst y'
    have h := congrArg Prod.snd he
    let f (v : ℂ) := -(α y:ℂ)/(v+1)
    have hfH (v : ℂ) (hv : v∈H) : f v∈H := by
      have ha : 0<v.im := hv
      have hn : v+1≠0 := by intro he;have hi:=congrArg Complex.im he;simp at hi;exact ha.ne' hi
      show 0<(-(α y:ℂ)/(v+1)).im
      simp only [div_im,neg_im,ofReal_im,neg_zero,neg_re,ofReal_re,add_im,Complex.one_im,add_zero]
      have hh := Complex.normSq_pos.2 hn
      positivity
    have he' : f z=f z' := injOn_fwdMapInv_H ((hwc y).comp Real.continuous_toNNReal)
      (by simpa using hw0 y) u.coe_nonneg (hfH z z.2) (hfH z' z'.2) (add_right_cancel h)
    apply Prod.ext rfl
    apply Subtype.ext
    have hn : (z:ℂ)+1≠0 := by intro he;have hi:=congrArg Complex.im he;simp at hi;exact (show 0<(z:ℂ).im from z.2).ne' hi
    have hn' : (z':ℂ)+1≠0 := by intro he;have hi:=congrArg Complex.im he;simp at hi;exact (show 0<(z':ℂ).im from z'.2).ne' hi
    have hαc : (α y:ℂ)≠0 := by exact_mod_cast (hα y).ne'
    dsimp [f] at he'
    field_simp [hn,hn',hαc] at he'
    linear_combination (mul_left_cancel₀ (neg_ne_zero.2 hαc) he')
  let e := hEm.measurableEmbedding hInj
  let F₀ : Y×ℂ→ℂ := Function.extend E (fun q=>(q.2:ℂ)) (fun _=>0)
  have hF₀ := e.measurable_extend (measurable_subtype_coe.comp measurable_snd) measurable_const
  let F (q : Y×ℂ) := if q.2=0 then 0 else F₀ q
  refine ⟨F,Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const) measurable_const hF₀,
    fun y=>by simp [F],?_⟩
  intro y z hz hn
  simp only [F,hn,if_false,F₀]
  exact e.injective.extend_apply _ _ (y,⟨z,hz⟩)

end IGBlueprint.Lib.N3_2
