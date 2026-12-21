import IGBlueprint.Lib.N28_2ClosureAngularSecants
import IGBlueprint.Lib.N28_2ClosureClockOrientation

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex

namespace IGBlueprint.Lib.N28_2
open N29_1 N27_5LogExterior

/-- Complete the charged old-circle clock at both visits, preserving
its exact orientation and all interior trace reads. -/
theorem closed_old_circle_clock {a : PlaneRay} {u s : ℝ} (hus : u<s) (e : Side)
    {x : ℝ→ℝ} (hxc : ContinuousOn x (Ioo u s))
    (hX : BijOn x (Ioo u s) (Ioo 0 fullTurn))
    (hM : StrictMonoOn x (Ioo u s)) :
    ∃ X : ℝ→ℝ,ContinuousOn X (Icc u s) ∧ StrictMonoOn X (Icc u s) ∧
      X u=0 ∧ X s=fullTurn ∧ EqOn X x (Ioo u s) := by
  obtain ⟨hl,hr⟩ := old_clock_endpoint_limits hus hX hM
  let X := extendFrom (Ioo u s) x
  have hXu : X u=0 := eq_lim_at_left_extendFrom_Ioo hus hl
  have hXs : X s=fullTurn := eq_lim_at_right_extendFrom_Ioo hus hr
  have hEq : EqOn X x (Ioo u s) := fun v hv=>extendFrom_eq (subset_closure hv) (hxc v hv).tendsto
  refine ⟨X,continuousOn_Icc_extendFrom_Ioo hxc hl hr,?_,hXu,hXs,hEq⟩
  intro v hv w hw hvw
  by_cases hvu : v=u
  · subst v
    rw [hXu]
    by_cases hws : w=s
    · rw [hws,hXs];unfold fullTurn;positivity
    · have hw' : w∈Ioo u s := ⟨hvw,lt_of_le_of_ne hw.2 hws⟩
      rw [hEq hw']
      exact (hX.mapsTo hw').1
  · have hv' : v∈Ioo u s := ⟨lt_of_le_of_ne hv.1 hvu.symm,hvw.trans_le hw.2⟩
    rw [hEq hv']
    by_cases hws : w=s
    · rw [hws,hXs];exact (hX.mapsTo hv').2
    · have hw' : w∈Ioo u s := ⟨hv'.1.trans hvw,lt_of_le_of_ne hw.2 hws⟩
      rw [hEq hw']
      exact hM hv' hw' hvw

/-- The actual lifted Jordan path and the boundary exterior log
have a single common additive logarithmic deck on the full closed
clock, with exact early and late contact values. -/
theorem closure_closed_log_read {a : PlaneRay} {u s : ℝ}
    (hg : a.geometricTo s) (hc : a.closes u s) (e : Side)
    {x : ℝ→ℝ} (hxc : ContinuousOn x (Ioo u s))
    (hX : BijOn x (Ioo u s) (Ioo 0 fullTurn)) (hM : StrictMonoOn x (Ioo u s))
    (hRead : ∀ v∈Ioo u s,pt (a.η v)=a.inv s (pt (cis (a.w s+e.sign*x v))))
    {ell : ℝ→ℂ} (hell : ContinuousOn ell (Icc u s))
    (hExp : ∀ v∈Icc u s,Complex.exp (ell v)=a.η v) :
    ∃ X : ℝ→ℝ,∃ n : ℤ,ContinuousOn X (Icc u s) ∧ StrictMonoOn X (Icc u s) ∧
      X u=0 ∧ X s=fullTurn ∧ EqOn X x (Ioo u s) ∧
      ∀ v∈Icc u s,
        ell v=(s:ℂ)+bdLog s (a.inv s) (cis (a.w s+e.sign*X v))-
          ((a.w s+e.sign*X v):ℂ)*Complex.I+(n:ℂ)*(2*Real.pi*Complex.I) := by
  obtain ⟨X,hXc,hXm,hXu,hXs,hEq⟩ := closed_old_circle_clock hc.1 e hxc hX hM
  let g := fun t : ℝ=>(s:ℂ)+bdLog s (a.inv s) (cis t)-(t:ℂ)*Complex.I
  obtain ⟨hgC,hgE,_⟩ := closure_circle_log_spec hg hc
  let f := fun v=>g (a.w s+e.sign*X v)
  have hf : ContinuousOn f (Icc u s) := hgC.comp_continuousOn (continuousOn_const.add (hXc.const_mul _))
  have he (v : ℝ) (hv : v∈Ioo u s) : Complex.exp (ell v)=Complex.exp (f v) := by
    rw [hExp v (Ioo_subset_Icc_self hv)]
    change _=Complex.exp (g (a.w s+e.sign*X v))
    rw [hEq hv,hgE,←hRead v hv]
    rfl
  have he' : EqOn (Complex.exp ∘ ell) (Complex.exp ∘ f) (Icc u s) :=
    (show EqOn (Complex.exp ∘ ell) (Complex.exp ∘ f) (Ioo u s) from he).of_subset_closure
      (Complex.continuous_exp.comp_continuousOn hell) (Complex.continuous_exp.comp_continuousOn hf)
      Ioo_subset_Icc_self (by rw [closure_Ioo hc.1.ne])
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (he' (show u∈Icc u s from ⟨le_rfl,hc.1.le⟩))
  let F := fun v=>f v+(n:ℂ)*(2*Real.pi*Complex.I)
  have hFc : ContinuousOn F (Icc u s) := hf.add continuousOn_const
  have hEF (v : ℝ) (hv : v∈Icc u s) : Complex.exp (ell v)=Complex.exp (F v) := by
    rw [F,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]
    exact he' hv
  letI : PreconnectedSpace (Icc u s) := Subtype.preconnectedSpace isPreconnected_Icc
  have hConst := Complex.isCoveringMap_exp.eq_of_comp_eq
    (continuousOn_iff_continuous_restrict.1 hell)
    (continuousOn_iff_continuous_restrict.1 hFc)
    (funext fun v=>Subtype.ext (hEF v v.2)) ⟨u,⟨le_rfl,hc.1.le⟩⟩ hn
  exact ⟨X,n,hXc,hXm,hXu,hXs,hEq,fun v hv=>congrFun hConst ⟨v,hv⟩⟩

end IGBlueprint.Lib.N28_2
