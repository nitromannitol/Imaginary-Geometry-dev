import IGBlueprint.Lib.N21_2OldBand
import IGBlueprint.Lib.GapPath

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Real NNReal ENNReal
namespace IGBlueprint.Lib.N21_2
open IGBlueprint

/-- The intact boundary flow is strictly increasing in its starting
angle. Uniform cotangent Lipschitz control excludes two old images
meeting at any finite surviving time. -/
theorem oldPoint_strict_order {e : PlaneRay} {s t : ℝ} (hst : s≤t) (hU : Continuous e.U)
    {f g : ℝ→ℝ}
    (hf : ∀ u∈Icc s t,f u+e.U u∈Ioo 0 fullTurn ∧
      HasDerivWithinAt f (Real.cot ((f u+e.U u)/2)) (Icc s t) u)
    (hg : ∀ u∈Icc s t,g u+e.U u∈Ioo 0 fullTurn ∧
      HasDerivWithinAt g (Real.cot ((g u+e.U u)/2)) (Icc s t) u)
    (hstart : f s<g s) : ∀ u∈Icc s t,f u<g u := by
  obtain ⟨a,ha,haπ,hfa⟩ := oldPoint_band hst hU hf
  obtain ⟨b,hb,hbπ,hgb⟩ := oldPoint_band hst hU hg
  let δ := min a b
  have hδ : 0<δ := lt_min ha hb
  have hδπ : δ<π := (min_le_left _ _).trans_lt haπ
  obtain ⟨K,hK⟩ : ∃ K : ℝ≥0,LipschitzOnWith K (fun y:ℝ=>Real.cot (y/2)) (Icc δ (2*π-δ)) :=
    ⟨_,IGBlueprint.Lib.GapPath.lipschitzOnWith_cot_half hδ hδπ⟩
  let D (u : ℝ) := g u-f u
  let d (u : ℝ) := Real.cot ((g u+e.U u)/2)-Real.cot ((f u+e.U u)/2)
  have hd (u : ℝ) (hu : u∈Icc s t) : HasDerivWithinAt D (d u) (Icc s t) u :=
    (hg u hu).2.sub (hf u hu).2
  have hc : ContinuousOn D (Icc s t) := fun u hu=>(hd u hu).continuousWithinAt
  have hdb (u : ℝ) (hu : u∈Icc s t) : |d u|≤K*|D u| := by
    have hi : g u+e.U u∈Icc δ (2*π-δ) := ⟨(min_le_right _ _).trans (hgb u hu).1,by
      have := (hgb u hu).2
      unfold fullTurn at this
      linarith [min_le_right a b]⟩
    have hj : f u+e.U u∈Icc δ (2*π-δ) := ⟨(min_le_left _ _).trans (hfa u hu).1,by
      have := (hfa u hu).2
      unfold fullTurn at this
      linarith [min_le_left a b]⟩
    have hh := hK.dist_le_mul _ hi _ hj
    simpa only [Real.dist_eq,add_sub_add_right_eq_sub,d,D] using hh
  let E (u : ℝ) := Real.exp (2*K*u)*D u^2
  have hE : MonotoneOn E (Icc s t) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc s t)
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul (hc.pow 2))
    · intro u hu
      rw [interior_Icc] at hu ⊢
      have hExp : HasDerivAt (fun v : ℝ=>Real.exp (2*K*v)) (Real.exp (2*K*u)*(2*K)) u := by
        convert ((hasDerivAt_id u).const_mul (2*(K:ℝ))).exp using 1 <;> simp
      exact (hExp.hasDerivWithinAt.mul (((hd u (Ioo_subset_Icc_self hu)).pow 2).mono Ioo_subset_Icc_self))
    · intro u hu
      have hu' : u∈Icc s t := by rw [interior_Icc] at hu; exact Ioo_subset_Icc_self hu
      have hab := hdb u hu'
      have hprod : -(K:ℝ)*(D u)^2≤D u*d u := by
        have hh := mul_le_mul_of_nonneg_left hab (abs_nonneg (D u))
        rw [← abs_mul] at hh
        nlinarith [neg_abs_le (D u*d u),sq_abs (D u)]
      have hp := Real.exp_pos (2*K*u)
      simp only [Nat.cast_ofNat,Nat.reduceSubDiff,pow_one,Pi.pow_apply]
      nlinarith [mul_nonneg hp.le (show 0≤(2*(K:ℝ))*D u^2+2*D u*d u by linarith)]
  intro u hu
  by_contra! hbad
  have hD0 : 0<D s := sub_pos.mpr hstart
  have hDu : D u≤0 := sub_nonpos.mpr hbad
  obtain ⟨v,hv,hv0⟩ := intermediate_value_Icc' hu.1 (hc.mono (Icc_subset_Icc le_rfl hu.2)) ⟨hDu,hD0.le⟩
  have hle := hE ⟨le_rfl,hst⟩ (Icc_subset_Icc le_rfl hu.2 hv) hv.1
  change Real.exp (2*K*s)*D s^2≤Real.exp (2*K*v)*D v^2 at hle
  rw [hv0] at hle
  simp only [zero_pow (by decide : (2:ℕ)≠0),mul_zero] at hle
  exact (not_lt_of_ge hle) (mul_pos (Real.exp_pos _) (sq_pos_of_pos hD0))

end IGBlueprint.Lib.N21_2

namespace IGBlueprint.Lib.N21_2
open IGBlueprint

theorem oldPoint_eq_of_start_eq {e : PlaneRay} {s t : ℝ} (hst : s≤t)
    {f g : ℝ→ℝ}
    (hf : ∀ u∈Icc s t,f u+e.U u∈Ioo 0 fullTurn ∧
      HasDerivWithinAt f (Real.cot ((f u+e.U u)/2)) (Icc s t) u)
    (hg : ∀ u∈Icc s t,g u+e.U u∈Ioo 0 fullTurn ∧
      HasDerivWithinAt g (Real.cot ((g u+e.U u)/2)) (Icc s t) u)
    (hstart : f s=g s) : ∀ u∈Icc s t,f u=g u := by
  let D (u : ℝ) := f u-g u
  have hd (u : ℝ) (hu : u∈Icc s t) : HasDerivWithinAt D
      (Real.cot ((f u+e.U u)/2)-Real.cot ((g u+e.U u)/2)) (Icc s t) u :=
    (hf u hu).2.sub (hg u hu).2
  have hc : ContinuousOn D (Icc s t) := fun u hu=>(hd u hu).continuousWithinAt
  have hm : AntitoneOn (fun u=>D u^2) (Icc s t) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc s t) (hc.pow 2)
    · intro u hu
      rw [interior_Icc] at hu ⊢
      exact ((hd u (Ioo_subset_Icc_self hu)).pow 2).mono Ioo_subset_Icc_self
    · intro u hu
      have hu' : u∈Icc s t := by rw [interior_Icc] at hu;exact Ioo_subset_Icc_self hu
      have h := IGBlueprint.Lib.GapContraction.cot_half_monotone (hf u hu').1 (hg u hu').1
      simp only [Nat.cast_ofNat,Nat.reduceSubDiff,pow_one,D]
      nlinarith
  intro u hu
  have h := hm ⟨le_rfl,hst⟩ hu hu.1
  change (f u-g u)^2≤(f s-g s)^2 at h
  rw [hstart,sub_self] at h
  nlinarith

theorem oldPoint_weak_order {e : PlaneRay} {s t : ℝ} (hst : s≤t) (hU : Continuous e.U)
    {f g : ℝ→ℝ}
    (hf : ∀ u∈Icc s t,f u+e.U u∈Ioo 0 fullTurn ∧
      HasDerivWithinAt f (Real.cot ((f u+e.U u)/2)) (Icc s t) u)
    (hg : ∀ u∈Icc s t,g u+e.U u∈Ioo 0 fullTurn ∧
      HasDerivWithinAt g (Real.cot ((g u+e.U u)/2)) (Icc s t) u)
    (hstart : f s≤g s) : ∀ u∈Icc s t,f u≤g u := by
  rcases hstart.lt_or_eq with h|h
  · exact fun u hu=>(oldPoint_strict_order hst hU hf hg h u hu).le
  · exact fun u hu=>(oldPoint_eq_of_start_eq hst hf hg h u hu).le

end IGBlueprint.Lib.N21_2
