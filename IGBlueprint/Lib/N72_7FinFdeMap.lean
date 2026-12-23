import IGBlueprint.Lib.CurveMapCongr
import IGBlueprint.Lib.N72_7FinFdeWrd
import IGBlueprint.Lib.N62_5FinVie
import IGBlueprint.Lib.N47_2FinLawAct
import IGBlueprint.Lib.N63_6FinCut
import IGBlueprint.Lib.N62_7FinGeo
import IGBlueprint.Lib.N59_1FinTrkLin

/-!
# Node 72.7, `TurnStep`, the deterministic parts: the change of chart `mv e κ`

`mv e κ` is a homeomorphism of the sphere which preserves the closed half-plane (`mv_cont`, `mv_inj`, `mv_half`); on the line it is `mr e κ` (`mv_real`).
`mv_shift`: the change of chart at a new root. `line_mv`: segments go to segments. `tf_shift`: the field at a new root.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Fot.Tu.Fde

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin (Conf)

variable {k e κ y : ℝ}

/-! ### The map of the sphere -/

theorem mv_pt (e κ : ℝ) (z : ℂ) (h : (e : ℂ) + κ * z ≠ 0) : mv e κ (pt z) = pt (e * (κ * z) / (e + κ * z)) := by
  show targetMap e (pt ((κ : ℂ) * z)) = _
  exact ite_eq_right fun h' => h (by rw [h']; ring)

theorem mv_sing (e κ : ℝ) (z : ℂ) (h : (e : ℂ) + κ * z = 0) : mv e κ (pt z) = pole := by
  show targetMap e (pt ((κ : ℂ) * z)) = _
  exact ite_eq_left (by linear_combination h)

theorem mv_pole (e κ : ℝ) : mv e κ pole = realPt e := rfl

theorem mv_real {x : ℝ} (h : e + κ * x ≠ 0) : mv e κ (realPt x) = realPt (mr e κ x) := by
  have h' : (e : ℂ) + κ * (x : ℂ) ≠ 0 := by exact_mod_cast h
  refine (mv_pt e κ x h').trans (congrArg pt ?_)
  unfold mr; push_cast; rfl

theorem mv_cont (he : 0 < e) (hκ : 0 < κ) : Continuous (mv e κ) :=
  (N33_1Fin.continuous_targetMap he.ne').comp (N61_1.continuous_dilation hκ.ne')

theorem dil_inj (hκ : 0 < κ) : Function.Injective (dilation κ) := by
  have h : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
  intro a b hab
  induction a using OnePoint.rec with
  | infty => induction b using OnePoint.rec with
    | infty => rfl
    | coe w => exact absurd hab (OnePoint.infty_ne_coe _)
  | coe z => induction b using OnePoint.rec with
    | infty => exact absurd hab (OnePoint.coe_ne_infty _)
    | coe w =>
      have h1 : (κ : ℂ) * z = κ * w := OnePoint.coe_injective hab
      exact congrArg _ (mul_left_cancel₀ h h1)

theorem target_inj (he : e ≠ 0) : Function.Injective (targetMap e) := (N33_1FinBd.mob_target he).bij.injective

theorem mv_inj (he : 0 < e) (hκ : 0 < κ) : Function.Injective (mv e κ) := (target_inj he.ne').comp (dil_inj hκ)

theorem mv_H (he : 0 < e) (hκ : 0 < κ) {z : ℂ} (hz : z ∈ H) : localCoord (targetMap e) ((κ : ℂ) * z) ∈ H ∧ mv e κ (pt z) = pt (localCoord (targetMap e) ((κ : ℂ) * z)) := by
  have h1 := (N47_2FinLaw.conf_dil hκ).maps hz
  refine ⟨(N62_5Fin.conf_coord he.ne').1.maps h1, ?_⟩
  rw [N33_1FinBd.coord_target h1]
  exact mv_pt e κ z (N33_1FinBd.add_ne h1)

theorem mv_half (he : 0 < e) (hκ : 0 < κ) : MapsTo (mv e κ) (closure half) (closure half) := by
  refine MapsTo.closure_of_continuousOn ?_ (mv_cont he hκ).continuousOn
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨_, (mv_H he hκ hz).1, (mv_H he hκ hz).2.symm⟩

/-! ### A new root -/

/-- The new root in the other chart. -/
def rt (e κ y : ℝ) : ℝ := e * y / (κ * (e - y))

theorem kn (he : 0 < e) (hκ : 0 < κ) (hy : y < e) : 0 < κ * (e - y) ^ 2 / e ^ 2 := by
  have : 0 < e - y := by linarith
  positivity

theorem den_shift (he : 0 < e) (hκ : 0 < κ) (hy : y < e) (x : ℝ) :
    e + κ * (x + rt e κ y) = (e ^ 2 / (e - y) ^ 2) * ((e - y) + κ * (e - y) ^ 2 / e ^ 2 * x) := by
  have h : 0 < e - y := by linarith
  unfold rt; field_simp; ring

theorem mr_shift (he : 0 < e) (hκ : 0 < κ) (hy : y < e) {x : ℝ} (hx : (e - y) + κ * (e - y) ^ 2 / e ^ 2 * x ≠ 0) :
    mr e κ (x + rt e κ y) = mr (e - y) (κ * (e - y) ^ 2 / e ^ 2) x + y := by
  have h : 0 < e - y := by linarith
  have h1 := den_shift he hκ hy x
  have h2 : e + κ * (x + rt e κ y) ≠ 0 := by rw [h1]; exact mul_ne_zero (by positivity) hx
  have h3 := (inv_mr he hκ h2).1
  have h4 := (inv_mr h (kn he hκ hy) hx).1
  have h5 : e - mr e κ (x + rt e κ y) = (e - y) - mr (e - y) (κ * (e - y) ^ 2 / e ^ 2) x := by
    rw [h3, h4, h1]; field_simp
  linarith

theorem mv_shift (he : 0 < e) (hκ : 0 < κ) (hy : y < e) :
    mv e κ ∘ translate ((rt e κ y : ℝ) : ℂ) = translate (y : ℂ) ∘ mv (e - y) (κ * (e - y) ^ 2 / e ^ 2) := by
  have h : 0 < e - y := by linarith
  have c1 : (e : ℂ) ≠ 0 := by exact_mod_cast he.ne'
  have c2 : (e : ℂ) - y ≠ 0 := by exact_mod_cast h.ne'
  have c3 : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
  funext p
  induction p using OnePoint.rec with
  | infty =>
    show realPt e = translate (y : ℂ) (realPt (e - y))
    rw [N7_3Fin.translate_realPt]; congr 1; ring
  | coe z =>
    show mv e κ (pt (z + ((rt e κ y : ℝ) : ℂ))) = translate (y : ℂ) (mv (e - y) (κ * (e - y) ^ 2 / e ^ 2) (pt z))
    have h1 : (e : ℂ) + κ * (z + ((rt e κ y : ℝ) : ℂ)) = (e ^ 2 / (e - y) ^ 2) * (((e - y : ℝ) : ℂ) + ((κ * (e - y) ^ 2 / e ^ 2 : ℝ) : ℂ) * z) := by
      unfold rt; push_cast; field_simp; ring
    have h2 : ((e : ℂ) ^ 2 / (e - y) ^ 2) ≠ 0 := div_ne_zero (pow_ne_zero 2 c1) (pow_ne_zero 2 c2)
    by_cases h0 : ((e - y : ℝ) : ℂ) + ((κ * (e - y) ^ 2 / e ^ 2 : ℝ) : ℂ) * z = 0
    · rw [mv_sing _ _ _ h0, mv_sing _ _ _ (by rw [h1, h0, mul_zero])]; rfl
    · have h3 : (e : ℂ) + κ * (z + ((rt e κ y : ℝ) : ℂ)) ≠ 0 := by rw [h1]; exact mul_ne_zero h2 h0
      rw [mv_pt _ _ _ h0, mv_pt _ _ _ h3]
      show pt _ = pt (_ + (y : ℂ))
      congr 1
      have h4 : (e : ℂ) * (κ * (z + ((rt e κ y : ℝ) : ℂ))) / (e + κ * (z + ((rt e κ y : ℝ) : ℂ))) = e - e ^ 2 / (e + κ * (z + ((rt e κ y : ℝ) : ℂ))) := by
        field_simp; ring
      have h5 : ((e - y : ℝ) : ℂ) * (((κ * (e - y) ^ 2 / e ^ 2 : ℝ) : ℂ) * z) / (((e - y : ℝ) : ℂ) + ((κ * (e - y) ^ 2 / e ^ 2 : ℝ) : ℂ) * z) =
          ((e - y : ℝ) : ℂ) - ((e - y : ℝ) : ℂ) ^ 2 / (((e - y : ℝ) : ℂ) + ((κ * (e - y) ^ 2 / e ^ 2 : ℝ) : ℂ) * z) := by
        rw [eq_sub_iff_add_eq, ← add_div, div_eq_iff h0]; ring
      rw [h4, h5, h1]
      generalize ((e - y : ℝ) : ℂ) + ((κ * (e - y) ^ 2 / e ^ 2 : ℝ) : ℂ) * z = D at h0
      push_cast
      field_simp
      ring

/-! ### Segments -/

theorem mr_rt (he : 0 < e) (hκ : 0 < κ) (hy : y < e) : 0 < e + κ * rt e κ y ∧ mr e κ (rt e κ y) = y := by
  have h := mr_inv he hκ hy.ne
  refine ⟨?_, h.2⟩
  have h1 := den_shift he hκ hy 0
  rw [zero_add, mul_zero, add_zero] at h1
  rw [h1]
  have : 0 < e - y := by linarith
  positivity

theorem mr_zero (e κ : ℝ) : mr e κ 0 = 0 := by unfold mr; simp

theorem mr_strict (he : 0 < e) (hκ : 0 < κ) : StrictMonoOn (mr e κ) {x | 0 < e + κ * x} := by
  intro a ha b hb hab
  have ha' : 0 < e + κ * a := ha
  have hb' : 0 < e + κ * b := hb
  have h1 := (inv_mr he hκ ha'.ne').1
  have h2 := (inv_mr he hκ hb'.ne').1
  have h3 : e ^ 2 / (e + κ * b) < e ^ 2 / (e + κ * a) := div_lt_div_of_pos_left (by positivity) ha' (by nlinarith)
  linarith

theorem line_mv (he : 0 < e) (hκ : 0 < κ) {x₁ x₂ : ℝ} (h1 : 0 < e + κ * x₁) (h2 : 0 < e + κ * x₂) :
    (linePiece x₁ x₂).map (mv e κ) = linePiece (mr e κ x₁) (mr e κ x₂) := by
  have hc := (mv_cont he hκ).continuousOn (s := (linePiece x₁ x₂).trace)
  by_cases h0 : x₁ = x₂
  · subst h0
    have e1 : ∀ x : ℝ, linePiece x x = Curve.const (realPt x) := fun x => by
      unfold linePiece Curve.const; congr 1; funext t; rw [sub_self, mul_zero, add_zero]
    rw [e1, e1, ← mv_real h1.ne', CurveMapCongr.map_congr (f' := fun _ => mv e κ (realPt x₁))]
    · rfl
    · intro z hz
      rw [DefectA06.trace_const] at hz
      rw [mem_singleton_iff.1 hz]
  have hs := mr_strict he hκ
  have hne : mr e κ x₁ ≠ mr e κ x₂ := fun h => h0 (hs.injOn h1 h2 h)
  obtain ⟨f1, f2, f3⟩ := N7_4Fin.map_facts' hc
  have hdom : ∀ x ∈ uIcc x₁ x₂, 0 < e + κ * x := fun x hx => by
    rcases le_total x₁ x₂ with h | h
    · rw [uIcc_of_le h] at hx; nlinarith [hx.1]
    · rw [uIcc_of_ge h] at hx; nlinarith [hx.1]
  have hcon : ContinuousOn (mr e κ) (uIcc x₁ x₂) := fun x hx => (mr_cont (hdom x hx).ne').continuousWithinAt
  have himg : mr e κ '' uIcc x₁ x₂ = uIcc (mr e κ x₁) (mr e κ x₂) := by
    refine Subset.antisymm ?_ (intermediate_value_uIcc hcon)
    rintro _ ⟨x, hx, rfl⟩
    have hm : MonotoneOn (mr e κ) (uIcc x₁ x₂) := (hs.mono fun x hx => hdom x hx).monotoneOn
    rcases le_total x₁ x₂ with h | h
    · have h3 := hm left_mem_uIcc right_mem_uIcc h
      rw [uIcc_of_le h] at hm hx
      rw [uIcc_of_le h3]
      exact ⟨hm (left_mem_Icc.2 h) hx hx.1, hm hx (right_mem_Icc.2 h) hx.2⟩
    · have h3 := hm right_mem_uIcc left_mem_uIcc h
      rw [uIcc_of_ge h] at hm hx
      rw [uIcc_of_ge h3]
      exact ⟨hm (left_mem_Icc.2 h) hx hx.1, hm hx (right_mem_Icc.2 h) hx.2⟩
  have hls := N59_1Fin.line_simple h0
  have hls' := N59_1Fin.line_simple hne
  have hfin : ∀ a b : ℝ, (linePiece a b).finish = realPt b := fun a b => by
    obtain ⟨q, hq, hqu⟩ := N43_3Fin.line_eq a b
    rw [hq, N4_3Rep.finish_ofRaw, hqu]
    congr 1; show a + 1 * (b - a) = b; ring
  refine N9_4Fin.simple_eq (N7_4Fin.simple_map' hls.1 hc (mv_inj he hκ).injOn) hls'.1 ?_ ?_ ?_
  · rw [f3, N62_7Fin.Slit.line_trace, N62_7Fin.Slit.line_trace, ← himg, image_image, image_image]
    exact image_congr fun x hx => mv_real (hdom x hx).ne'
  · rw [hls'.2, ← mv_real h1.ne', ← hls.2]; exact f1
  · rw [hfin, ← mv_real h2.ne', ← hfin x₁ x₂]; exact f2

/-! ### The field -/

theorem conf_tf (he : 0 < e) (hκ : 0 < κ) : Conf fun z : ℂ => localCoord (targetMap e) ((κ : ℂ) * z) :=
  have hf := (N62_5Fin.conf_coord he.ne').1
  have hg := N47_2FinLaw.conf_dil hκ
  ⟨hf.hol.comp hg.hol hg.maps, hf.inj.comp hg.inj hg.maps, hf.maps.comp hg.maps⟩

theorem cont_tf (hκ : 0 < κ) : ContinuousOn (fun z : ℂ => -chi k * targetArgument e ((κ : ℂ) * z)) H :=
  continuousOn_const.mul (N33_1FinBd.cont_targetArgument.comp (N47_2FinLaw.conf_dil hκ).hol.continuousOn (N47_2FinLaw.conf_dil hκ).maps)

theorem tf_shift (he : 0 < e) (hκ : 0 < κ) (hy : y < e) (h : HField) :
    pullAdd hWin (fun z => z + ((rt e κ y : ℝ) : ℂ)) (fun _ => 0) (tf e κ k h) =
      tf (e - y) (κ * (e - y) ^ 2 / e ^ 2) k (pullAdd hWin (fun z => z + (y : ℂ)) (fun _ => 0) h) := by
  have he' : 0 < e - y := by linarith
  have hκ' := kn he hκ hy
  unfold tf coordField
  rw [(conf_tf he hκ).pullAdd_comp (N42_1Fin.conf_shift _) (cont_tf hκ) continuousOn_const,
    (N42_1Fin.conf_shift y).pullAdd_comp (conf_tf he' hκ') continuousOn_const (cont_tf hκ')]
  refine N42_1Fin.pullAdd_congr (fun z hz => ?_) (fun z hz => ?_) h
  · have h1 : z + ((rt e κ y : ℝ) : ℂ) ∈ H := (N42_1Fin.conf_shift _).maps hz
    have h2 := congrFun (mv_shift he hκ hy) (pt z)
    have h3 := (mv_H he hκ h1).2
    have h4 := (mv_H he' hκ' hz).2
    refine OnePoint.coe_injective (h3.symm.trans (h2.trans ?_))
    show translate (y : ℂ) (mv _ _ (pt z)) = _
    rw [h4]; rfl
  · show -chi k * targetArgument e (κ * (z + ((rt e κ y : ℝ) : ℂ))) + 0 = 0 + -chi k * targetArgument (e - y) (((κ * (e - y) ^ 2 / e ^ 2 : ℝ) : ℂ) * z)
    rw [add_zero, zero_add]
    unfold targetArgument
    rw [ite_eq_right (not_lt.2 he.le), ite_eq_right (not_lt.2 he'.le)]
    have c1 : (e : ℂ) ≠ 0 := by exact_mod_cast he.ne'
    have c2 : (e : ℂ) - y ≠ 0 := by exact_mod_cast he'.ne'
    have c3 : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
    have h1 : (κ : ℂ) * (z + ((rt e κ y : ℝ) : ℂ)) + e = ((e ^ 2 / (e - y) ^ 2 : ℝ) : ℂ) * (((κ * (e - y) ^ 2 / e ^ 2 : ℝ) : ℂ) * z + ((e - y : ℝ) : ℂ)) := by
      unfold rt; push_cast; field_simp; ring
    rw [h1, Complex.arg_real_mul _ (by positivity)]

end IGBlueprint.Lib.N72_7Fin.Fot.Tu.Fde
