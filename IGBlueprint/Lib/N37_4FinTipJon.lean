import IGBlueprint.Lib.N37_4FinTipStp
import IGBlueprint.Lib.N60_3FinJoi

/-!
# Node 37.4: a longer part of a ray is the shorter part, continued by a piece of the ray

`fun_join`: a curve is the join of its two pieces at a cut. `cut_join`: the part of a ray up to `v` is the part up to `T`, continued by the
positions between `T` and `v`. `init_of`: the parts up to the times of an open visit are initial curves of the response.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N25_6Fin IGBlueprint.Lib.N62_7Fin
open IGBlueprint.Lib.N28_2Fin (Fine low_alive)
open IGBlueprint.Lib.N60_3Fin (cat cat_l cat_r join_fun)

variable {U C : Window} {q : Ray}

/-- An increasing continuous function from `0` to `1` is a clock. -/
theorem clk_of_mono {φ : ℝ → ℝ} (hm : MonotoneOn φ (Icc 0 1)) (hc : ContinuousOn φ (Icc 0 1)) (h0 : φ 0 = 0) (h1 : φ 1 = 1) : N62_7Fin.Clk φ := by
  refine ⟨hm, fun x hx => ⟨?_, ?_⟩, ?_⟩
  · rw [← h0]; exact hm ⟨le_rfl, zero_le_one⟩ hx hx.1
  · rw [← h1]; exact hm hx ⟨zero_le_one, le_rfl⟩ hx.2
  · have := intermediate_value_Icc zero_le_one hc
    rwa [h0, h1] at this

/-- **A curve is the join of its two pieces.** -/
theorem fun_join {F : ℝ → Sph} (hF : ContinuousOn F (Icc 0 1)) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    (Curve.ofFun fun x => F (r * x)).join (Curve.ofFun fun x => F (r + (1 - r) * x)) = Curve.ofFun F := by
  have m1 : ∀ x ∈ Icc (0 : ℝ) 1, r * x ∈ Icc (0 : ℝ) 1 := fun x hx => ⟨mul_nonneg hr.1 hx.1, by nlinarith [hr.1, hr.2, hx.1, hx.2]⟩
  have m2 : ∀ x ∈ Icc (0 : ℝ) 1, r + (1 - r) * x ∈ Icc (0 : ℝ) 1 := fun x hx =>
    ⟨by nlinarith [hr.1, hr.2, hx.1], by nlinarith [hr.1, hr.2, hx.2]⟩
  rw [join_fun (F := fun x => F (r * x)) (G := fun x => F (r + (1 - r) * x)) (hF.comp (by fun_prop) m1) (hF.comp (by fun_prop) m2) (by simp)]
  let φ : ℝ → ℝ := fun t => min (2 * r * t) r + max ((1 - r) * (2 * t - 1)) 0
  have e1 : ∀ t, t ≤ 1 / 2 → φ t = r * (2 * t) := fun t ht => by
    show min (2 * r * t) r + max ((1 - r) * (2 * t - 1)) 0 = _
    rw [min_eq_left (by nlinarith [hr.1]), max_eq_right (by nlinarith [hr.1, hr.2])]; ring
  have e2 : ∀ t, 1 / 2 ≤ t → φ t = r + (1 - r) * (2 * t - 1) := fun t ht => by
    show min (2 * r * t) r + max ((1 - r) * (2 * t - 1)) 0 = _
    rw [min_eq_right (by nlinarith [hr.1]), max_eq_left (by nlinarith [hr.1, hr.2])]
  have hm : Monotone φ := fun x y hxy => add_le_add (min_le_min (by nlinarith [hr.1]) le_rfl) (max_le_max (by nlinarith [hr.2]) le_rfl)
  refine ofFun_reparam hF (clk_of_mono (φ := φ) (hm.monotoneOn _) (by fun_prop) ?_ ?_) fun t _ => ?_
  · rw [e1 0 (by norm_num)]; ring
  · rw [e2 1 (by norm_num)]; ring
  · rcases le_or_gt t (1 / 2) with h | h
    · rw [cat_l _ _ h, e1 t h]
    · rw [cat_r _ _ h, e2 t h.le]

/-- **The part up to a later time.** -/
theorem cut_join (h : Fine U q) {o : Option ℝ} {T v : ℝ} (hv : v ∈ Alive U q) (hT : T < v) (ho : ∀ s, o = some s → s ≤ T) :
    (Ray.betweenCuts U q o T).join (Curve.ofFun fun x => pt (posAt U q (T + (v - T) * x))) = Ray.betweenCuts U q o v := by
  have hTa := low_alive hv hT.le
  have hd : 0 < v - T := by linarith
  cases o with
  | none =>
    have hF := head_cont h hv
    have hr := exp_mem hT.le
    have hr0 := Real.exp_pos (T - v)
    rw [cut_none h hv hF, cut_none h hTa (head_cont h hTa), ← fun_join hF hr]
    congr 1
    · refine N5_2.ofFun_congr fun x _ => ?_
      rw [head_scale hr0, Real.log_exp]
      congr 1; ring
    · have hpos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < Real.exp (T - v) + (1 - Real.exp (T - v)) * x := fun x hx => by nlinarith [hx.1, hr.2]
      symm
      refine ofFun_reparam (φ := fun x => (v + Real.log (Real.exp (T - v) + (1 - Real.exp (T - v)) * x) - T) / (v - T)) ?_ (clk_of_mono ?_ ?_ ?_ ?_) fun x hx => ?_
      · exact mid_cont h hv hT.le
      · intro x hx y hy hxy
        exact div_le_div_of_nonneg_right (by
          have := Real.log_le_log (hpos x hx) (show Real.exp (T - v) + (1 - Real.exp (T - v)) * x ≤ Real.exp (T - v) + (1 - Real.exp (T - v)) * y by
            nlinarith [hr.2])
          linarith) hd.le
      · exact ((continuousOn_const.add (ContinuousOn.log (by fun_prop) fun x hx => (hpos x hx).ne')).sub continuousOn_const).div_const _
      · simp
      · simp [hd.ne']
      · show pt (posAt U q (T + (v - T) * (_ / (v - T)))) = headF U q v _
        unfold headF
        rw [ite_eq_right (not_le.2 (hpos x hx)), mul_div_cancel₀ _ hd.ne']
        congr 2; ring
  | some s =>
    have hs := ho s rfl
    have h0 : 0 < v - s := by linarith
    rw [cut_some h hv (hs.trans hT.le), cut_some h hTa hs, ← fun_join (mid_cont h hv (hs.trans hT.le)) (r := (T - s) / (v - s))
      ⟨div_nonneg (by linarith) h0.le, (div_le_one h0).2 (by linarith)⟩]
    congr 1
    · refine N5_2.ofFun_congr fun x _ => ?_
      rw [mid_scale]
      congr 1; field_simp [h0.ne']; ring
    · refine N5_2.ofFun_congr fun x _ => ?_
      unfold midF
      congr 2; field_simp [h0.ne']; ring

/-- **Initial curves of the response.** -/
theorem init_of (h : Fine U q) {T : ℝ} (hT : T ∈ Ray.inFace U q C) : Bt U C q T ∈ (resp U q C).initial := by
  obtain ⟨i, hi⟩ := exists_upto h hT
  obtain ⟨h1, -⟩ := upto_ok h ⟨T, hT⟩ i
  exact ⟨i, cut_pre h h1 hi.le fun s hs => (entry_lt h hT s hs).le⟩

end IGBlueprint.Lib.N37_4Fin
