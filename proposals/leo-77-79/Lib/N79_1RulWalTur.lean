import IGBlueprint.Lib.N79_1RulWalRay
import IGBlueprint.Lib.N29_5FinLog

/-!
# `WallStep` (step 1b of 79.1): one number of turns for both walls

`Wall.turns`: the argument `T` of the divided differences of the chart can be chosen so that it is the argument of the secants of the line below on
the right ray, and the argument of the secants of the line above, less `π`, on the left ray. The two choices are the same, since both secants from the
entrance to the exit have one argument (`sec_meet`), and since `T 0 (-x)` is `T 0 x - π` in the limit.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N79_1RulWal

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet)
open IGBlueprint.Lib.N79_1RulOrd (turn_inj)

theorem argOf_scale {t r : ℝ} (hr : 0 < r) {w : ℂ} (h : ArgOf t (w / (r : ℂ))) : ArgOf t w := by
  have h0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have h1 := N29_1.argOf_product h (N27_3Fin.argOf_arg (z := (r : ℂ)) h0)
  rwa [Complex.arg_ofReal_of_nonneg hr.le, add_zero, div_mul_cancel₀ _ h0] at h1

/-- The ordered pairs of a ray. -/
def Pairs : Set (ℝ × ℝ) := {x | 0 ≤ x.1 ∧ x.1 < x.2}

theorem pairs_conn : IsPreconnected Pairs := by
  refine Convex.isPreconnected ?_
  intro x hx y hy s t hs ht hst
  obtain ⟨hx0, hx⟩ := hx
  obtain ⟨hy0, hy⟩ := hy
  refine ⟨show 0 ≤ s * x.1 + t * y.1 by positivity, ?_⟩
  show s * x.1 + t * y.1 < s * x.2 + t * y.2
  rcases hs.eq_or_lt with rfl | hs
  · have : t = 1 := by linarith
    subst this; linarith
  · nlinarith [mul_lt_mul_of_pos_left hx hs, mul_le_mul_of_nonneg_left hy.le ht]

theorem far_near {f : ℂ → ℂ} {q : ℂ} (h : Tendsto f (cocompact ℂ ⊓ 𝓟 (closure H)) (𝓝 q)) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ w ∈ closure H, R ≤ ‖w‖ → ‖f w - q‖ < ε := by
  have h1 := h.eventually (Metric.ball_mem_nhds q hε)
  rw [eventually_inf_principal, ← Metric.cobounded_eq_cocompact] at h1
  obtain ⟨R, -, hR⟩ := (hasBasis_cobounded_norm (E := ℂ)).eventually_iff.1 h1
  exact ⟨R, fun w hw hwR => by rw [← dist_eq_norm]; exact hR hwR hw⟩

/-- **Along a large half circle around the entrance the direction to the exit does not turn.** -/
theorem half_turn {f : ℂ → ℂ} {q : ℂ} (hc : ContinuousOn f (closure H)) (hi : InjOn f (closure H))
    (h : Tendsto f (cocompact ℂ ⊓ 𝓟 (closure H)) (𝓝 q)) (hq : f 0 ≠ q) {T : ℂ → ℂ → ℝ} (hT : PairLift (closure H) f T) :
    ∃ c : ℝ, Tendsto (fun x : ℝ => T 0 x) atTop (𝓝 c) ∧ Tendsto (fun x : ℝ => T 0 (-x : ℝ) + π) atTop (𝓝 c) := by
  have hp : q - f 0 ≠ 0 := sub_ne_zero.2 hq.symm
  obtain ⟨R, hR⟩ := far_near h (norm_pos_iff.2 hp)
  let u : ℂ → ℂ := fun w => (f w - f 0) / (q - f 0)
  have hu : ∀ w ∈ closure H, R ≤ ‖w‖ → u w ∈ Complex.slitPlane := fun w hw hwR => by
    left
    have h1 : ‖u w - 1‖ < 1 := by
      have : u w - 1 = (f w - q) / (q - f 0) := by simp only [u]; field_simp; ring
      rw [this, norm_div, div_lt_one (norm_pos_iff.2 hp)]; exact hR w hw hwR
    have h2 := (Complex.abs_re_le_norm (u w - 1)).trans_lt h1
    rw [Complex.sub_re, Complex.one_re] at h2
    linarith [(abs_lt.1 h2).1]
  set R' := max R 1 with hR'
  let W : ℝ × ℝ → ℂ := fun x => (x.1 : ℂ) * Complex.exp (x.2 * Complex.I)
  have hWc : Continuous W := by fun_prop
  set S : Set (ℝ × ℝ) := Ici R' ×ˢ Icc 0 π with hS
  have hpos : ∀ x ∈ S, 0 < x.1 := fun x hx => one_pos.trans_le ((le_max_right R 1).trans hx.1)
  have hWn : ∀ x ∈ S, ‖W x‖ = x.1 := fun x hx => by
    simp only [W, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs, abs_of_pos (hpos x hx)]
  have hWC : ∀ x ∈ S, W x ∈ closure H := fun x hx => mem_cl.2 (by
    simp only [W, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    exact mul_nonneg (hpos x hx).le (Real.sin_nonneg_of_mem_Icc hx.2))
  have hW0 : ∀ x ∈ S, W x ≠ 0 := fun x hx => norm_pos_iff.1 (by rw [hWn x hx]; exact hpos x hx)
  have hWR : ∀ x ∈ S, R ≤ ‖W x‖ := fun x hx => by rw [hWn x hx]; exact (le_max_left R 1).trans hx.1
  have hfne : ∀ x ∈ S, f (W x) - f 0 ≠ 0 := fun x hx => sub_ne_zero.2 fun e => hW0 x hx (hi (hWC x hx) (mem_cl.2 le_rfl) e)
  have h0C : (0 : ℂ) ∈ closure H := mem_cl.2 le_rfl
  obtain ⟨n, hn⟩ := N29_13Fin.lift_const (S := S) (f := fun x => T 0 (W x) + x.2) (g := fun x => (u (W x)).arg + (q - f 0).arg)
    (B := fun x => f (W x) - f 0) ((convex_Ici _).prod (convex_Icc _ _)).isPreconnected ⟨(R', 0), self_mem_Ici, le_rfl, Real.pi_pos.le⟩
    ((hT.1.comp (f := fun x => ((0 : ℂ), W x)) (by fun_prop) fun x hx => ⟨h0C, hWC x hx, (hW0 x hx).symm⟩).add (by fun_prop))
    ((arg_cont (((hc.comp hWc.continuousOn hWC).sub continuousOn_const).div_const _) fun x hx => hu _ (hWC x hx) (hWR x hx)).add continuousOn_const)
    (fun x hx => by
      have h1 := (hT.2 0 h0C (W x) (hWC x hx) (hW0 x hx).symm).1
      have h2 : ArgOf x.2 (W x) := ⟨hW0 x hx, by rw [hWn x hx]; rfl⟩
      have h3 := N29_1.argOf_product h1 h2
      rwa [sub_zero, div_mul_cancel₀ _ (hW0 x hx)] at h3)
    fun x hx => by
      have h1 := N29_1.argOf_product (N27_3Fin.argOf_arg (z := u (W x)) (div_ne_zero (hfne x hx) hp)) (N27_3Fin.argOf_arg hp)
      rwa [div_mul_cancel₀ _ hp] at h1
  have key : ∀ e : ℝ, |e| = 1 → Tendsto (fun x : ℝ => (u ((e * x : ℝ) : ℂ)).arg + (q - f 0).arg + fullTurn * n) atTop
      (𝓝 ((q - f 0).arg + fullTurn * n)) := fun e he => by
    have h1 := ray_lim h he
    have h2 : Tendsto (fun x : ℝ => u ((e * x : ℝ) : ℂ)) atTop (𝓝 1) := by
      have := (h1.sub_const (f 0)).div_const (q - f 0)
      rwa [div_self hp] at this
    have h3 := (Complex.continuousAt_arg (x := 1) (Or.inl (by simp))).tendsto.comp h2
    rw [Complex.arg_one] at h3
    have h4 := (h3.add_const (q - f 0).arg).add_const (fullTurn * n)
    rwa [zero_add] at h4
  refine ⟨(q - f 0).arg + fullTurn * n, (key 1 (by simp)).congr' ?_, (key (-1) (by simp)).congr' ?_⟩
  · filter_upwards [eventually_ge_atTop R'] with x hx
    have h1 := hn (x, 0) ⟨hx, le_rfl, Real.pi_pos.le⟩
    have h2 : W (x, 0) = x := by simp [W]
    simp only [h2, add_zero] at h1
    rw [h1, one_mul]
  · filter_upwards [eventually_ge_atTop R'] with x hx
    have h1 := hn (x, π) ⟨hx, Real.pi_pos.le, le_rfl⟩
    have h2 : W (x, π) = ((-x : ℝ) : ℂ) := by simp [W, Complex.exp_pi_mul_I]
    simp only [h2] at h1
    rw [h1, neg_one_mul]

theorem pairLift_turn {U : Set ℂ} {f : ℂ → ℂ} {T : ℂ → ℂ → ℝ} (h : PairLift U f T) (k : ℤ) :
    PairLift U f fun z w => T z w + fullTurn * k := by
  refine ⟨h.1.add continuousOn_const, fun z hz w hw hne => ⟨?_, by show T z w + _ = T w z + _; rw [(h.2 z hz w hw hne).2]⟩⟩
  show ArgOf (T z w + fullTurn * k) _
  convert N27_3Fin.argOf_add_turn (h.2 z hz w hw hne).1 k using 1
  unfold fullTurn; ring

variable {f : ℂ → ℂ} {F K : ℝ → ℂ} {a a' b b' : ℝ}

/-- **One turn for both walls.** -/
theorem Wall.turns (h : Wall f F K a a' b b') (hf : DifferentiableOn ℂ f H) (hd : ∀ s ≤ a, ∀ v, b' ≤ v → F s ≠ K v) :
    ∃ (T : ℂ → ℂ → ℝ) (τ σ : ℝ → ℝ), PairLift (closure H) f T ∧
      Runs (fun x : ℝ => f ((1 * x : ℝ) : ℂ)) F a a' τ ∧ Runs (fun x : ℝ => f ((-1 * x : ℝ) : ℂ)) K b b' σ ∧
      (∀ x y : ℝ, 0 ≤ x → x < y → logSecants univ F (τ x) (τ y) = T x y) ∧
      ∀ x y : ℝ, 0 ≤ x → x < y → logSecants univ K (σ x) (σ y) = T ((-x : ℝ) : ℂ) ((-y : ℝ) : ℂ) + π := by
  obtain ⟨T, hT⟩ := N29_5Fin.exists_pairLift (convex_halfSpace_im_gt 0) (isOpen_lt continuous_const Complex.continuous_im)
    ⟨Complex.I, by simp⟩ subset_closure Subset.rfl hf h.cont h.inj
  obtain ⟨τ, σ, hτ, hσ⟩ := h.split hT
  have ncast : ∀ {x y : ℝ}, x ≠ y → (x : ℂ) ≠ y := fun hne e => hne (Complex.ofReal_injective e)
  have cτ : ∀ x, 0 ≤ x → F (τ x) = f x := fun x hx => by have := hτ.eq x hx; rwa [one_mul] at this
  have cσ : ∀ x, 0 ≤ x → K (σ x) = f ((-x : ℝ) : ℂ) := fun x hx => by have := hσ.eq x hx; rwa [neg_one_mul] at this
  have fst0 : ∀ x ∈ Pairs, x.1 ∈ Ici (0:ℝ) := fun x hx => hx.1
  have snd0 : ∀ x ∈ Pairs, x.2 ∈ Ici (0:ℝ) := fun x hx => hx.1.trans hx.2.le
  have hP : (((0:ℝ), (1:ℝ)) : ℝ × ℝ) ∈ Pairs := ⟨le_rfl, one_pos⟩
  obtain ⟨k, hk⟩ := N29_13Fin.lift_const (S := Pairs) (f := fun x => logSecants univ F (τ x.1) (τ x.2)) (g := fun x => T (x.1 : ℂ) (x.2 : ℂ))
    (B := fun x => F (τ x.2) - F (τ x.1)) pairs_conn ⟨_, hP⟩
    (sec_cont h.pF (hτ.cont.comp continuousOn_fst fst0) (hτ.cont.comp continuousOn_snd snd0) fun x hx => hτ.mono (fst0 x hx) (snd0 x hx) hx.2)
    (hT.1.comp (f := fun x : ℝ × ℝ => ((x.1 : ℂ), (x.2 : ℂ))) (by fun_prop) fun x hx => ⟨real_cl _, real_cl _, ncast hx.2.ne⟩)
    (fun x hx => sec_arg h.pF (hτ.mono (fst0 x hx) (snd0 x hx) hx.2)) fun x hx => by
      have h1 := (hT.2 _ (real_cl x.1) _ (real_cl x.2) (ncast hx.2.ne)).1
      rw [cτ _ (fst0 x hx), cτ _ (snd0 x hx)]
      rw [← Complex.ofReal_sub] at h1
      exact argOf_scale (sub_pos.2 hx.2) h1
  obtain ⟨m, hm⟩ := N29_13Fin.lift_const (S := Pairs) (f := fun x => logSecants univ K (σ x.1) (σ x.2))
    (g := fun x => T ((-x.1 : ℝ) : ℂ) ((-x.2 : ℝ) : ℂ) + π)
    (B := fun x => K (σ x.2) - K (σ x.1)) pairs_conn ⟨_, hP⟩
    (sec_cont h.pK (hσ.cont.comp continuousOn_fst fst0) (hσ.cont.comp continuousOn_snd snd0) fun x hx => hσ.mono (fst0 x hx) (snd0 x hx) hx.2)
    ((hT.1.comp (f := fun x : ℝ × ℝ => (((-x.1 : ℝ) : ℂ), ((-x.2 : ℝ) : ℂ))) (by fun_prop) fun x hx =>
      ⟨real_cl _, real_cl _, ncast (neg_injective.ne hx.2.ne)⟩).add continuousOn_const)
    (fun x hx => sec_arg h.pK (hσ.mono (fst0 x hx) (snd0 x hx) hx.2)) fun x hx => by
      have h1 := (hT.2 _ (real_cl (-x.1)) _ (real_cl (-x.2)) (ncast (neg_injective.ne hx.2.ne))).1
      rw [cσ _ (fst0 x hx), cσ _ (snd0 x hx)]
      have h2 := N29_1.argOf_product h1 (N27_3Fin.argOf_arg (z := (-1 : ℂ)) (by norm_num))
      rw [Complex.arg_neg_one] at h2
      refine argOf_scale (sub_pos.2 hx.2) ?_
      convert h2 using 1
      have h3 : (x.2 : ℂ) - x.1 ≠ 0 := sub_ne_zero.2 (ncast hx.2.ne')
      have h4 : (-(x.2 : ℂ)) - -(x.1 : ℂ) ≠ 0 := by rw [neg_sub_neg, ← neg_sub]; exact neg_ne_zero.2 h3
      push_cast
      field_simp
      ring
  have hq : f 0 ≠ F a' := by rw [h.zF]; exact fun e => h.haa.ne (h.pF.inj e)
  obtain ⟨c, h1, h2⟩ := half_turn h.cont h.inj h.lim hq hT
  have h3 : Tendsto (fun x => logSecants univ F a (τ x)) atTop (𝓝 (logSecants univ F a a')) :=
    ((sec_cont h.pF (S := Ioi a) continuousOn_const continuousOn_id fun x hx => hx).continuousAt (Ioi_mem_nhds h.haa)).tendsto.comp hτ.top
  have h4 : Tendsto (fun x => logSecants univ K b (σ x)) atTop (𝓝 (logSecants univ K b b')) :=
    ((sec_cont h.pK (S := Ioi b) continuousOn_const continuousOn_id fun x hx => hx).continuousAt (Ioi_mem_nhds h.hbb)).tendsto.comp hσ.top
  have h5 : logSecants univ F a a' = c + fullTurn * k := by
    refine tendsto_nhds_unique h3 ((h1.add_const (fullTurn * (k:ℝ))).congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with x hx
    have := hk (0, x) ⟨le_rfl, hx⟩
    simp only [hτ.zero, Complex.ofReal_zero] at this
    exact this.symm
  have h6 : logSecants univ K b b' = c + fullTurn * m := by
    refine tendsto_nhds_unique h4 ((h2.add_const (fullTurn * (m:ℝ))).congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with x hx
    have := hm (0, x) ⟨le_rfl, hx⟩
    simp only [hσ.zero, neg_zero, Complex.ofReal_zero] at this
    exact this.symm
  have h7 := sec_meet h.pF h.pK h.haa h.hbb (h.zF.symm.trans h.zK) h.top hd
  have hkm : m = k := turn_inj (by linarith)
  refine ⟨fun z w => T z w + fullTurn * k, τ, σ, pairLift_turn hT k, hτ, hσ, fun x y hx hxy => hk (x, y) ⟨hx, hxy⟩,
    fun x y hx hxy => ?_⟩
  have := hm (x, y) ⟨hx, hxy⟩
  simp only [hkm] at this
  rw [this]; ring

end IGBlueprint.Lib.N79_1RulWal
