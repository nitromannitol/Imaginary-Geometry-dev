import IGBlueprint.Lib.N43_3FinRstMap
import IGBlueprint.Lib.N29_8FinZeta

/-!
# Node 43.3, the restart: arguments of secants of the slit chart

`F` is a univalent map near the identity of the half-plane into itself, `Λ` the argument of its secants.
`sec_end`: the secants from a real point with a real image. `outer`: where `F` is real it is increasing and the argument of the
derivative tends to `0`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N43_3Fin.Rst

open IGBlueprint IGBlueprint.Lib InteractingSLE IGBlueprint.Lib.N29_7Fin
open IGBlueprint.Lib.N29_8Fin (NearId SecArg Tq Edge exists_edge)
local notation "QH" => QuantumZipper.H

variable {F : ℂ → ℂ} {Λ : ℂ × ℂ → ℝ} {τ : ℂ → ℝ}

theorem closure_subset {S : Set ℂ} (h : ∀ y ∈ S, 0 ≤ y.im) (h' : QH ⊆ S) : IsPreconnected S :=
  N29_7Fin.convex_H.isPreconnected.subset_closure h' fun y hy => H_mem_closure (h y hy)

theorem Tq_symm {p : ℂ × ℂ} (h : p ∈ Tq F) : p.swap ∈ Tq F := by
  rcases h with h | h
  · exact Or.inl ⟨h.2, h.1⟩
  · exact Or.inr ⟨h.2.1, h.1, h.2.2.symm⟩

theorem Tq_pre : IsPreconnected (Tq F) := by
  refine (N29_7Fin.convex_H.prod N29_7Fin.convex_H).isPreconnected.subset_closure (fun p hp => Or.inl hp) ?_
  rintro p (hp | hp)
  · exact subset_closure hp
  · rw [closure_prod_eq]; exact ⟨H_mem_closure hp.1, H_mem_closure hp.2.1⟩

/-- A high point of the half-plane. -/
theorem high_mem {R : ℝ} (hR : 0 < R) : ((R : ℂ) * I) ∈ QH ∧ ((R : ℂ) * I).im = R := by
  have : ((R : ℂ) * I).im = R := by simp
  exact ⟨show 0 < ((R : ℂ) * I).im by rw [this]; exact hR, this⟩

theorem sec_symm (hΛ : SecArg F Λ) {u v : ℂ} (h : (u, v) ∈ Tq F) : Λ (u, v) = Λ (v, u) := by
  have hc : ContinuousOn (fun p : ℂ × ℂ => Λ p.swap) (Tq F) := hΛ.cont.comp continuous_swap.continuousOn fun p hp => Tq_symm hp
  obtain ⟨j, hj⟩ := arg_const Tq_pre hΛ.cont hc (z := fun p => dslope F p.1 p.2) hΛ.arg (fun p hp => by
    have := hΛ.arg p.swap (Tq_symm hp)
    rwa [Prod.fst_swap, Prod.snd_swap, N29_5Fin.dslope_symm] at this)
  obtain ⟨R, hR, h1⟩ := hΛ.high
  obtain ⟨hm, hi⟩ := high_mem hR
  have h2 := hj ((R : ℂ) * I, (R : ℂ) * I) (Or.inl ⟨hm, hm⟩)
  have hj0 : (j : ℝ) * (2 * π) = 0 := by
    simp only [Prod.swap_prod_mk] at h2; linarith
  have h3 := hj _ h
  rw [hj0, add_zero] at h3
  exact h3

/-- **The diagonal** is the argument of the derivative. -/
theorem diag_eq (hΛ : SecArg F Λ) (hτ : Lift IGBlueprint.H F τ) (h0 : Tendsto τ (cocompact ℂ ⊓ 𝓟 IGBlueprint.H) (𝓝 0)) :
    ∀ y ∈ QH, Λ (y, y) = τ y := by
  obtain ⟨j, hj⟩ := arg_const N29_7Fin.convex_H.isPreconnected (x := fun y => Λ (y, y)) (y := τ) (z := deriv F)
    (hΛ.cont.comp (f := fun y : ℂ => (y, y)) (by fun_prop) fun y hy => Or.inl ⟨hy, hy⟩) hτ.1
    (fun y hy => by have := hΛ.arg (y, y) (Or.inl ⟨hy, hy⟩); rwa [dslope_same] at this) hτ.2
  obtain ⟨R, hR, h1⟩ := hΛ.high
  have h2 : Tendsto (fun T : ℝ => (T : ℂ) * I) atTop (cocompact ℂ ⊓ 𝓟 IGBlueprint.H) := by
    refine tendsto_inf.2 ⟨?_, tendsto_principal.2 ?_⟩
    · rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
      refine tendsto_abs_atTop_atTop.congr fun T => ?_
      simp
    · filter_upwards [eventually_gt_atTop 0] with T hT using (high_mem hT).1
  have h3 : ∀ᶠ T : ℝ in atTop, |τ ((T : ℂ) * I)| < 1 := by
    have := (h0.comp h2).abs
    rw [abs_zero] at this
    exact this.eventually (gt_mem_nhds one_pos)
  obtain ⟨T, h4, h5, h6⟩ := (h3.and ((eventually_ge_atTop R).and (eventually_gt_atTop 0))).exists
  obtain ⟨hm, hi⟩ := high_mem h6
  have h7 := h1 _ _ (by rw [hi]; exact h5) (by rw [hi]; exact h5 : R ≤ ((T : ℂ) * I).im)
  have h8 := eq_of_near_turn (hj _ hm) (by
    rw [abs_lt] at h4 h7 ⊢
    constructor <;> linarith [Real.pi_gt_three, h4.1, h4.2, h7.1, h7.2])
  intro y hy
  have h9 := hj _ hm
  have h10 : (j : ℝ) * (2 * π) = 0 := by linarith
  rw [hj y hy, h10, add_zero]

/-- **The secants from a real point with a real image.** -/
theorem sec_end (hF : NearId F) (hm : MapsTo F QH QH) (hΛ : SecArg F Λ) {u : ℝ} (hu : (F u).im = 0) {y : ℂ} (hy : 0 ≤ y.im)
    (hne : F y ≠ F u) : Λ ((u : ℂ), y) = (F y - F u).arg - (y - u).arg := by
  set S : Set ℂ := {v | 0 ≤ v.im ∧ F v ≠ F u} with hS
  have hFc : ∀ v : ℂ, 0 ≤ v.im → 0 ≤ (F v).im := fun v hv => by
    have : (𝓝[QH] v).NeBot := nhds_H_neBot hv
    have h1 : Tendsto F (𝓝[QH] v) (𝓝 (F v)) := (hF.cont v hv).mono_left (nhdsWithin_mono v fun w (hw : 0 < w.im) => le_of_lt hw)
    exact ge_of_tendsto ((Complex.continuous_im.tendsto _).comp h1) (by
      filter_upwards [self_mem_nhdsWithin] with w hw using le_of_lt (hm hw))
  have hHS : QH ⊆ S := fun v hv => ⟨le_of_lt hv, fun h => by
    have h1 : 0 < (F v).im := hm hv
    rw [h, hu] at h1; exact lt_irrefl _ h1⟩
  have hTq : ∀ v ∈ S, ((u : ℂ), v) ∈ Tq F := fun v hv => Or.inr ⟨by simp, hv.1, hv.2.symm⟩
  have hvu : ∀ v ∈ S, v ≠ u := fun v hv h => hv.2 (by rw [h])
  have h1 : ∀ v ∈ S, F v - F u ∈ {z : ℂ | 0 ≤ z.im ∧ z ≠ 0} := fun v hv =>
    ⟨by rw [Complex.sub_im, hu, sub_zero]; exact hFc v hv.1, sub_ne_zero.2 hv.2⟩
  have h2 : ∀ v ∈ S, v - u ∈ {z : ℂ | 0 ≤ z.im ∧ z ≠ 0} := fun v hv =>
    ⟨by rw [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact hv.1, sub_ne_zero.2 (hvu v hv)⟩
  obtain ⟨j, hj⟩ := arg_const (closure_subset (fun v hv => hv.1) hHS) (x := fun v => Λ ((u : ℂ), v))
    (y := fun v => (F v - F u).arg - (v - u).arg) (z := fun v => dslope F u v)
    (hΛ.cont.comp (f := fun v : ℂ => ((u : ℂ), v)) (by fun_prop) hTq)
    ((contOn_arg.comp ((hF.cont.mono fun v hv => hv.1).sub continuousOn_const) h1).sub
      (contOn_arg.comp (f := fun v : ℂ => v - u) (by fun_prop) h2))
    (fun v hv => hΛ.arg _ (hTq v hv)) (fun v hv => by
      rw [dslope_of_ne _ (hvu v hv), slope_def_field]
      exact argOf_div (argOf_principal (h1 v hv).2) (argOf_principal (h2 v hv).2))
  obtain ⟨R, hR⟩ := hΛ.norm u (by simp)
  have hR1 : 0 < max R 1 := lt_max_of_lt_right one_pos
  obtain ⟨hw, hwi⟩ := high_mem hR1
  have h3 := hR _ (by rw [hwi]; exact le_max_left _ _ : R ≤ (((max R 1 : ℝ) : ℂ) * I).im)
  have hwS := hHS hw
  have h4 := hj _ hwS
  have h5 := arg_mem (h1 _ hwS).1
  have h6 := arg_mem (h2 _ hwS).1
  have h7 := eq_of_near_turn h4 (by
    rw [abs_lt] at h3 ⊢
    constructor <;> linarith [Real.pi_pos, h3.1, h3.2, h5.1, h5.2, h6.1, h6.2])
  have h8 : (j : ℝ) * (2 * π) = 0 := by linarith
  have h9 := hj y ⟨hy, hne⟩
  rw [h8, add_zero] at h9
  exact h9

/-- **Where `F` is real** it is increasing, and the argument of the derivative tends to `0`. -/
theorem outer (hF : NearId F) (hm : MapsTo F QH QH) (hΛ : SecArg F Λ) {a b : ℝ} (hr : ∀ x ∈ Ioo a b, (F x).im = 0) :
    StrictMonoOn (fun x : ℝ => (F x).re) (Ioo a b) ∧
      ∀ t ∈ Ioo a b, Tendsto (fun y => Λ (y, y)) (𝓝[QH] (t : ℂ)) (𝓝 0) := by
  have hlim : ∀ x : ℝ, Tendsto F (𝓝[QH] (x : ℂ)) (𝓝 (F x)) := fun x =>
    (hF.cont x (by simp)).mono_left (nhdsWithin_mono _ fun w (hw : 0 < w.im) => le_of_lt hw)
  obtain ⟨z, hz⟩ := exists_edge hF.diff hm hF.inj (a := a) (b := b) fun x hx => by
    have h1 := (Complex.continuous_im.tendsto _).comp (hlim x)
    rwa [hr x hx] at h1
  have hzF : ∀ x ∈ Ioo a b, F x = z x := fun x hx => by
    have : (𝓝[QH] (x : ℂ)).NeBot := nhds_H_neBot (y := (x : ℂ)) (by simp)
    exact tendsto_nhds_unique (hlim x) (hz.lim x hx)
  have hmono : StrictMonoOn (fun x : ℝ => (F x).re) (Ioo a b) := fun x hx y hy hxy => by
    show (F x).re < (F y).re
    rw [hzF x hx, hzF y hy]
    exact_mod_cast hz.mono hx hy hxy
  refine ⟨hmono, fun t ht => ?_⟩
  obtain ⟨c, hc, hs⟩ := hz.slope t ht
  have h1 : ∀ᶠ p in 𝓝[QH ×ˢ QH] ((t : ℂ), (t : ℂ)), 0 < (dslope F p.1 p.2).re :=
    ((Complex.continuous_re.tendsto _).comp hs).eventually (lt_mem_nhds (by simpa using hc))
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhdsWithin_iff.1 h1
  -- two real points near `t`
  obtain ⟨u, hu1, hu2⟩ : ∃ u, max a (t - ε) < u ∧ u < t := exists_between (max_lt ht.1 (by linarith))
  obtain ⟨v, hv1, hv2⟩ : ∃ v, t < v ∧ v < min b (t + ε) := exists_between (lt_min ht.2 (by linarith))
  have hu : u ∈ Ioo a b := ⟨(le_max_left _ _).trans_lt hu1, hu2.trans ht.2⟩
  have hv : v ∈ Ioo a b := ⟨ht.1.trans hv1, hv2.trans_le (min_le_left _ _)⟩
  have hub : ((u : ℂ), (v : ℂ)) ∈ ball ((t : ℂ), (t : ℂ)) ε := by
    rw [mem_ball, Prod.dist_eq, max_lt_iff, Complex.dist_eq, Complex.dist_eq, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_lt, abs_lt]
    have := (le_max_right a (t - ε)).trans_lt hu1
    have := hv2.trans_le (min_le_right b (t + ε))
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have huv : (F u).re < (F v).re := hmono hu hv (hu2.trans hv1)
  have hne : F v ≠ F u := fun h => huv.ne (by rw [h])
  set S₀ : Set (ℂ × ℂ) := ball ((t : ℂ), (t : ℂ)) ε ∩ (QH ×ˢ QH) with hS₀
  have hconv : Convex ℝ S₀ := (convex_ball _ _).inter (N29_7Fin.convex_H.prod N29_7Fin.convex_H)
  have hSp : IsPreconnected (insert ((u : ℂ), (v : ℂ)) S₀) := by
    refine hconv.isPreconnected.subset_closure (subset_insert _ _) (insert_subset ?_ subset_closure)
    refine isOpen_ball.inter_closure ⟨hub, ?_⟩
    rw [closure_prod_eq]
    exact ⟨H_mem_closure (by simp), H_mem_closure (by simp)⟩
  have hST : insert ((u : ℂ), (v : ℂ)) S₀ ⊆ Tq F := insert_subset (Or.inr ⟨by simp, by simp, hne.symm⟩) fun p hp => Or.inl hp.2
  have hpos : ∀ p ∈ insert ((u : ℂ), (v : ℂ)) S₀, 0 < (dslope F p.1 p.2).re := by
    rintro p (rfl | hp)
    · have huv' : (v : ℂ) ≠ u := fun h => (hu2.trans hv1).ne' (Complex.ofReal_injective h)
      show 0 < (dslope F (u : ℂ) (v : ℂ)).re
      rw [dslope_of_ne _ huv', slope_def_field, hzF u hu, hzF v hv, ← Complex.ofReal_sub, ← Complex.ofReal_sub, ← Complex.ofReal_div,
        Complex.ofReal_re]
      exact div_pos (sub_pos.2 (hz.mono hu hv (hu2.trans hv1))) (by linarith)
    · exact hεs hp
  obtain ⟨j, hj⟩ := arg_const hSp (hΛ.cont.mono hST) (y := fun p => (dslope F p.1 p.2).arg)
    (z := fun p => dslope F p.1 p.2)
    (fun p hp => ContinuousAt.comp_continuousWithinAt (f := fun p : ℂ × ℂ => dslope F p.1 p.2) (x := p)
      (Complex.continuousAt_arg (Or.inl (hpos p hp))) ((hF.ds_cont.mono hST) p hp))
    (fun p hp => hΛ.arg p (hST hp)) (fun p hp => argOf_principal fun h => by
      have := hpos p hp; rw [h] at this; simp at this)
  have h2 := hj _ (mem_insert _ _)
  have h3 : Λ ((u : ℂ), (v : ℂ)) = 0 := by
    rw [sec_end hF hm hΛ (hr u hu) (by simp) hne, hzF u hu, hzF v hv, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
      Complex.arg_ofReal_of_nonneg, Complex.arg_ofReal_of_nonneg, sub_zero]
    · linarith
    · linarith [hz.mono hu hv (hu2.trans hv1)]
  have h4 := eq_of_near_turn h2 (by
    rw [h3, zero_sub, abs_neg]
    have := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (hpos _ (mem_insert _ _)))
    linarith [Real.pi_pos])
  have h5 : (j : ℝ) * (2 * π) = 0 := by linarith
  have h6 : Tendsto (fun y : ℂ => (dslope F y y).arg) (𝓝[QH] (t : ℂ)) (𝓝 0) := by
    have h7 : Tendsto (fun y : ℂ => (y, y)) (𝓝[QH] (t : ℂ)) (𝓝[QH ×ˢ QH] ((t : ℂ), (t : ℂ))) := by
      refine tendsto_nhdsWithin_iff.2 ⟨((by fun_prop : Continuous fun y : ℂ => (y, y)).tendsto _).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with y hy using ⟨hy, hy⟩
    have h8 := (Complex.continuousAt_arg (x := (c : ℂ)) (Or.inl (by simpa using hc))).tendsto.comp (hs.comp h7)
    rwa [Complex.arg_ofReal_of_nonneg hc.le] at h8
  refine h6.congr' ?_
  have h9 : ∀ᶠ y : ℂ in 𝓝[QH] (t : ℂ), y ∈ ball (t : ℂ) ε := mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hε)
  filter_upwards [self_mem_nhdsWithin, h9] with y hy hyb
  have h10 := hj (y, y) (Or.inr ⟨by rw [mem_ball, Prod.dist_eq, max_self]; exact hyb, hy, hy⟩)
  rw [h5, add_zero] at h10
  exact h10.symm

end IGBlueprint.Lib.N43_3Fin.Rst
