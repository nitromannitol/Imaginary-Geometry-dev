import IGBlueprint.Lib.N78_MvrWal

/-!
# Node 78.1, `CornerStep`: the argument of the secants of a univalent map

`Mp f s t`: `f` is univalent on the half-plane and continuous up to the interval `(s, t)`. `exists_sec`, `wall_int` are the lemmas of `N78_MvrSec` and
`N78_MvrWal` with the same proofs, for `Mp` in place of the chart at a ray (which use nothing else of the chart). `wall_real`: both points on the wall.
`Sec.chain`: the arguments of the secants add in a composition.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N78_Mvq

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib InteractingSLE IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N78_Mvr
open IGBlueprint.Lib.N29_8Fin (Edge exists_edge)
open IGBlueprint.Lib.N43_3Fin.Rst (real_ball)
local notation "QH" => QuantumZipper.H

variable {f : ℂ → ℂ} {s t u w x₀ : ℝ} {A : ℂ → ℝ} {Λ : ℂ × ℂ → ℝ} {m : ℤ}

/-- A univalent map of the half-plane, continuous up to an interval. -/
structure Mp (f : ℂ → ℂ) (s t : ℝ) : Prop where
  diff : DifferentiableOn ℂ f QH
  inj : InjOn f QH
  cont : ContinuousOn f (QH ∪ (fun x : ℝ => (x : ℂ)) '' Ioo s t)

theorem Mp.sub (h : Mp f s t) {s' t' : ℝ} (hs : s ≤ s') (ht : t' ≤ t) : Mp f s' t' :=
  ⟨h.diff, h.inj, h.cont.mono (union_subset_union_right _ (image_mono (Ioo_subset_Ioo hs ht)))⟩

theorem Mp.lim (h : Mp f s t) {x : ℝ} (hx : x ∈ Ioo s t) : Tendsto f (𝓝[QH] (x : ℂ)) (𝓝 (f x)) :=
  (h.cont x (Or.inr ⟨x, hx, rfl⟩)).mono_left (nhdsWithin_mono _ subset_union_left)

theorem Mp.ds_ne (h : Mp f s t) {p : ℂ × ℂ} (hp : p ∈ Dm f s t) : dslope f p.1 p.2 ≠ 0 := by
  rcases hp with hp | hp
  · exact N29_5Fin.dslope_ne_zero H_open h.diff h.inj hp.1 hp.2
  · have hne : p.2 ≠ p.1 := fun h0 => hp.2.2 (by rw [h0])
    rw [dslope_of_ne _ hne, slope_def_field]
    exact div_ne_zero (sub_ne_zero.2 (Ne.symm hp.2.2)) (sub_ne_zero.2 hne)

theorem Mp.ds_cont (h : Mp f s t) : ContinuousOn (fun p : ℂ × ℂ => dslope f p.1 p.2) (Dm f s t) := by
  rintro p (hp | hp)
  · exact ((N29_5Fin.continuousOn_dslope H_open h.diff).continuousAt ((H_open.prod H_open).mem_nhds hp)).continuousWithinAt
  · have hne : p.2 ≠ p.1 := fun h0 => hp.2.2 (by rw [h0])
    have hsub : Dm f s t ⊆ cl s t ×ˢ cl s t := by
      rintro q (hq | hq)
      · exact ⟨Or.inl hq.1, Or.inl hq.2⟩
      · exact ⟨hq.1, hq.2.1⟩
    have h1 : ContinuousWithinAt (fun q : ℂ × ℂ => (f q.2 - f q.1) / (q.2 - q.1)) (Dm f s t) p := by
      refine ContinuousWithinAt.div ?_ ?_ (sub_ne_zero.2 hne)
      · exact (((h.cont p.2 hp.2.1).comp continuousWithinAt_snd (fun q hq => (hsub hq).2)).sub
          ((h.cont p.1 hp.1).comp continuousWithinAt_fst (fun q hq => (hsub hq).1)))
      · exact (continuous_snd.sub continuous_fst).continuousWithinAt
    refine h1.congr_of_eventuallyEq ?_ ?_
    · have h2 : ∀ᶠ q : ℂ × ℂ in 𝓝 p, q.2 ≠ q.1 :=
        (continuous_snd.sub continuous_fst).continuousAt.eventually_ne (sub_ne_zero.2 hne) |>.mono
          fun q hq => sub_ne_zero.1 hq
      filter_upwards [mem_nhdsWithin_of_mem_nhds h2] with q hq
      rw [dslope_of_ne _ hq, slope_def_field]
    · rw [dslope_of_ne _ hne, slope_def_field]

/-- **The argument of the secants.** -/
theorem exists_sec (h : Mp f s t) (hA : Lift QH f A) : ∃ Λ, Sec f s t A Λ := by
  obtain ⟨ℓ, hℓ, he⟩ := N29_5Fin.exists_log_convex (N29_7Fin.convex_H.prod N29_7Fin.convex_H) (H_open.prod H_open)
    (N29_7Fin.H_nonempty.prod N29_7Fin.H_nonempty) (N29_5Fin.continuousOn_dslope H_open h.diff)
    (fun p hp => h.ds_ne (Or.inl hp))
  have hcl : Dm f s t ⊆ closure (QH ×ˢ QH) := by
    rintro p (hp | hp)
    · exact subset_closure hp
    · rw [closure_prod_eq]; exact ⟨H_mem_closure (cl_im hp.1), H_mem_closure (cl_im hp.2.1)⟩
  obtain ⟨m, hmc, hme, -⟩ := N29_5Fin.extend_log (ℓ := ℓ) (fun p hp => Or.inl hp) hcl
    h.ds_cont (fun p hp => h.ds_ne hp) hℓ he (by
      intro b _ U hU
      obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
      exact ⟨ball b ε, ball_mem_nhds b hε, hεU,
        ((convex_ball b ε).inter (N29_7Fin.convex_H.prod N29_7Fin.convex_H)).isPreconnected⟩)
  have hma : ∀ p ∈ Dm f s t, ArgOf (m p).im (dslope f p.1 p.2) := by
    intro p hp
    rw [← hme _ hp]
    refine ⟨Complex.exp_ne_zero _, ?_⟩
    rw [cis, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
  have hmi : ContinuousOn (fun p => (m p).im) (Dm f s t) := Complex.continuous_im.comp_continuousOn hmc
  obtain ⟨j, hj⟩ := arg_const (S := QH) N29_7Fin.convex_H.isPreconnected (x := fun y => (m (y, y)).im) (y := A) (z := deriv f)
    (hmi.comp (f := fun y : ℂ => (y, y)) (by fun_prop) fun y hy => Or.inl ⟨hy, hy⟩) hA.1
    (fun y hy => by simpa only [dslope_same] using hma (y, y) (Or.inl ⟨hy, hy⟩)) hA.2
  refine ⟨fun p => (m p).im - j * (2 * π), hmi.sub continuousOn_const, fun p hp => ?_, fun y hy => by
    show (m (y, y)).im - _ = _
    rw [hj y hy]; ring⟩
  have := N27_3Fin.argOf_add_turn (hma p hp) (-j)
  convert this using 1
  unfold fullTurn; push_cast; ring

/-- The integer near an inner point of the wall. -/
theorem wall_near (h : Mp f s t) (hL : Sec f s t A Λ) {zf : ℝ → ℝ} (hE : Edge f u w zf) (hs : Ioo u w ⊆ Ioo s t)
    (hv : ∀ x ∈ Ioo u w, f (x : ℂ) = (zf x : ℂ)) {v₀ : ℝ} (h0 : v₀ ∈ Ioo u w) (hA : Tendsto A (𝓝[QH] (v₀ : ℂ)) (𝓝 (2 * π * m))) :
    ∃ ε > 0, ∀ v ∈ Ioo (v₀ - ε) (v₀ + ε), v ∈ Ioo u w → v ≠ v₀ → Λ ((v₀ : ℂ), (v : ℂ)) = m * (2 * π) := by
  obtain ⟨c, hc, hsl⟩ := hE.slope v₀ h0
  obtain ⟨ε, hε, h1⟩ := Metric.mem_nhdsWithin_iff.1 (((Complex.continuous_re.tendsto _).comp hsl).eventually
    (lt_mem_nhds (show (0 : ℝ) < ((c : ℝ) : ℂ).re by simpa using hc)))
  set B : Set ℂ := QH ∩ ball (v₀ : ℂ) ε with hB
  have hBH : B ⊆ QH := inter_subset_left
  have hre : ∀ p ∈ B ×ˢ B, 0 < (dslope f p.1 p.2).re := fun p hp => h1 ⟨by
    rw [mem_ball, Prod.dist_eq]; exact max_lt hp.1.2 hp.2.2, hp.1.1, hp.2.1⟩
  have hsub : B ×ˢ B ⊆ Dm f s t := fun p hp => Or.inl ⟨hBH hp.1, hBH hp.2⟩
  obtain ⟨i, hi⟩ := arg_const (S := B ×ˢ B)
    ((N29_7Fin.convex_H.inter (convex_ball _ _)).prod (N29_7Fin.convex_H.inter (convex_ball _ _))).isPreconnected
    (hL.cont.mono hsub) (y := fun p => (dslope f p.1 p.2).arg)
    (fun p hp => ContinuousAt.comp_continuousWithinAt (f := fun p : ℂ × ℂ => dslope f p.1 p.2) (x := p)
      (Complex.continuousAt_arg (Or.inl (hre p hp))) ((h.ds_cont p (hsub hp)).mono hsub))
    (fun p hp => hL.arg p (hsub hp)) (fun p hp => argOf_principal (h.ds_ne (hsub hp)))
  have hnb : (𝓝[QH] (v₀ : ℂ)).NeBot := nhds_H_neBot (by simp)
  have him : i = m := by
    have h2 : Tendsto (fun y : ℂ => (y, y)) (𝓝[QH] (v₀ : ℂ)) (𝓝[QH ×ˢ QH] ((v₀ : ℂ), (v₀ : ℂ))) :=
      tendsto_nhdsWithin_iff.2 ⟨((by fun_prop : Continuous fun y : ℂ => (y, y)).tendsto _).mono_left nhdsWithin_le_nhds, by
        filter_upwards [self_mem_nhdsWithin] with y hy using ⟨hy, hy⟩⟩
    have h3 := (Complex.continuousAt_arg (x := (c : ℂ)) (Or.inl (by simpa using hc))).tendsto.comp (hsl.comp h2)
    rw [Complex.arg_ofReal_of_nonneg hc.le] at h3
    have h4 := h3.add_const ((i : ℝ) * (2 * π))
    have h5 := tendsto_nhds_unique hA (h4.congr' (by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (v₀ : ℂ) hε)] with y a1 a2
      have h6 := hi (y, y) ⟨⟨a1, a2⟩, ⟨a1, a2⟩⟩
      rw [hL.diag y a1] at h6
      exact h6.symm))
    exact key_int (by linarith)
  refine ⟨ε, hε, fun v hvε hvw hne => ?_⟩
  have hBcl : ∀ x ∈ Ioo (v₀ - ε) (v₀ + ε), (x : ℂ) ∈ closure B := fun x hx => by
    rw [hB, inter_comm]
    exact isOpen_ball.inter_closure ⟨real_ball.2 hx, H_mem_closure (by simp)⟩
  have hnb2 : (𝓝[B ×ˢ B] ((v₀ : ℂ), (v : ℂ))).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
    rw [closure_prod_eq]; exact ⟨hBcl v₀ ⟨by linarith, by linarith⟩, hBcl v hvε⟩)
  have hzz : zf v₀ ≠ zf v := fun h2 => hne (hE.mono.injOn h0 hvw h2).symm
  have hD : ((v₀ : ℂ), (v : ℂ)) ∈ Dm f s t := Or.inr ⟨cl_real (hs h0), cl_real (hs hvw), by
    show f v₀ ≠ f v
    rw [hv _ h0, hv _ hvw]; exact fun h2 => hzz (Complex.ofReal_injective h2)⟩
  have hval : dslope f (v₀ : ℂ) (v : ℂ) = (((zf v - zf v₀) / (v - v₀) : ℝ) : ℂ) := by
    rw [dslope_of_ne _ (fun h2 => hne (Complex.ofReal_injective h2)), slope_def_field, hv _ h0, hv _ hvw]; push_cast; rfl
  have hpos : 0 < (zf v - zf v₀) / (v - v₀) := by
    rcases lt_or_gt_of_ne hne with h2 | h2
    · exact div_pos_of_neg_of_neg (sub_neg.2 (hE.mono hvw h0 h2)) (sub_neg.2 h2)
    · exact div_pos (sub_pos.2 (hE.mono h0 hvw h2)) (sub_pos.2 h2)
  have l1 := ((hL.cont _ hD).mono hsub).tendsto
  have l2 := (Complex.continuousAt_arg (x := dslope f (v₀ : ℂ) (v : ℂ)) (Or.inl (by rw [hval, Complex.ofReal_re]; exact hpos))).tendsto.comp
    ((h.ds_cont _ hD).mono hsub).tendsto
  have h7 := tendsto_nhds_unique l1 ((l2.add_const ((i : ℝ) * (2 * π))).congr' (by
    filter_upwards [self_mem_nhdsWithin] with p hp using (hi p hp).symm))
  rw [h7, hval, Complex.arg_ofReal_of_nonneg hpos.le, him, zero_add]

/-- **The argument of the secants from the end of a wall.** The wall is `(u, w)`, and `x₀` is one of its ends. -/
theorem wall_int (h : Mp f s t) (hm : MapsTo f QH QH) (hL : Sec f s t A Λ) (hx : x₀ ∈ Ioo s t) (hs : Ioo u w ⊆ Ioo s t) (huw : u < w)
    (hend : x₀ = u ∨ x₀ = w) (hy : (f x₀).im = 0) (hw : ∀ x ∈ Ioo u w, (f x).im = 0 ∧ Tendsto A (𝓝[QH] (x : ℂ)) (𝓝 (2 * π * m)))
    {x₁ : ℂ} (h1 : x₁ ∈ cl s t) (h1i : 0 < (f x₁).im) :
    Λ ((x₀ : ℂ), x₁) = (f x₁ - f x₀).arg - (x₁ - x₀).arg + m * (2 * π) := by
  obtain ⟨zf, hE⟩ := exists_edge h.diff hm h.inj (a := u) (b := w) fun x hx => by
    have := (Complex.continuous_im.tendsto _).comp (h.lim (hs hx))
    rwa [(hw x hx).1] at this
  have hv : ∀ x ∈ Ioo u w, f (x : ℂ) = (zf x : ℂ) := fun x hx => by
    have : (𝓝[QH] (x : ℂ)).NeBot := nhds_H_neBot (by simp)
    exact tendsto_nhds_unique (h.lim (hs hx)) (hE.lim x hx)
  obtain ⟨v₀, a1, a2⟩ := exists_between huw
  have h0 : v₀ ∈ Ioo u w := ⟨a1, a2⟩
  obtain ⟨ε, hε, hnear⟩ := wall_near h hL hE hs hv h0 (hw v₀ h0).2
  have hfc : ContinuousOn (fun x : ℝ => f x) (Ioo s t) :=
    h.cont.comp (f := fun x : ℝ => (x : ℂ)) Complex.continuous_ofReal.continuousOn fun x hx => cl_real hx
  have hlim : Tendsto (fun x : ℝ => (f x).re) (𝓝 x₀) (𝓝 (f x₀).re) :=
    (Complex.continuous_re.tendsto _).comp (hfc.continuousAt (isOpen_Ioo.mem_nhds hx)).tendsto
  have hreal : f x₀ = (((f x₀).re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hy])
  -- positive quotients
  obtain ⟨v₁, hv1w, hv1ε, hv1n, hquo⟩ : ∃ v₁ ∈ Ioo u w, v₁ ∈ Ioo (v₀ - ε) (v₀ + ε) ∧ v₁ ≠ v₀ ∧
      ∀ v ∈ uIcc v₁ x₀, v ≠ v₀ ∧ ∃ ρ : ℝ, 0 < ρ ∧ f v - f v₀ = ρ * ((v : ℂ) - v₀) := by
    have hin : ∀ v ∈ Ioo u w, v ≠ v₀ → ∃ ρ : ℝ, 0 < ρ ∧ f v - f v₀ = ρ * ((v : ℂ) - v₀) := fun v hvw hne => by
      refine ⟨(zf v - zf v₀) / (v - v₀), ?_, ?_⟩
      · rcases lt_or_gt_of_ne hne with h2 | h2
        · exact div_pos_of_neg_of_neg (sub_neg.2 (hE.mono hvw h0 h2)) (sub_neg.2 h2)
        · exact div_pos (sub_pos.2 (hE.mono h0 hvw h2)) (sub_pos.2 h2)
      · have h3 : ((v : ℂ) - v₀) ≠ 0 := sub_ne_zero.2 fun h2 => hne (Complex.ofReal_injective h2)
        rw [hv v hvw, hv v₀ h0]; push_cast; field_simp
    rcases hend with he | he
    · -- the wall is to the right of `x₀`
      obtain ⟨v₁, b1, b2⟩ := exists_between (max_lt h0.1 (show v₀ - ε < v₀ by linarith))
      have hv1 : v₁ ∈ Ioo u w := ⟨(le_max_left _ _).trans_lt b1, b2.trans h0.2⟩
      refine ⟨v₁, hv1, ⟨(le_max_right _ _).trans_lt b1, by linarith⟩, b2.ne, fun v hv' => ?_⟩
      rw [uIcc_of_ge (he ▸ hv1.1.le)] at hv'
      have hvn : v ≠ v₀ := (hv'.2.trans_lt b2).ne
      refine ⟨hvn, ?_⟩
      rcases hv'.1.eq_or_lt with h2 | h2
      · have h3 : (f x₀).re ≤ zf v₁ := by
          refine le_of_tendsto (hlim.mono_left (nhdsWithin_le_nhds (s := Ioi x₀))) ?_
          filter_upwards [Ioo_mem_nhdsGT (show x₀ < v₁ from he ▸ hv1.1)] with y hy
          have hyw : y ∈ Ioo u w := ⟨he ▸ hy.1, hy.2.trans hv1.2⟩
          rw [hv y hyw, Complex.ofReal_re]
          exact (hE.mono hyw hv1 hy.2).le
        have h4 := hE.mono hv1 h0 b2
        have h5 : x₀ - v₀ < 0 := by rw [he]; linarith [h0.1]
        refine ⟨((f x₀).re - zf v₀) / (x₀ - v₀), div_pos_of_neg_of_neg (by linarith) h5, ?_⟩
        have h6 : ((x₀ : ℂ) - v₀) ≠ 0 := by exact_mod_cast h5.ne
        rw [← h2, hreal, hv v₀ h0]; push_cast; field_simp; rw [Complex.ofReal_re]
      · exact hin v ⟨he ▸ h2, hv'.2.trans_lt hv1.2⟩ hvn
    · obtain ⟨v₁, b1, b2⟩ := exists_between (lt_min h0.2 (show v₀ < v₀ + ε by linarith))
      have hv1 : v₁ ∈ Ioo u w := ⟨h0.1.trans b1, b2.trans_le (min_le_left _ _)⟩
      refine ⟨v₁, hv1, ⟨by linarith, b2.trans_le (min_le_right _ _)⟩, b1.ne', fun v hv' => ?_⟩
      rw [uIcc_of_le (he ▸ hv1.2.le)] at hv'
      have hvn : v ≠ v₀ := (b1.trans_le hv'.1).ne'
      refine ⟨hvn, ?_⟩
      rcases hv'.2.eq_or_lt with h2 | h2
      · have h3 : zf v₁ ≤ (f x₀).re := by
          refine ge_of_tendsto (hlim.mono_left (nhdsWithin_le_nhds (s := Iio x₀))) ?_
          filter_upwards [Ioo_mem_nhdsLT (show v₁ < x₀ from he ▸ hv1.2)] with y hy
          have hyw : y ∈ Ioo u w := ⟨hv1.1.trans hy.1, he ▸ hy.2⟩
          rw [hv y hyw, Complex.ofReal_re]
          exact (hE.mono hv1 hyw hy.1).le
        have h4 := hE.mono h0 hv1 b1
        have h5 : 0 < x₀ - v₀ := by rw [he]; linarith [h0.2]
        refine ⟨((f x₀).re - zf v₀) / (x₀ - v₀), div_pos (by linarith) h5, ?_⟩
        have h6 : ((x₀ : ℂ) - v₀) ≠ 0 := by exact_mod_cast h5.ne'
        rw [h2, hreal, hv v₀ h0]; push_cast; field_simp; rw [Complex.ofReal_re]
      · exact hin v ⟨hv1.1.trans_le hv'.1, he ▸ h2⟩ hvn
  have hKs : ∀ v ∈ uIcc v₁ x₀, v ∈ Ioo s t := fun v hv' => ordConnected_Ioo.uIcc_subset (hs hv1w) hx hv'
  have hsubne : ∀ v ∈ uIcc v₁ x₀, ((v : ℂ) - v₀) ≠ 0 := fun v hv' => sub_ne_zero.2 fun h2 => (hquo v hv').1 (Complex.ofReal_injective h2)
  have hDv : ∀ v ∈ uIcc v₁ x₀, ((v₀ : ℂ), (v : ℂ)) ∈ Dm f s t := fun v hv' => by
    refine Or.inr ⟨cl_real (hs h0), cl_real (hKs v hv'), fun h2 => ?_⟩
    obtain ⟨-, ρ, hρ, h3⟩ := hquo v hv'
    simp only at h2
    rw [← h2, sub_self] at h3
    exact mul_ne_zero (by exact_mod_cast hρ.ne') (hsubne v hv') h3.symm
  -- along the wall
  have hΛ0 : Λ ((v₀ : ℂ), (x₀ : ℂ)) = m * (2 * π) := by
    obtain ⟨i, hi⟩ := arg_const (isPreconnected_uIcc (a := v₁) (b := x₀)) (x := fun v : ℝ => Λ ((v₀ : ℂ), (v : ℂ))) (y := fun _ => 0)
      (z := fun v : ℝ => dslope f v₀ v) (hL.cont.comp (f := fun v : ℝ => ((v₀ : ℂ), (v : ℂ))) (by fun_prop) hDv) continuousOn_const
      (fun v hv' => hL.arg _ (hDv v hv')) fun v hv' => by
        obtain ⟨hne, ρ, hρ, h3⟩ := hquo v hv'
        rw [dslope_of_ne _ fun h2 => hne (Complex.ofReal_injective h2), slope_def_field, h3, mul_div_assoc, div_self (hsubne v hv'), mul_one]
        have := argOf_principal (show ((ρ : ℝ) : ℂ) ≠ 0 by exact_mod_cast hρ.ne')
        rwa [Complex.arg_ofReal_of_nonneg hρ.le] at this
    have h2 := hi v₁ left_mem_uIcc
    have h3 := hi x₀ right_mem_uIcc
    rw [h3, ← h2, hnear v₁ hv1ε hv1w hv1n]
  -- through the half-plane
  obtain ⟨hne0, ρ, hρ, hq0⟩ := hquo x₀ right_mem_uIcc
  have hsn := hsubne x₀ right_mem_uIcc
  have hf0 : f v₀ - f x₀ = ρ * ((v₀ : ℂ) - x₀) := by rw [← neg_sub (f x₀), hq0]; ring
  have hsn' : ((v₀ : ℂ) - x₀) ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.2 hsn
  have hfne : f v₀ - f x₀ ≠ 0 := by rw [hf0]; exact mul_ne_zero (by exact_mod_cast hρ.ne') hsn'
  set W : Set ℂ := insert x₁ (insert (v₀ : ℂ) QH) with hW
  have hWs : W ⊆ cl s t := insert_subset h1 (insert_subset (cl_real (hs h0)) subset_union_left)
  have hWp : IsPreconnected W := N29_7Fin.convex_H.isPreconnected.subset_closure ((subset_insert _ _).trans (subset_insert _ _))
    fun v hv' => H_mem_closure (cl_im (hWs hv'))
  have hWf : ∀ v ∈ W, 0 ≤ (f v - f x₀).im ∧ f v - f x₀ ≠ 0 := by
    have hup : ∀ v : ℂ, 0 < (f v).im → 0 ≤ (f v - f x₀).im ∧ f v - f x₀ ≠ 0 := fun v hv' => by
      have h2 : 0 < (f v - f x₀).im := by rw [Complex.sub_im, hy, sub_zero]; exact hv'
      exact ⟨h2.le, fun h3 => by rw [h3] at h2; simp at h2⟩
    rintro v (rfl | rfl | hv')
    · exact hup _ h1i
    · exact ⟨by rw [Complex.sub_im, hy, (hw v₀ h0).1, sub_zero], hfne⟩
    · exact hup v (hm hv')
  have hWv : ∀ v ∈ W, 0 ≤ (v - x₀).im ∧ v - x₀ ≠ 0 := fun v hv' => by
    refine ⟨by rw [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact cl_im (hWs hv'), fun h2 => (hWf v hv').2 ?_⟩
    rw [sub_eq_zero.1 h2, sub_self]
  have hWD : ∀ v ∈ W, ((x₀ : ℂ), v) ∈ Dm f s t := fun v hv' => Or.inr ⟨cl_real hx, hWs hv', fun h2 => (hWf v hv').2 (by
    simp only at h2; rw [h2, sub_self])⟩
  obtain ⟨i, hi⟩ := arg_const hWp (x := fun v => Λ ((x₀ : ℂ), v)) (y := fun v => (f v - f x₀).arg - (v - x₀).arg)
    (z := fun v => dslope f x₀ v) (hL.cont.comp (f := fun v : ℂ => ((x₀ : ℂ), v)) (by fun_prop) hWD)
    ((contOn_arg.comp ((h.cont.mono hWs).sub continuousOn_const) hWf).sub (contOn_arg.comp (by fun_prop) hWv))
    (fun v hv' => hL.arg _ (hWD v hv')) fun v hv' => by
      rw [dslope_of_ne _ (sub_ne_zero.1 (hWv v hv').2), slope_def_field]
      exact argOf_div (argOf_principal (hWf v hv').2) (argOf_principal (hWv v hv').2)
  have h2 := hi v₀ (by simp [hW])
  rw [hL.symm (cl_real hx) (cl_real (hs h0)) (fun h3 => hfne (by rw [h3, sub_self])), hΛ0, hf0, Complex.arg_real_mul _ hρ, sub_self, zero_add] at h2
  rw [hi x₁ (mem_insert _ _), ← h2]

/-- Both points on the wall. -/
theorem wall_real (h : Mp f s t) (hm : MapsTo f QH QH) (hL : Sec f s t A Λ) (hx : x₀ ∈ Ioo s t) (hs : Ioo u w ⊆ Ioo s t) (huw : u < w)
    (hend : x₀ = u ∨ x₀ = w) (hy : (f x₀).im = 0) (hw : ∀ x ∈ Ioo u w, (f x).im = 0 ∧ Tendsto A (𝓝[QH] (x : ℂ)) (𝓝 (2 * π * m)))
    {x₁ : ℝ} (h1 : x₁ ∈ Ioo s t) (h1i : (f x₁).im = 0) (hsg : 0 < ((f x₁).re - (f x₀).re) * (x₁ - x₀)) :
    Λ ((x₀ : ℂ), (x₁ : ℂ)) = m * (2 * π) := by
  have hnb : (𝓝[QH] (x₁ : ℂ)).NeBot := nhds_H_neBot (by simp)
  have e0 : f x₀ = (((f x₀).re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hy])
  have e1 : f x₁ = (((f x₁).re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h1i])
  have n1 : (f x₁).re - (f x₀).re ≠ 0 := left_ne_zero_of_mul hsg.ne'
  have n2 : x₁ - x₀ ≠ 0 := right_ne_zero_of_mul hsg.ne'
  have hne : f x₁ - f x₀ ≠ 0 := by rw [e0, e1, ← Complex.ofReal_sub]; exact_mod_cast n1
  have hne' : (x₁ : ℂ) - x₀ ≠ 0 := by exact_mod_cast n2
  have hD : ((x₀ : ℂ), (x₁ : ℂ)) ∈ Dm f s t := Or.inr ⟨cl_real hx, cl_real h1, fun h2 => hne (by simp only at h2; rw [h2, sub_self])⟩
  have ev : ∀ᶠ v in 𝓝[QH] (x₁ : ℂ), f v ≠ f x₀ := by
    filter_upwards [(h.lim h1).eventually_ne (sub_ne_zero.1 hne)] with v hv using hv
  have l1 : Tendsto (fun v : ℂ => Λ ((x₀ : ℂ), v)) (𝓝[QH] (x₁ : ℂ)) (𝓝 (Λ ((x₀ : ℂ), (x₁ : ℂ)))) :=
    (hL.cont _ hD).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨((by fun_prop : Continuous fun v : ℂ => ((x₀ : ℂ), v)).tendsto _).mono_left nhdsWithin_le_nhds, by
      filter_upwards [ev, self_mem_nhdsWithin] with v hv hv' using Or.inr ⟨cl_real hx, Or.inl hv', hv.symm⟩⟩)
  have a1 : Tendsto (fun v : ℂ => (f v - f x₀).arg) (𝓝[QH] (x₁ : ℂ)) (𝓝 (f x₁ - f x₀).arg) :=
    (contOn_arg (f x₁ - f x₀) ⟨by rw [Complex.sub_im, h1i, hy, sub_zero], hne⟩).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨(h.lim h1).sub_const _, by
      filter_upwards [ev, self_mem_nhdsWithin] with v hv hv'
      exact ⟨by rw [Complex.sub_im, hy, sub_zero]; exact le_of_lt (hm hv'), sub_ne_zero.2 hv⟩⟩)
  have a2 : Tendsto (fun v : ℂ => (v - x₀).arg) (𝓝[QH] (x₁ : ℂ)) (𝓝 ((x₁ : ℂ) - x₀).arg) :=
    (contOn_arg ((x₁ : ℂ) - x₀) ⟨by simp, hne'⟩).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨(tendsto_id.mono_left nhdsWithin_le_nhds).sub_const _, by
      filter_upwards [self_mem_nhdsWithin] with v hv
      have hv0 : 0 < v.im := hv
      refine ⟨by simpa using hv0.le, fun h2 => ?_⟩
      rw [show v = x₀ from sub_eq_zero.1 h2] at hv0
      simp at hv0⟩)
  have l2 := (a1.sub a2).add_const ((m : ℝ) * (2 * π))
  have h3 := tendsto_nhds_unique l1 (l2.congr' (by
    filter_upwards [self_mem_nhdsWithin] with v hv using (wall_int h hm hL hx hs huw hend hy hw (Or.inl hv) (hm hv)).symm))
  have h4 : (f x₁ - f x₀).arg = ((x₁ : ℂ) - x₀).arg := by
    rw [e0, e1, ← Complex.ofReal_sub, ← Complex.ofReal_sub]
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hsg with ⟨b1, b2⟩ | ⟨b1, b2⟩
    · rw [Complex.arg_ofReal_of_nonneg b1.le, Complex.arg_ofReal_of_nonneg b2.le]
    · rw [Complex.arg_ofReal_of_neg b1, Complex.arg_ofReal_of_neg b2]
  rw [h3, h4, sub_self, zero_add]

/-- **The arguments of the secants add.** `f = F ∘ h` with the argument `B ∘ h + C`. -/
theorem chain {F h : ℂ → ℂ} {s' t' s₁ t₁ : ℝ} {B C : ℂ → ℝ} {Λf ΛF Λh : ℂ × ℂ → ℝ} (hf : Sec f s t A Λf) (hF : Sec F s' t' B ΛF) (hh : Sec h s₁ t₁ C Λh)
    (hhc : ContinuousOn h QH) (hm : MapsTo h QH QH) (he : ∀ y ∈ QH, f y = F (h y)) (hd : DifferentiableOn ℂ h QH) (hFd : DifferentiableOn ℂ F QH)
    (hA : ∀ y ∈ QH, A y = B (h y) + C y) {u v u' v' : ℂ} (h1 : (u, v) ∈ Dm f s t) (h2 : (u', v') ∈ Dm F s' t') (h3 : (u, v) ∈ Dm h s₁ t₁)
    (hu : u ∈ closure QH) (hv : v ∈ closure QH) (lu : Tendsto h (𝓝[QH] u) (𝓝 u')) (lv : Tendsto h (𝓝[QH] v) (𝓝 v')) :
    Λf (u, v) = ΛF (u', v') + Λh (u, v) := by
  have ds : ∀ p ∈ QH ×ˢ QH, dslope f p.1 p.2 = dslope F (h p.1) (h p.2) * dslope h p.1 p.2 := by
    rintro ⟨y, y'⟩ ⟨hy, hy'⟩
    by_cases h0 : y' = y
    · subst h0
      simp only [dslope_same]
      have h5 : f =ᶠ[𝓝 y'] F ∘ h := by filter_upwards [H_open.mem_nhds hy] with x hx using he x hx
      rw [h5.deriv_eq, deriv_comp _ (hFd.differentiableAt (H_open.mem_nhds (hm hy))) (hd.differentiableAt (H_open.mem_nhds hy))]
    · simp only [dslope_of_ne f h0, dslope_of_ne h h0, slope_def_field, he y hy, he y' hy']
      by_cases h6 : h y' = h y
      · rw [h6]; simp
      · rw [dslope_of_ne F h6, slope_def_field]
        have := sub_ne_zero.2 h6
        have := sub_ne_zero.2 h0
        field_simp
  have sub : ∀ {g : ℂ → ℂ} {a b : ℝ}, QH ×ˢ QH ⊆ Dm g a b := fun {g a b} p hp => Or.inl hp
  have hmm : MapsTo (fun p : ℂ × ℂ => (h p.1, h p.2)) (QH ×ˢ QH) (QH ×ˢ QH) := fun p hp => ⟨hm hp.1, hm hp.2⟩
  have hhh : ContinuousOn (fun p : ℂ × ℂ => (h p.1, h p.2)) (QH ×ˢ QH) :=
    (hhc.comp continuousOn_fst fun p hp => hp.1).prodMk (hhc.comp continuousOn_snd fun p hp => hp.2)
  obtain ⟨j, hj⟩ := arg_const (S := QH ×ˢ QH) (N29_7Fin.convex_H.prod N29_7Fin.convex_H).isPreconnected (x := Λf) (y := fun p => ΛF (h p.1, h p.2) + Λh p)
    (z := fun p => dslope f p.1 p.2) (hf.cont.mono sub) (((hF.cont.mono sub).comp hhh hmm).add (hh.cont.mono sub)) (fun p hp => hf.arg p (sub hp))
    fun p hp => by
      have a1 := hF.arg _ (sub (hmm hp))
      have a2 := hh.arg p (sub hp)
      refine ⟨by rw [ds p hp]; exact mul_ne_zero a1.1 a2.1, ?_⟩
      rw [ds p hp, norm_mul]
      conv_lhs => rw [a1.2, a2.2]
      rw [show cis (ΛF (h p.1, h p.2) + Λh p) = cis (ΛF (h p.1, h p.2)) * cis (Λh p) by
        unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring]
      push_cast; ring
  have hj0 : (j : ℝ) * (2 * π) = 0 := by
    have hI : I ∈ QH := by show 0 < I.im; simp
    have h5 := hj (I, I) ⟨hI, hI⟩
    simp only [hf.diag I hI, hF.diag _ (hm hI), hh.diag I hI, hA I hI] at h5
    linarith
  set l : Filter (ℂ × ℂ) := 𝓝[QH ×ˢ QH] (u, v) with hl
  have hnb : l.NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_prod_eq]; exact ⟨hu, hv⟩)
  have k1 : Tendsto Λf l (𝓝 (Λf (u, v))) := (hf.cont _ h1).mono_left (nhdsWithin_mono _ sub)
  have k2 : Tendsto Λh l (𝓝 (Λh (u, v))) := (hh.cont _ h3).mono_left (nhdsWithin_mono _ sub)
  have k3 : Tendsto (fun p : ℂ × ℂ => (h p.1, h p.2)) l (𝓝[Dm F s' t'] (u', v')) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · rw [hl, nhdsWithin_prod_eq, nhds_prod_eq]
      exact (lu.comp tendsto_fst).prodMk (lv.comp tendsto_snd)
    · filter_upwards [self_mem_nhdsWithin] with p hp using sub (hmm hp)
  refine tendsto_nhds_unique k1 ((((hF.cont _ h2).tendsto.comp k3).add k2).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with p hp
  rw [hj p hp, hj0, add_zero]; rfl

end IGBlueprint.Lib.N78_Mvq
