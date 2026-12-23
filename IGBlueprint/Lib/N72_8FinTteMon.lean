import IGBlueprint.Lib.N72_8FinTteOrd

/-!
# Node 72.8, `TubeExists`: the order of the flat pieces, end

`Ord.same`: the multiple of `2π` is the same for all real points with real values. `Ord.mono`, `Ord.lift`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N72_8Fin.Tsn.Tte

open IGBlueprint

namespace Ord
variable {ψ : ℂ → ℂ} {J : Set ℝ} {p : ℂ} {Γ : ℝ → ℂ} (F : Ord ψ J p Γ)

/-- The real points with real values. -/
def Rl (ψ : ℂ → ℂ) (x : ℝ) : Prop := (ψ x).im = 0

theorem pc_real (x : ℝ) : (x : ℂ) ∈ Pc := by simp [Pc]

include F

/-- The path from `ψ i` to infinity, off the values at the real points. -/
theorem exists_path : ∃ Δ : ℝ → ℂ, ContinuousOn Δ (Ici 0) ∧ Δ 0 = ψ Complex.I ∧ (∀ t, 0 ≤ t → Δ t ∈ H) ∧ (∀ t, 0 ≤ t → ∀ x : ℝ, ψ x ≠ Δ t) ∧
    Tendsto (fun t => ‖Δ t‖) atTop atTop := by
  classical
  let u : ℝ → ℂ := fun t => ((1 - t)⁻¹ : ℝ) * Complex.I
  have hu : ∀ t < 1, u t ∈ H := fun t ht => by
    have h : 0 < (1 - t)⁻¹ := inv_pos.2 (by linarith)
    show 0 < (((1 - t)⁻¹ : ℝ) * Complex.I).im
    rw [Complex.im_ofReal_mul, Complex.I_im, mul_one]; exact h
  let Δ : ℝ → ℂ := fun t => if t < 1 then ψ (u t) else Γ (t - 1)
  have h1 : ∀ t < 1, Δ t = ψ (u t) := fun t ht => ite_eq_left ht
  have h2 : ∀ t, 1 ≤ t → Δ t = Γ (t - 1) := fun t ht => ite_eq_right (not_lt.2 ht)
  refine ⟨Δ, ?_, ?_, fun t ht => ?_, fun t ht x hx => ?_, ?_⟩
  · intro t ht
    rcases lt_trichotomy t 1 with h | h | h
    · refine ContinuousAt.continuousWithinAt ?_
      have k1 : ContinuousAt (fun s => ψ (u s)) t := by
        refine ContinuousAt.comp ((F.cont.mono H_sub_Pc).continuousAt (isOpen_H.mem_nhds (hu t h))) ?_
        have : (1 : ℝ) - t ≠ 0 := by linarith
        exact (Complex.continuous_ofReal.continuousAt.comp ((continuousAt_const.sub continuousAt_id).inv₀ this)).mul continuousAt_const
      refine k1.congr ?_
      filter_upwards [Iio_mem_nhds h] with s hs using (h1 s hs).symm
    · subst h
      have k0 : Δ 1 = p := by rw [h2 1 le_rfl, sub_self, F.zero]
      have k1 : Tendsto Δ (𝓝[<] 1) (𝓝 p) := by
        have k2 : Tendsto u (𝓝[<] 1) (Bornology.cobounded ℂ ⊓ 𝓟 Pc) := by
          refine tendsto_inf.2 ⟨?_, tendsto_principal.2 ?_⟩
          · rw [← tendsto_norm_atTop_iff_cobounded]
            have k3 : Tendsto (fun t : ℝ => 1 - t) (𝓝[<] 1) (𝓝[>] 0) := by
              refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
              · have : Tendsto (fun t : ℝ => 1 - t) (𝓝 1) (𝓝 (1 - 1)) := (continuous_const.sub continuous_id).tendsto 1
                rw [sub_self] at this
                exact this.mono_left nhdsWithin_le_nhds
              · filter_upwards [self_mem_nhdsWithin] with s hs
                have : s < 1 := hs
                show 0 < 1 - s; linarith
            refine (tendsto_inv_nhdsGT_zero.comp k3).congr' ?_
            filter_upwards [self_mem_nhdsWithin] with s hs
            have hs : s < 1 := hs
            show (1 - s)⁻¹ = ‖(((1 - s)⁻¹ : ℝ) : ℂ) * Complex.I‖
            rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (by linarith))]
          · filter_upwards [self_mem_nhdsWithin] with s hs using H_sub_Pc (hu s hs)
        refine (F.lim.comp k2).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs using (h1 s hs).symm
      have k3 : Tendsto Δ (𝓝[≥] 1) (𝓝 p) := by
        have k4 : Tendsto Γ (𝓝[≥] 0) (𝓝 p) := by
          have := F.path 0 self_mem_Ici
          rwa [ContinuousWithinAt, F.zero] at this
        have k5 : Tendsto (fun t : ℝ => t - 1) (𝓝[≥] 1) (𝓝[≥] 0) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
          · have : Tendsto (fun t : ℝ => t - 1) (𝓝 1) (𝓝 (1 - 1)) := (continuous_id.sub continuous_const).tendsto 1
            rw [sub_self] at this
            exact this.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with s hs
            have : 1 ≤ s := hs
            show 0 ≤ s - 1; linarith
        refine (k4.comp k5).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs using (h2 s hs).symm
      refine ContinuousAt.continuousWithinAt ?_
      rw [ContinuousAt, k0, ← nhdsLT_sup_nhdsGE]
      exact k1.sup k3
    · refine ContinuousAt.continuousWithinAt ?_
      have k1 : ContinuousAt (fun s => Γ (s - 1)) t := by
        refine ContinuousAt.comp (F.path.continuousAt (Ici_mem_nhds (by linarith))) (continuousAt_id.sub continuousAt_const)
      refine k1.congr ?_
      filter_upwards [Ioi_mem_nhds h] with s hs using (h2 s (le_of_lt hs)).symm
  · rw [h1 0 zero_lt_one]; simp [u]
  · by_cases h : t < 1
    · rw [h1 t h]; exact F.maps (hu t h)
    · rw [h2 t (not_lt.1 h)]; exact F.pH _ (by linarith [not_lt.1 h])
  · by_cases h : t < 1
    · rw [h1 t h] at hx
      have k := F.inj (pc_real x) (H_sub_Pc (hu t h)) hx
      have k2 : 0 < (u t).im := hu t h
      rw [← k, Complex.ofReal_im] at k2; exact lt_irrefl _ k2
    · rw [h2 t (not_lt.1 h)] at hx
      exact F.off _ (by linarith [not_lt.1 h]) x (pc_real x) hx
  · refine (F.inf.comp (tendsto_atTop_add_const_right _ (-1 : ℝ) tendsto_id)).congr' ?_
    filter_upwards [Ici_mem_atTop (1 : ℝ)] with t ht
    show ‖Γ (t + -1)‖ = ‖Δ t‖
    rw [h2 t ht]; rfl

/-- **The change of the argument along the real points**, seen from `ψ i`: it is the change of the principal argument. -/
theorem arg_change {b : ℝ → ℝ} {l r : ℝ} (hlr : l ≤ r) (hb : ContinuousOn b (Icc l r)) (hb' : ∀ x ∈ Icc l r, ArgOf (b x) (ψ x - ψ Complex.I)) (hl : Rl ψ l) (hr : Rl ψ r) :
    b r - b l = (ψ r - ψ Complex.I).arg - (ψ l - ψ Complex.I).arg := by
  obtain ⟨Δ, d1, d2, d3, d4, d5⟩ := F.exists_path
  have hψ : ContinuousOn (fun x : ℝ => ψ x) (Icc l r) := F.cont.comp Complex.continuous_ofReal.continuousOn fun x _ => pc_real x
  obtain ⟨B, hBc, hB⟩ := star_arg (S := Icc l r ×ˢ Ici (0 : ℝ)) (c := (l, 0)) ⟨left_mem_Icc.2 hlr, self_mem_Ici⟩
    (((convex_Icc l r).prod (convex_Ici 0)).starConvex ⟨left_mem_Icc.2 hlr, self_mem_Ici⟩) (f := fun e : ℝ × ℝ => ψ e.1 - Δ e.2)
    ((hψ.comp continuousOn_fst fun e he => he.1).sub (d1.comp continuousOn_snd fun e he => he.2)) fun e he => sub_ne_zero.2 (d4 e.2 he.2 e.1)
  -- at the time zero
  have hrow : ∀ t, 0 ≤ t → ContinuousOn (fun x => B (x, t)) (Icc l r) := fun t ht => hBc.comp (continuousOn_id.prodMk continuousOn_const) fun x hx => ⟨hx, ht⟩
  obtain ⟨k, hk⟩ := lifts_const isPreconnected_Icc hb (hrow 0 le_rfl) hb' fun x hx => by have := hB (x, 0) ⟨hx, self_mem_Ici⟩; dsimp only at this; rwa [d2] at this
  -- along the path, from one real point
  have hcol : ∀ x ∈ Icc l r, Rl ψ x → ∃ m : ℤ, ∀ t ∈ Ici (0 : ℝ), B (x, t) = (ψ x - Δ t).arg + 2 * π * m := fun x hx hR => by
    refine lifts_const isPreconnected_Ici (hBc.comp (continuousOn_const.prodMk continuousOn_id) fun t ht => ⟨hx, ht⟩) (fun t ht => ?_) (fun t ht => hB (x, t) ⟨hx, ht⟩)
      fun t ht => argOf_arg (sub_ne_zero.2 (d4 t ht x))
    refine (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inr ?_))).comp_continuousWithinAt (continuousWithinAt_const.sub (d1 t ht))
    have : 0 < (Δ t).im := d3 t ht
    rw [Complex.sub_im, show (ψ x).im = 0 from hR]; linarith
  obtain ⟨m, hm⟩ := hcol l (left_mem_Icc.2 hlr) hl
  obtain ⟨m', hm'⟩ := hcol r (right_mem_Icc.2 hlr) hr
  -- far away
  have hmm : m = m' := by
    obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn hψ).isBounded.exists_norm_le
    obtain ⟨t, ht0, ht⟩ := ((eventually_ge_atTop (0 : ℝ)).and (d5.eventually_gt_atTop (max C 0))).exists
    have hΔ : Δ t ≠ 0 := norm_pos_iff.1 ((le_max_right _ _).trans_lt ht)
    have hs : ∀ x ∈ Icc l r, 0 < (1 - ψ x / Δ t).re := fun x hx => by
      have h1 : ‖ψ x / Δ t‖ < 1 := by
        rw [norm_div, div_lt_one (norm_pos_iff.2 hΔ)]
        exact (hC _ ⟨x, hx, rfl⟩).trans_lt ((le_max_left _ _).trans_lt ht)
      have h2 := (Complex.re_le_norm (ψ x / Δ t)).trans_lt h1
      rw [Complex.sub_re, Complex.one_re]; linarith
    obtain ⟨j, hj⟩ := lifts_const isPreconnected_Icc (a := fun x => B (x, t)) (b := fun x : ℝ => (-Δ t).arg + (1 - ψ x / Δ t).arg) (hrow t ht0) (fun x hx => by
        refine ContinuousWithinAt.add continuousWithinAt_const ?_
        exact (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl (hs x hx)))).comp_continuousWithinAt (f := fun x : ℝ => 1 - ψ x / Δ t) (continuousWithinAt_const.sub ((hψ x hx).div_const (Δ t))))
      (fun x hx => hB (x, t) ⟨hx, ht0⟩) fun x hx => by
        have h1 : ψ x - Δ t = -Δ t * (1 - ψ x / Δ t) := by field_simp; ring
        dsimp only
        rw [h1]
        exact argOf_add (argOf_arg (neg_ne_zero.2 hΔ)) (argOf_arg fun h => by have := hs x hx; rw [h] at this; exact lt_irrefl _ this)
    have a1 := hj l (left_mem_Icc.2 hlr)
    have a2 := hj r (right_mem_Icc.2 hlr)
    have a3 := hm t ht0
    have a4 := hm' t ht0
    have c1 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (hs l (left_mem_Icc.2 hlr)))
    have c2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (hs r (right_mem_Icc.2 hlr)))
    have c3 : ∀ x : ℝ, Rl ψ x → (ψ x - Δ t).arg ∈ Ioo (-π) 0 := fun x hx => by
      have h1 : 0 < (Δ t - ψ x).im := by rw [Complex.sub_im, show (ψ x).im = 0 from hx, sub_zero]; exact d3 t ht0
      have h2 := arg_up_mem h1
      rw [← neg_sub, arg_neg_up h1]
      constructor <;> linarith [h2.1, h2.2]
    have c4 := c3 l hl
    have c5 := c3 r hr
    rw [abs_lt] at c1 c2
    have hp := Real.pi_pos
    have h6 : (2 * π) * ((m' : ℝ) - m) < 2 * π * 1 := by linarith [c4.1, c4.2, c5.1, c5.2, c1.1, c1.2, c2.1, c2.2]
    have h7 : (2 * π) * ((m : ℝ) - m') < 2 * π * 1 := by linarith [c4.1, c4.2, c5.1, c5.2, c1.1, c1.2, c2.1, c2.2]
    have h8 : (m' : ℝ) - m < 1 := lt_of_mul_lt_mul_left h6 (by positivity)
    have h9 : (m : ℝ) - m' < 1 := lt_of_mul_lt_mul_left h7 (by positivity)
    have h10 : m' - m < 1 := by exact_mod_cast h8
    have h11 : m - m' < 1 := by exact_mod_cast h9
    omega
  have e1 := hk l (left_mem_Icc.2 hlr)
  have e2 := hk r (right_mem_Icc.2 hlr)
  have e3 := hm 0 self_mem_Ici
  have e4 := hm' 0 self_mem_Ici
  rw [d2] at e3 e4
  rw [hmm] at e3
  linarith

/-- `Θ` is an argument of the quotient. -/
def IsTh (ψ : ℂ → ℂ) (J : Set ℝ) (Θ : ℂ × ℂ → ℝ) : Prop := ContinuousOn Θ (Prs J) ∧ ∀ e ∈ Prs J, ArgOf (Θ e) (quo ψ e)

variable {Θ : ℂ × ℂ → ℝ} (T : IsTh ψ J Θ)
include T

theorem one_turn {x : ℝ} (hx : Rl ψ x) : ∃ n : ℤ, ∀ w ∈ Pc, w ≠ x → Θ (x, w) = (ψ w - ψ x).arg - (w - x).arg + 2 * π * n := by
  have hP : ∀ w ∈ Pc \ {(x : ℂ)}, ((x : ℂ), w) ∈ Prs J := fun w hw => ⟨pc_real x, hw.1, fun h => absurd h.symm hw.2⟩
  have h1 : ∀ w ∈ Pc \ {(x : ℂ)}, ψ w - ψ x ∈ {z : ℂ | 0 ≤ z.im} \ {0} := fun w hw => by
    refine ⟨?_, fun h => hw.2 (F.inj hw.1 (pc_real x) (sub_eq_zero.1 h))⟩
    have : 0 ≤ (ψ w).im := F.up hw.1
    show 0 ≤ (ψ w - ψ x).im
    rw [Complex.sub_im, show (ψ x).im = 0 from hx, sub_zero]; exact this
  have h2 : ∀ w ∈ Pc \ {(x : ℂ)}, w - x ∈ {z : ℂ | 0 ≤ z.im} \ {0} := fun w hw => by
    refine ⟨?_, fun h => hw.2 (sub_eq_zero.1 h)⟩
    have : 0 ≤ w.im := hw.1
    show 0 ≤ (w - x).im
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact this
  have hc : ((x : ℂ) + Complex.I) ∈ Pc \ {(x : ℂ)} := ⟨by simp [Pc], fun h => by simp at h⟩
  obtain ⟨n, hn⟩ := lifts_const (S := Pc \ {(x : ℂ)}) ((pc_diff_star x).isPathConnected hc).isConnected.isPreconnected
    (a := fun w => Θ (x, w)) (b := fun w => (ψ w - ψ x).arg - (w - x).arg) (f := fun w => (ψ w - ψ x) / (w - x))
    (T.1.comp (continuousOn_const.prodMk continuousOn_id) hP)
    ((arg_cont_up.comp ((F.cont.mono sdiff_subset).sub continuousOn_const) h1).sub (arg_cont_up.comp (continuousOn_id.sub continuousOn_const) h2))
    (fun w hw => by have := T.2 _ (hP w hw); rwa [quo_swap, quo_ne (fun h => hw.2 h)] at this)
    fun w hw => argOf_sub (argOf_arg (h1 w hw).2) (argOf_arg (h2 w hw).2)
  exact ⟨n, fun w hw hne => hn w ⟨hw, hne⟩⟩

/-- **The number of turns is the same at all real points with real values.** -/
theorem same_turn {l r : ℝ} (hlr : l ≤ r) (hl : Rl ψ l) (hr : Rl ψ r) {n m : ℤ} (hn : ∀ w ∈ Pc, w ≠ l → Θ (l, w) = (ψ w - ψ l).arg - (w - l).arg + 2 * π * n)
    (hm : ∀ w ∈ Pc, w ≠ r → Θ (r, w) = (ψ w - ψ r).arg - (w - r).arg + 2 * π * m) : n = m := by
  have hI : Complex.I ∈ Pc := by simp [Pc]
  have hne : ∀ x : ℝ, Complex.I ≠ x := fun x h => by have := congrArg Complex.im h; simp at this
  have hP : ∀ x : ℝ, ((x : ℂ), Complex.I) ∈ Prs J := fun x => ⟨pc_real x, hI, fun h => absurd h.symm (hne x)⟩
  have hs : ∀ x : ℝ, (x : ℂ) - Complex.I ∈ Complex.slitPlane := fun x => Complex.mem_slitPlane_iff.2 (Or.inr (by simp))
  have key := F.arg_change (b := fun x : ℝ => Θ (x, Complex.I) + ((x : ℂ) - Complex.I).arg) hlr
    ((T.1.comp (Complex.continuous_ofReal.continuousOn.prodMk continuousOn_const) fun x _ => hP x).add
      (Continuous.continuousOn (continuous_iff_continuousAt.2 fun x => (Complex.continuousAt_arg (hs x)).comp (f := fun x : ℝ => (x : ℂ) - Complex.I)
        (Complex.continuous_ofReal.sub continuous_const).continuousAt)))
    (fun x _ => by
      have h1 := T.2 _ (hP x)
      rw [quo_ne (Ne.symm (hne x))] at h1
      have h2 := argOf_add h1 (argOf_arg (sub_ne_zero.2 (Ne.symm (hne x))))
      rwa [div_mul_cancel₀ _ (sub_ne_zero.2 (Ne.symm (hne x)))] at h2) hl hr
  have hψ : 0 < (ψ Complex.I).im := F.maps (show 0 < Complex.I.im by simp)
  have e1 : ∀ x : ℝ, Rl ψ x → (ψ x - ψ Complex.I).arg = (ψ Complex.I - ψ x).arg - π := fun x hx => by
    rw [← neg_sub]; exact arg_neg_up (by rw [Complex.sub_im, show (ψ x).im = 0 from hx, sub_zero]; exact hψ)
  have e2 : ∀ x : ℝ, ((x : ℂ) - Complex.I).arg = (Complex.I - x).arg - π := fun x => by
    rw [← neg_sub]; exact arg_neg_up (by simp)
  have a1 := hn _ hI (hne l)
  have a2 := hm _ hI (hne r)
  rw [e1 l hl, e1 r hr, e2 l, e2 r, a1, a2] at key
  have h3 : (2 * π) * ((m : ℝ) - n) = 0 := by linarith
  rcases mul_eq_zero.1 h3 with h | h
  · exact absurd h (by positivity)
  · have : (n : ℝ) = m := by linarith
    exact_mod_cast this

theorem th_symm {e : ℂ × ℂ} (he : e ∈ Prs J) : Θ e = Θ e.swap := by
  have hsw : ∀ e ∈ Prs J, e.swap ∈ Prs J := fun e he => ⟨he.2.1, he.1, fun h => by
    have h' : e.1 = e.2 := h.symm
    show e.2 ∈ H ∨ ∃ x ∈ J, (x : ℂ) = e.2
    rw [← h']; exact he.2.2 h'⟩
  obtain ⟨n, hn⟩ := lifts_const ((prs_star J).isPathConnected (prs_center J)).isConnected.isPreconnected T.1 (T.1.comp continuous_swap.continuousOn hsw) T.2
    fun e he => by have := T.2 _ (hsw e he); rwa [show quo ψ e.swap = quo ψ e from quo_swap ψ e.2 e.1] at this
  have h1 := hn _ (prs_center J)
  have h2 : 2 * π * (n : ℝ) = 0 := by
    have : Θ (Complex.I, Complex.I) = Θ (Complex.I, Complex.I) + 2 * π * n := h1
    linarith
  have := hn e he
  rw [h2, add_zero] at this; exact this

omit T in
/-- **`ψ` is increasing on the real points with real values.** -/
theorem mono {x y : ℝ} (hxy : x < y) (hx : Rl ψ x) (hy : Rl ψ y) : (ψ x).re < (ψ y).re := by
  obtain ⟨Θ, T⟩ : ∃ Θ, IsTh ψ J Θ := F.exists_arg
  obtain ⟨n, hn⟩ := F.one_turn T hx
  obtain ⟨m, hm⟩ := F.one_turn T hy
  obtain rfl := F.same_turn T hxy.le hx hy hn hm
  have hne : (y : ℂ) ≠ x := fun h => hxy.ne' (Complex.ofReal_injective h)
  have a1 := hn y (pc_real y) hne
  have a2 := hm x (pc_real x) hne.symm
  have a3 : Θ (x, y) = Θ (y, x) := F.th_symm T (e := (x, y)) ⟨pc_real x, pc_real y, fun h => absurd h.symm hne⟩
  have r : ∀ u : ℝ, Rl ψ u → ψ u = ((ψ u).re : ℂ) := fun u hu => Complex.ext (by simp) (by rw [Complex.ofReal_im]; exact hu)
  by_contra hle
  have hlt : (ψ y).re < (ψ x).re := lt_of_le_of_ne (not_lt.1 hle) fun h => hne (F.inj (pc_real y) (pc_real x) (by rw [r x hx, r y hy, h]))
  rw [r x hx, r y hy, ← Complex.ofReal_sub, ← Complex.ofReal_sub, Complex.arg_ofReal_of_neg (by linarith), Complex.arg_ofReal_of_nonneg (by linarith)] at a1
  rw [r x hx, r y hy, ← Complex.ofReal_sub, ← Complex.ofReal_sub, Complex.arg_ofReal_of_nonneg (by linarith), Complex.arg_ofReal_of_neg (by linarith)] at a2
  have := Real.pi_pos
  linarith

omit T in
/-- **One argument of the derivative has the limit `0` at the flat points.** -/
theorem lift (h0 : (0 : ℝ) ∈ J) : ∃ β : ℂ → ℝ, Lift H ψ β ∧ ∀ x ∈ J, Tendsto β (𝓝[H] (x : ℂ)) (𝓝 0) := by
  obtain ⟨Θ, T⟩ : ∃ Θ, IsTh ψ J Θ := F.exists_arg
  obtain ⟨n, hn⟩ := F.one_turn T (F.real 0 h0)
  have hall : ∀ x ∈ J, ∀ w ∈ Pc, w ≠ x → Θ (x, w) = (ψ w - ψ x).arg - (w - x).arg + 2 * π * n := fun x hx => by
    obtain ⟨m, hm⟩ := F.one_turn T (F.real x hx)
    have : n = m := by
      rcases le_total 0 x with h | h
      · exact F.same_turn T h (F.real 0 h0) (F.real x hx) hn hm
      · exact (F.same_turn T h (F.real x hx) (F.real 0 h0) hm hn).symm
    rw [this]; exact hm
  have hsh : ∀ {a : ℝ} {z : ℂ}, ArgOf a z → ArgOf (a - 2 * π * n) z := fun {a z} h => ⟨h.1, by
    rw [show cis (a - 2 * π * n) = cis a from cis_eq_iff.2 ⟨-n, by push_cast; ring⟩]; exact h.2⟩
  have hD : ∀ z ∈ H, (z, z) ∈ Prs J := fun z hz => ⟨H_sub_Pc hz, H_sub_Pc hz, fun _ => Or.inl hz⟩
  have hdc : Continuous fun z : ℂ => (z, z) := continuous_id.prodMk continuous_id
  refine ⟨fun z => Θ (z, z) - 2 * π * n, ⟨(T.1.comp hdc.continuousOn hD).sub continuousOn_const, fun z hz => ?_⟩, fun x hx => ?_⟩
  · have h1 := T.2 _ (hD z hz)
    rw [quo_eq, derivWithin_of_mem_nhds (mem_of_superset (isOpen_H.mem_nhds hz) H_sub_Pc)] at h1
    exact hsh h1
  · have hPx : ((x : ℂ), (x : ℂ)) ∈ Prs J := ⟨pc_real x, pc_real x, fun _ => Or.inr ⟨x, hx, rfl⟩⟩
    have t1 : Tendsto (fun z : ℂ => Θ (z, z)) (𝓝[H] (x : ℂ)) (𝓝 (Θ (x, x))) :=
      (T.1 _ hPx).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨(hdc.tendsto (x : ℂ)).mono_left nhdsWithin_le_nhds, by filter_upwards [self_mem_nhdsWithin] with z hz using hD z hz⟩)
    have t2 : Tendsto (fun z : ℂ => Θ (x, z)) (𝓝[H] (x : ℂ)) (𝓝 (Θ (x, x))) :=
      (T.1 _ hPx).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨((continuous_const.prodMk continuous_id).tendsto (x : ℂ)).mono_left nhdsWithin_le_nhds, by
        filter_upwards [self_mem_nhdsWithin] with z hz
        exact ⟨pc_real x, H_sub_Pc hz, fun h => by
          have hz : 0 < z.im := hz
          have h : (x : ℂ) = z := h
          rw [← h, Complex.ofReal_im] at hz; exact absurd hz (lt_irrefl _)⟩⟩)
    have hcl : (𝓝[H] (x : ℂ)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, show H = {z : ℂ | 0 < z.im} from rfl, Complex.closure_setOfPred_lt_im]
      simp
    have hb : |Θ (x, x) - 2 * π * n| ≤ π := by
      refine le_of_tendsto ((t2.sub_const (2 * π * n)).abs) ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hz' : 0 < z.im := hz
      have hne : z ≠ x := fun h => by rw [h, Complex.ofReal_im] at hz'; exact lt_irrefl _ hz'
      rw [hall x hx z (H_sub_Pc hz) hne]
      have b1 := arg_up_mem (z := ψ z - ψ x) (by rw [Complex.sub_im, F.real x hx, sub_zero]; exact F.maps hz)
      have b2 := arg_up_mem (z := z - x) (by rw [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact hz')
      rw [abs_le]; constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
    obtain ⟨c, hc, hcd⟩ := F.pos x hx
    have h1 := hsh (T.2 _ hPx)
    rw [quo_eq, hcd] at h1
    obtain ⟨k, hk⟩ := argOf_eq h1 (argOf_arg h1.1)
    rw [Complex.arg_ofReal_of_nonneg hc.le, zero_add] at hk
    have hk0 : k = 0 := by
      rw [hk, abs_le] at hb
      have hp := Real.pi_pos
      have c1 : (k : ℝ) < 1 := by nlinarith [hb.2]
      have c2 : (-1 : ℝ) < k := by nlinarith [hb.1]
      have c1 : k < 1 := by exact_mod_cast c1
      have c2 : -1 < k := by exact_mod_cast c2
      omega
    rw [hk0, Int.cast_zero, mul_zero] at hk
    have := t1.sub_const (2 * π * n)
    rwa [hk] at this

end Ord
end IGBlueprint.Lib.N72_8Fin.Tsn.Tte
