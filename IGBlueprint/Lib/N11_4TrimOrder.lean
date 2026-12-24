import IGBlueprint.Lib.N11_4TrimLine

/-!
# Node 11.4: the order of the line under an injective map of the half plane

For the word of the alternative chord the radius of the path's chord has to go on increasing across the places where the two boundaries are not
the same (`TrimSideAt`), where `bdry_line` says nothing.  An injective continuous map of the half plane into itself which keeps infinity keeps
the order of three boundary points at which it has real limits.  It rests on the crossing of two paths in the closed half plane.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N11_4

open Set Filter Topology Metric Complex
open IGBlueprint IGBlueprint.Lib
open scoped Real

/-- A logarithm of `G` moves as the principal logarithm of a turn of `G` which stays off the negative axis. -/
theorem log_move {L G : ℝ → ℂ} {c : ℂ} (hc : c ≠ 0) (hL : ContinuousOn L (Icc 0 1)) (hG : ContinuousOn G (Icc 0 1))
    (he : ∀ s ∈ Icc (0 : ℝ) 1, exp (L s) = G s) (hs : ∀ s ∈ Icc (0 : ℝ) 1, c * G s ∈ slitPlane) :
    L 1 - L 0 = log (c * G 1) - log (c * G 0) := by
  set h : ℝ → ℂ := fun s => L s - log (c * G s) with hh
  have hcont : ContinuousOn h (Icc 0 1) := hL.sub ((continuousOn_const.mul hG).clog hs)
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have o1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hexp : ∀ s ∈ Icc (0 : ℝ) 1, exp (h s) = c⁻¹ := fun s m => by
    have g0 : G s ≠ 0 := right_ne_zero_of_mul (slitPlane_ne_zero (hs s m))
    rw [hh]
    simp only [exp_sub, he s m, exp_log (slitPlane_ne_zero (hs s m))]
    field_simp
  have hint : ∀ s ∈ Icc (0 : ℝ) 1, ∃ n : ℤ, h s = h 0 + n * (2 * π * I) := fun s m =>
    exp_eq_exp_iff_exists_int.1 ((hexp s m).trans (hexp 0 z0).symm)
  have key : h 1 = h 0 := by
    obtain ⟨n, hn⟩ := hint 1 o1
    rcases eq_or_ne n 0 with h0 | h0
    · rw [hn, h0]; simp
    exfalso
    set k : ℝ → ℝ := fun s => ((h s - h 0).im) / (2 * π) with hk
    have kc : ContinuousOn k (Icc 0 1) := (continuous_im.comp_continuousOn (hcont.sub continuousOn_const)).div_const _
    have kv : ∀ s ∈ Icc (0 : ℝ) 1, ∀ m : ℤ, h s = h 0 + m * (2 * π * I) → k s = m := fun s _ m e => by
      have : (h s - h 0).im = m * (2 * π) := by
        rw [e, add_sub_cancel_left]; simp
      rw [hk]; simp only [this]
      field_simp
    have k0 : k 0 = 0 := by simp [hk]
    have k1 : k 1 = n := kv 1 o1 n hn
    have half : ∃ s ∈ Icc (0 : ℝ) 1, k s = 1 / 2 ∨ k s = -(1 / 2) := by
      rcases lt_or_gt_of_ne h0 with hneg | hpos
      · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
        obtain ⟨s, m, e⟩ := intermediate_value_Icc' zero_le_one kc
          (show -(1 / 2 : ℝ) ∈ Icc (k 1) (k 0) from ⟨by rw [k1]; linarith, by rw [k0]; norm_num⟩)
        exact ⟨s, m, Or.inr e⟩
      · have : (1 : ℝ) ≤ n := by exact_mod_cast hpos
        obtain ⟨s, m, e⟩ := intermediate_value_Icc zero_le_one kc
          (show (1 / 2 : ℝ) ∈ Icc (k 0) (k 1) from ⟨by rw [k0]; norm_num, by rw [k1]; linarith⟩)
        exact ⟨s, m, Or.inl e⟩
    obtain ⟨s, m, e⟩ := half
    obtain ⟨j, hj⟩ := hint s m
    rw [kv s m j hj] at e
    have h2 : (2 * j : ℤ) = 1 ∨ (2 * j : ℤ) = -1 := by
      rcases e with e | e
      · exact Or.inl (by exact_mod_cast (show (2 * j : ℝ) = 1 by rw [e]; norm_num))
      · exact Or.inr (by exact_mod_cast (show (2 * j : ℝ) = -1 by rw [e]; norm_num))
    omega
  have := key
  simp only [hh] at this
  linear_combination this

theorem arg_I_mul_sub {a R : ℝ} (hR : 0 < R) : (log (I * ((a : ℂ) - R * I))).im = Real.arctan (a / R) := by
  have e : I * ((a : ℂ) - R * I) = (R : ℂ) + a * I := by
    linear_combination (-(R : ℂ)) * I_mul_I
  rw [e, log_im, arg_of_re_nonneg (by simp [hR.le]), Real.arctan_eq_arcsin]
  congr 1
  have h1 : ‖(R : ℂ) + a * I‖ = R * Real.sqrt (1 + (a / R) ^ 2) := by
    rw [norm_add_mul_I]
    have : R ^ 2 + a ^ 2 = R ^ 2 * (1 + (a / R) ^ 2) := by field_simp
    rw [this, Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR.le]
  have h2 : ((R : ℂ) + a * I).im = a := by simp
  rw [h1, h2, div_div]

/-- **Two paths in the closed half plane whose ends on the line alternate meet.**  The second one goes up to `R i`, above the first. -/
theorem half_cross {γ δ : ℝ → ℂ} {x y z R : ℝ} (hγ : ContinuousOn γ (Icc 0 1)) (hδ : ContinuousOn δ (Icc 0 1))
    (γim : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ (γ s).im) (δim : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (δ t).im)
    (g0 : γ 0 = x) (g1 : γ 1 = y) (d0 : δ 0 = z) (d1 : δ 1 = R * I) (hR : ∀ s ∈ Icc (0 : ℝ) 1, (γ s).im < R)
    (h1 : x < z) (h2 : z < y) : ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, γ s = δ t := by
  by_contra hne
  push Not at hne
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have o1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have R0 : 0 < R := by
    have := hR 0 z0
    rw [g0] at this; simpa using this
  set P : ℝ → ℝ := fun s => (projIcc (0 : ℝ) 1 zero_le_one s : ℝ) with hP
  have Pm : ∀ s, P s ∈ Icc (0 : ℝ) 1 := fun s => (projIcc (0 : ℝ) 1 zero_le_one s).2
  have Pid : ∀ s ∈ Icc (0 : ℝ) 1, P s = s := fun s m => by rw [hP]; simp only [projIcc_of_mem _ m]
  have Pc : Continuous P := continuous_subtype_val.comp continuous_projIcc
  have F0 : ∀ p : ℝ × ℝ, γ (P p.1) - δ (P p.2) ≠ 0 := fun p => sub_ne_zero.2 (hne _ (Pm _) _ (Pm _))
  have Fc : Continuous fun p : ℝ × ℝ => γ (P p.1) - δ (P p.2) :=
    (hγ.comp_continuous (Pc.comp continuous_fst) fun p => Pm _).sub (hδ.comp_continuous (Pc.comp continuous_snd) fun p => Pm _)
  -- a logarithm on the whole plane
  obtain ⟨L, ⟨-, hL⟩, -⟩ := isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨fun p : ℝ × ℝ => (⟨_, F0 p⟩ : {z : ℂ // z ≠ 0}), Fc.subtype_mk _⟩ (0, 0) (log (γ (P 0) - δ (P 0)))
    (Subtype.ext (exp_log (F0 (0, 0))))
  have eL : ∀ p : ℝ × ℝ, exp (L p) = γ (P p.1) - δ (P p.2) := fun p => congrArg Subtype.val (congrFun hL p)
  have slit : ∀ {c w : ℂ}, w ≠ 0 → (c = -I ∧ 0 ≤ w.im) ∨ (c = I ∧ w.im ≤ 0) → c * w ∈ slitPlane := by
    intro c w w0 h
    have key : 0 ≤ (c * w).re ∧ ((c * w).re = 0 → (c * w).im ≠ 0) := by
      rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · have r : (-I * w).re = w.im := by simp
        have i : (-I * w).im = -w.re := by simp
        refine ⟨r ▸ h, fun k k' => w0 (Complex.ext ?_ (r ▸ k))⟩
        rw [i] at k'; simpa using k'
      · have r : (I * w).re = -w.im := by simp
        have i : (I * w).im = w.re := by simp
        refine ⟨by rw [r]; linarith, fun k k' => w0 (Complex.ext (i ▸ k') ?_)⟩
        rw [r] at k; simpa using k
    rcases key.1.lt_or_eq with k | k
    · exact Or.inl k
    · exact Or.inr (key.2 k.symm)
  -- the four sides
  have side : ∀ (q : ℝ → ℝ × ℝ) (c : ℂ), Continuous q → (c = -I ∨ c = I) →
      (∀ s ∈ Icc (0 : ℝ) 1, (c = -I ∧ 0 ≤ (γ (P (q s).1) - δ (P (q s).2)).im) ∨ (c = I ∧ (γ (P (q s).1) - δ (P (q s).2)).im ≤ 0)) →
      L (q 1) - L (q 0) = log (c * (γ (P (q 1).1) - δ (P (q 1).2))) - log (c * (γ (P (q 0).1) - δ (P (q 0).2))) := by
    intro q c hq hc h
    refine log_move (L := fun s => L (q s)) (G := fun s => γ (P (q s).1) - δ (P (q s).2)) (c := c) ?_
      (L.continuous.comp hq).continuousOn (Fc.comp hq).continuousOn (fun s _ => eL (q s)) (fun s m => slit (F0 _) (h s m))
    rcases hc with rfl | rfl
    · exact neg_ne_zero.2 I_ne_zero
    · exact I_ne_zero
  have bottom := side (fun s => (s, 0)) (-I) (by fun_prop) (Or.inl rfl) fun s m => Or.inl ⟨rfl, by
    simp only [Pid s m, Pid 0 z0, d0, sub_im, ofReal_im, sub_zero]; exact γim s m⟩
  have right := side (fun t => (1, t)) I (by fun_prop) (Or.inr rfl) fun t m => Or.inr ⟨rfl, by
    simp only [Pid t m, Pid 1 o1, g1, sub_im, ofReal_im, zero_sub]; linarith [δim t m]⟩
  have top := side (fun s => (s, 1)) I (by fun_prop) (Or.inr rfl) fun s m => Or.inr ⟨rfl, by
    have e : ((R : ℂ) * I).im = R := by simp
    simp only [Pid s m, Pid 1 o1, d1, sub_im, e]; linarith [hR s m]⟩
  have left := side (fun t => (0, t)) I (by fun_prop) (Or.inr rfl) fun t m => Or.inr ⟨rfl, by
    simp only [Pid t m, Pid 0 z0, g0, sub_im, ofReal_im, zero_sub]; linarith [δim t m]⟩
  simp only [Pid 0 z0, Pid 1 o1, g0, g1, d0, d1] at bottom right top left
  have total := congrArg Complex.im (show (L (1, 0) - L (0, 0)) + (L (1, 1) - L (1, 0)) - (L (1, 1) - L (0, 1)) - (L (0, 1) - L (0, 0)) = 0 by ring)
  rw [bottom, right, top, left] at total
  simp only [sub_im, add_im, zero_im, arg_I_mul_sub R0] at total
  -- the arguments at the corners on the line
  have yz : (0 : ℝ) < y - z := by linarith
  have xz : x - z < 0 := by linarith
  have a1 : (log (-I * ((y : ℂ) - z))).im = -(π / 2) := by
    have e : -I * ((y : ℂ) - z) = ((y - z : ℝ) : ℂ) * -I := by push_cast; ring
    rw [e, log_im, arg_real_mul _ yz, arg_neg_I]
  have a2 : (log (-I * ((x : ℂ) - z))).im = π / 2 := by
    have e : -I * ((x : ℂ) - z) = ((z - x : ℝ) : ℂ) * I := by push_cast; ring
    rw [e, log_im, arg_real_mul _ (by linarith), arg_I]
  have a3 : (log (I * ((y : ℂ) - z))).im = π / 2 := by
    have e : I * ((y : ℂ) - z) = ((y - z : ℝ) : ℂ) * I := by push_cast; ring
    rw [e, log_im, arg_real_mul _ yz, arg_I]
  have a4 : (log (I * ((x : ℂ) - z))).im = -(π / 2) := by
    have e : I * ((x : ℂ) - z) = ((z - x : ℝ) : ℂ) * -I := by push_cast; ring
    rw [e, log_im, arg_real_mul _ (by linarith), arg_neg_I]
  rw [a1, a2, a3, a4] at total
  linarith [Real.pi_pos]

/-- **The order of three points of the line is kept.** -/
theorem line_order {F : ℂ → ℂ} (hc : ContinuousOn F H) (hi : InjOn F H) (hm : MapsTo F H H)
    (hinf : ∀ M : ℝ, ∃ T : ℝ, ∀ w ∈ H, T < ‖w‖ → M < ‖F w‖) {t0 t1 t2 y0 y1 y2 : ℝ} (t01 : t0 < t1) (t12 : t1 < t2)
    (h0 : Tendsto F (𝓝[H] (t0 : ℂ)) (𝓝 (y0 : ℂ))) (h1 : Tendsto F (𝓝[H] (t1 : ℂ)) (𝓝 (y1 : ℂ)))
    (h2 : Tendsto F (𝓝[H] (t2 : ℂ)) (𝓝 (y2 : ℂ))) (y01 : y0 < y1) (y02 : y0 < y2) : y1 ≤ y2 := by
  by_contra hlt
  replace hlt : y2 < y1 := not_le.1 hlt
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have o1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- the first path: the half circle from `t0` to `t1`
  set w : ℝ → ℂ := fun s => (((t0 + t1) / 2 - (t1 - t0) / 2 * Real.cos (π * s) : ℝ) : ℂ) +
    (((t1 - t0) / 2 * Real.sin (π * s) : ℝ) : ℂ) * I with hw
  have wc : Continuous w := by rw [hw]; fun_prop
  have wre : ∀ s, (w s).re = (t0 + t1) / 2 - (t1 - t0) / 2 * Real.cos (π * s) := fun s => by
    simp only [hw, add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im]; ring
  have wim : ∀ s, (w s).im = (t1 - t0) / 2 * Real.sin (π * s) := fun s => by
    simp only [hw, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]; ring
  have wH : ∀ s ∈ Ioo (0 : ℝ) 1, w s ∈ H := fun s m => by
    show 0 < (w s).im
    rw [wim]
    exact mul_pos (by linarith) (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos m.1)
      (by nlinarith [Real.pi_pos, m.2]))
  have w0 : w 0 = t0 := by
    apply Complex.ext
    · rw [wre]; simp; ring
    · rw [wim]; simp
  have w1 : w 1 = t1 := by
    apply Complex.ext
    · rw [wre]; simp; ring
    · rw [wim]; simp
  set γ : ℝ → ℂ := fun s => if s = 0 then (y0 : ℂ) else if s = 1 then (y1 : ℂ) else F (w s) with hγ
  have γ0 : γ 0 = y0 := by simp [hγ]
  have γ1 : γ 1 = y1 := by simp [hγ]
  have γin : ∀ s ∈ Ioo (0 : ℝ) 1, γ s = F (w s) := fun s m => by simp [hγ, m.1.ne', m.2.ne]
  have cases01 : ∀ s ∈ Icc (0 : ℝ) 1, s = 0 ∨ s = 1 ∨ s ∈ Ioo (0 : ℝ) 1 := fun s m => by
    rcases m.1.lt_or_eq with a | a
    · rcases m.2.lt_or_eq with b | b
      exacts [Or.inr (Or.inr ⟨a, b⟩), Or.inr (Or.inl b)]
    exact Or.inl a.symm
  have γc : ContinuousOn γ (Icc 0 1) := by
    have ends : ∀ (e : ℝ) (t y : ℝ), w e = t → γ e = y → Tendsto F (𝓝[H] (t : ℂ)) (𝓝 (y : ℂ)) →
        (∀ᶠ s in 𝓝[Icc (0 : ℝ) 1 \ {e}] e, s ∈ Ioo (0 : ℝ) 1) → ContinuousWithinAt γ (Icc 0 1) e := by
      intro e t y we ge hF hin
      rw [← continuousWithinAt_sdiff_self]
      show Tendsto γ (𝓝[Icc (0 : ℝ) 1 \ {e}] e) (𝓝 (γ e))
      rw [ge]
      have : Tendsto w (𝓝[Icc (0 : ℝ) 1 \ {e}] e) (𝓝[H] (t : ℂ)) := tendsto_nhdsWithin_iff.2
        ⟨we ▸ wc.continuousWithinAt, hin.mono fun s m => wH s m⟩
      exact (hF.comp this).congr' (hin.mono fun s m => (γin s m).symm)
    intro s m
    rcases cases01 s m with rfl | rfl | m'
    · refine ends 0 t0 y0 w0 γ0 h0 ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one' ℝ))] with s a b
      exact ⟨a.1.1.lt_of_ne fun k => a.2 k.symm, b⟩
    · refine ends 1 t1 y1 w1 γ1 h1 ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (zero_lt_one' ℝ))] with s a b
      exact ⟨b, a.1.2.lt_of_ne fun k => a.2 k⟩
    · have : ContinuousAt (fun s => F (w s)) s := (hc.continuousAt (N1_1.isOpen_H.mem_nhds (wH s m'))).comp wc.continuousAt
      exact (this.congr (Filter.mem_of_superset (isOpen_Ioo.mem_nhds m') fun u hu => (γin u hu).symm)).continuousWithinAt
  have γim : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ (γ s).im := fun s m => by
    rcases cases01 s m with rfl | rfl | m'
    · rw [γ0]; simp
    · rw [γ1]; simp
    · rw [γin s m']
      exact le_of_lt (hm (wH s m'))
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn γc
  -- the second path: up from `t2`, then round to the imaginary axis
  obtain ⟨T, hT⟩ := hinf (max B 0)
  set T' : ℝ := max T 0 + 1 with hT'
  have T'0 : 0 < T' := by have := le_max_right T 0; rw [hT']; linarith
  set v : ℝ → ℂ := fun τ => (t2 : ℂ) + (τ : ℂ) * I with hv
  have vim : ∀ τ, (v τ).im = τ := fun τ => by simp [hv]
  have vc : Continuous v := by rw [hv]; fun_prop
  have vH : ∀ τ, 0 < τ → v τ ∈ H := fun τ h => show 0 < (v τ).im by rw [vim]; exact h
  set e : ℂ := F (v T') with he
  have eH : e ∈ H := hm (vH _ T'0)
  have eM : max B 0 < ‖e‖ := by
    refine hT _ (vH _ T'0) ?_
    have h1 : T' ≤ ‖v T'‖ := by
      have := abs_im_le_norm (v T')
      rw [vim, abs_of_pos T'0] at this
      exact this
    have := le_max_left T 0
    rw [hT'] at h1 ⊢; linarith
  set R : ℝ := ‖e‖ with hR
  have R0 : 0 < R := lt_of_le_of_lt (le_max_right B 0) eM
  set p : ℝ → ℂ := fun σ => if σ = 0 then (y2 : ℂ) else F (v (σ * T')) with hp
  have pc : ContinuousOn p (Icc 0 1) := by
    intro σ m
    rcases m.1.lt_or_eq with a | a
    · have : ContinuousAt (fun σ => F (v (σ * T'))) σ :=
        ContinuousAt.comp (g := F) (f := fun σ => v (σ * T'))
          (hc.continuousAt (N1_1.isOpen_H.mem_nhds (vH _ (mul_pos a T'0))))
          (vc.comp (continuous_id.mul continuous_const)).continuousAt
      exact (this.congr (Filter.mem_of_superset (isOpen_Ioi.mem_nhds a) fun u hu => by
        simp [hp, (show (0 : ℝ) < u from hu).ne'])).continuousWithinAt
    · subst a
      rw [← continuousWithinAt_sdiff_self]
      show Tendsto p (𝓝[Icc (0 : ℝ) 1 \ {0}] 0) (𝓝 (p 0))
      have p0 : p 0 = y2 := by simp [hp]
      rw [p0]
      have pos : ∀ᶠ σ in 𝓝[Icc (0 : ℝ) 1 \ {0}] 0, (0 : ℝ) < σ :=
        eventually_mem_nhdsWithin.mono fun s a => a.1.1.lt_of_ne fun k => a.2 k.symm
      have v0 : v (0 * T') = t2 := by simp [hv]
      have : Tendsto (fun σ => v (σ * T')) (𝓝[Icc (0 : ℝ) 1 \ {0}] 0) (𝓝[H] (t2 : ℂ)) := tendsto_nhdsWithin_iff.2
        ⟨v0 ▸ (vc.comp (continuous_id.mul continuous_const)).continuousWithinAt, pos.mono fun s a => vH _ (mul_pos a T'0)⟩
      exact (h2.comp this).congr' (pos.mono fun s a => by simp [hp, a.ne'])
  set θ : ℝ → ℝ := fun σ => arg e + σ * (π / 2 - arg e) with hθ
  set q : ℝ → ℂ := fun σ => (R : ℂ) * exp ((θ σ : ℂ) * I) with hq
  have θm : ∀ σ ∈ Icc (0 : ℝ) 1, θ σ ∈ Ioo 0 π := fun σ m => by
    have a1 : 0 < arg e := by
      refine (arg_nonneg_iff.2 (le_of_lt eH)).lt_of_ne fun k => ?_
      exact (ne_of_gt (show 0 < e.im from eH)) (arg_eq_zero_iff.1 k.symm).2
    have a2 : arg e < π := arg_lt_pi_iff.2 (Or.inr (ne_of_gt eH))
    have e1 : θ σ = (1 - σ) * arg e + σ * (π / 2) := by rw [hθ]; ring
    have := Real.pi_pos
    constructor <;> rw [e1]
    · rcases m.2.lt_or_eq with k | k
      · nlinarith [mul_pos (sub_pos.2 k) a1, mul_nonneg m.1 (show 0 ≤ π / 2 by linarith)]
      · rw [k]; linarith
    · nlinarith [mul_le_mul_of_nonneg_left a2.le (sub_nonneg.2 m.2), m.1]
  have qn : ∀ σ, ‖q σ‖ = R := fun σ => by
    rw [hq]; simp only [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg R0.le]
  have qim : ∀ σ ∈ Icc (0 : ℝ) 1, 0 < (q σ).im := fun σ m => by
    have : (q σ).im = R * Real.sin (θ σ) := by
      rw [hq]; simp only [im_ofReal_mul, exp_ofReal_mul_I_im]
    rw [this]; exact mul_pos R0 (Real.sin_pos_of_pos_of_lt_pi (θm σ m).1 (θm σ m).2)
  have q0 : q 0 = e := by
    have : θ 0 = arg e := by simp [hθ]
    rw [hq]; simp only [this, hR]; exact norm_mul_exp_arg_mul_I e
  have q1 : q 1 = R * I := by
    have : θ 1 = π / 2 := by rw [hθ]; ring
    rw [hq]; simp only [this]; rw [show ((π / 2 : ℝ) : ℂ) = (π : ℂ) / 2 by push_cast; ring, exp_pi_div_two_mul_I]
  have qc : Continuous q := by rw [hq, hθ]; fun_prop
  -- glued
  set δ : ℝ → ℂ := fun τ => if τ ≤ 1 / 2 then p (2 * τ) else q (2 * τ - 1) with hδ
  have pT : p 1 = e := by simp [hp, he]
  have δc : ContinuousOn δ (Icc 0 1) := by
    have e1 : Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 := (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
    rw [e1]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · refine (pc.comp (continuousOn_const.mul continuousOn_id) fun τ m => ?_).congr fun τ m => if_pos m.2
      show 2 * τ ∈ Icc (0 : ℝ) 1
      exact ⟨by linarith [m.1], by linarith [m.2]⟩
    · refine (qc.comp (by fun_prop : Continuous fun τ : ℝ => 2 * τ - 1)).continuousOn.congr fun τ m => ?_
      rcases m.1.lt_or_eq with k | k
      · exact if_neg (not_le.2 k)
      · subst k
        have a : (2 * (1 / 2) : ℝ) = 1 := by norm_num
        have b : (2 * (1 / 2) - 1 : ℝ) = 0 := by norm_num
        simp only [hδ, le_refl, if_true, Function.comp_apply, b, q0]; rw [a, pT]
  have δ0 : δ 0 = y2 := by
    have : (0 : ℝ) ≤ 1 / 2 := by norm_num
    simp only [hδ, if_pos this, mul_zero, hp, if_true]
  have δ1 : δ 1 = R * I := by
    have a : ¬ (1 : ℝ) ≤ 1 / 2 := by norm_num
    have b : (2 * 1 - 1 : ℝ) = 1 := by norm_num
    simp only [hδ, if_neg a, b, q1]
  have δpts : ∀ τ ∈ Icc (0 : ℝ) 1, δ τ = y2 ∨ (∃ σ, 0 < σ ∧ δ τ = F (v σ)) ∨ (‖δ τ‖ = R ∧ 0 < (δ τ).im) := fun τ m => by
    by_cases k : τ ≤ 1 / 2
    · rcases m.1.lt_or_eq with a | a
      · refine Or.inr (Or.inl ⟨2 * τ * T', mul_pos (by linarith) T'0, ?_⟩)
        simp only [hδ, if_pos k, hp, if_neg (show (2 * τ) ≠ 0 by linarith)]
      · subst a; exact Or.inl δ0
    · have m' : 2 * τ - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [not_le.1 k], by linarith [m.2]⟩
      have : δ τ = q (2 * τ - 1) := if_neg k
      exact Or.inr (Or.inr ⟨by rw [this, qn], by rw [this]; exact qim _ m'⟩)
  have δim : ∀ τ ∈ Icc (0 : ℝ) 1, 0 ≤ (δ τ).im := fun τ m => by
    rcases δpts τ m with a | ⟨σ, s, a⟩ | ⟨-, a⟩
    · rw [a]; simp
    · rw [a]; exact le_of_lt (hm (vH σ s))
    · exact a.le
  have γlt : ∀ s ∈ Icc (0 : ℝ) 1, ‖γ s‖ < R := fun s m => lt_of_le_of_lt ((hB s m).trans (le_max_left B 0)) eM
  have hz : ∀ s ∈ Icc (0 : ℝ) 1, (γ s).im < R := fun s m => lt_of_le_of_lt ((le_abs_self _).trans (abs_im_le_norm _)) (γlt s m)
  obtain ⟨s, ms, τ, mτ, hsτ⟩ := half_cross γc δc γim δim γ0 γ1 δ0 δ1 hz y02 hlt
  have real_ne : ∀ {a : ℝ} {z : ℂ}, z ∈ H → z ≠ (a : ℂ) := fun {a z} h k => by
    have : 0 < z.im := h
    rw [k] at this; simp at this
  rcases cases01 s ms with rfl | rfl | m'
  all_goals rcases δpts τ mτ with a | ⟨σ, sσ, a⟩ | ⟨a, b⟩
  · rw [γ0, a] at hsτ; exact y02.ne (ofReal_injective hsτ)
  · rw [γ0, a] at hsτ; exact real_ne (hm (vH σ sσ)) hsτ.symm
  · rw [γ0] at hsτ; rw [← hsτ] at b; simp at b
  · rw [γ1, a] at hsτ; exact hlt.ne' (ofReal_injective hsτ)
  · rw [γ1, a] at hsτ; exact real_ne (hm (vH σ sσ)) hsτ.symm
  · rw [γ1] at hsτ; rw [← hsτ] at b; simp at b
  · rw [γin s m', a] at hsτ; exact real_ne (hm (wH s m')) hsτ
  · rw [γin s m', a] at hsτ
    have := hi (wH s m') (vH σ sσ) hsτ
    have h3 := congrArg Complex.re this
    rw [wre, show (v σ).re = t2 by simp [hv]] at h3
    nlinarith [Real.neg_one_le_cos (π * s), Real.cos_le_one (π * s)]
  · have := γlt s ms
    rw [hsτ, a] at this; exact lt_irrefl _ this

end IGBlueprint.Lib.N11_4
