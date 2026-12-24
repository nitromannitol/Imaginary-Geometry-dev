import IGBlueprint.Lib.N78_LshFinTop
import IGBlueprint.Lib.N29_1TurnConstant

/-!
# `LiftShift` of 78.1: two lifts of one path, the theorem

`lifts`: two simple lifts of one path in the strip, which does not come back to an end of the stub, differ by one whole number of periods.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N78_LshFin

variable {E : Type} {g : ℂ → E} {S : ℝ → E} {μ : ℝ → ℝ} {T d f M : ℝ}

/-- It is 0 exactly at the periods. -/
def gauge (T : ℝ) (z : ℂ) : ℝ := |z.re| + |Real.sin (Real.pi * z.im / T)|

theorem gauge_cont (T : ℝ) : Continuous (gauge T) := by unfold gauge; fun_prop

theorem gauge_zero (hT : 0 < T) {z : ℂ} : gauge T z = 0 ↔ ∃ n : ℤ, z = (n * T : ℝ) * Complex.I := by
  unfold gauge
  constructor
  · intro h
    have h1 : z.re = 0 := abs_eq_zero.1 (le_antisymm (by linarith [abs_nonneg (Real.sin (Real.pi * z.im / T))]) (abs_nonneg _))
    have h2 : Real.sin (Real.pi * z.im / T) = 0 := abs_eq_zero.1 (le_antisymm (by linarith [abs_nonneg z.re]) (abs_nonneg _))
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h2
    refine ⟨n, Complex.ext (by simp [h1]) ?_⟩
    have h3 : z.im = n * T := by
      have hp := Real.pi_pos.ne'
      field_simp at hn
      linarith
    rw [h3]; simp
  · rintro ⟨n, rfl⟩
    have h2 : Real.sin (Real.pi * (n * T) / T) = 0 := by
      rw [← mul_assoc, mul_div_assoc, div_self hT.ne', mul_one, mul_comm]; exact Real.sin_int_mul_pi n
    simp only [Complex.re_ofReal_mul, Complex.I_re, mul_zero, abs_zero, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add]
    rw [h2, abs_zero]

variable {b b' : ℝ → ℂ}

/-- A finite choice at a frequent event. -/
theorem frequently_int {l : Filter ℝ} {P : ℝ → ℤ → Prop} (N : Finset ℤ) (h : ∃ᶠ t in l, ∃ n ∈ N, P t n) : ∃ n ∈ N, ∃ᶠ t in l, P t n := by
  by_contra hn
  push Not at hn
  refine h ?_
  have h1 : ∀ᶠ t in l, ∀ n ∈ N, ¬ P t n := (Filter.eventually_all_finset N).2 fun n hnN => hn n hnN
  filter_upwards [h1] with t ht ⟨n, hnN, hp⟩
  exact ht n hnN hp

/-- The number of the period is bounded near a time. -/
theorem period_bound (hT : 0 < T) {l : Filter ℝ} {y : ℝ → ℝ} {c f : ℝ} (hy : Tendsto y l (𝓝 c)) :
    ∃ N : Finset ℤ, ∀ᶠ t in l, ∀ p : ℤ, y t - p * T ∈ Icc (f - T) f → p ∈ N := by
  refine ⟨Finset.Icc ⌊(c - 1 - f) / T⌋ ⌈(c + 1 - f + T) / T⌉, ?_⟩
  filter_upwards [hy.eventually (Ioo_mem_nhds (sub_one_lt c) (lt_add_one c))] with t ht p hp
  rw [Finset.mem_Icc]
  constructor
  · have h1 : ((⌊(c - 1 - f) / T⌋ : ℤ) : ℝ) ≤ p := (Int.floor_le _).trans (by rw [div_le_iff₀ hT]; linarith [ht.1, hp.2])
    exact_mod_cast h1
  · have h1 : (p : ℝ) ≤ ((⌈(c + 1 - f + T) / T⌉ : ℤ) : ℝ) := le_trans (by rw [le_div_iff₀ hT]; linarith [ht.2, hp.1]) (Int.le_ceil _)
    exact_mod_cast h1

/-- **The end of an interval of contacts is at the start of the stub or at a height of the tip.** -/
theorem Banks.finish (H : Banks g S μ T d f M) {l τ : ℝ} (hlτ : l < τ) {y y' : ℝ → ℝ} (hy : ContinuousOn y (Icc l τ)) (hy' : ContinuousOn y' (Icc l τ))
    (hi : InjOn y (Ioo l τ)) (hi' : InjOn y' (Ioo l τ)) (e : ∀ t ∈ Ioo l τ, g (y t * Complex.I) = g (y' t * Complex.I))
    (hne : ∀ t ∈ Ioo l τ, ∀ n : ℤ, y' t ≠ y t + n * T) {n : ℤ} (hτ : y' τ = y τ + n * T) :
    g (y τ * Complex.I) = S 0 ∨ ∃ m : ℤ, y τ = d + m * T := by
  have hτI : τ ∈ Icc l τ := ⟨hlτ.le, le_rfl⟩
  have hle : 𝓝[<] τ ≤ 𝓝[Icc l τ] τ := by
    rw [← nhdsWithin_Ioo_eq_nhdsLT hlτ]; exact nhdsWithin_mono _ Ioo_subset_Icc_self
  have l1 : Tendsto y (𝓝[<] τ) (𝓝 (y τ)) := (hy τ hτI).tendsto.mono_left hle
  have l2 : Tendsto y' (𝓝[<] τ) (𝓝 (y' τ)) := (hy' τ hτI).tendsto.mono_left hle
  set K : Set (ℝ × ℝ) := {w | w ∈ Icc (f - T) d ×ˢ Icc d f ∧ μ w.1 - μ w.2 = 0} with hK
  have hKc : IsClosed K := by
    have h1 : ContinuousOn (fun w : ℝ × ℝ => μ w.1 - μ w.2) (Icc (f - T) d ×ˢ Icc d f) :=
      (H.cont.comp continuousOn_fst fun w hw => ⟨hw.1.1, hw.1.2.trans H.high.le⟩).sub (H.cont.comp continuousOn_snd fun w hw => ⟨H.low.le.trans hw.2.1, hw.2.2⟩)
    have h2 := h1.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_Icc) (isClosed_singleton (x := (0:ℝ)))
    exact h2
  -- frequently the heights are on different banks
  have hfr : ∃ᶠ t in 𝓝[<] τ, ∃ p q : ℤ, y t - p * T ∈ Icc (f - T) f ∧ y' t - q * T ∈ Icc (f - T) f ∧
      ((y t - p * T, y' t - q * T) ∈ K ∨ (y' t - q * T, y t - p * T) ∈ K) := by
    rw [frequently_iff]
    intro U hU
    obtain ⟨s, hs, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hlτ).1 hU
    have hm : max l s < τ := max_lt hlτ hs
    have hsm : Ioo (max l s) τ ⊆ Ioo l τ := Ioo_subset_Ioo_left (le_max_left _ _)
    obtain ⟨t, ht, p, q, h1, h2, h3⟩ := H.facing hm (hy.mono (hsm.trans Ioo_subset_Icc_self)) (hy'.mono (hsm.trans Ioo_subset_Icc_self)) (hi.mono hsm)
      (hi'.mono hsm) fun t ht => e t (hsm ht)
    refine ⟨t, hsub ⟨(le_max_right _ _).trans_lt ht.1, ht.2⟩, p, q, h1, h2, ?_⟩
    rcases lt_trichotomy (y t - p * T) (y' t - q * T) with h | h | h
    · obtain ⟨k1, k2⟩ := H.sides h1 h2 h h3
      exact Or.inl ⟨⟨⟨h1.1, k1⟩, ⟨k2, h2.2⟩⟩, sub_eq_zero.2 h3⟩
    · exact absurd (show y' t = y t + ((q - p : ℤ) : ℝ) * T by push_cast; linarith) (hne t (hsm ht) _)
    · obtain ⟨k1, k2⟩ := H.sides h2 h1 h h3.symm
      exact Or.inr ⟨⟨⟨h2.1, k1⟩, ⟨k2, h1.2⟩⟩, sub_eq_zero.2 h3.symm⟩
  obtain ⟨N, hN⟩ := period_bound (f := f) H.pos l1
  obtain ⟨N', hN'⟩ := period_bound (f := f) H.pos l2
  obtain ⟨p, -, hp⟩ := frequently_int N ((hfr.and_eventually hN).mono fun t ⟨⟨p, q, h1, h2, h3⟩, h4⟩ =>
    (⟨p, h4 p h1, ⟨q, h2, h3⟩⟩ : ∃ p ∈ N, ∃ q : ℤ, y' t - q * T ∈ Icc (f - T) f ∧ ((y t - p * T, y' t - q * T) ∈ K ∨ (y' t - q * T, y t - p * T) ∈ K)))
  obtain ⟨q, -, hq⟩ := frequently_int N' ((hp.and_eventually hN').mono fun t ⟨⟨q, h2, h3⟩, h4⟩ =>
    (⟨q, h4 q h2, h3⟩ : ∃ q ∈ N', ((y t - p * T, y' t - q * T) ∈ K ∨ (y' t - q * T, y t - p * T) ∈ K)))
  have t1 := l1.sub_const (p * T)
  have t2 := l2.sub_const (q * T)
  have done : ∀ {u v : ℝ} {w : ℝ} {j : ℤ}, (u, v) ∈ K → v = u + j * T → v = w - (p : ℝ) * T ∨ v = w - (q : ℝ) * T →
      g (w * Complex.I) = S 0 ∨ ∃ m : ℤ, w = d + m * T := fun {u v w j} h1 h2 h3 => by
    have h4 := (H.mem v ⟨H.low.le.trans h1.1.2.1, h1.1.2.2⟩).2
    have h5 : g (v * Complex.I) = g (w * Complex.I) := by
      rcases h3 with h3 | h3 <;> rw [h3, H.shift_eq]
    rcases H.meet h1.1.1 h1.1.2 (sub_eq_zero.1 h1.2) h2 with h6 | h6
    · exact Or.inl (by rw [← h5, h4, h6])
    · rcases h3 with h3 | h3
      · exact Or.inr ⟨p, by linarith⟩
      · exact Or.inr ⟨q, by linarith⟩
  rcases frequently_or_distrib.1 hq with h | h
  · have h1 : (y τ - p * T, y' τ - q * T) ∈ K := hKc.closure_eq ▸ mem_closure_of_frequently_of_tendsto h (t1.prodMk_nhds t2)
    have h2 := done (w := y' τ) (j := n + p - q) h1 (by rw [hτ]; push_cast; ring) (Or.inr rfl)
    rw [show g (y' τ * Complex.I) = g (y τ * Complex.I) by rw [← H.shift_eq n (y' τ), hτ, add_sub_cancel_right]] at h2
    exact h2.imp_right fun ⟨m, hm⟩ => ⟨m - n, by push_cast; linarith⟩
  · have h1 : (y' τ - q * T, y τ - p * T) ∈ K := hKc.closure_eq ▸ mem_closure_of_frequently_of_tendsto h (t2.prodMk_nhds t1)
    exact done (w := y τ) (j := q - n - p) h1 (by rw [hτ]; push_cast; ring) (Or.inl rfl)

/-- **Two lifts of one path.** -/
theorem Banks.lifts (H : Banks g S μ T d f M) (hb : ContinuousOn b (Icc 0 1)) (hb' : ContinuousOn b' (Icc 0 1)) (hi : InjOn b (Icc 0 1)) (hi' : InjOn b' (Icc 0 1))
    (hr : ∀ t ∈ Ico (0:ℝ) 1, (b t).re ∈ Ico 0 M) (hr' : ∀ t ∈ Ico (0:ℝ) 1, (b' t).re ∈ Ico 0 M) (e : ∀ t ∈ Ico (0:ℝ) 1, g (b t) = g (b' t))
    (h0 : ∀ t ∈ Ioo (0:ℝ) 1, g (b t) ≠ S 0) (h1 : ∀ t ∈ Ioo (0:ℝ) 1, ∀ m : ℤ, b t ≠ (d + m * T : ℝ) * Complex.I) (hend : 0 < (b 1).re) {k : ℤ}
    (hst : b' 0 = b 0 + (k * T : ℝ) * Complex.I) : ∀ t ∈ Icc (0:ℝ) 1, b' t = b t + (k * T : ℝ) * Complex.I := by
  have hT := H.pos
  have hD : ContinuousOn (fun t => gauge T (b' t - b t)) (Icc 0 1) := (gauge_cont T).comp_continuousOn (hb'.sub hb)
  have hin : ∀ t ∈ Ico (0:ℝ) 1, 0 < (b t).re ∨ 0 < (b' t).re → gauge T (b' t - b t) = 0 := fun t ht h => by
    rw [gauge_zero hT]
    rcases h with h | h
    · obtain ⟨n, hn⟩ := H.inside _ _ h (hr t ht).2 (hr' t ht).1 (hr' t ht).2 (e t ht)
      exact ⟨n, by rw [hn]; ring⟩
    · obtain ⟨n, hn⟩ := H.inside _ _ h (hr' t ht).2 (hr t ht).1 (hr t ht).2 (e t ht).symm
      exact ⟨-n, by rw [hn]; push_cast; ring⟩
  have hall : ∀ t ∈ Ico (0:ℝ) 1, gauge T (b' t - b t) = 0 := by
    intro t₀ ht₀
    by_contra hcon
    set C : Set ℝ := Icc t₀ 1 ∩ (fun t => gauge T (b' t - b t)) ⁻¹' {0} with hC
    have hsub : Icc t₀ 1 ⊆ Icc 0 1 := Icc_subset_Icc_left ht₀.1
    have hCc : IsClosed C := (hD.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    obtain ⟨s, hs, hsC⟩ : ∃ s < 1, s ∈ C := by
      have h2 : ∀ᶠ t in 𝓝[<] (1:ℝ), 0 < (b t).re := by
        have h3 : ContinuousWithinAt (fun t => (b t).re) (Icc 0 1) 1 := (Complex.continuous_re.comp_continuousOn hb) 1 ⟨zero_le_one, le_rfl⟩
        have h4 := h3.eventually (lt_mem_nhds hend)
        rw [← nhdsWithin_Ioo_eq_nhdsLT (zero_lt_one (α := ℝ))]
        exact h4.filter_mono (nhdsWithin_mono _ Ioo_subset_Icc_self)
      obtain ⟨s, hs1, hs2⟩ := (h2.and (Ioo_mem_nhdsLT ht₀.2)).exists
      exact ⟨s, hs2.2, ⟨hs2.1.le, hs2.2.le⟩, hin s ⟨ht₀.1.trans hs2.1.le, hs2.2⟩ (Or.inl hs1)⟩
    have hbdd : BddBelow C := ⟨t₀, fun t ht => ht.1.1⟩
    set τ := sInf C with hτ
    have hτC : τ ∈ C := hCc.csInf_mem ⟨s, hsC⟩ hbdd
    have hτ1 : τ < 1 := (csInf_le hbdd hsC).trans_lt hs
    have hτ0 : t₀ < τ := lt_of_le_of_ne hτC.1.1 fun h => hcon (h ▸ hτC.2)
    have hnot : ∀ t ∈ Ico t₀ τ, gauge T (b' t - b t) ≠ 0 := fun t ht h => (csInf_le hbdd (show t ∈ C from ⟨⟨ht.1, (ht.2.trans hτ1).le⟩, h⟩)).not_gt ht.2
    have hI : Icc t₀ τ ⊆ Ico (0:ℝ) 1 := fun t ht => ⟨ht₀.1.trans ht.1, ht.2.trans_lt hτ1⟩
    have hII : Icc t₀ τ ⊆ Icc (0:ℝ) 1 := fun t ht => Ico_subset_Icc_self (hI ht)
    have zero : ∀ t ∈ Ico t₀ τ, (b t).re = 0 ∧ (b' t).re = 0 := fun t ht => by
      have h2 := hI (Ico_subset_Icc_self ht)
      constructor
      · by_contra h; exact hnot t ht (hin t h2 (Or.inl (lt_of_le_of_ne (hr t h2).1 (Ne.symm h))))
      · by_contra h; exact hnot t ht (hin t h2 (Or.inr (lt_of_le_of_ne (hr' t h2).1 (Ne.symm h))))
    have zτ : ∀ {w : ℝ → ℂ}, ContinuousOn w (Icc 0 1) → (∀ t ∈ Ico t₀ τ, (w t).re = 0) → ∀ t ∈ Icc t₀ τ, w t = ((w t).im : ℂ) * Complex.I := fun {w} hw h t ht => by
      have h2 : EqOn (fun t => (w t).re) (fun _ => 0) (Icc t₀ τ) := by
        have h3 : EqOn (fun t => (w t).re) (fun _ => 0) (Ico t₀ τ) := h
        refine h3.of_subset_closure ((Complex.continuous_re.comp_continuousOn hw).mono hII) continuousOn_const Ico_subset_Icc_self ?_
        rw [closure_Ico hτ0.ne]
      exact Complex.ext (by simpa using h2 ht) (by simp)
    have zb := zτ hb fun t ht => (zero t ht).1
    have zb' := zτ hb' fun t ht => (zero t ht).2
    have him : ∀ {w : ℝ → ℂ}, InjOn w (Icc 0 1) → (∀ t ∈ Icc t₀ τ, w t = ((w t).im : ℂ) * Complex.I) → InjOn (fun t => (w t).im) (Ioo t₀ τ) := fun {w} hw h s hs t ht h2 =>
      hw (hII (Ioo_subset_Icc_self hs)) (hII (Ioo_subset_Icc_self ht)) (by
        rw [h s (Ioo_subset_Icc_self hs), h t (Ioo_subset_Icc_self ht)]; exact congrArg (fun r : ℝ => (r : ℂ) * Complex.I) h2)
    obtain ⟨n, hn⟩ := (gauge_zero hT).1 hτC.2
    have hτI : τ ∈ Icc t₀ τ := ⟨hτ0.le, le_rfl⟩
    have key := H.finish hτ0 (y := fun t => (b t).im) (y' := fun t => (b' t).im) (Complex.continuous_im.comp_continuousOn (hb.mono hII))
      (Complex.continuous_im.comp_continuousOn (hb'.mono hII)) (him hi zb) (him hi' zb') (fun t ht => by
        show g (((b t).im : ℂ) * Complex.I) = g (((b' t).im : ℂ) * Complex.I)
        rw [← zb t (Ioo_subset_Icc_self ht), ← zb' t (Ioo_subset_Icc_self ht)]; exact e t (hI (Ioo_subset_Icc_self ht)))
      (fun t ht m h2 => hnot t (Ioo_subset_Ico_self ht) ((gauge_zero hT).2 ⟨m, by
        rw [zb t (Ioo_subset_Icc_self ht), zb' t (Ioo_subset_Icc_self ht), show (b' t).im = (b t).im + m * T from h2]; push_cast; ring⟩)) (n := n) (by
        have h2 := congrArg Complex.im hn
        simp only [Complex.sub_im, Complex.im_ofReal_mul, Complex.I_im, mul_one] at h2
        show (b' τ).im = (b τ).im + n * T
        linarith)
    have hτ01 : τ ∈ Ioo (0:ℝ) 1 := ⟨ht₀.1.trans_lt hτ0, hτ1⟩
    rw [show ((fun t => (b t).im) τ : ℂ) * Complex.I = b τ from (zb τ hτI).symm] at key
    refine key.elim (h0 τ hτ01) fun ⟨m, hm⟩ => h1 τ hτ01 m ?_
    rw [zb τ hτI]; exact congrArg (fun r : ℝ => (r : ℂ) * Complex.I) hm
  have hall1 : ∀ t ∈ Icc (0:ℝ) 1, gauge T (b' t - b t) = 0 := by
    have h2 : EqOn (fun t => gauge T (b' t - b t)) (fun _ => 0) (Ico 0 1) := hall
    exact h2.of_subset_closure hD continuousOn_const Ico_subset_Icc_self (by rw [closure_Ico zero_ne_one])
  have hft : (0:ℝ) < fullTurn := Real.two_pi_pos
  intro t ht
  have h2 := N29_1.connected_turn_constant (d := fun t => (b' t - b t).im / T * fullTurn) (U := Icc (0:ℝ) 1) isPreconnected_Icc
    (((Complex.continuous_im.comp_continuousOn (hb'.sub hb)).div_const T).mul continuousOn_const) (fun u hu => by
      obtain ⟨n, hn⟩ := (gauge_zero hT).1 (hall1 u hu)
      refine ⟨n, ?_⟩
      show (b' u - b u).im / T * fullTurn = _
      rw [hn, Complex.im_ofReal_mul, Complex.I_im, mul_one, mul_div_cancel_right₀ _ hT.ne']) ht ⟨le_rfl, zero_le_one⟩
  have h3 : (b' t - b t).im = (b' 0 - b 0).im := by
    have h4 := mul_right_cancel₀ hft.ne' h2
    exact (div_left_inj' hT.ne').1 h4
  obtain ⟨n, hn⟩ := (gauge_zero hT).1 (hall1 t ht)
  have h5 : b' 0 - b 0 = (k * T : ℝ) * Complex.I := by rw [hst]; ring
  rw [hn, h5, Complex.im_ofReal_mul, Complex.im_ofReal_mul, Complex.I_im, mul_one, mul_one] at h3
  rw [← h3, ← hn]; ring

end IGBlueprint.Lib.N78_LshFin
