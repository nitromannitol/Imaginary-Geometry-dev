import IGBlueprint.Lib.N47_4FinClk
import IGBlueprint.Lib.N47_4FinStg

/-!
# Node 47.4: normalised secants of a curve to infinity

`esc_exists`: a simple curve in the closed half-plane which runs to infinity has normalised secants. `esc_clk`: they agree on a common tail of two curves.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Bornology
open scoped Real

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib

theorem half_close {q : ℂ} (h : ‖q - 1‖ < 1) : 0 < q.re := by
  have := (abs_lt.1 ((Complex.abs_re_le_norm (q - 1)).trans_lt h)).1
  rw [Complex.sub_re, Complex.one_re] at this; linarith

/-- Two shifts of one number into the same open interval of length `2π` agree. -/
theorem shift_uniq {x : ℝ} {k m : ℤ} (h : x - k * (2 * π) ∈ Ioo (-(π/2)) (3*π/2)) (h' : x - m * (2 * π) ∈ Ioo (-(π/2)) (3*π/2)) : k = m := by
  have hp := Real.pi_pos
  have h1 : (k - m : ℝ) * (2 * π) < 1 * (2 * π) := by linarith [h.1, h'.2]
  have h2 : (-1 : ℝ) * (2 * π) < (k - m : ℝ) * (2 * π) := by linarith [h.2, h'.1]
  have h3 : (k - m : ℝ) < 1 := lt_of_mul_lt_mul_right h1 (by positivity)
  have h4 : (-1 : ℝ) < k - m := lt_of_mul_lt_mul_right h2 (by positivity)
  have h5 : k - m < 1 := by exact_mod_cast h3
  have h6 : -1 < k - m := by exact_mod_cast h4
  omega

variable {v : ℝ → ℂ}

theorem esc_block {a : ℝ → ℝ → ℝ} (ha : liftedSecants (Ico 0 1) v a) (hc : ContinuousOn v (Ico 0 1)) (hi : ∀ t ∈ Ico (0 : ℝ) 1, 0 ≤ (v t).im)
    (hinf : Tendsto v (𝓝[<] (1 : ℝ)) (cobounded ℂ)) {S : ℝ} (hS : S ∈ Ico (0 : ℝ) 1) :
    ∃ k : ℤ, ∃ t₁ ∈ Ico S 1, ∀ s ∈ Icc 0 S, ∀ t ∈ Ioo t₁ 1, a s t - k * (2 * π) ∈ Ioo (-(π/2)) (3*π/2) := by
  have hsub : Icc 0 S ⊆ Ico (0 : ℝ) 1 := fun s hs => ⟨hs.1, hs.2.trans_lt hS.2⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn (hc.mono hsub)).isBounded.exists_norm_le
  have hC' : ∀ s ∈ Icc 0 S, ‖v s‖ ≤ C := fun s hs => hC _ ⟨s, hs, rfl⟩
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC' 0 ⟨le_rfl, hS.1⟩)
  set c := C + 1 with ec
  have hc0 : 0 < c := by linarith
  obtain ⟨t₁, ht₁, h1⟩ : ∃ t₁ ∈ Ico S 1, ∀ t ∈ Ioo t₁ 1, 3 * c + C < ‖v t‖ := by
    have h2 := (tendsto_norm_cobounded_atTop.comp hinf).eventually (eventually_gt_atTop (3 * c + C))
    obtain ⟨l, hl, hl'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 h2
    exact ⟨max l S, ⟨le_max_right _ _, max_lt hl hS.2⟩, fun t ht => hl' ⟨(le_max_left _ _).trans_lt ht.1, ht.2⟩⟩
  set D : Set (ℝ × ℝ) := Icc 0 S ×ˢ Ioo t₁ 1 with eD
  have hD : ∀ p ∈ D, p ∈ secantDomain (Ico (0 : ℝ) 1) := fun p hp =>
    ⟨hsub hp.1, ⟨hS.1.trans (ht₁.1.trans hp.2.1.le), hp.2.2⟩, hp.1.2.trans_lt (ht₁.1.trans_lt hp.2.1)⟩
  let g : ℝ × ℝ → ℂ := fun p => v p.2 - v p.1 + c * Complex.I
  have hv : ContinuousOn (fun p : ℝ × ℝ => v p.2 - v p.1) D :=
    (hc.comp continuousOn_snd fun p hp => (hD p hp).2.1).sub (hc.comp continuousOn_fst fun p hp => (hD p hp).1)
  have hg : ContinuousOn g D := hv.add continuousOn_const
  have him : ∀ p ∈ D, 0 < (g p).im := fun p hp => by
    have h2 := hi _ (hD p hp).2.1
    have h3 := (le_abs_self _).trans ((Complex.abs_im_le_norm (v p.1)).trans (hC' _ hp.1))
    have : (g p).im = (v p.2).im - (v p.1).im + c := by simp [g]
    rw [this]; linarith
  have hgs : ∀ p ∈ D, g p ∈ Complex.slitPlane := fun p hp => Or.inr (him p hp).ne'
  have hg0 : ∀ p ∈ D, g p ≠ 0 := fun p hp => Complex.slitPlane_ne_zero (hgs p hp)
  let q : ℝ × ℝ → ℂ := fun p => (v p.2 - v p.1) / g p
  have hq : ∀ p ∈ D, 0 < (q p).re := fun p hp => by
    refine half_close ?_
    have h2 : q p - 1 = -(c * Complex.I) / g p := by
      simp only [q]
      rw [div_sub_one (hg0 p hp)]
      congr 1; simp only [g]; ring
    have h3 : c < ‖g p‖ := by
      have h4 := h1 _ hp.2
      have h5 := hC' _ hp.1
      have h6 : ‖v p.2‖ ≤ ‖g p‖ + ‖v p.1‖ + c := by
        have e : v p.2 = g p + v p.1 - c * Complex.I := by simp only [g]; ring
        calc ‖v p.2‖ = ‖g p + v p.1 - c * Complex.I‖ := by rw [← e]
          _ ≤ ‖g p + v p.1‖ + ‖(c : ℂ) * Complex.I‖ := norm_sub_le _ _
          _ ≤ ‖g p‖ + ‖v p.1‖ + c := by
            have := norm_add_le (g p) (v p.1)
            have e2 : ‖(c : ℂ) * Complex.I‖ = c := by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc0]
            rw [e2]; linarith
      linarith
    rw [h2, norm_div, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc0,
      div_lt_one (hc0.trans h3)]
    exact h3
  have hqs : ∀ p ∈ D, q p ∈ Complex.slitPlane := fun p hp => Or.inl (hq p hp)
  have hqc : ContinuousOn (fun p => (g p).arg + (q p).arg) D :=
    (fun p hp => ((Complex.continuousAt_arg (hgs p hp)).comp_continuousWithinAt (hg p hp)).add
      ((Complex.continuousAt_arg (hqs p hp)).comp_continuousWithinAt ((hv p hp).div (hg p hp) (hg0 p hp))))
  have hqa : ∀ p ∈ D, ArgOf ((g p).arg + (q p).arg) (v p.2 - v p.1) := fun p hp => by
    have h2 := N25_6Fin.argOf_mul (N27_1Fin.argOf_arg (hg0 p hp)) (N27_1Fin.argOf_arg (Complex.slitPlane_ne_zero (hqs p hp)))
    rwa [mul_div_cancel₀ _ (hg0 p hp)] at h2
  have hDc : IsPreconnected D := ((convex_Icc 0 S).prod (convex_Ioo t₁ 1)).isPreconnected
  set t₂ := (t₁ + 1) / 2 with et₂
  have hp₀ : ((0 : ℝ), t₂) ∈ D := ⟨⟨le_rfl, hS.1⟩, by simp only [et₂]; linarith [ht₁.2], by simp only [et₂]; linarith [ht₁.2]⟩
  have hd : ∀ p ∈ D, ∃ n : ℤ, a p.1 p.2 - ((g p).arg + (q p).arg) = n * (2 * π) := fun p hp => N27_1Fin.argOf_diff (ha.2 p (hD p hp)) (hqa p hp)
  obtain ⟨k, hk⟩ := hd _ hp₀
  refine ⟨k, t₁, ht₁, fun s hs t ht => ?_⟩
  have hp : (s, t) ∈ D := ⟨hs, ht⟩
  have h2 := N29_1.connected_turn_constant hDc (d := fun p : ℝ × ℝ => a p.1 p.2 - ((g p).arg + (q p).arg)) ((ha.1.mono hD).sub hqc) hd hp hp₀
  simp only at h2 hk
  rw [hk] at h2
  have h3 : a s t - k * (2 * π) = (g (s, t)).arg + (q (s, t)).arg := by linarith
  rw [h3]
  have h4 := Complex.arg_nonneg_iff.2 (him _ hp).le
  have h5 := Complex.arg_le_pi (g (s, t))
  have h6 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (hq _ hp)))
  constructor <;> linarith [h6.1, h6.2]

/-- **Normalised secants of a path to infinity.** -/
theorem esc_path (hc : ContinuousOn v (Ico 0 1)) (hj : InjOn v (Ico 0 1)) (hi : ∀ t ∈ Ico (0 : ℝ) 1, 0 ≤ (v t).im)
    (hinf : Tendsto v (𝓝[<] (1 : ℝ)) (cobounded ℂ)) :
    ∃ a, liftedSecants (Ico 0 1) v a ∧ ∀ s ∈ Ico (0 : ℝ) 1, ∀ᶠ t in 𝓝[<] (1 : ℝ), a s t ∈ Ioo (-(π/2)) (3*π/2) := by
  let D : Set (ℝ × ℝ) := {p | p.1 < p.2 ∧ 0 < p.2 ∧ p.2 < 1}
  have hDo : IsOpen D := (isOpen_lt continuous_fst continuous_snd).inter ((isOpen_lt continuous_const continuous_snd).inter
    (isOpen_lt continuous_snd continuous_const))
  have hDc : Convex ℝ D := by
    intro p hp q hq x y hx hy hxy
    obtain ⟨p1, p2, p3⟩ := hp
    obtain ⟨q1, q2, q3⟩ := hq
    simp only [D, mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rcases eq_or_lt_of_le hx with rfl | hx'
    · have : y = 1 := by linarith
      subst this; simp only [zero_mul, one_mul, zero_add]; exact ⟨q1, q2, q3⟩
    · refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
  have hf : ContinuousOn (fun p : ℝ × ℝ => v p.2 - v (max p.1 0)) D :=
    (hc.comp continuousOn_snd fun p hp => ⟨hp.2.1.le, hp.2.2⟩).sub
      (hc.comp (continuous_fst.max continuous_const).continuousOn fun p hp => ⟨le_max_right _ _, max_lt (hp.1.trans hp.2.2) one_pos⟩)
  have hn : ∀ p ∈ D, v p.2 - v (max p.1 0) ≠ 0 := fun p hp => sub_ne_zero.2 fun e =>
    (max_lt hp.1 hp.2.1).ne' (hj ⟨hp.2.1.le, hp.2.2⟩ ⟨le_max_right _ _, max_lt (hp.1.trans hp.2.2) one_pos⟩ e)
  obtain ⟨A₀, hA₀, hA₀'⟩ := N27_1Fin.exists_lift hDo hDc ⟨(0, 1/2), by norm_num [D]⟩ hf hn
  let A : ℝ × ℝ → ℝ := fun p => (A₀ p).im
  have hA : ContinuousOn A D := Complex.continuous_im.comp_continuousOn hA₀
  have hA' : ∀ p ∈ D, ArgOf (A p) (v p.2 - v (max p.1 0)) := fun p hp => N27_1Fin.argOf_im (hA₀' p hp)
  have hsD : ∀ p ∈ secantDomain (Ico (0 : ℝ) 1), p ∈ D := fun p hp => ⟨hp.2.2, hp.1.1.trans_lt hp.2.2, hp.2.1.2⟩
  have ha : liftedSecants (Ico 0 1) v fun s t => A (s, t) := ⟨hA.mono hsD, fun p hp => by
    have := hA' p (hsD p hp)
    rwa [max_eq_left hp.1.1] at this⟩
  obtain ⟨k, t₀, ht₀, h0⟩ := esc_block ha hc hi hinf (S := 0) ⟨le_rfl, one_pos⟩
  refine ⟨fun s t => A (s, t) - k * (2 * π), ⟨ha.1.sub continuousOn_const, fun p hp => ?_⟩, fun s hs => ?_⟩
  · have h1 := ha.2 p hp
    refine ⟨h1.1, h1.2.trans ?_⟩
    congr 1
    have h2 := Complex.exp_periodic.int_mul (-k) ((A p : ℝ) * Complex.I)
    show cis (A p) = cis (A p - k * (2 * π))
    unfold cis
    rw [← h2]; congr 1; push_cast; ring
  · obtain ⟨m, t₁, ht₁, h1⟩ := esc_block ha hc hi hinf hs
    have hkm : k = m := by
      have hh : (max t₀ t₁ + 1) / 2 ∈ Ioo (max t₀ t₁) 1 := by
        have := max_lt ht₀.2 ht₁.2
        exact ⟨by linarith, by linarith⟩
      exact shift_uniq (h0 0 ⟨le_rfl, le_rfl⟩ _ ⟨(le_max_left _ _).trans_lt hh.1, hh.2⟩) (h1 0 ⟨le_rfl, hs.1⟩ _ ⟨(le_max_right _ _).trans_lt hh.1, hh.2⟩)
    filter_upwards [Ioo_mem_nhdsLT ht₁.2] with t ht
    rw [hkm]; exact h1 s ⟨hs.1, le_rfl⟩ t ht

/-- **The secants agree on a common tail.** -/
theorem esc_clk {W W' : Curve} {a a' : ℝ → ℝ → ℝ} (ha : escapingSecants W a) (ha' : escapingSecants W' a') {φ : ℝ → ℝ} {l m : ℝ} (hl : 0 ≤ l) (hm : 0 ≤ m)
    (hφ : ContinuousOn φ (Icc l 1)) (hmono : StrictMonoOn φ (Icc l 1)) (hmap : MapsTo φ (Icc l 1) (Icc m 1)) (h1 : φ 1 = 1)
    (hr : ∀ t ∈ Icc l 1, W'.run (φ t) = W.run t) {t v : ℝ} (ht : l ≤ t) (htv : t < v) (hv : v < 1) : a t v = a' (φ t) (φ v) := by
  have hc : IsPreconnected (secantDomain (Ico l 1)) := (N28_2Fin.convex_secant (convex_Ico l 1)).isPreconnected
  have hl1 : (1 : ℝ) ∈ Icc l 1 := ⟨ht.trans (htv.trans hv).le, le_rfl⟩
  have hI : ∀ {r}, r ∈ Ico l 1 → r ∈ Icc l 1 := fun hr => Ico_subset_Icc_self hr
  have hφ1 : ∀ {r}, r ∈ Ico l 1 → φ r ∈ Ico (0 : ℝ) 1 := fun {r} hr' => ⟨hm.trans (hmap (hI hr')).1, by rw [← h1]; exact hmono (hI hr') hl1 hr'.2⟩
  have d1 : ∀ p ∈ secantDomain (Ico l 1), p ∈ secantDomain (Ico (0 : ℝ) 1) := fun p hp => ⟨⟨hl.trans hp.1.1, hp.1.2⟩, ⟨hl.trans hp.2.1.1, hp.2.1.2⟩, hp.2.2⟩
  have d2 : ∀ p ∈ secantDomain (Ico l 1), (φ p.1, φ p.2) ∈ secantDomain (Ico (0 : ℝ) 1) := fun p hp =>
    ⟨hφ1 hp.1, hφ1 hp.2.1, hmono (hI hp.1) (hI hp.2.1) hp.2.2⟩
  have hdom : ∀ {r}, r ∈ Ioo t 1 → (t, r) ∈ secantDomain (Ico l 1) := fun {r} hr => ⟨⟨ht, hr.1.trans hr.2⟩, ⟨ht.trans hr.1.le, hr.2⟩, hr.1⟩
  have ht0 : t ∈ Ico l 1 := ⟨ht, htv.trans hv⟩
  have hlim : Tendsto φ (𝓝[<] (1 : ℝ)) (𝓝[<] (1 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h2 := (hφ 1 hl1).tendsto
      rw [h1] at h2
      refine h2.mono_left (nhdsWithin_le_iff.2 ?_)
      filter_upwards [Ioo_mem_nhdsLT (htv.trans hv)] with r hr using ⟨ht.trans hr.1.le, hr.2.le⟩
    · filter_upwards [Ioo_mem_nhdsLT (htv.trans hv)] with r hr using (hφ1 ⟨ht.trans hr.1.le, hr.2⟩).2
  obtain ⟨r, k1, k2, k3⟩ := ((ha.2 t ⟨hl.trans ht, htv.trans hv⟩).and ((hlim.eventually (ha'.2 (φ t) (hφ1 ht0))).and (Ioo_mem_nhdsLT (htv.trans hv)))).exists
  have hdif : ∀ p ∈ secantDomain (Ico l 1), ∃ n : ℤ, a p.1 p.2 - a' (φ p.1) (φ p.2) = n * (2 * π) := fun p hp => by
    refine N27_1Fin.argOf_diff (ha.1.2 p (d1 p hp)) ?_
    have h2 := ha'.1.2 _ (d2 p hp)
    simp only [Function.comp_apply] at h2 ⊢
    rwa [hr _ (hI hp.1), hr _ (hI hp.2.1)] at h2
  have hcφ : ContinuousOn (fun p : ℝ × ℝ => (φ p.1, φ p.2)) (secantDomain (Ico l 1)) :=
    (hφ.comp continuousOn_fst fun p hp => hI hp.1).prodMk (hφ.comp continuousOn_snd fun p hp => hI hp.2.1)
  have key := N29_1.connected_turn_constant hc (d := fun p : ℝ × ℝ => a p.1 p.2 - a' (φ p.1) (φ p.2)) ((ha.1.1.mono d1).sub (ha'.1.1.comp hcφ d2))
    hdif (hdom ⟨htv, hv⟩) (hdom k3)
  simp only at key
  obtain ⟨n, hn⟩ := hdif _ (hdom k3)
  simp only at hn
  have h4 : (0 : ℤ) = n := by
    refine shift_uniq (x := a t r) (by simpa using k1) ?_
    rw [show a t r - n * (2 * π) = a' (φ t) (φ r) by linarith]; exact k2
  rw [← h4] at hn
  simp only [Int.cast_zero, zero_mul] at hn
  linarith

/-- **A simple curve in the closed half-plane from a finite point to infinity has normalised secants.** -/
theorem esc_exists {W : Curve} (hs : W.Simple) (hp : W.trace ⊆ closure half) (h1 : W.run 1 = pole) : ∃ a, escapingSecants W a := by
  have hI : ∀ {t}, t ∈ Ico (0 : ℝ) 1 → t ∈ unitInterval := fun ht => Ico_subset_Icc_self ht
  have hne : ∀ t ∈ Ico (0 : ℝ) 1, W.run t ≠ pole := fun t ht e => ht.2.ne (hs (hI ht) ⟨zero_le_one, le_rfl⟩ (e.trans h1.symm))
  have hpt : ∀ t ∈ Ico (0 : ℝ) 1, pt (value (W.run t)) = W.run t := fun t ht => N17_2Chart.pt_value (hne t ht)
  have hW := N17_2Window.continuous_run W
  refine esc_path (v := value ∘ W.run) (fun t ht => ?_) (fun t ht r hr e => ?_) (fun t ht => ?_) ?_
  · exact ((N4_5.continuousAt_value (hne t ht)).comp (f := W.run) hW.continuousAt).continuousWithinAt
  · refine hs (hI ht) (hI hr) ?_
    rw [← hpt t ht, ← hpt r hr]; exact congrArg pt e
  · have h2 : pt (value (W.run t)) ∈ closure half := by rw [hpt t ht]; exact hp ⟨t, hI ht, rfl⟩
    exact N47_2Fin.mem_chalf.1 h2
  · rw [Metric.cobounded_eq_cocompact, ← coclosedCompact_eq_cocompact, ← OnePoint.comap_coe_nhds_infty, tendsto_comap_iff]
    have h2 : Tendsto W.run (𝓝[<] (1 : ℝ)) (𝓝 pole) := by rw [← h1]; exact hW.continuousAt.continuousWithinAt.tendsto
    refine h2.congr' ?_
    filter_upwards [Ico_mem_nhdsLT (show (0 : ℝ) < 1 from one_pos)] with t ht using (hpt t ht).symm

end IGBlueprint.Lib.N47_4Fin
