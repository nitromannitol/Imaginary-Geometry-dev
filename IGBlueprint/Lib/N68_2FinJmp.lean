import IGBlueprint.Lib.N68_2FinDefs
import IGBlueprint.Lib.N29_13FinGap
import IGBlueprint.Lib.N27_3FinArg

/-!
# Node 68.2: the jump of the argument across a path

`Jmp γ f a b n`: the increments on `[a, b]` of the arguments of `γ - v` and `γ - w`, for `v` above and `w` below the real line of the flattening `f`, differ by
`n` full turns in the limit. Each passage through the base point along the real line, from left to right, adds one turn (`jmp_count`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N68_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_3Fin (argOf_arg argOf_mul pairLift_add)

/-- `A` is an argument of `γ - v` on `[a, b]`. -/
def Lft (γ : ℝ → ℂ) (v : ℂ) (a b : ℝ) (A : ℝ → ℝ) : Prop :=
  ContinuousOn A (Icc a b) ∧ ∀ t ∈ Icc a b, ArgOf (A t) (γ t - v)

theorem Lft.mono {γ : ℝ → ℂ} {v : ℂ} {a b a' b' : ℝ} {A : ℝ → ℝ} (h : Lft γ v a b A) (ha : a ≤ a') (hb : b' ≤ b) : Lft γ v a' b' A :=
  ⟨h.1.mono (Icc_subset_Icc ha hb), fun t ht => h.2 t (Icc_subset_Icc ha hb ht)⟩

/-- The jump of the argument. -/
def Jmp (γ : ℝ → ℂ) (f : Flattening) (a b : ℝ) (n : ℕ) : Prop :=
  ∀ ε > 0, ∃ R > 0, ∀ v w, ‖f.F v‖ < R → ‖f.F w‖ < R → 0 < (f.F v).im → (f.F w).im < 0 → ∀ A B : ℝ → ℝ, Lft γ v a b A → Lft γ w a b B →
    |(A b - A a) - (B b - B a) - n * fullTurn| < ε

variable {γ : ℝ → ℂ} {f : Flattening} {a b c : ℝ} {n m : ℕ}

theorem Jmp.add (h1 : Jmp γ f a b n) (h2 : Jmp γ f b c m) (hab : a ≤ b) (hbc : b ≤ c) : Jmp γ f a c (n + m) := by
  intro ε hε
  obtain ⟨R₁, r1, k1⟩ := h1 (ε / 2) (half_pos hε)
  obtain ⟨R₂, r2, k2⟩ := h2 (ε / 2) (half_pos hε)
  refine ⟨min R₁ R₂, lt_min r1 r2, fun v w hv hw iv iw A B hA hB => ?_⟩
  have e1 := k1 v w (hv.trans_le (min_le_left _ _)) (hw.trans_le (min_le_left _ _)) iv iw A B (hA.mono le_rfl hbc) (hB.mono le_rfl hbc)
  have e2 := k2 v w (hv.trans_le (min_le_right _ _)) (hw.trans_le (min_le_right _ _)) iv iw A B (hA.mono hab le_rfl) (hB.mono hab le_rfl)
  rw [abs_lt] at e1 e2 ⊢
  push_cast
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]

/-- Small in the chart is small in the plane. -/
theorem chart_small (f : Flattening) {p : ℂ} (hp : f.F p = 0) {O : Set ℂ} (hO : O ∈ 𝓝 p) : ∃ R > 0, ∀ v, ‖f.F v‖ < R → v ∈ O := by
  have h0 : f.F.symm 0 = p := by rw [← hp, f.F.symm_apply_apply]
  have h1 : f.F.symm ⁻¹' O ∈ 𝓝 (0 : ℂ) := f.F.symm.continuous.continuousAt (by rw [h0]; exact hO)
  obtain ⟨R, hR, h2⟩ := Metric.mem_nhds_iff.1 h1
  refine ⟨R, hR, fun v hv => ?_⟩
  have := h2 (mem_ball_zero_iff.2 hv)
  rwa [mem_preimage, f.F.symm_apply_apply] at this

theorem small {X : Type} {l : Filter X} {g : X → ℝ} {c : ℝ} (h : Tendsto g l (𝓝 c)) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ z in l, |g z - c| < ε := by
  simpa [Real.dist_eq] using Metric.tendsto_nhds.1 h ε hε

/-- **No visit, no jump.** -/
theorem jmp_zero {p : ℂ} (hp : f.F p = 0) (hγ : ContinuousOn γ (Icc a b)) (hab : a ≤ b) (hn : ∀ t ∈ Icc a b, γ t ≠ p) : Jmp γ f a b 0 := by
  intro ε hε
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab) (hγ.sub continuousOn_const : ContinuousOn (fun t => γ t - p) _).norm
  set d := ‖γ t₀ - p‖ with hd
  have hd0 : 0 < d := norm_pos_iff.2 (sub_ne_zero.2 (hn t₀ ht₀))
  -- the argument near one
  have h1 : ∀ᶠ z in 𝓝 (1 : ℂ), |z.arg| < ε / 2 ∧ z ∈ Complex.slitPlane := by
    have h2 : ContinuousAt Complex.arg 1 := Complex.continuousAt_arg Complex.one_mem_slitPlane
    have h3 := small h2.tendsto (half_pos hε)
    simp only [Complex.arg_one, sub_zero] at h3
    exact h3.and (Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane)
  obtain ⟨η, hη, h2⟩ := Metric.eventually_nhds_iff.1 h1
  set r := min (d / 2) (η * d / 8) with hr
  have hr0 : 0 < r := by positivity
  obtain ⟨R, hR, h3⟩ := chart_small f hp (Metric.ball_mem_nhds p hr0)
  refine ⟨R, hR, fun v w hv hw _ _ A B hA hB => ?_⟩
  have hv' := mem_ball_iff_norm.1 (h3 v hv)
  have hw' := mem_ball_iff_norm.1 (h3 w hw)
  have hfar : ∀ t ∈ Icc a b, d / 2 ≤ ‖γ t - w‖ := fun t ht => by
    have h4 : d ≤ ‖γ t - p‖ := hmin ht
    have h5 := norm_sub_norm_le (γ t - p) (w - p)
    rw [show γ t - p - (w - p) = γ t - w by ring] at h5
    linarith [min_le_left (d / 2) (η * d / 8)]
  set q : ℝ → ℂ := fun t => (γ t - v) / (γ t - w) with hq
  have hne : ∀ t ∈ Icc a b, γ t - w ≠ 0 := fun t ht => norm_pos_iff.1 (lt_of_lt_of_le (by positivity) (hfar t ht))
  have hq1 : ∀ t ∈ Icc a b, |(q t).arg| < ε / 2 ∧ q t ∈ Complex.slitPlane := fun t ht => by
    refine h2 ?_
    rw [dist_eq_norm, show q t - 1 = (w - v) / (γ t - w) by rw [hq]; field_simp [hne t ht]; ring, norm_div]
    rw [div_lt_iff₀ (norm_pos_iff.2 (hne t ht))]
    have h4 : ‖w - v‖ < 2 * r := by
      have := norm_sub_le (w - p) (v - p)
      rw [show w - p - (v - p) = w - v by ring] at this; linarith
    have h5 := mul_le_mul_of_nonneg_left (hfar t ht) hη.le
    have h6 := min_le_right (d / 2) (η * d / 8)
    nlinarith
  have hqc : ContinuousOn q (Icc a b) := (hγ.sub continuousOn_const).div (hγ.sub continuousOn_const) hne
  have hac : ContinuousOn (fun t => B t + (q t).arg) (Icc a b) := hB.1.add fun t ht =>
    ContinuousAt.comp_continuousWithinAt (g := Complex.arg) (Complex.continuousAt_arg (hq1 t ht).2) (hqc t ht)
  obtain ⟨k, hk⟩ := N29_13Fin.lift_const (B := fun t => γ t - v) isPreconnected_Icc ⟨a, le_rfl, hab⟩ hA.1 hac hA.2 fun t ht => by
    have h4 := argOf_mul (hB.2 t ht) (argOf_arg (Complex.slitPlane_ne_zero (hq1 t ht).2))
    rwa [hq, mul_div_cancel₀ _ (hne t ht)] at h4
  have e1 := hk a ⟨le_rfl, hab⟩
  have e2 := hk b ⟨hab, le_rfl⟩
  have e3 := abs_lt.1 (hq1 a ⟨le_rfl, hab⟩).1
  have e4 := abs_lt.1 (hq1 b ⟨hab, le_rfl⟩).1
  rw [abs_lt]; push_cast
  constructor <;> linarith [e3.1, e3.2, e4.1, e4.2]

theorem arg_cont_im {S : Set ℝ} {g : ℝ → ℂ} (hg : ContinuousOn g S) (h : ∀ t ∈ S, (g t).im ≠ 0) : ContinuousOn (fun t => (g t).arg) S := fun t ht =>
  ContinuousAt.comp_continuousWithinAt (g := Complex.arg) (Complex.continuousAt_arg (Or.inr (h t ht))) (hg t ht)

/-- **One passage along the real line, from left to right.** -/
theorem jmp_one {p : ℂ} (hp : f.F p = 0) (hl : PairLift univ f.F f.L) (hγ : ContinuousOn γ (Icc a b)) (hab : a < b)
    (hre : ∀ t ∈ Icc a b, (f.F (γ t)).im = 0) (ha : (f.F (γ a)).re < 0) (hb : 0 < (f.F (γ b)).re) : Jmp γ f a b 1 := by
  have ma : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have mb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have pa : p ≠ γ a := fun e => by rw [← e, hp] at ha; exact lt_irrefl _ ha
  have pb : p ≠ γ b := fun e => by rw [← e, hp] at hb; exact lt_irrefl _ hb
  -- the correction is continuous in the base point
  have hLc : ∀ q, p ≠ q → ContinuousAt (fun v => f.L v q) p := fun q hq => by
    have h1 : IsOpen {z : ℂ × ℂ | z.1 ∈ (univ : Set ℂ) ∧ z.2 ∈ (univ : Set ℂ) ∧ z.1 ≠ z.2} := by
      simpa using isOpen_ne_fun continuous_fst continuous_snd
    have h2 := hl.1.continuousAt (h1.mem_nhds (show (p, q) ∈ _ from ⟨mem_univ _, mem_univ _, hq⟩))
    exact ContinuousAt.comp (f := fun v : ℂ => (v, q)) h2 (by fun_prop)
  intro ε hε
  have hx : (f.F (γ a)) = ((f.F (γ a)).re : ℂ) := Complex.ext rfl (by simpa using hre a ma)
  -- the limits of the arguments
  have g1 : ∀ᶠ z in 𝓝 (f.F (γ b)), |z.arg| < ε / 8 := by
    have h1 : f.F (γ b) ∈ Complex.slitPlane := Or.inl hb
    have h2 := small (Complex.continuousAt_arg h1).tendsto (ε := ε / 8) (by positivity)
    simpa only [Complex.arg_eq_zero_iff.2 ⟨hb.le, hre b mb⟩, sub_zero] using h2
  have g2 : ∀ᶠ z in 𝓝 (f.F (γ a)), z.im < 0 → |z.arg + π| < ε / 8 := by
    have h1 := Complex.tendsto_arg_nhdsWithin_im_neg_of_re_neg_of_im_zero ha (hre a ma)
    have h2 := small h1 (ε := ε / 8) (by positivity)
    simp only [sub_neg_eq_add] at h2
    exact eventually_nhdsWithin_iff.1 h2
  have g3 : ∀ᶠ z in 𝓝 (f.F (γ a)), 0 < z.im → |z.arg - π| < ε / 8 := by
    have h1 := Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero ha (hre a ma)
    have h2 := small h1 (ε := ε / 8) (by positivity)
    filter_upwards [eventually_nhdsWithin_iff.1 h2] with z hz hz' using hz hz'.le
  have hO : ∀ᶠ v in 𝓝 p, |f.L v (γ a) - f.L p (γ a)| < ε / 8 ∧ |f.L v (γ b) - f.L p (γ b)| < ε / 8 ∧ |(f.F (γ b) - f.F v).arg| < ε / 8 ∧
      ((f.F (γ a) - f.F v).im < 0 → |(f.F (γ a) - f.F v).arg + π| < ε / 8) ∧
      (0 < (f.F (γ a) - f.F v).im → |(f.F (γ a) - f.F v).arg - π| < ε / 8) ∧ v ≠ γ a := by
    have t1 : ∀ q, Tendsto (fun v => f.F q - f.F v) (𝓝 p) (𝓝 (f.F q)) := fun q => by
      have : ContinuousAt (fun v => f.F q - f.F v) p := by fun_prop
      have h := this.tendsto
      rwa [hp, sub_zero] at h
    have s1 : ∀ q, p ≠ q → ∀ᶠ v in 𝓝 p, |f.L v q - f.L p q| < ε / 8 := fun q hq =>
      small (hLc q hq).tendsto (by positivity)
    filter_upwards [s1 _ pa, s1 _ pb, (t1 _).eventually g1, (t1 _).eventually g2, (t1 _).eventually g3, isOpen_ne.mem_nhds pa] with v h1 h2 h3 h4 h5 h6
      using ⟨h1, h2, h3, h4, h5, h6⟩
  obtain ⟨R, hR, h3⟩ := chart_small f hp hO
  -- the increment at one base point
  have key : ∀ v, (f.F v).im ≠ 0 → ∀ A, Lft γ v a b A →
      A b - A a = (f.F (γ b) - f.F v).arg - (f.F (γ a) - f.F v).arg - (f.L v (γ b) - f.L v (γ a)) := fun v hv A hA => by
    have hne : ∀ t ∈ Icc a b, v ≠ γ t := fun t ht e => hv (by rw [e]; exact hre t ht)
    have hLv : ContinuousOn (fun t => f.L v (γ t)) (Icc a b) :=
      hl.1.comp (f := fun t => (v, γ t)) (continuousOn_const.prodMk hγ) fun t ht => ⟨mem_univ _, mem_univ _, hne t ht⟩
    obtain ⟨k, hk⟩ := N29_13Fin.lift_const (B := fun t => f.F (γ t) - f.F v) isPreconnected_Icc ⟨a, ma⟩ (hA.1.add hLv)
      (arg_cont_im (g := fun t => f.F (γ t) - f.F v) ((f.F.continuous.comp_continuousOn hγ).sub continuousOn_const) fun t ht => by
        rw [Complex.sub_im, hre t ht, zero_sub]; exact neg_ne_zero.2 hv)
      (fun t ht => pairLift_add hl (mem_univ _) (mem_univ _) (hA.2 t ht))
      (fun t ht => argOf_arg fun e => hv (by have := congrArg Complex.im e; rw [Complex.sub_im, hre t ht] at this; simpa using this))
    have e1 := hk a ma
    have e2 := hk b mb
    simp only [Pi.add_apply] at e1 e2
    linarith
  refine ⟨R, hR, fun v w hv hw iv iw A B hA hB => ?_⟩
  rw [key v iv.ne' A hA, key w iw.ne B hB]
  obtain ⟨v1, v2, v3, v4, -, -⟩ := h3 v hv
  obtain ⟨w1, w2, w3, -, w5, -⟩ := h3 w hw
  have v4' := v4 (by rw [Complex.sub_im, hre a ma]; linarith)
  have w5' := w5 (by rw [Complex.sub_im, hre a ma]; linarith)
  rw [abs_lt] at v1 v2 v3 v4' w1 w2 w3 w5' ⊢
  unfold fullTurn; push_cast
  constructor <;> linarith [v1.1, v1.2, v2.1, v2.2, v3.1, v3.2, v4'.1, v4'.2, w1.1, w1.2, w2.1, w2.2, w3.1, w3.2, w5'.1, w5'.2]

/-- Near `t` the path runs along the real line of the chart, from left to right. -/
def Crs (γ : ℝ → ℂ) (f : Flattening) (t : ℝ) : Prop :=
  ∃ N ∈ 𝓝 t, StrictMonoOn (fun r => (f.F (γ r)).re) N ∧ ∀ r ∈ N, (f.F (γ r)).im = 0

/-- **The jump counts the visits.** -/
theorem jmp_count {p : ℂ} (hp : f.F p = 0) (hl : PairLift univ f.F f.L) : ∀ (n : ℕ) (b : ℝ) (T : Finset ℝ), T.card = n → ContinuousOn γ (Icc a b) → a ≤ b →
    (∀ t, t ∈ T ↔ t ∈ Icc a b ∧ γ t = p) → (∀ t ∈ T, t ∈ Ioo a b ∧ Crs γ f t) → Jmp γ f a b n := by
  intro n
  induction n with
  | zero =>
    intro b T hT hγ hab h1 _
    rw [Finset.card_eq_zero] at hT
    exact jmp_zero hp hγ hab fun t ht e => by have := (h1 t).2 ⟨ht, e⟩; rw [hT] at this; simp at this
  | succ n ih =>
    intro b T hT hγ hab h1 h2
    have hne : T.Nonempty := Finset.card_pos.1 (by omega)
    set t := T.max' hne with ht
    have htT := T.max'_mem hne
    obtain ⟨htI, N, hN, hm, hre⟩ := h2 t htT
    have hE : ((T.erase t : Finset ℝ) : Set ℝ)ᶜ ∈ 𝓝 t := (T.erase t).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
    have hev : ∀ᶠ r in 𝓝 t, r ∈ N ∧ r ∈ Ioo a b ∧ r ∉ T.erase t := by
      filter_upwards [hN, Ioo_mem_nhds htI.1 htI.2, hE] with r r1 r2 r3 using ⟨r1, r2, r3⟩
    obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff.1 hev
    set δ := ε / 2 with hδ
    have hδ0 : 0 < δ := half_pos hε
    have h4 : ∀ r ∈ Icc (t - δ) (t + δ), r ∈ N ∧ r ∈ Ioo a b ∧ r ∉ T.erase t := fun r hr => h3 (by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2])
    have m0 := h4 t ⟨by linarith, by linarith⟩
    have m1 := h4 (t - δ) ⟨le_rfl, by linarith⟩
    have m2 := h4 (t + δ) ⟨by linarith, le_rfl⟩
    have hγt : f.F (γ t) = 0 := by rw [((h1 t).1 htT).2, hp]
    have j1 : Jmp γ f a (t - δ) n := by
      refine ih (t - δ) (T.erase t) (by rw [Finset.card_erase_of_mem htT, hT]; rfl) (hγ.mono (Icc_subset_Icc_right m1.2.1.2.le)) m1.2.1.1.le (fun r => ?_)
        fun r hr => ?_
      · rw [Finset.mem_erase, h1]
        constructor
        · rintro ⟨r1, r2, r3⟩
          refine ⟨⟨r2.1, ?_⟩, r3⟩
          have r4 : r ≤ t := T.le_max' r ((h1 r).2 ⟨r2, r3⟩)
          by_contra r5
          exact (h4 r ⟨(not_le.1 r5).le, by linarith⟩).2.2 (Finset.mem_erase.2 ⟨r1, (h1 r).2 ⟨r2, r3⟩⟩)
        · rintro ⟨r1, r2⟩
          exact ⟨by linarith [r1.2] |> fun h : r < t => h.ne, ⟨r1.1, r1.2.trans m1.2.1.2.le⟩, r2⟩
      · obtain ⟨r1, r2⟩ := Finset.mem_erase.1 hr
        refine ⟨⟨(h2 r r2).1.1, ?_⟩, (h2 r r2).2⟩
        have r4 : r ≤ t := T.le_max' r r2
        by_contra r5
        exact (h4 r ⟨not_lt.1 r5, by linarith⟩).2.2 hr
    have hsub : Icc (t - δ) (t + δ) ⊆ Icc a b := fun r hr => ⟨(h4 r hr).2.1.1.le, (h4 r hr).2.1.2.le⟩
    have j2 : Jmp γ f (t - δ) (t + δ) 1 := by
      refine jmp_one hp hl (hγ.mono hsub) (by linarith) (fun r hr => hre r (h4 r hr).1) ?_ ?_
      · have := hm m1.1 m0.1 (by linarith : t - δ < t)
        simp only [hγt, Complex.zero_re] at this; exact this
      · have := hm m0.1 m2.1 (by linarith : t < t + δ)
        simp only [hγt, Complex.zero_re] at this; exact this
    have j3 : Jmp γ f (t + δ) b 0 := by
      refine jmp_zero hp (hγ.mono (Icc_subset_Icc_left m2.2.1.1.le)) m2.2.1.2.le fun r hr e => ?_
      have r4 : r ≤ t := T.le_max' r ((h1 r).2 ⟨⟨m2.2.1.1.le.trans hr.1, hr.2⟩, e⟩)
      linarith [hr.1]
    exact (j1.add j2 m1.2.1.1.le (by linarith)).add j3 (m1.2.1.1.le.trans (by linarith)) m2.2.1.2.le

end IGBlueprint.Lib.N68_2Fin
