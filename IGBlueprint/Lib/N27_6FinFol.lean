import IGBlueprint.Lib.N27_6FinEnd

/-!
# Node 27.6: the chord follows the ray, without a bound for the clock

The landing point of the ray may be the point at infinity of the seed, so its clock may have no finite end. `follow`: if each
stopped piece of the ray is the segment of one simple chord which leaves the region, and the ray, seen in the chart, stays in
the region, then each limit point of the ray is on the chord.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N27_6Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N24_1Fin IGBlueprint.Lib.N25_6Land
open IGBlueprint.Lib.N27_1Fin hiding argOf_diff argOf_arg nst mem_H
open IGBlueprint.Lib.N24_3Fin hiding back

local notation "I" => unitInterval

variable {K : Set ℂ} {o : Opening} {G k₀ : ℂ → ℂ} {δ : ℝ} {G₂ k₂ : ℂ → ℂ} {δ₂ d : ℝ}

/-- The first exits pass each time of the ray. -/
theorem exit_pass (R : Rig K o G k₀ δ G₂ k₂ δ₂ d) {β : ℝ → ℂ} {J : Set ℝ} (hJ : ∀ t ∈ J, Icc 0 t ⊆ J)
    (hc : ContinuousOn β J) (h0 : β 0 = 0) (hH : ∀ t ∈ J, 0 < t → β t ∈ G₂ '' H) {F : ℕ → ℝ}
    (hF : ∀ n, 0 < F n ∧ F n ∈ J)
    (hFE : ∀ n : ℕ, β (F n) ∈ (hat G₂ k₂ ∘ karc ((n : ℝ) + 1) (d / 4)) '' I) {a : ℝ} (ha : a ∈ J) :
    ∀ᶠ n in atTop, a < F n := by
  have hd := R.d0
  have hdδ := R.dδ
  have hoff : ∀ (n : ℕ) (v : ℂ), v ∈ S0 δ₂ → β (F n) = hat G₂ k₂ v →
      v.re ^ 2 + v.im ^ 2 - 2 * ((n : ℝ) + 1) * v.im = (d / 4) ^ 2 := by
    intro n v hv he
    obtain ⟨t, ht, h1⟩ := hFE n
    have hr := kcap_region (h := (n : ℝ) + 1) (d := d / 4) (by positivity) (by linarith)
    have h2 : karc ((n : ℝ) + 1) (d / 4) t ∈ S0 δ₂ :=
      R.h₂.dom' hr (by linarith) (by linarith) (hr.arc_sub ⟨t, ht, rfl⟩)
    have h3 := R.h₂.injS0 h2 hv (h1.trans he)
    rw [← h3]
    exact karc_normSq (by positivity) (by linarith) t
  obtain ⟨ρ, hρ, hρ'⟩ : ∃ ρ > 0, ∀ p ∈ ball (0 : ℂ) ρ, ∃ v ∈ ball (0 : ℂ) (d / 4), p = hat G₂ k₂ v := by
    have h1 : hat G₂ k₂ '' ball (0 : ℂ) (d / 4) ∈ 𝓝 (0 : ℂ) := by
      have ho : IsOpen (hat G₂ k₂ '' ball (0 : ℂ) (d / 4)) :=
        SmallGammaGeodesics.CC.isOpen_image_conf isOpen_ball
          (R.h₂.diffS0.mono fun z hz => Or.inr (ball_subset_ball (by linarith) hz))
          (R.h₂.injS0.mono fun z hz => Or.inr (ball_subset_ball (by linarith) hz))
      refine ho.mem_nhds ⟨0, mem_ball_self (by linarith), R.h₂.hat_zero⟩
    obtain ⟨ρ, hρ, h2⟩ := Metric.mem_nhds_iff.1 h1
    exact ⟨ρ, hρ, fun p hp => by obtain ⟨v, hv, rfl⟩ := h2 hp; exact ⟨v, hv, rfl⟩⟩
  have h0J : (0 : ℝ) ∈ J := hJ _ (hF 0).2 ⟨le_rfl, (hF 0).1.le⟩
  have hsm : Tendsto β (𝓝[J] 0) (𝓝 0) := by
    have := (hc 0 h0J).tendsto; rwa [h0] at this
  obtain ⟨η, hη, hη'⟩ := Metric.tendsto_nhdsWithin_nhds.1 hsm ρ hρ
  have hearly : ∀ n, η ≤ F n := fun n => by
    by_contra h1
    have h1 : F n < η := not_le.1 h1
    have h2 := hη' (x := F n) (hF n).2 (by
      rw [Real.dist_eq, sub_zero, abs_of_pos (hF n).1]; exact h1)
    obtain ⟨v, hv, he⟩ := hρ' _ h2
    have hvS : v ∈ S0 δ₂ := Or.inr (ball_subset_ball (by linarith) hv)
    have h3 := hoff n v hvS he
    obtain ⟨z, hz, hz'⟩ := hH _ (hF n).2 (hF n).1
    have h4 : v ∈ H := by
      rw [mem_H, ← R.h₂.im_pos hvS, ← he, ← hz']; exact R.h₂.maps hz
    have h5 : 0 < v.im := h4
    have h6 : v.re ^ 2 + v.im ^ 2 < (d / 4) ^ 2 := by
      have h7 := mem_ball_zero_iff.1 hv
      have h8 := Complex.normSq_eq_norm_sq v
      rw [Complex.normSq_apply] at h8
      nlinarith [norm_nonneg v]
    nlinarith [mul_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1) h5]
  have hsub : ∀ t ∈ Icc η a, t ∈ J ∧ 0 < t := fun t ht =>
    ⟨hJ a ha ⟨hη.le.trans ht.1, ht.2⟩, hη.trans_le ht.1⟩
  let g : ℝ → ℂ := fun t => back G₂ k₂ δ₂ (β t)
  have hg : ∀ t ∈ J, 0 < t → g t ∈ H ∧ β t = hat G₂ k₂ (g t) := fun t ht ht0 => by
    obtain ⟨z, hz, hz'⟩ := hH t ht ht0
    have h1 : β t = hat G₂ k₂ z := by rw [hat_up hz, hz']
    have h2 : g t = z := by show back _ _ _ _ = _; rw [h1, R.h₂.back_hat (Or.inl hz)]
    rw [h2]; exact ⟨hz, h1⟩
  have hgc : ContinuousOn g (Icc η a) := fun t ht => by
    have h1 := hg t (hsub t ht).1 (hsub t ht).2
    have h2 : ContinuousAt (back G₂ k₂ δ₂) (β t) := by
      rw [h1.2]; exact R.h₂.cont_back (Or.inl h1.1)
    exact h2.comp_continuousWithinAt ((hc.mono fun u hu => (hsub u hu).1) t ht)
  rcases (Icc η a).eq_empty_or_nonempty with he | hne
  · refine Eventually.of_forall fun n => ?_
    have h1 : a < η := by rw [Icc_eq_empty_iff, not_le] at he; exact he
    exact h1.trans_le (hearly n)
  obtain ⟨t₁, ht₁, hmin⟩ := isCompact_Icc.exists_isMinOn hne (Complex.continuous_im.comp_continuousOn hgc)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hgc
  have hm : 0 < (g t₁).im := (hg t₁ (hsub _ ht₁).1 (hsub _ ht₁).2).1
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (M ^ 2 / (2 * (g t₁).im))
  filter_upwards [eventually_ge_atTop n₀] with n hn
  by_contra h1
  have h1 : F n ≤ a := not_lt.1 h1
  have h2 : F n ∈ Icc η a := ⟨hearly n, h1⟩
  have h3 := hg (F n) (hF n).2 (hF n).1
  have h4 := hoff n _ (Or.inl h3.1) h3.2
  have h5 : (g t₁).im ≤ (g (F n)).im := hmin h2
  have h6 := hM _ h2
  have h7 := Complex.normSq_eq_norm_sq (g (F n))
  rw [Complex.normSq_apply] at h7
  have h8 : M ^ 2 < 2 * (n : ℝ) * (g t₁).im := by
    rw [div_lt_iff₀ (by positivity)] at hn₀
    have : (n₀ : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have h9 : ‖g (F n)‖ ^ 2 ≤ M ^ 2 := by nlinarith [norm_nonneg (g (F n))]
  have h10 : 2 * (n : ℝ) * (g t₁).im ≤ 2 * ((n : ℝ) + 1) * (g (F n)).im := by
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith [mul_nonneg hn0 (sub_nonneg.2 h5)]
  nlinarith [sq_nonneg (d / 4)]

variable {r : ℕ → Radial} {b : ℕ → ℝ≥0} {ℓ₁ ℓ₂ ℓ₃ : ℂ → ℂ}

theorem follow (R : Rig K o G k₀ δ G₂ k₂ δ₂ d) (L : Logs o G k₀ δ ℓ₁ ℓ₂ ℓ₃) {w : Word}
    (hw : w.ready) (P : Tail o (nst G k₀ G₂ k₂ d) r b) {c : Curve} (hs : c.Simple)
    (h0 : c.start = pt 0) (hcl : ∀ t ∈ Icc (0 : ℝ) 1, c.run t ∈ closure half)
    (hout : ∃ bc ∈ Ioc (0 : ℝ) 1, value (c.run bc) ∉ closure (G₂ '' H) ∧ ∀ t ∈ Icc 0 bc, c.run t ≠ pole)
    (hedge : ∀ n, o.toEdge (nst G k₀ G₂ k₂ d n) (r n) = (lch w G k₀ δ ℓ₃).segment (nst G k₀ G₂ k₂ d n) c)
    {J : Set ℝ} (hJ : ∀ t ∈ J, Icc 0 t ⊆ J) (hJ0 : ∀ t ∈ J, 0 ≤ t) (hbJ : ∀ n, (b n : ℝ) ∈ J) {u : ℝ → ℂ}
    (huc : ContinuousOn u J) (hu0 : u 0 = 0) (huH : ∀ t ∈ J, 0 < t → u t ∈ G₂ '' H)
    (hut : ∀ n, ∀ t : ℝ≥0, t ≤ b n → (r n).tip t = o.f (hat G k₀ (u t)))
    {l : Filter ℝ} [l.NeBot] (hl : ∀ᶠ t in l, t ∈ J) {y : ℂ} (hy : Tendsto u l (𝓝 y)) : pt y ∈ c.trace := by
  obtain ⟨bc, hbc, hout, hnp⟩ := hout
  have hall : ∀ t ∈ Icc 0 bc, ∃ z : ℂ, 0 ≤ z.im ∧ c.run t = pt z := fun t ht => by
    have h2 := hcl t ⟨ht.1, ht.2.trans hbc.2⟩
    refine ⟨value (c.run t), ?_, (N4_5.pt_value' (hnp t ht)).symm⟩
    rw [← N4_5.pt_value' (hnp t ht)] at h2
    exact im_of_closure h2
  have hend : ∀ n : ℕ, value (c.run bc) ∉ closure (G₂ '' kcap ((n : ℝ) + 1) (d / 4)) := fun n h =>
    hout (closure_mono (image_mono fun v hv => hv.1) h)
  set T : ℕ → ℝ := fun n => (o.exitClock (nst G k₀ G₂ k₂ d n) (r n) : ℝ) with hT
  choose F hF hFE φ hφc hφm hφ0 hφT hφv using fun n => R.phi L hw P hs h0 hbc hall n (hend n) (hedge n)
  have hclk := fun n => R.clock P n
  have hTe : ∀ n, 0 < T n ∧ T n ∈ J := fun n => ⟨NNReal.coe_pos.2 (hclk n).1,
    hJ _ (hbJ n) ⟨NNReal.coe_nonneg _, (NNReal.coe_lt_coe.2 (hclk n).2.1).le⟩⟩
  have hφmem : ∀ n, ∀ t ∈ Icc 0 (T n), φ n t ∈ Icc 0 bc := fun n t ht => by
    constructor
    · rw [← hφ0 n]; exact (hφm n).monotoneOn ⟨le_rfl, (hTe n).1.le⟩ ht ht.1
    · refine le_trans ?_ (hF n).2.le
      rw [← hφT n]; exact (hφm n).monotoneOn ht ⟨(hTe n).1.le, le_rfl⟩ ht.2
  have hcim : ∀ t ∈ Icc 0 bc, 0 ≤ (value (c.run t)).im ∧ c.run t = pt (value (c.run t)) := fun t ht => by
    obtain ⟨z, h2, h3⟩ := hall t ht
    rw [h3]; exact ⟨h2, rfl⟩
  have huS : ∀ t ∈ J, u t ∈ S0 δ ∧ 0 ≤ (u t).im := fun t ht => by
    rcases eq_or_lt_of_le (hJ0 t ht) with h2 | h2
    · rw [← h2, hu0]; exact ⟨zero_mem_S0 R.C.chart.pos, le_rfl⟩
    · obtain ⟨z, hz, h3⟩ := huH t ht h2
      have h4 : 0 < (u t).im := by rw [← h3]; exact R.h₂.maps hz
      exact ⟨Or.inl h4, h4.le⟩
  have key : ∀ n, ∀ t ∈ Icc 0 (T n), u t = value (c.run (φ n t)) := fun n t ht => by
    obtain ⟨h2, h3⟩ := hφv n t ht
    have h4 := hut n t.toNNReal ((Real.toNNReal_le_iff_le_coe.2 ht.2).trans (hclk n).2.1.le)
    rw [Real.coe_toNNReal _ ht.1] at h4
    have h5 := huS t (hJ _ (hTe n).2 ht)
    exact hat_f_inj R.C h5.1 h2 h5.2 (hcim _ (hφmem n t ht)).1 (h4.symm.trans h3)
  have hpass : ∀ a ∈ J, ∀ᶠ n in atTop, a < T n := fun a ha =>
    exit_pass R hJ huc hu0 huH hTe (fun n => by
      rw [key n (T n) ⟨(hTe n).1.le, le_rfl⟩, show φ n (T n) = F n from hφT n]; exact hFE n) ha
  have hcl' : IsClosed c.trace := (N19_2.isCompact_trace c).isClosed
  refine hcl'.mem_of_tendsto (((OnePoint.continuous_coe (X := ℂ)).tendsto y).comp hy) ?_
  filter_upwards [hl] with t ht
  obtain ⟨n, hn⟩ := (hpass t ht).exists
  have h1 : t ∈ Icc 0 (T n) := ⟨hJ0 t ht, hn.le⟩
  refine ⟨φ n t, ⟨(hφmem n t h1).1, (hφmem n t h1).2.trans hbc.2⟩, ?_⟩
  show _ = pt (u t)
  rw [key n t h1]; exact (hcim _ (hφmem n t h1)).2

end IGBlueprint.Lib.N27_6Fin
