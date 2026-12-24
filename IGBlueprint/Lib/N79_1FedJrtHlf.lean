import IGBlueprint.Lib.N79_1FedJrtLin

/-!
# `JoinRoot` of node 79.1: the lines from near roots, in the half-plane

`Near A B τ σ`: `A` at the time `τ` and `B` at the time `σ` are at one point, and near it the two curves are one curve. `near_root`: a line which touches the real line at `Y`
is near `Y` a line from a rational root as near to `Y` as one likes, on the side of its own root. `half_join`: so it is near `Y` the line from each rational point of this side
near `Y`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace IGBlueprint.Lib.N79_1FedJrt

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Cov IGBlueprint.Lib.N79_1Fed
open IGBlueprint.Lib.N62_6Fin (chd line_chd run_c)
open IGBlueprint.Lib.N5_2Fin (limL limR)

variable {k θ x : ℝ} {b : Steps} {h : HField}

/-- Near a common point the two curves are one curve. -/
structure Near (A B : Curve) (τ σ : ℝ) : Prop where
  eq : A.run τ = B.run σ
  fwd : ∀ᶠ s in 𝓝 τ, A.run s ∈ B.trace
  bwd : ∀ᶠ s in 𝓝 σ, B.run s ∈ A.trace

/-- Near a point of a simple curve the curve is only at times near the time of this point. -/
theorem local_time {A : Curve} (hA : A.Simple) {τ : ℝ} (hτ : τ ∈ Icc (0:ℝ) 1) {P : ℝ → Prop} (hP : ∀ᶠ s in 𝓝 τ, P s) :
    ∀ᶠ q in 𝓝 (A.run τ), q ∈ A.trace → ∃ s ∈ Icc (0:ℝ) 1, P s ∧ A.run s = q := by
  obtain ⟨U, hU, hUo, hτU⟩ := _root_.mem_nhds_iff.1 hP
  have hK : IsClosed (A.run '' (Icc 0 1 \ U)) := ((isCompact_Icc.diff hUo).image (run_c A)).isClosed
  have hn : A.run τ ∉ A.run '' (Icc 0 1 \ U) := by
    rintro ⟨s, hs, e⟩
    exact hs.2 (hA hs.1 hτ e ▸ hτU)
  filter_upwards [hK.isOpen_compl.mem_nhds hn] with q hq
  rintro ⟨s, hs, rfl⟩
  exact ⟨s, hs, hU (by_contra fun h => hq ⟨s, ⟨hs, h⟩, rfl⟩), rfl⟩

theorem Near.symm {A B : Curve} {τ σ : ℝ} (h : Near A B τ σ) : Near B A σ τ := ⟨h.eq.symm, h.bwd, h.fwd⟩

theorem Near.trans {A B C : Curve} {τ σ ρ : ℝ} (hB : B.Simple) (hσ : σ ∈ Icc (0:ℝ) 1) (h1 : Near A B τ σ) (h2 : Near B C σ ρ) : Near A C τ ρ := by
  have key : ∀ {A C : Curve} {τ ρ : ℝ}, Near A B τ σ → Near B C σ ρ → ∀ᶠ s in 𝓝 τ, A.run s ∈ C.trace := fun {A C τ ρ} h1 h2 => by
    have h3 := local_time hB hσ h2.fwd
    rw [← h1.eq] at h3
    filter_upwards [h1.fwd, (run_c A).continuousAt.eventually h3] with s g1 g2
    obtain ⟨s', -, g3, g4⟩ := g2 g1
    exact g4 ▸ g3
  exact ⟨h1.eq.trans h2.eq, key h1 h2, key h2.symm h1.symm⟩

/-- A common arc. -/
theorem near_of_part {A B : Curve} (hA : A.Simple) (hB : B.Simple) {s τ r' r t' : ℝ} (h0 : 0 ≤ s) (h1 : s < τ) (h2 : τ < r') (h3 : r' ≤ 1) (k0 : 0 ≤ r) (k1 : r < t')
    (k2 : t' ≤ 1) (e : A.part s r' = B.part r t') : ∃ σ ∈ Ioo r t', Near A B τ σ ∧ ∀ u ∈ Ico s τ, ∃ w ∈ Ico r σ, B.run w = A.run u := by
  obtain ⟨φ, m1, m2, m3, m4⟩ := part_iso hA hB h0 (h1.trans h2) h3 k0 k1 k2 e
  have hs : s ∈ Icc s r' := ⟨le_rfl, (h1.trans h2).le⟩
  have hr : r' ∈ Icc s r' := ⟨(h1.trans h2).le, le_rfl⟩
  have ht : τ ∈ Icc s r' := ⟨h1.le, h2.le⟩
  have hσ : φ τ ∈ Ioo r t' := ⟨(m2 hs).1.trans_lt (m1 hs ht h1), (m1 ht hr h2).trans_le (m2 hr).2⟩
  refine ⟨φ τ, hσ, ⟨(m4 τ ht).symm, ?_, ?_⟩, fun u hu => ?_⟩
  · filter_upwards [Ioo_mem_nhds h1 h2] with u hu
    have hu' := Ioo_subset_Icc_self hu
    exact ⟨φ u, ⟨k0.trans (m2 hu').1, (m2 hu').2.trans k2⟩, m4 u hu'⟩
  · filter_upwards [Ioo_mem_nhds hσ.1 hσ.2] with w hw
    obtain ⟨u, hu, rfl⟩ := m3 (Ioo_subset_Icc_self hw)
    exact ⟨u, ⟨h0.trans hu.1, hu.2.trans h3⟩, (m4 u hu).symm⟩
  · have hu' : u ∈ Icc s r' := ⟨hu.1, (hu.2.trans h2).le⟩
    exact ⟨φ u, ⟨(m2 hu').1, m1 hu' ht hu.2⟩, m4 u hu'⟩

/-- An earlier contact `f` on the near side of `Y` puts the root on this side. -/
theorem root_side {z f Y x : ℝ} (hf : (f - Y) * (Y - x) < 0) (ho : 0 ≤ (f - z) * (Y - z) → |f - z| < |Y - z|) : (z - Y) * (Y - x) < 0 := by
  rcases mul_neg_iff.1 hf with ⟨g1, g2⟩ | ⟨g1, g2⟩
  · refine mul_neg_of_pos_of_neg ?_ g2
    by_contra hn
    have := ho (mul_nonneg (by linarith) (by linarith))
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at this; linarith
  · refine mul_neg_of_neg_of_pos ?_ g2
    by_contra hn
    have := ho (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at this; linarith

theorem ball_real {Y ρ y : ℝ} (h : realPt y ∈ pt '' ball (Y:ℂ) ρ) : |y - Y| < ρ := by
  obtain ⟨w, hw, he⟩ := h
  rwa [OnePoint.coe_injective he, mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real] at hw

/-- What the lines from `x` and from the rational points have. -/
structure All (b : Steps) (k x θ : ℝ) (h : HField) : Prop where
  base : Ln b k x θ h
  rat : ∀ v : ℚ, (b.word k v θ).ready → Ln b k v θ h ∧ Joins b k θ (b.line k x θ h) (b.line k v θ h)
  gate : ∀ τ ∈ Ioo (0:ℝ) 1, ∀ Y : ℝ, (b.line k x θ h).run τ = realPt Y → limL b.value Y = limR b.value Y → ∀ ρ : ℝ, 0 < ρ → ∀ τ₁ ∈ Ico 0 τ,
    (∀ u ∈ Ioo τ₁ τ, (b.line k x θ h).run u ∈ pt '' H) → ∃ z : ℚ, (b.word k z θ).ready ∧ ∃ a t s f, N79_1Fed.Gate (b.line k x θ h) (b.line k z θ h) ∅ Y ρ a t s f ∧ s ∈ Ioo τ₁ τ ∧
      (f - Y) * (Y - x) < 0
  cover : ∀ τ ∈ Ioo (0:ℝ) 1, ∀ y₀ : ℝ, (b.line k x θ h).run τ = realPt y₀ → limL b.value y₀ = limR b.value y₀ → ∀ r : ℝ, 0 < r → ∃ x' : ℚ, |x' - y₀| < r ∧
    (b.word k x' θ).ready ∧ ∃ a a' t t' : ℝ, 0 ≤ a ∧ a < τ ∧ τ < a' ∧ a' ≤ 1 ∧ 0 ≤ t ∧ t < t' ∧ t' ≤ (b.line k x' θ h).firstTime (discOut x' r) ∧
      (b.line k x θ h).part a a' = (b.line k x' θ h).part t t'

theorem ae_all' (hk : flowing k) (hb : b.valid) (hw : (b.word k x θ).ready) : ∀ᵐ h ∂b.law, All b k x θ h := by
  have h1 : ∀ᵐ h ∂b.law, ∀ v : ℚ, (b.word k v θ).ready → Ln b k v θ h ∧ Joins b k θ (b.line k x θ h) (b.line k v θ h) := ae_all_iff.2 fun v => by
    by_cases hv : (b.word k v θ).ready
    · filter_upwards [ae_ln hk hb hv, pair_join hk hb hw hv] with h g1 g2 _ using ⟨g1, g2⟩
    · exact Eventually.of_forall fun _ g => absurd g hv
  filter_upwards [ae_ln hk hb hw, h1, pocketGates k hk b hb x θ hw ∅ (range fun q : ℚ => (q:ℝ)) (by simp) (countable_range _) Rat.denseRange_cast (disjoint_empty _),
    cover_times hk hb hw] with h g1 g2 g3 g4
  refine ⟨g1, g2, fun τ hτ Y hY hLR ρ hρ τ₁ hτ₁ hu => ?_, fun τ hτ y₀ hy hLR r hr => ?_⟩
  · obtain ⟨_, ⟨z, rfl⟩, g5, g6⟩ := (g3 τ hτ Y hY hLR ρ hρ).2 τ₁ hτ₁ hu
    exact ⟨z, g5, g6⟩
  · obtain ⟨x', a1, a2, -, a, a', t, t', a3, a4, a5, a6, -, a7⟩ := g4.2 τ hτ y₀ hy hLR r hr 2 (by linarith [hτ.2])
    exact ⟨x', a1, a2, a, a', t, t', a3, a4, a5, a6, a7⟩

/-- **A root near the contact on the side of the root of the line.** -/
theorem near_root (F : All b k x θ h) {τ Y : ℝ} (hτ : τ ∈ Ioo (0:ℝ) 1) (hY : (b.line k x θ h).run τ = realPt Y) (hG : Good b k θ Y) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ z : ℚ, (b.word k z θ).ready ∧ (z - Y) * (Y - x) < 0 ∧ ∃ σ ∈ Ioo (0:ℝ) 1, Near (b.line k x θ h) (b.line k z θ h) τ σ ∧
      ∀ w ∈ Icc 0 σ, (b.line k z θ h).run w ∈ pt '' ball (Y:ℂ) ρ := by
  have hLR : limL b.value Y = limR b.value Y := by obtain ⟨_, _, e1, e2⟩ := good_lims hG; rw [e1, e2]
  have hYx : Y ≠ x := fun e => hτ.1.ne' (F.base.simple (Ioo_subset_Icc_self hτ) ⟨le_rfl, zero_le_one⟩ (by rw [hY, F.base.start, e]))
  have hn : ∀ y : ℝ, realPt y ∉ pt '' H := fun y => real_not_half y
  obtain ⟨η, hη, hηV⟩ := Metric.isOpen_iff.1 ((pt_ball_open (Y:ℂ) (min ρ |Y - x|)).preimage (run_c (b.line k x θ h))) τ (by
    show (b.line k x θ h).run τ ∈ pt '' ball (Y:ℂ) _; rw [hY]; exact ⟨_, mem_ball_self (lt_min hρ (abs_pos.2 (sub_ne_zero.2 hYx))), rfl⟩)
  have hηb : ∀ u ∈ Ioo (τ - η) (τ + η), (b.line k x θ h).run u ∈ pt '' ball (Y:ℂ) (min ρ |Y - x|) := fun u hu => hηV (by
    rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2])
  have hbρ : ∀ {q}, q ∈ pt '' ball (Y:ℂ) (min ρ |Y - x|) → q ∈ pt '' ball (Y:ℂ) ρ := fun h => image_mono (ball_subset_ball (min_le_left _ _)) h
  by_cases hE : ∃ τ₁ ∈ Ico 0 τ, ∀ u ∈ Ioo τ₁ τ, (b.line k x θ h).run u ∈ pt '' H
  · -- an excursion ends at `Y`
    obtain ⟨τ₁, hτ₁, hu⟩ := hE
    obtain ⟨z, hz, a, t, s, f, g, hs, hf⟩ := F.gate τ hτ Y hY hLR ρ hρ (max τ₁ (τ - η)) ⟨hτ₁.1.trans (le_max_left _ _), max_lt hτ₁.2 (by linarith)⟩
      fun u h1 => hu u ⟨(le_max_left _ _).trans_lt h1.1, h1.2⟩
    obtain ⟨hzL, hJ⟩ := F.rat z hz
    have hs0 : 0 ≤ s := hτ₁.1.trans ((le_max_left _ _).trans hs.1.le)
    have hsη : τ - η < s := (le_max_right _ _).trans_lt hs.1
    have ht0 : 0 ≤ t := g.zero_le.trans g.lt.le
    obtain ⟨ρ', hρ', hj⟩ := hJ s t τ hs0 hs.2 hτ.2 ht0 g.lt_one g.hit.symm fun u hu' y hy => by
      rcases hu'.2.lt_or_eq with e | rfl
      · exact absurd (hy ▸ hu u ⟨((le_max_left _ _).trans_lt hs.1).trans_le hu'.1, e⟩) (hn y)
      · rw [hY] at hy
        rwa [← Complex.ofReal_injective (OnePoint.coe_injective hy)]
    obtain ⟨r', h1, h2⟩ := exists_between (lt_min hρ'.1 (show τ < τ + η by linarith))
    have h3 := h2.trans_le (min_le_left _ _)
    have h4 := h2.trans_le (min_le_right _ _)
    obtain ⟨t', ht', e⟩ := hj r' ⟨h1, h3⟩
    obtain ⟨σ, hσ, hN, -⟩ := near_of_part F.base.simple hzL.simple hs0 hs.2 h1 (h3.le.trans hρ'.2) ht0 ht'.1 ht'.2.le e
    have hσ1 : σ < 1 := hσ.2.trans ht'.2
    refine ⟨z, hz, root_side hf fun h5 => hzL.order a σ f Y g.zero_le (g.lt.trans hσ.1) hσ1 g.foot (hN.eq.symm.trans hY) h5, σ, ⟨ht0.trans_lt hσ.1, hσ1⟩, hN, fun w hw => ?_⟩
    rcases le_total w t with e' | e'
    · exact g.small w ⟨hw.1, e'⟩
    · have himg := congrArg Curve.trace e
      rw [N15_1.trace_part _ hs0 (hs.2.trans h1).le (h3.le.trans hρ'.2), N15_1.trace_part _ ht0 ht'.1.le ht'.2.le] at himg
      obtain ⟨w', hw', he⟩ := himg.ge (mem_image_of_mem _ ⟨e', hw.2.trans hσ.2.le⟩)
      rw [← he]
      exact hbρ (hηb w' ⟨hsη.trans_le hw'.1, hw'.2.trans_lt h4⟩)
  · -- the contacts accumulate at `Y`
    push Not at hE
    obtain ⟨z, h1, hz, a, a', t, t', a1, a2, a3, a4, a5, a6, a7, e⟩ := F.cover τ hτ Y hY hLR (ρ/2) (by linarith)
    obtain ⟨hzL, -⟩ := F.rat z hz
    have ht'1 : t' ≤ 1 := a7.trans (N37_3.firstTime_mem _ _).2
    obtain ⟨σ, hσ, hN, hord⟩ := near_of_part F.base.simple hzL.simple a1 a2 a3 a4 a5 a6 ht'1 e
    obtain ⟨u, hu, hun⟩ := hE (max a (τ - η)) ⟨a1.trans (le_max_left _ _), max_lt a2 (by linarith)⟩
    have hua : a < u := (le_max_left _ _).trans_lt hu.1
    have hu1 : u < 1 := hu.2.trans hτ.2
    obtain ⟨Y₁, hY₁⟩ := (half_or_real (F.base.half ⟨u, ⟨a1.trans hua.le, hu1.le⟩, rfl⟩) (F.base.fin u ⟨a1.trans hua.le, hu1⟩)).resolve_left hun
    have h2 := ball_real (hY₁ ▸ hηb u ⟨(le_max_right _ _).trans_lt hu.1, by linarith [hu.2]⟩)
    have h3 := h2.trans_le (min_le_right _ _)
    obtain ⟨w₁, hw₁, e₁⟩ := hord u ⟨hua.le, hu.2⟩
    have hf : (Y₁ - Y) * (Y - x) < 0 := by
      have ho := F.base.order u τ Y₁ Y (a1.trans hua.le) hu.2 hτ.2 hY₁ hY
      rcases lt_or_gt_of_ne hYx with e | e
      · rw [abs_of_neg (sub_neg.2 e)] at h3
        have h4 := (abs_lt.1 h3)
        have h5 := ho (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at h5
        exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
      · rw [abs_of_pos (sub_pos.2 e)] at h3
        have h4 := (abs_lt.1 h3)
        have h5 := ho (mul_nonneg (by linarith) (by linarith))
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at h5
        exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
    refine ⟨z, hz, root_side hf fun h5 => hzL.order w₁ σ Y₁ Y (a5.trans hw₁.1) hw₁.2 (hσ.2.trans_le ht'1) (e₁.trans hY₁) (hN.eq.symm.trans hY) h5, σ,
      ⟨a5.trans_lt hσ.1, hσ.2.trans_le ht'1⟩, hN, fun w hw => ?_⟩
    have h4 := not_mem_before hw.1 ((hw.2.trans_lt hσ.2).trans_le a7)
    obtain ⟨ζ, ⟨-, h5⟩, h6⟩ := not_not.1 h4
    refine ⟨ζ, ?_, h6⟩
    rw [mem_ball, dist_eq_norm, show ζ - (Y:ℂ) = (ζ - ((z:ℝ):ℂ)) + (((z:ℝ) - Y : ℝ):ℂ) by push_cast; ring]
    refine (norm_add_le _ _).trans_lt ?_
    rw [Complex.norm_real, Real.norm_eq_abs]; linarith

end IGBlueprint.Lib.N79_1FedJrt
