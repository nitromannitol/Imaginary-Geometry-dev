import IGBlueprint.Lib.N79_1FogeoClk
import IGBlueprint.Lib.N79_1FoaTxt

/-!
# `GeoStep` of 79.1, part 8: the curve in the disc is proper

`inner`: for one good sample the second line in the disc is a proper traversal (`N79_1Foa.Inner`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N79_1Fogeo

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N54_2Fin
open IGBlueprint.Lib.N79_1RulOrd (Straight exists_global)
open IGBlueprint.Lib.N79_1Foa (Inner left)

variable {e : PlaneRay} {b : ℝ → ℂ} {F : Flattening}
variable (he : Fine e) (h : Mid e.tipLog b) (hF : Straight F b)
include he h hF

/-- A point inside the disc whose image is on no sheet of the past is not on the past of the curve. -/
theorem off_past {v t r₀ : ℝ} (hr₀ : ∀ s, 0 < s → s ≤ t → tm e.tipLog b s ≤ r₀) {y : ℂ} (hy : y ∈ H)
    (h1 : ¬ Low e.tipLog b (Iic r₀) (Psi e 1 y)) (h2 : ¬ High e.tipLog b (Iic r₀) (Psi e 1 y)) (h3 : ∀ s ≤ r₀, Psi e 1 y ≠ b s) :
    cis (v - e.v 1) * cexp (I * y) ∉ cu e F b v '' Icc 0 t := by
  rintro ⟨s, ⟨hs0, hst⟩, hs⟩
  rcases hs0.lt_or_eq with h4 | h4
  · obtain ⟨k, hk⟩ := same_point he h hF h4 hs.symm
    have h5 := hr₀ s h4 hst
    rcases lt_trichotomy k 0 with h6 | h6 | h6
    · exact h1 (Or.inr ⟨k, by omega, _, h5, hk.symm⟩)
    · rw [h6, deck0] at hk; exact h3 _ h5 hk
    · exact h2 (Or.inr ⟨k, by omega, _, h5, hk.symm⟩)
  · rw [← h4, cu_zero] at hs
    have h5 := congrArg norm hs
    rw [norm_mul, norm_cis', norm_cis', one_mul, norm_exp_I] at h5
    have h6 : Real.exp (-y.im) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 hy)
    exact h6.ne h5.symm

theorem near_all (hX : e.X 1 ∈ Ioo 0 (2 * π)) (v : ℝ) {t : ℝ} (ht : 0 < t) {u ε : ℝ} (hu : t < u) (hε : 0 < ε) :
    ∃ γ : ℝ → ℂ, ContinuousOn γ (Icc t u) ∧ MapsTo γ (Icc t u) (left (cu e F b v) t) ∧ ∀ r ∈ Icc t u, dist (γ r) (cu e F b v r) < ε := by
  set c := cu e F b v with hc
  have hcc : ContinuousOn c (Ici 0) := cu_cont he h hF hX v
  have hK : IsCompact (c '' Icc 0 t) := isCompact_Icc.image_of_continuousOn (hcc.mono fun s hs => hs.1)
  have h0K : (0 : ℂ) ∉ c '' Icc 0 t := by rintro ⟨s, hs, h1⟩; exact (cu_mem he h hF v hs.1).2 h1
  obtain ⟨κ₀, hκ₀, h1⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl 0 h0K
  set κ := min κ₀ 1 with hκd
  have hκ : 0 < κ := lt_min hκ₀ one_pos
  obtain ⟨u', hu', hcu⟩ : ∃ u' ≥ u, ‖c u'‖ < κ / 2 := by
    have h2 := (cu_lim he h hF v).norm
    rw [norm_zero] at h2
    exact ((eventually_ge_atTop u).and (h2.eventually (gt_mem_nhds (half_pos hκ)))).exists
  set ε₁ := min ε (κ / 2) with hε₁d
  have hε₁ : 0 < ε₁ := lt_min hε (half_pos hκ)
  have htu : t < u' := hu.trans_le hu'
  -- a time a little after `t`
  obtain ⟨t₁, ht₁, htc⟩ : ∃ t₁ ∈ Ioo t u', ∀ s ∈ Icc t t₁, dist (c s) (c t₁) < ε₁ / 2 := by
    obtain ⟨d, hd, h2⟩ := Metric.continuousAt_iff.1 (hcc.continuousAt (Ici_mem_nhds ht)) (ε₁ / 4) (by linarith)
    have h3 : 0 < min (d / 2) ((u' - t) / 2) := lt_min (half_pos hd) (by linarith)
    have h4 : ∀ s ∈ Icc t (t + min (d / 2) ((u' - t) / 2)), dist (c s) (c t) < ε₁ / 4 := fun s hs => h2 (by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2, min_le_left (d / 2) ((u' - t) / 2)])
    refine ⟨t + min (d / 2) ((u' - t) / 2), ⟨by linarith, by linarith [min_le_right (d / 2) ((u' - t) / 2)]⟩, fun s hs => ?_⟩
    have h5 := h4 s hs
    have h6 := h4 _ ⟨by linarith, le_rfl⟩
    have := dist_triangle_right (c s) (c (t + min (d / 2) ((u' - t) / 2))) (c t)
    linarith
  have ht₁0 : 0 < t₁ := ht.trans ht₁.1
  set T := tm e.tipLog b with hT
  have hTm := tm_mono h
  have hTc := tm_cont h
  obtain ⟨Γ, η₀, hη₀, hΓc, hΓ0, hΓ1⟩ := lift he h hF (S := Iic (T t)) (α := T t₁) (β := T u') isClosed_Iic (tm_after h ht₁0)
    fun s hs => lt_of_le_of_lt hs (hTm ht ht₁0 ht₁.1)
  set φ : ℝ × ℝ → ℂ := fun q => cis (v - e.v 1) * cexp (I * Γ q) with hφ
  have hφc : ContinuousOn φ (Icc (T t₁) (T u') ×ˢ Icc 0 η₀) :=
    continuousOn_const.mul (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul hΓc))
  obtain ⟨d, hd, hud⟩ := Metric.uniformContinuousOn_iff.1 ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hφc) (ε₁ / 2)
    (half_pos hε₁)
  set η := min η₀ (d / 2) with hηd
  have hη : 0 < η := lt_min hη₀ (half_pos hd)
  have hη1 : η ∈ Ioc 0 η₀ := ⟨hη, min_le_left _ _⟩
  have hTI : ∀ s ∈ Icc t₁ u', T s ∈ Icc (T t₁) (T u') := fun s hs =>
    ⟨hTm.monotoneOn ht₁0 (ht₁0.trans_le hs.1) hs.1, hTm.monotoneOn (ht₁0.trans_le hs.1) (ht.trans htu) hs.2⟩
  have hclose : ∀ s ∈ Icc t₁ u', dist (φ (T s, η)) (c s) < ε₁ / 2 := fun s hs => by
    have h2 := hud (T s, η) ⟨hTI s hs, hη.le, hη1.2⟩ (T s, 0) ⟨hTI s hs, le_rfl, hη₀.le⟩ (by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_pos hη]
      exact max_lt hd (lt_of_le_of_lt (min_le_right _ _) (by linarith)))
    have h3 : φ (T s, 0) = c s := by
      rw [hc, cu_pos F v (ht₁0.trans_le hs.1)]
      simp only [hφ]; rw [(hΓ0 _ (hTI s hs)).1]
    rwa [h3] at h2
  have hmx : ∀ s ∈ Icc t u', max s t₁ ∈ Icc t₁ u' := fun s hs => ⟨le_max_right _ _, max_le hs.2 ht₁.2.le⟩
  set γ : ℝ → ℂ := fun s => φ (T (max s t₁), η) with hγ
  have hγc : ContinuousOn γ (Icc t u') := by
    refine hφc.comp (ContinuousOn.prodMk ?_ continuousOn_const) fun s hs => ⟨hTI _ (hmx s hs), hη.le, hη1.2⟩
    exact hTc.comp (continuous_id.max continuous_const).continuousOn fun s hs => ht₁0.trans_le (hmx s hs).1
  have hγd : ∀ s ∈ Icc t u', dist (γ s) (c s) < ε₁ := fun s hs => by
    have h2 := hclose _ (hmx s hs)
    rcases le_total t₁ s with h3 | h3
    · rw [max_eq_left h3] at h2
      show dist (φ (T (max s t₁), η)) (c s) < ε₁
      rw [max_eq_left h3]; linarith
    · rw [max_eq_right h3] at h2
      show dist (φ (T (max s t₁), η)) (c s) < ε₁
      rw [max_eq_right h3]
      have h4 := htc s ⟨hs.1, h3⟩
      have := dist_triangle (φ (T t₁, η)) (c t₁) (c s)
      rw [dist_comm (c t₁)] at this
      linarith
  have hin : ∀ s ∈ Icc t u', γ s ∈ D \ c '' Icc 0 t := fun s hs => by
    obtain ⟨a1, a2, a3, a4⟩ := hΓ1 _ (hTI _ (hmx s hs)) η hη1
    refine ⟨?_, off_past he h hF (r₀ := T t) (fun x hx hxt => hTm.monotoneOn hx ht hxt) a1 a2 a3 fun x hx => a4 x ?_⟩
    · show γ s ∈ ball (0 : ℂ) 1
      rw [mem_ball_zero_iff]
      show ‖cis (v - e.v 1) * cexp (I * Γ _)‖ < 1
      rw [norm_mul, norm_cis', one_mul, norm_exp_I]
      exact Real.exp_lt_one_iff.2 (neg_lt_zero.2 a1)
    · exact ((lt_of_le_of_lt hx (hTm ht ht₁0 ht₁.1)).trans_le (hTI _ (hmx s hs)).1).ne
  refine ⟨γ, hγc.mono (Icc_subset_Icc le_rfl hu'), fun s hs => ?_, fun s hs => (hγd s ⟨hs.1, hs.2.trans hu'⟩).trans_le (min_le_left _ _)⟩
  have hball : ball (0 : ℂ) κ ⊆ D \ c '' Icc 0 t := fun z hz => by
    rw [mem_ball_zero_iff] at hz
    exact ⟨by show z ∈ ball (0 : ℂ) 1; rw [mem_ball_zero_iff]; exact hz.trans_le (min_le_right _ _),
      h1 (by rw [mem_ball_zero_iff]; exact hz.trans_le (min_le_left _ _))⟩
  have hend : γ u' ∈ ball (0 : ℂ) κ := by
    rw [mem_ball_zero_iff]
    have h2 := hγd u' ⟨htu.le, le_rfl⟩
    have h3 := norm_sub_norm_le (γ u') (c u')
    rw [← dist_eq_norm] at h3
    have h4 : ε₁ ≤ κ / 2 := min_le_right _ _
    linarith
  have hP : IsPreconnected (γ '' Icc t u' ∪ ball (0 : ℂ) κ) :=
    (isPreconnected_Icc.image _ hγc).union (γ u') ⟨u', ⟨htu.le, le_rfl⟩, rfl⟩ hend (convex_ball _ _).isPreconnected
  refine hP.subset_connectedComponentIn (Or.inr (mem_ball_self hκ)) (union_subset ?_ hball) (Or.inl ⟨s, ⟨hs.1, hs.2.trans hu'⟩, rfl⟩)
  rintro _ ⟨x, hx, rfl⟩; exact hin x hx

theorem strict_all (hX : e.X 1 ∈ Ioo 0 (2 * π)) (v : ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    left (cu e F b v) t ⊂ left (cu e F b v) s := by
  set c := cu e F b v with hc
  have hmono : ∀ {x y : ℝ}, x ≤ y → left c y ⊆ left c x := fun hxy =>
    connectedComponentIn_mono 0 (sdiff_subset_sdiff_right (image_mono (Icc_subset_Icc le_rfl hxy)))
  obtain ⟨r, hr, hf⟩ := tm_free h hs hst
  have hr0 : 0 < r := hs.trans_lt hr.1
  have hcov := free_in he h hF (tm_after h hr0) hf
  have hrD : c r ∈ D := by
    show c r ∈ ball (0 : ℂ) 1
    rw [mem_ball_zero_iff, hc, cu_norm hr0]
    exact Real.exp_lt_one_iff.2 (neg_lt_zero.2 hcov)
  have hrK : c r ∉ c '' Icc 0 s := by
    rintro ⟨x, hx, he'⟩
    rcases hx.1.lt_or_eq with h1 | h1
    · obtain ⟨k, hk⟩ := same_point he h hF h1 (v := v) (y := cov e F b (tm e.tipLog b r)) (by rw [← cu_pos F v hr0]; exact he'.symm)
      rw [(cov_spec he h hF (tm_after h hr0)).2] at hk
      by_cases h2 : k = 0
      · rw [h2, deck0] at hk
        exact ((tm_mono h) h1 hr0 (hx.2.trans_lt hr.1)).ne (h.lb.inj hk).symm
      · exact hf.2 k h2 ⟨_, hk.symm⟩
    · rw [← h1] at he'
      have h2 := congrArg norm he'
      rw [hc, cu_zero, norm_cis'] at h2
      have h3 : ‖c r‖ < 1 := by simpa [D] using hrD
      exact h3.ne h2.symm
  have hK : IsCompact (c '' Icc 0 s) := isCompact_Icc.image_of_continuousOn ((cu_cont he h hF hX v).mono fun s hs => hs.1)
  have hopen : IsOpen (D \ c '' Icc 0 s) := isOpen_ball.sdiff hK.isClosed
  obtain ⟨ε, hε, h1⟩ := Metric.isOpen_iff.1 hopen (c r) ⟨hrD, hrK⟩
  obtain ⟨t', ht', -⟩ := tm_free h hs hr.1
  have ht'0 : 0 < t' := hs.trans_lt ht'.1
  obtain ⟨γ, -, h2, h3⟩ := near_all he h hF hX v ht'0 (u := r) ht'.2 hε
  have h4 : γ r ∈ left c s := hmono ht'.1.le (h2 ⟨ht'.2.le, le_rfl⟩)
  have h5 : c r ∈ left c s := by
    have h6 : ball (c r) ε ⊆ connectedComponentIn (D \ c '' Icc 0 s) (γ r) :=
      (convex_ball (c r) ε).isPreconnected.subset_connectedComponentIn (h3 r ⟨ht'.2.le, le_rfl⟩) h1
    have h7 : connectedComponentIn (D \ c '' Icc 0 s) (γ r) = left c s := (connectedComponentIn_eq h4).symm
    rw [h7] at h6
    exact h6 (mem_ball_self hε)
  exact ⟨hmono hst.le, fun h6 => (connectedComponentIn_subset _ _ (h6 h5)).2 ⟨r, ⟨hr0.le, hr.2.le⟩, rfl⟩⟩

/-- **The second line is a proper traversal of the disc.** -/
theorem inner (hX : e.X 1 ∈ Ioo 0 (2 * π)) (v : ℝ) : Inner v (cu e F b v) where
  cont := cu_cont he h hF hX v
  start := cu_zero F v
  mem := fun _ ht => cu_mem he h hF v ht
  lim := cu_lim he h hF v
  strict := fun _ _ hs hst => strict_all he h hF hX v hs hst
  near := fun a₀ b₀ ha hab => ⟨(a₀ + b₀) / 2, ⟨by linarith, by linarith⟩, fun _ hu _ hε => near_all he h hF hX v (by linarith) hu hε⟩

end IGBlueprint.Lib.N79_1Fogeo
