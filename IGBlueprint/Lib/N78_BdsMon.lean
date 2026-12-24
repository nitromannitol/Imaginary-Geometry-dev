import IGBlueprint.Lib.N78_BdsRef

/-!
# 78.1, `boundary_steps`: two facts of analysis

`mono_glue`: a continuous function which is strictly monotone near each point of an interval is strictly monotone on it.
`no_const`: a univalent function of an upper half disk has no constant boundary values on the diameter.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N78_Bds

open QuantumZipper (H)

/-- Strictly monotone near `x`. -/
def MonoNear (τ : ℝ → ℝ) (x : ℝ) : Prop := ∃ ε > 0, StrictMonoOn τ (Ioo (x - ε) (x + ε)) ∨ StrictAntiOn τ (Ioo (x - ε) (x + ε))

theorem no_extr {τ : ℝ → ℝ} {x : ℝ} (h : MonoNear τ x) : ¬ IsLocalExtr τ x := by
  obtain ⟨ε, hε, h⟩ := h
  have hx : x ∈ Ioo (x - ε) (x + ε) := ⟨by linarith, by linarith⟩
  have side : ∀ p : ℝ → Prop, (∀ᶠ y in 𝓝 x, p y) → (∃ y ∈ Ioo (x - ε) (x + ε), y < x ∧ p y) ∧ ∃ y ∈ Ioo (x - ε) (x + ε), x < y ∧ p y := by
    intro p hp
    obtain ⟨δ, hδ, h1⟩ := Metric.eventually_nhds_iff.1 hp
    set d := min δ ε / 2 with hd
    have h0 : 0 < min δ ε := lt_min hδ hε
    have h2 : min δ ε ≤ δ := min_le_left _ _
    have h3 : min δ ε ≤ ε := min_le_right _ _
    refine ⟨⟨x - d, ⟨by rw [hd]; linarith, by rw [hd]; linarith⟩, by rw [hd]; linarith, h1 ?_⟩,
      ⟨x + d, ⟨by rw [hd]; linarith, by rw [hd]; linarith⟩, by rw [hd]; linarith, h1 ?_⟩⟩
    · rw [Real.dist_eq, show x - d - x = -d by ring, abs_neg, abs_of_pos (by rw [hd]; linarith), hd]; linarith
    · rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by rw [hd]; linarith), hd]; linarith
  rintro (hm | hm)
  · obtain ⟨⟨a, ha, hax, h1⟩, ⟨b, hb, hxb, h2⟩⟩ := side _ hm
    rcases h with h | h
    · exact absurd (h ha hx hax) (not_lt.2 h1)
    · exact absurd (h hx hb hxb) (not_lt.2 h2)
  · obtain ⟨⟨a, ha, hax, h1⟩, ⟨b, hb, hxb, h2⟩⟩ := side _ hm
    rcases h with h | h
    · exact absurd (h hx hb hxb) (not_lt.2 h2)
    · exact absurd (h ha hx hax) (not_lt.2 h1)

theorem mono_glue {τ : ℝ → ℝ} {a b : ℝ} (hc : ContinuousOn τ (Ioo a b)) (h : ∀ x ∈ Ioo a b, MonoNear τ x) :
    StrictMonoOn τ (Ioo a b) ∨ StrictAntiOn τ (Ioo a b) := by
  rcases le_or_gt b a with hab | hab
  · rw [Ioo_eq_empty hab.not_gt]; exact Or.inl fun x hx => absurd hx (notMem_empty x)
  have key : ∀ c ∈ Ioo a b, ∀ d ∈ Ioo a b, c < d → τ c ≠ τ d := by
    intro c hc' d hd hcd he
    obtain ⟨z, hz, hz'⟩ := exists_isLocalExtr_Ioo hcd (hc.mono (Icc_subset_Ioo hc'.1 hd.2)) he
    exact no_extr (h z ⟨hc'.1.trans hz.1, hz.2.trans hd.2⟩) hz'
  have hi : InjOn τ (Ioo a b) := by
    intro c hc' d hd he
    rcases lt_trichotomy c d with h1 | h1 | h1
    · exact absurd he (key c hc' d hd h1)
    · exact h1
    · exact absurd he.symm (key d hd c hc' h1)
  exact ContinuousOn.strictMonoOn_of_injOn_Ioo hab hc hi

/-- **No constant boundary values.** -/
theorem no_const {f : ℂ → ℂ} {x r : ℝ} (hr : 0 < r) (hd : DifferentiableOn ℂ f (H ∩ ball (x : ℂ) r)) (hi : InjOn f (H ∩ ball (x : ℂ) r))
    {w : ℂ} (hl : ∀ s ∈ Ioo (x - r) (x + r), Tendsto f (𝓝[H] (s : ℂ)) (𝓝 w)) : False := by
  have hup : N79_1Foy.up = H := rfl
  have hO : IsOpen (H ∩ ball (x : ℂ) r) := QuantumZipper.isOpen_H.inter isOpen_ball
  have hOc : Convex ℝ (H ∩ ball (x : ℂ) r) := (convex_halfSpace_im_gt (0 : ℝ)).inter (convex_ball _ _)
  obtain ⟨G, hG, hre, c, him⟩ := N79_1Foy.local_rep (f := fun z => f z - w) (h := fun _ => 0) hr
    (by rw [hup, inter_comm]; exact hd.sub_const _) fun s hs => by
      rw [hup]
      have h1 := (hl s (by rw [abs_lt] at hs; constructor <;> linarith)).sub_const w
      simpa using h1
  -- `G` is constant on the diameter, so everywhere
  have hax : ∀ s : ℝ, |s - x| < r → G s = G x := by
    intro s hs
    have hs' : (s : ℂ) ∈ ball (x : ℂ) r := by rw [mem_ball, dist_eq, ← ofReal_sub, norm_real]; exact hs
    have h0 : ((x : ℝ) : ℂ) ∈ ball (x : ℂ) r := mem_ball_self hr
    have hx0 : |x - x| < r := by simpa using hr
    refine Complex.ext ?_ ?_
    · rw [hre _ hs', hre _ h0]; simp [N80GreenUnique.oddExt]
    · have a1 := him s hs
      have a2 := him x hx0
      linarith
  have hcon : ∀ z ∈ ball (x : ℂ) r, G z = G x := by
    have h1 : AnalyticOnNhd ℂ (fun _ : ℂ => G x) (ball (x : ℂ) r) := analyticOnNhd_const
    refine hG.eqOn_of_preconnected_of_frequently_eq h1 (convex_ball _ _).isPreconnected (mem_ball_self hr) ?_
    have h2 : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[≠] x) (𝓝[≠] (x : ℂ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (by filter_upwards [self_mem_nhdsWithin] with s hs using fun h => hs (ofReal_injective h))
    refine h2.frequently (Eventually.frequently ?_)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hr)] with s hs
    exact hax s (by rwa [mem_ball, Real.dist_eq] at hs)
  have hGx : (G x).re = 0 := by
    rw [hre _ (mem_ball_self hr)]; simp [N80GreenUnique.oddExt]
  have h0 : ∀ z ∈ H ∩ ball (x : ℂ) r, (f z - w).re = 0 := by
    intro z hz
    have h1 := hre z hz.2
    rw [hcon z hz.2, hGx] at h1
    have h2 : 0 < z.im := hz.1
    simpa [N80GreenUnique.oddExt, h2] using h1.symm
  have h3 := N79_1Foy.const_of_re hO hOc (hd.sub_const w) h0
  have p1 : ∀ t ∈ Ioo (0 : ℝ) r, (x : ℂ) + (t : ℂ) * I ∈ H ∩ ball (x : ℂ) r := fun t ht =>
    ⟨by show 0 < ((x : ℂ) + (t : ℂ) * I).im; simp [ht.1], by
      rw [mem_ball, dist_eq, add_sub_cancel_left, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos ht.1]; exact ht.2⟩
  have q1 := p1 (r / 2) ⟨by linarith, by linarith⟩
  have q2 := p1 (r / 3) ⟨by linarith, by linarith⟩
  have h4 := hi q1 q2 (sub_left_injective (h3 _ q1 _ q2))
  have h5 := congrArg im h4
  simp at h5
  linarith

end IGBlueprint.Lib.N78_Bds
