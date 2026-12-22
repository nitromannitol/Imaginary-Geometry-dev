import IGBlueprint.Lib.N59_2FinChart

/-!
# Node 59.2: real points of a chart

Real points are not sent into the exterior (`Chart.real_notMem`), far real points are sent to far
real points (`Chart.far`), an untouched real point has one real preimage (`Chart.real_unique`), and
the preimages of a connected set of untouched real points lie on one side of the tip
(`Chart.same_side`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N59_2Fin

variable {E : Set ℂ} {a : ℂ} {x : ℝ} {f g : ℂ → ℂ} {θ : ℂ → ℝ}

theorem ofReal_mem_Hc (y : ℝ) : (y : ℂ) ∈ Hc := by show (0:ℝ) ≤ (y:ℂ).im; simp

theorem Chart.tendsto_real (c : Chart E a x f g θ) (y : ℝ) :
    Tendsto f (𝓝[H] (y : ℂ)) (𝓝 (f y)) :=
  (c.cont y (ofReal_mem_Hc y)).tendsto.mono_left (nhdsWithin_mono _ H_sub)

theorem Chart.real_notMem (c : Chart E a x f g θ) (y : ℝ) : f y ∉ E := by
  intro h
  have h1 : Tendsto (fun z => g (f z)) (𝓝[H] (y : ℂ)) (𝓝 (g (f y))) :=
    ((c.gdiff.continuousOn.continuousAt (c.isOpen.mem_nhds h)).tendsto).comp (c.tendsto_real y)
  have h2 : Tendsto (fun z => g (f z)) (𝓝[H] (y : ℂ)) (𝓝 (y : ℂ)) := by
    refine Tendsto.congr' ?_ (tendsto_id.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with z hz using (c.left z hz).symm
  have := neBot_uh y
  have h3 := c.gmaps h
  rw [tendsto_nhds_unique h1 h2] at h3
  have h4 : (0:ℝ) < (y : ℂ).im := h3
  simp at h4

theorem Chart.bdd' (c : Chart E a x f g θ) : ∃ M : ℝ, ∀ z ∈ Hc, ‖f z - z‖ ≤ M := by
  obtain ⟨M, hM⟩ := c.bdd
  refine ⟨M, fun z hz => ?_⟩
  have : (𝓝[H] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (mem_closure_uh hz)
  have h1 : Tendsto (fun w => ‖f w - w‖) (𝓝[H] z) (𝓝 ‖f z - z‖) :=
    (((c.cont z hz).tendsto.mono_left (nhdsWithin_mono _ H_sub)).sub
      (tendsto_id.mono_left nhdsWithin_le_nhds)).norm
  refine le_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with w hw using hM w hw

theorem Chart.maps_Hc (c : Chart E a x f g θ) {z : ℂ} (hz : z ∈ Hc) : f z ∈ Hc := by
  have : (𝓝[H] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (mem_closure_uh hz)
  refine (isClosed_le continuous_const Complex.continuous_im).mem_of_tendsto
    ((c.cont z hz).tendsto.mono_left (nhdsWithin_mono _ H_sub)) ?_
  filter_upwards [self_mem_nhdsWithin] with w hw using H_sub (c.sub (c.maps hw))

/-- Large points of the half-plane are in the exterior. -/
def Big (E : Set ℂ) : Prop := ∃ R : ℝ, ∀ z ∈ H, R ≤ ‖z‖ → z ∈ E

theorem Big.untouched {E : Set ℂ} (h : Big E) :
    ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → ∃ r > 0, ball z r ∩ H ⊆ E := by
  obtain ⟨R, hR⟩ := h
  refine ⟨R + 1, fun z hz => ⟨1, one_pos, fun w hw => hR w hw.2 ?_⟩⟩
  have h1 := mem_ball.1 hw.1
  rw [dist_comm, dist_eq_norm] at h1
  have := norm_sub_norm_le z w
  linarith

/-- Far real points. -/
theorem Chart.far (c : Chart E a x f g θ) (hE : Big E) {σ : ℝ} (hσ : |σ| = 1) (K : ℝ) :
    ∃ N : ℝ, ∀ y : ℝ, N < σ * y → (f y).im = 0 ∧ K < σ * (f y).re ∧ ∃ r > 0, ball (f y) r ∩ H ⊆ E := by
  obtain ⟨M, hM⟩ := c.bdd'
  obtain ⟨R, hR⟩ := hE
  obtain ⟨R', hR'⟩ := Big.untouched ⟨R, hR⟩
  refine ⟨max (max R R') K + M, fun y hy => ?_⟩
  have h1 := hM y (ofReal_mem_Hc y)
  have h2 : |σ * ((f y).re - y)| ≤ M := by
    rw [abs_mul, hσ, one_mul]
    have := (Complex.abs_re_le_norm (f y - y)).trans h1
    simpa using this
  have h3 : max (max R R') K < σ * (f y).re := by
    have := (abs_le.1 h2).1
    rw [mul_sub] at this
    linarith
  have h4 : max R R' ≤ ‖f y‖ := by
    refine ((le_max_left _ K).trans h3.le).trans ((le_abs_self _).trans ?_)
    rw [abs_mul, hσ, one_mul]; exact Complex.abs_re_le_norm _
  refine ⟨?_, (le_max_right _ _).trans_lt h3, hR' _ ((le_max_right _ _).trans h4)⟩
  have h5 : 0 ≤ (f y).im := c.maps_Hc (ofReal_mem_Hc y)
  by_contra h6
  exact c.real_notMem y (hR _ (lt_of_le_of_ne h5 (Ne.symm h6)) ((le_max_left _ _).trans h4))

/-- The extension of the inverse chart at an untouched real point. -/
theorem Chart.inv_ext (c : Chart E a x f g θ) {w : ℝ} (hw : ∃ r > 0, ball (w : ℂ) r ∩ H ⊆ E) :
    ∃ G : ℂ → ℂ, ∃ δ > 0, RH G w δ ∧ ∀ v : ℝ, (v : ℂ) ∈ ball (w : ℂ) δ →
      f ((G v).re : ℝ) = v ∧ ∀ y : ℝ, f y = v → y = (G v).re := by
  obtain ⟨r, hr, hr'⟩ := hw
  obtain ⟨G, δ, hδ, hδr, hR, hu, -, hv, -⟩ := collar c (ψ := id) hr continuousOn_id differentiableOn_id
    (fun z hz => hr' hz) (injOn_id _) (fun y _ h => by
      have h1 : (0:ℝ) < (y:ℂ).im := c.sub h
      simp at h1)
  refine ⟨G, δ, hδ, hR, fun v hv' => ?_⟩
  have e : G v = ((G v).re : ℂ) := Complex.ext (by simp) (by simp [hR.real v hv'])
  refine ⟨by rw [← e]; exact hv v hv' (by simp), fun y hy => ?_⟩
  have h1 : Tendsto (fun z => G (f z)) (𝓝[H] (y : ℂ)) (𝓝 (G v)) := by
    refine Tendsto.comp ?_ (c.tendsto_real y)
    rw [hy]
    exact (hR.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds hv')).tendsto
  have h2 : Tendsto (fun z => G (f z)) (𝓝[H] (y : ℂ)) (𝓝 (y : ℂ)) := by
    refine Tendsto.congr' ?_ (tendsto_id.mono_left nhdsWithin_le_nhds)
    have h3 : ∀ᶠ z in 𝓝[H] (y:ℂ), f z ∈ ball (w:ℂ) δ :=
      (c.tendsto_real y).eventually (by rw [hy]; exact isOpen_ball.mem_nhds hv')
    filter_upwards [self_mem_nhdsWithin, h3] with z hz hz'
    rw [hu _ hz' (c.sub (c.maps hz)), id, id, c.left z hz]
  have := neBot_uh y
  have h3 := tendsto_nhds_unique h2 h1
  rw [← h3]; simp

/-- **Preimages of a connected set of untouched real points lie on one side of the tip.** -/
theorem Chart.same_side (c : Chart E a x f g θ) (ha : 0 < a.im) {I : Set ℝ} (hI : IsPreconnected I)
    (hun : ∀ w ∈ I, ∃ r > 0, ball (w : ℂ) r ∩ H ⊆ E) {y₀ y w₀ w : ℝ} (hw₀ : w₀ ∈ I) (hw : w ∈ I)
    (h₀ : f y₀ = w₀) (h : f y = w) : 0 < (y₀ - x) * (y - x) := by
  have hex : ∀ w : ℝ, ∃ y : ℝ, w ∈ I → f y = w := fun w => by
    by_cases hw : w ∈ I
    · obtain ⟨G, δ, hδ, -, hG⟩ := c.inv_ext (hun w hw)
      exact ⟨_, fun _ => (hG w (mem_ball_self hδ)).1⟩
    · exact ⟨0, fun h => absurd h hw⟩
  choose k hk using hex
  have hu : ∀ w ∈ I, ∀ y : ℝ, f y = w → y = k w := fun w hw y hy => by
    obtain ⟨G, δ, hδ, -, hG⟩ := c.inv_ext (hun w hw)
    have h1 := (hG w (mem_ball_self hδ)).2
    rw [h1 y hy, h1 (k w) (hk w hw)]
  have hkc : ContinuousOn k I := by
    intro w hw
    obtain ⟨G, δ, hδ, hR, hG⟩ := c.inv_ext (hun w hw)
    have h1 : ContinuousAt (fun v : ℝ => (G v).re) w :=
      Complex.continuous_re.continuousAt.comp
        ((hR.diff.continuousOn.continuousAt (ball_mem_nhds _ hδ)).comp Complex.continuous_ofReal.continuousAt)
    have h2 : ∀ᶠ v : ℝ in 𝓝 w, (v:ℂ) ∈ ball (w:ℂ) δ :=
      Complex.continuous_ofReal.continuousAt.eventually (ball_mem_nhds _ hδ)
    refine h1.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h2] with v hv hv'
      exact (hG v hv').2 _ (hk v hv)
    · exact (hG w (mem_ball_self hδ)).2 _ (hk w hw)
  have hne : ∀ w ∈ I, k w ≠ x := fun w hw e => by
    have h1 := hk w hw
    rw [e, c.tip] at h1
    rw [h1] at ha
    simp at ha
  have hC := hI.image k hkc
  rw [hu w₀ hw₀ y₀ h₀, hu w hw y h]
  have m₀ : k w₀ ∈ k '' I := ⟨w₀, hw₀, rfl⟩
  have m : k w ∈ k '' I := ⟨w, hw, rfl⟩
  have hx : x ∉ k '' I := fun ⟨v, hv, e⟩ => hne v hv e
  rcases lt_or_gt_of_ne (hne w₀ hw₀) with h1 | h1 <;> rcases lt_or_gt_of_ne (hne w hw) with h2 | h2
  · nlinarith
  · exact absurd (hC.Icc_subset m₀ m ⟨h1.le, h2.le⟩) hx
  · exact absurd (hC.Icc_subset m m₀ ⟨h2.le, h1.le⟩) hx
  · nlinarith

end IGBlueprint.Lib.N59_2Fin
