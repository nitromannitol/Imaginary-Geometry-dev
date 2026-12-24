import IGBlueprint.Lib.N78_MvqCor

/-!
# Node 78.1, `CornerStep`: the first cusp on the whole intervals
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function
open scoped Real

namespace IGBlueprint.Lib.N78_Mvq

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Mva IGBlueprint.Lib.N78_Mvm

local notation "I" => unitInterval

variable {q : ℝ} {Y L : Curve} {u t : ℝ} {gY gL g : ℂ → ℝ}

theorem exists_time (M : Merge Y L u t) : ∃ σ, 0 ≤ σ ∧ σ < u ∧ ∀ v ∈ Icc σ 1, Y.run v ∈ half := by
  have h1 : ∀ᶠ v in 𝓝 u, Y.run v ∈ half :=
    ((N17_2Window.continuous_run Y).tendsto u).eventually (N1_1.isOpen_half.mem_nhds (M.inside u ⟨le_rfl, M.hu.2.le⟩))
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
  refine ⟨max 0 (u - ε / 2), le_max_left _ _, max_lt M.hu.1 (by linarith), fun v hv => ?_⟩
  rcases le_total u v with h | h
  · exact M.inside v ⟨h, hv.2⟩
  · refine h2 v ?_
    rw [mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [(le_max_right _ _).trans hv.1], by linarith⟩

/-- **The cusp between the stopped line and the seed line.** -/
theorem first_cusp (M : Merge Y L u t)
    (hTip : ∀ σ ∈ Ico (0 : ℝ) 1, (∀ v ∈ Icc σ 1, Y.run v ∈ half) → ∃ ψ b yl yr, Tip q gY Y σ ψ b yl yr)
    (hL : SideValues q L.finiteTrace gL L 0) (hgY : SideValues q (Y.finiteTrace ∪ L.finiteTrace) g Y 0)
    (hgL : SideValues q (Y.finiteTrace ∪ L.finiteTrace) g L 0) (sY : Same Y.finiteTrace (Y.finiteTrace ∪ L.finiteTrace) gY g)
    (sL : Same L.finiteTrace (Y.finiteTrace ∪ L.finiteTrace) gL g) : CuspTie q (Y.finiteTrace ∪ L.finiteTrace) g (Y.part 0 u) L (Y.run u) := by
  rintro φ a ⟨z₀, hz₀, hd, hi, him, la⟩ s x₀ e hs he hφc hp ⟨τ₁, ⟨c1, r1⟩, m1⟩ ⟨τ', ⟨c2, r2⟩, m2⟩
  obtain ⟨σ, h0, hσu, hin⟩ := exists_time M
  obtain ⟨ψ, b, yl, yr, hT⟩ := hTip σ ⟨h0, hσu.trans M.hu.2⟩ hin
  have hφ : Mp φ s e := ⟨hd, hi, hφc⟩
  have hφT : MapsTo φ H (H \ (Y.finiteTrace ∪ L.finiteTrace)) := fun w hw => by
    have h : φ w ∈ connectedComponentIn (H \ (Y.finiteTrace ∪ L.finiteTrace)) z₀ := by rw [← him]; exact mem_image_of_mem φ hw
    exact connectedComponentIn_subset _ _ h
  have hu0 := M.hu.1
  have hrun : ∀ x ∈ Ioo s x₀, u * τ₁ x ∈ I ∧ u * τ₁ x < u ∧ pt (φ x) = Y.run (u * τ₁ x) := fun x hx => by
    obtain ⟨-, a2, a3⟩ := r1 x hx
    obtain ⟨x', h3, h4⟩ := exists_between hx.2
    have h5 := (m1 hx ⟨hx.1.trans h3, h4⟩ h3).trans_le (r1 x' ⟨hx.1.trans h3, h4⟩).2.1.2
    have h6 : u * τ₁ x < u := by nlinarith
    exact ⟨⟨mul_nonneg hu0.le a2.1, h6.le.trans M.hu.2.le⟩, h6, by rw [a3, part_at M a2]⟩
  have hτm : StrictMonoOn (fun x => u * τ₁ x) (Ioo s x₀) := fun x hx z hz h => mul_lt_mul_of_pos_left (m1 hx hz h) hu0
  have s1 : Ioo s x₀ ⊆ Ioo s e := Ioo_subset_Ioo le_rfl he.le
  have s2 : Ioo x₀ e ⊆ Ioo s e := Ioo_subset_Ioo hs.le le_rfl
  have k1 : ContinuousOn φ (H ∪ (fun x : ℝ => (x : ℂ)) '' Ioo s x₀) := hφc.mono (union_subset_union_right _ (image_mono s1))
  have k2 : ContinuousOn φ (H ∪ (fun x : ℝ => (x : ℂ)) '' Ioo x₀ e) := hφc.mono (union_subset_union_right _ (image_mono s2))
  have onY : ∀ x ∈ Ioo s x₀, φ x ∈ Y.finiteTrace := fun x hx => show pt _ ∈ Y.trace from (hrun x hx).2.2 ▸ ⟨_, (hrun x hx).1, rfl⟩
  have onL : ∀ x ∈ Ioo x₀ e, φ x ∈ L.finiteTrace := fun x hx => show pt _ ∈ L.trace from (r2 x hx).2.2 ▸ ⟨_, (r2 x hx).2.1, rfl⟩
  obtain ⟨k, δ, hδ, v1, v2⟩ := cusp_near M h0 hin hT ⟨hσu, M.hu.2⟩ hL la (x₀ := x₀) ⟨hs, he⟩ hφ hφT hp hτm hrun (fun x hx => (r1 x hx).1) c2 m2
    (fun x hx => (r2 x hx).2) fun ψ₂ p1 p2 p3 p4 p5 x hx => by
      have q1 := sY ψ₂ p1 p2 p3 0 1 p4 (fun z hz => .inl (p5 z hz).1) x hx
      have q2 := sL ψ₂ p1 p2 p3 0 1 p4 (fun z hz => .inl (p5 z hz).2) x hx
      have := q2.sub q1
      rw [sub_zero] at this
      exact this.congr fun w => by ring
  obtain ⟨n₁, h1⟩ := (hgY z₀ hz₀ φ hd hi him a la s x₀ hs k1 _ (fun x hx => ⟨(r1 x hx).1, (hrun x hx).1, (hrun x hx).2.2⟩)
    (continuousOn_const.mul c1)).1 hτm
  obtain ⟨n₂, h2⟩ := (hgL z₀ hz₀ φ hd hi him a la x₀ e he k2 _ r2 c2).2 m2
  have w1 := sY φ hd hi hφT s x₀ k1 fun x hx => .inl (onY x hx)
  have w2 := sL φ hd hi hφT x₀ e k2 fun x hx => .inl (onL x hx)
  refine ⟨k, ?_, ?_⟩
  · obtain ⟨x, hx1, hx2⟩ := exists_between (max_lt hs (sub_lt_self x₀ hδ))
    have hxx : x ∈ Ioo s x₀ := ⟨(le_max_left _ _).trans_lt hx1, hx2⟩
    have hnb := bot_real' x
    have e1 := tendsto_nhds_unique (h1 x hxx) (((v1 x ⟨(le_max_right _ _).trans_lt hx1, hx2⟩).add (w1 x hxx)).congr fun w => by ring)
    rw [add_zero] at e1
    exact fun z hz => e1 ▸ h1 z hz
  · obtain ⟨x, hx1, hx2⟩ := exists_between (lt_min he (lt_add_of_pos_right x₀ hδ))
    have hxx : x ∈ Ioo x₀ e := ⟨hx1, hx2.trans_le (min_le_left _ _)⟩
    have hnb := bot_real' x
    have e1 := tendsto_nhds_unique (h2 x hxx) (((v2 x ⟨hx1, hx2.trans_le (min_le_right _ _)⟩).add (w2 x hxx)).congr fun w => by ring)
    rw [add_zero] at e1
    exact fun z hz => e1 ▸ h2 z hz

end IGBlueprint.Lib.N78_Mvq
