import IGBlueprint.Lib.N62_4ChartUniform
import IGBlueprint.Lib.N62_4LaunchExtend
import IGBlueprint.Lib.N4_1PhysicalRecordTrace
import IGBlueprint.Lib.N62_8FinRigEnd
import IGBlueprint.Lib.N62_8FinDetMid
import IGBlueprint.Lib.N62_8FinDetArr
import IGBlueprint.Lib.N28_2FinTrackB
import IGBlueprint.Lib.N15_1Simple

/-!
# Node 62.8: two samples compared through a real germ

`real_jets`: a holomorphic function which is real on a real interval has real Taylor coefficients.
`clock_of_launch`: two paths with one common stopped segment run through each other on their own clocks.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real ComplexConjugate

namespace IGBlueprint.Lib.N62_8Fin

open IGBlueprint.Lib.N62_4 IGBlueprint.Lib.N62_4ChartLaw

theorem conj_ball {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : conj z ∈ ball (0 : ℂ) 1 := by
  rwa [mem_ball_zero_iff, Complex.norm_conj, ← mem_ball_zero_iff]

theorem conj_of_real {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (ball 0 1)) (hr : ∀ x : ℝ, |x| < 1 → (f x).im = 0) :
    ∀ z ∈ ball (0 : ℂ) 1, f (conj z) = conj (f z) := by
  have h1 : DifferentiableOn ℂ (fun z => conj (f (conj z))) (ball 0 1) := fun z hz => by
    have h := ((hd _ (conj_ball hz)).differentiableAt (isOpen_ball.mem_nhds (conj_ball hz))).conj_conj
    rw [Complex.conj_conj] at h
    exact h.differentiableWithinAt
  have h2 : EqOn (fun z => conj (f (conj z))) f (ball 0 1) := by
    refine (h1.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_frequently_eq (hd.analyticOnNhd isOpen_ball)
      (convex_ball _ _).isPreconnected (mem_ball_self one_pos) ?_
    have h3 : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := (Complex.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        rwa [Complex.ofReal_zero] at this
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact Complex.ofReal_ne_zero.2 (ne_of_gt hx)
    refine h3.frequently (Eventually.frequently ?_)
    filter_upwards [Ioo_mem_nhdsGT one_pos] with x hx
    show conj (f (conj (x : ℂ))) = f x
    rw [Complex.conj_ofReal]
    exact Complex.conj_eq_iff_im.2 (hr x (by rw [abs_of_pos hx.1]; exact hx.2))
  intro z hz
  have := h2 (conj_ball hz)
  simp only [Complex.conj_conj] at this
  exact this.symm

theorem real_jets {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (ball 0 1)) (hr : ∀ x : ℝ, |x| < 1 → (f x).im = 0) :
    ∀ n : ℕ, (iteratedDeriv n f 0).im = 0 := symmetric_real_jets (conj_of_real hd hr)

/-- **The clocks of two paths with a common stopped segment.** `P` and `Q` are the two charts of the segment. -/
theorem clock_of_launch {N : Nest} (hN : N.valid) {A B : Launch} (hA : A.valid N) (hB : B.valid N) {c₁ c₂ : Curve}
    (h₁0 : c₁.start = pt 0) (h₂0 : c₂.start = pt 0) (h₁H : c₁.trace ⊆ closure half) (h₂H : c₂.trace ⊆ closure half)
    (h₁s : c₁.Simple) (h₂s : c₂.Simple) (he : A.segment N c₁ = B.segment N c₂) {R r : ℝ} (hr : 0 < r) {G : ℂ → ℂ}
    (hGc : ContinuousOn G (ball 0 R)) (hGi : InjOn G (ball 0 R)) (hG0 : G 0 = 0)
    (hmap : ∀ p ∈ closure (onSphere N.outer.inside), ∃ z ∈ ball (0 : ℂ) R, A.embed p = pt z ∧ B.embed p = pt (G z))
    (hedge : ∀ p ∈ N.inner.edge.trace, ∀ z, A.embed p = pt z → r < ‖z‖)
    (hfar : ∀ z, c₁.finish = pt z → r < ‖z‖) :
    ∃ t₁ ∈ Ioo (0 : ℝ) 1, ∃ σ : ℝ → ℝ, σ 0 = 0 ∧ ContinuousOn σ (Icc 0 t₁) ∧
        StrictMonoOn σ (Icc 0 t₁) ∧ MapsTo σ (Icc 0 t₁) (Ico 0 1) ∧
        (∀ u ∈ Icc 0 t₁, ∃ z : ℂ, 0 ≤ z.im ∧ ‖z‖ < R ∧ c₁.run u = pt z ∧ c₂.run (σ u) = pt (G z)) ∧
        ∃ z : ℂ, c₁.run t₁ = pt z ∧ r ≤ ‖z‖ := by
  set K := closure (onSphere N.outer.inside) with hK
  have hKc : IsCompact K := isClosed_closure.isCompact
  obtain ⟨hs₁, hm₁⟩ := N4_1.launch_segment_map_spec hN hA h₁0 h₁H
  obtain ⟨hs₂, hm₂⟩ := N4_1.launch_segment_map_spec hN hB h₂0 h₂H
  rw [← he] at hs₂ hm₂
  set e := A.segment N c₁ with hedef
  set τ₁ := c₁.firstTime (A.embed '' N.inner.edge.trace) with hτ₁
  set τ₂ := c₂.firstTime (B.embed '' N.inner.edge.trace) with hτ₂
  have i₁ := N4_1.firstTime_mem c₁ (A.embed '' N.inner.edge.trace)
  have i₂ := N4_1.firstTime_mem c₂ (B.embed '' N.inner.edge.trace)
  have T₁ : c₁.run '' Icc 0 τ₁ = A.embed '' e.trace := by
    rw [← N15_1.trace_part c₁ le_rfl i₁.1 i₁.2, ← N4_1.trace_map_compact hKc hs₁ hA.2.2.1, hm₁]; rfl
  have T₂ : c₂.run '' Icc 0 τ₂ = B.embed '' e.trace := by
    rw [← N15_1.trace_part c₂ le_rfl i₂.1 i₂.2, ← N4_1.trace_map_compact hKc hs₂ hB.2.2.1, hm₂]; rfl
  -- the two paths on the segment
  have M₁ : ∀ u ∈ Icc 0 τ₁, ∃ z ∈ ball (0 : ℂ) R, c₁.run u = pt z ∧ ∃ v ∈ Icc 0 τ₂, c₂.run v = pt (G z) := fun u hu => by
    obtain ⟨p, hp, h1⟩ : c₁.run u ∈ A.embed '' e.trace := T₁ ▸ ⟨u, hu, rfl⟩
    obtain ⟨z, hz, h2, h3⟩ := hmap p (hs₁ hp)
    obtain ⟨v, hv, h4⟩ : B.embed p ∈ c₂.run '' Icc 0 τ₂ := T₂ ▸ ⟨p, hp, rfl⟩
    exact ⟨z, hz, by rw [← h1, h2], v, hv, by rw [h4, h3]⟩
  have M₂ : ∀ v ∈ Icc 0 τ₂, ∃ z : ℂ, c₂.run v = pt z := fun v hv => by
    obtain ⟨p, hp, h1⟩ : c₂.run v ∈ B.embed '' e.trace := T₂ ▸ ⟨v, hv, rfl⟩
    obtain ⟨z, -, -, h3⟩ := hmap p (hs₁ hp)
    exact ⟨G z, by rw [← h1, h3]⟩
  have hvc : ∀ {c : Curve} {u : ℝ} {J : Set ℝ} {z : ℂ}, c.run u = pt z →
      ContinuousWithinAt (fun u => value (c.run u)) J u := fun {c u J z} h => by
    have h1 := (N17_2Window.continuous_run c).continuousAt (x := u)
    rw [ContinuousAt, h] at h1
    have h2 : ContinuousAt value (pt z) := OnePoint.continuousAt_coe.2 continuousAt_id
    have h3 : Tendsto (fun u => value (c.run u)) (𝓝 u) (𝓝 (value (c.run u))) := by rw [h]; exact h2.tendsto.comp h1
    exact h3.mono_left nhdsWithin_le_nhds
  set α : ℝ → ℂ := fun u => value (c₁.run u) with hα
  have hα1 : ∀ u ∈ Icc 0 τ₁, c₁.run u = pt (α u) ∧ α u ∈ ball (0 : ℂ) R := fun u hu => by
    obtain ⟨z, hz, h1, -⟩ := M₁ u hu
    have : α u = z := by simp only [hα, h1]; rfl
    rw [this]; exact ⟨h1, hz⟩
  have hαc : ContinuousOn α (Icc 0 τ₁) := fun u hu => hvc (hα1 u hu).1
  have hu1 : Icc 0 τ₁ ⊆ unitInterval := Icc_subset_Icc_right i₁.2
  have hu2 : Icc 0 τ₂ ⊆ unitInterval := Icc_subset_Icc_right i₂.2
  have hα0 : α 0 = 0 := by
    have h1 : c₁.run 0 = pt 0 := h₁0
    simp only [hα, h1]; rfl
  have hend : r < ‖α τ₁‖ := by
    have h1 := (hα1 τ₁ ⟨i₁.1, le_rfl⟩).1
    have hE : IsClosed (A.embed '' N.inner.edge.trace) := by
      refine ((N4_1.isCompact_trace _).image_of_continuousOn (hA.2.2.1.mono fun z hz => ?_)).isClosed
      apply N4_1.closure_inner_subset hN
      apply frontier_subset_closure
      rw [N4_1.frontier_of_valid hN.1]
      exact Or.inl hz
    rcases (N37_3.firstTime_le_iff hE c₁ τ₁).1 le_rfl with h2 | ⟨u, hu, h2⟩
    · have h3 : τ₁ = 1 := le_antisymm i₁.2 h2
      exact hfar _ (by rw [← h1, h3]; rfl)
    · have h3 : (u : ℝ) = τ₁ := le_antisymm hu (N4_1.firstTime_le u.2 (by rw [N1_2.run_eq_rep]; exact h2))
      obtain ⟨p, hp, h4⟩ := h2
      refine hedge p hp _ ?_
      rw [h4, ← h1, ← h3, N1_2.run_eq_rep]
  have hτ₁0 : 0 < τ₁ := lt_of_le_of_ne i₁.1 fun h => by
    rw [← h, hα0, norm_zero] at hend; exact absurd hend (not_lt.2 hr.le)
  have hinj : InjOn (fun u => G (α u)) (Icc 0 τ₁) := fun u hu v hv h => by
    have h1 := hGi (hα1 u hu).2 (hα1 v hv).2 h
    exact h₁s (hu1 hu) (hu1 hv) (by rw [(hα1 u hu).1, (hα1 v hv).1, h1])
  have hβi : InjOn (fun v => value (c₂.run v)) (Icc 0 τ₂) := fun u hu v hv h => by
    obtain ⟨z, h1⟩ := M₂ u hu
    obtain ⟨z', h2⟩ := M₂ v hv
    have h3 : z = z' := by
      have : value (c₂.run u) = value (c₂.run v) := h
      rw [h1, h2] at this; exact this
    exact h₂s (hu2 hu) (hu2 hv) (by rw [h1, h2, h3])
  have h20 : value (c₂.run 0) = 0 := by
    have h1 : c₂.run 0 = pt 0 := h₂0
    rw [h1]; rfl
  obtain ⟨σ, s1, s2, s3, s4, s5⟩ := N28_2Fin.follow_of_subset (α := fun u => G (α u)) (β := fun v => value (c₂.run v))
    hτ₁0 i₂.1 (hGc.comp hαc fun u hu => (hα1 u hu).2) (fun v hv => by obtain ⟨z, h1⟩ := M₂ v hv; exact hvc h1) hinj hβi
    (by rw [hα0, hG0, h20]) fun u hu => by
      obtain ⟨z, hz, h1, v, hv, h2⟩ := M₁ u hu
      refine ⟨v, hv, ?_⟩
      have h3 : α u = z := by simp only [hα, h1]; rfl
      rw [h2, h3]; rfl
  -- a time just before the exit
  obtain ⟨t₁, ht₁, ht₁r⟩ : ∃ t₁ ∈ Ioo 0 τ₁, r < ‖α t₁‖ := by
    have h1 : Tendsto (fun u => ‖α u‖) (𝓝[<] τ₁) (𝓝 ‖α τ₁‖) := by
      have h2 := (hαc τ₁ ⟨hτ₁0.le, le_rfl⟩).norm
      refine h2.mono_left ?_
      rw [← nhdsWithin_Ioo_eq_nhdsLT hτ₁0]
      exact nhdsWithin_mono _ Ioo_subset_Icc_self
    have h3 : ∀ᶠ u in 𝓝[<] τ₁, u ∈ Ioo 0 τ₁ := Ioo_mem_nhdsLT hτ₁0
    exact (h3.and (h1.eventually (lt_mem_nhds hend))).exists
  have hsub : Icc 0 t₁ ⊆ Icc 0 τ₁ := Icc_subset_Icc_right ht₁.2.le
  have hσ : ∀ u ∈ Icc 0 t₁, σ u ∈ Ico 0 τ₂ := fun u hu => by
    refine ⟨?_, ?_⟩
    · rw [← s3]; exact s2.monotoneOn ⟨le_rfl, hτ₁0.le⟩ (hsub hu) hu.1
    · exact (s2 (hsub hu) ⟨hτ₁0.le, le_rfl⟩ (hu.2.trans_lt ht₁.2)).trans_le s4
  refine ⟨t₁, ⟨ht₁.1, ht₁.2.trans_le i₁.2⟩, σ, s3, s1.mono hsub, s2.mono hsub,
    fun u hu => ⟨(hσ u hu).1, (hσ u hu).2.trans_le i₂.2⟩, fun u hu => ⟨α u, ?_, ?_, (hα1 u (hsub hu)).1, ?_⟩,
    α t₁, (hα1 t₁ ⟨ht₁.1.le, ht₁.2.le⟩).1, ht₁r.le⟩
  · exact closed_im (by rw [← (hα1 u (hsub hu)).1]; exact h₁H ⟨u, hu1 (hsub hu), rfl⟩)
  · exact mem_ball_zero_iff.1 (hα1 u (hsub hu)).2
  · obtain ⟨z, h1⟩ := M₂ (σ u) ⟨(hσ u hu).1, (hσ u hu).2.le⟩
    have h2 : value (c₂.run (σ u)) = G (α u) := s5 u (hsub hu)
    rw [h1] at h2 ⊢
    exact congrArg pt h2

end IGBlueprint.Lib.N62_8Fin
