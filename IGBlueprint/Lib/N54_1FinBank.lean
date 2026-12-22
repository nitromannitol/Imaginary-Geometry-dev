import IGBlueprint.Lib.N54_1FinTouch
import IGBlueprint.Lib.N52_1FinRide

/-!
# Node 54.1: which side of a bank a small connected set lies on

`split_image`: a connected set which avoids the image of the real line lies inside or outside the image of the half-plane.
`Banked.near`: a chart along a simple line is small only near the point.
`Dense0.mono`: only the points near the origin matter.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N54_1Fin

open IGBlueprint IGBlueprint.Lib.N27_4Fin
open QuantumZipper (Hbar)

variable {G : ℂ → ℂ} {σ : ℝ → ℂ}

theorem isClosed_Hbar : IsClosed Hbar := isClosed_le continuous_const Complex.continuous_im

theorem far_bound (hf : Tendsto (fun z => ‖G z‖) (Bornology.cobounded ℂ ⊓ 𝓟 Hbar) atTop) (C : ℝ) :
    ∃ R : ℝ, ∀ z ∈ Hbar, ‖G z‖ ≤ C → ‖z‖ ≤ R := by
  have h1 := hf.eventually (eventually_gt_atTop C)
  rw [eventually_inf_principal] at h1
  obtain ⟨R, -, h2⟩ := (hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff.1 h1
  refine ⟨R, fun z hz hzC => ?_⟩
  by_contra h3
  exact absurd hzC (not_le.2 (h2 (show z ∈ (closedBall 0 R)ᶜ from fun h4 => h3 (mem_closedBall_zero_iff.1 h4)) hz))

theorem isClosed_image (hc : ContinuousOn G Hbar) (hf : Tendsto (fun z => ‖G z‖) (Bornology.cobounded ℂ ⊓ 𝓟 Hbar) atTop)
    {S : Set ℂ} (hS : IsClosed S) (hSb : S ⊆ Hbar) : IsClosed (G '' S) := by
  refine isClosed_of_closure_subset fun w hw => ?_
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hw
  choose z hz hzu using hu
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto u hlim).exists_norm_le
  obtain ⟨R, hR⟩ := far_bound hf C
  have hK : IsCompact (closedBall (0 : ℂ) R ∩ S) := (isCompact_closedBall 0 R).inter_right hS
  obtain ⟨v, hv, φ, hφ, h1⟩ := hK.tendsto_subseq fun n =>
    show z n ∈ closedBall (0 : ℂ) R ∩ S from ⟨mem_closedBall_zero_iff.2 (hR _ (hSb (hz n)) (by rw [hzu]; exact hC _ ⟨n, rfl⟩)), hz n⟩
  refine ⟨v, hv.2, tendsto_nhds_unique (f := u ∘ φ) (l := atTop) ?_ (hlim.comp hφ.tendsto_atTop)⟩
  have h2 : Tendsto (fun n => G (z (φ n))) atTop (𝓝 (G v)) :=
    (hc v (hSb hv.2)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h1, Eventually.of_forall fun n => hSb (hz _)⟩)
  exact h2.congr fun n => hzu _

/-- **A connected set off the image of the line.** -/
theorem split_image (hc : ContinuousOn G Hbar) (hd : DifferentiableOn ℂ G QuantumZipper.H) (hi : InjOn G QuantumZipper.H)
    (hf : Tendsto (fun z => ‖G z‖) (Bornology.cobounded ℂ ⊓ 𝓟 Hbar) atTop) {M : Set ℂ} (hM : IsPreconnected M)
    (hr : ∀ x : ℝ, G x ∉ M) (hn : (M ∩ G '' QuantumZipper.H).Nonempty) : M ⊆ G '' QuantumZipper.H := by
  have h1 : IsOpen (G '' QuantumZipper.H) := N3_2.open_upper_image hd hi
  have h2 : IsOpen (G '' Hbar)ᶜ := (isClosed_image hc hf isClosed_Hbar Subset.rfl).isOpen_compl
  have hsub : QuantumZipper.H ⊆ Hbar := fun z hz => (show (0 : ℝ) < z.im from hz).le
  refine hM.subset_left_of_subset_union h1 h2 (disjoint_compl_right.mono_left (image_mono hsub)) (fun z hz => ?_) hn
  by_cases h3 : z ∈ G '' Hbar
  · obtain ⟨w, hw, rfl⟩ := h3
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ w.im from hw) with h4 | h4
    · exfalso
      refine hr w.re ?_
      rwa [show ((w.re : ℝ) : ℂ) = w from Complex.ext rfl (by rw [Complex.ofReal_im, h4])]
    · exact Or.inl ⟨w, h4, rfl⟩
  · exact Or.inr h3

/-- **A chart along a simple line is close to a value only near the point.** -/
theorem bank_near (h : Banked G σ) {z₀ : ℂ} (hz₀ : z₀ ∈ Hbar) {r : ℝ} (hr : 0 < r) :
    ∃ ε > 0, ∀ z ∈ Hbar, G z ∈ ball (G z₀) ε → z ∈ ball z₀ r := by
  have hS : IsClosed (G '' (Hbar ∩ (ball z₀ r)ᶜ)) :=
    isClosed_image h.cont h.far (isClosed_Hbar.inter isOpen_ball.isClosed_compl) inter_subset_left
  have h1 : G z₀ ∉ G '' (Hbar ∩ (ball z₀ r)ᶜ) := by
    rintro ⟨w, ⟨hw, hw'⟩, h2⟩
    exact hw' (bank_inj h hw hz₀ h2 ▸ mem_ball_self hr)
  obtain ⟨ε, hε, h2⟩ := Metric.isOpen_iff.1 hS.isOpen_compl _ h1
  refine ⟨ε, hε, fun z hz hzε => ?_⟩
  by_contra h3
  exact h2 hzε ⟨z, ⟨hz, h3⟩, rfl⟩

/-- Only the points near the origin matter. -/
theorem Dense0.near {k b : ℝ} {e : Side} {E E' : Set ℝ} (h : Dense0 k b e E) {η : ℝ} (hη : 0 < η)
    (h' : ∀ x ∈ E, |x| < η → x ∈ E') : Dense0 k b e E' := by
  unfold Dense0 at h ⊢
  filter_upwards [h] with X h1 ε hε
  obtain ⟨t, ht, h2, x, hx, h3⟩ := h1 (min ε η) (lt_min hε hη)
  refine ⟨t, ht, h2.trans (image_mono (ball_subset_ball (min_le_left _ _))), x, h' x hx ?_, h3⟩
  rw [N15_1.trace_part _ le_rfl ht.1.le ht.2.le] at h2
  obtain ⟨z, hz, h4⟩ := h2 ⟨t, ⟨ht.1.le, le_rfl⟩, h3⟩
  have h5 : z = (x : ℂ) := OnePoint.coe_injective h4
  rw [h5, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs] at hz
  exact hz.trans_le (min_le_right _ _)

/-- A simple path which is never at a rational point at positive times is off the real line at arbitrarily small times. -/
theorem off_early {η : ℝ≥0 → ℂ} (hc : Continuous η) (hi : Function.Injective η) (hb : ∀ s, η s ∈ Hbar)
    (ht : ∀ t : ℝ≥0, 0 < t → ∀ x : ℚ, η t ≠ ((x : ℝ) : ℂ)) {s₁ : ℝ≥0} (hs : 0 < s₁) :
    ∃ s, 0 < s ∧ s < s₁ ∧ η s ∈ QuantumZipper.H := by
  by_contra hcon
  push Not at hcon
  have hre : ∀ s, 0 < s → s < s₁ → η s = (((η s).re : ℝ) : ℂ) := fun s h1 h2 => by
    refine Complex.ext rfl ?_
    rw [Complex.ofReal_im]
    by_contra h3
    exact hcon s h1 h2 (lt_of_le_of_ne (hb s) (Ne.symm h3))
  obtain ⟨s, h1, h2⟩ := exists_between hs
  obtain ⟨t, h3, h4⟩ := exists_between h2
  have h5 : (η s).re ≠ (η t).re := fun h6 => h3.ne (hi (by rw [hre s h1 h2, hre t (h1.trans h3) h4, h6]))
  obtain ⟨q, hq⟩ : ∃ q : ℚ, (q : ℝ) ∈ uIoo (η s).re (η t).re := by
    obtain ⟨q, h7, h8⟩ := exists_rat_btwn (min_lt_max.2 h5)
    exact ⟨q, h7, h8⟩
  have h6 : ContinuousOn (fun u => (η u).re) (uIcc s t) := (Complex.continuous_re.comp hc).continuousOn
  obtain ⟨u, hu, h7⟩ := intermediate_value_uIcc h6 (Ioo_subset_Icc_self hq)
  rw [uIcc_of_le h3.le] at hu
  exact ht u (h1.trans_le hu.1) q (by rw [hre u (h1.trans_le hu.1) (hu.2.trans_lt h4)]; exact congrArg _ h7)

end IGBlueprint.Lib.N54_1Fin
