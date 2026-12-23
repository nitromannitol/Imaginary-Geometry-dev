import IGBlueprint.Lib.N77_2FinCuts
import IGBlueprint.PlaneGrowth
import IGBlueprint.Lib.N21_3Kern

/-!
# Node 77.2: later points are reached from the exterior

`Fut γ` collects what the growth theorem uses of a plane path `γ` from `0` to infinity: at a dense set of times after a cut
the path is in the exterior of the past, and near each later time these points lie in small connected parts of the exterior.
`Cuts.fut`: the projection of a proper line with `Cuts` has this property.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N77_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin

/-- The exterior of the path up to time `s`. -/
def Ex (γ : ℝ → ℂ) (s : ℝ) : Region := unboundedComp (seg γ s)

structure Fut (γ : ℝ → ℂ) : Prop where
  cont : Continuous γ
  zero : Tendsto γ atBot (𝓝 0)
  inf : Tendsto γ atTop (Bornology.cobounded ℂ)
  ne : ∀ t, γ t ≠ 0
  dense : ∀ s a b : ℝ, s ≤ a → a < b → ∃ u ∈ Ioo a b, pt (γ u) ∈ Ex γ s
  acc : ∀ s t : ℝ, s ≤ t → ∀ ε > 0, ∃ N : Set ℂ, IsPreconnected N ∧ N ⊆ ball (γ t) ε ∧ pt '' N ⊆ Ex γ s ∧
    ∀ᶠ u in 𝓝 t, s < u → pt (γ u) ∈ Ex γ s → γ u ∈ N

/-- Small half-disks on one side of a proper line. -/
theorem half_disk {f : ℝ → ℂ} (hf : ProperLine f) (t : ℝ) {E : Set ℂ} (hE : E = upSet f ∨ E = downSet f)
    {ε : ℝ} (hε : 0 < ε) : ∃ W : Set ℂ, IsPreconnected W ∧ W ⊆ E ∩ ball (f t) ε ∧
      ∃ r > 0, E ∩ ball (f t) r ⊆ W := by
  obtain ⟨F, hF⟩ := N28_4Fin.exists_flat (x := f) (s := t)
    ⟨1, one_pos, hf.cont.continuousOn, hf.inj.injOn⟩
  have hF0 : F.F (f t) = 0 := hF.2.1
  obtain ⟨V, hV, Sp, Sm, hS, hVS⟩ := two_sided hf (straightChart (a := N28_4Fin.pass f) hF)
  -- an open disk of the chart
  have h1 : F.F.symm ⁻¹' (V ∩ ball (f t) ε) ∈ 𝓝 (0 : ℂ) := by
    refine F.F.symm.continuous.continuousAt ?_
    rw [← hF0, F.F.symm_apply_apply]
    exact inter_mem hV (ball_mem_nhds _ hε)
  obtain ⟨ρ, hρ, hρV⟩ := Metric.mem_nhds_iff.1 h1
  have h2 : F.F ⁻¹' ball 0 ρ ∈ 𝓝 (f t) := F.F.continuous.continuousAt (by
    rw [hF0]; exact ball_mem_nhds _ hρ)
  obtain ⟨r, hr, hrF⟩ := Metric.mem_nhds_iff.1 h2
  have hback : ∀ w ∈ ball (0 : ℂ) ρ, F.F.symm w ∈ V ∧ F.F.symm w ∈ ball (f t) ε := fun w hw => hρV hw
  obtain ⟨-, -, hdis, hcov⟩ := hS.props hf
  have hSrange : ∀ z ∈ Sp ∪ Sm, z ∉ range f := fun z hz => by rw [hcov] at hz; exact hz
  have key : ∀ (T : Set ℂ) (S : Set ℂ), Convex ℝ T → (∀ z ∈ V, F.F z ∈ T → z ∈ S) →
      (∀ z ∈ V, z ∈ S → F.F z ∈ T) → ∃ W : Set ℂ, IsPreconnected W ∧ W ⊆ S ∩ ball (f t) ε ∧
        ∃ r > 0, S ∩ ball (f t) r ⊆ W := by
    intro T S hT hTS hST
    refine ⟨F.F.symm '' (T ∩ ball 0 ρ), ((hT.inter (convex_ball 0 ρ)).isPreconnected).image _
      F.F.symm.continuous.continuousOn, ?_, r, hr, ?_⟩
    · rintro _ ⟨w, ⟨hw1, hw2⟩, rfl⟩
      exact ⟨hTS _ (hback w hw2).1 (by rwa [F.F.apply_symm_apply]), (hback w hw2).2⟩
    · rintro z ⟨hz1, hz2⟩
      have hz3 : F.F z ∈ ball 0 ρ := hrF hz2
      have hzV : z ∈ V := by have := (hback _ hz3).1; rwa [F.F.symm_apply_apply] at this
      exact ⟨F.F z, ⟨hST z hzV hz1, hz3⟩, F.F.symm_apply_apply z⟩
  have hup := key {w | 0 < w.im} Sp (convex_halfSpace_im_gt 0) (fun z hz h => (hVS z hz).1 h) fun z hz hzS => by
    rcases lt_trichotomy (F.F z).im 0 with h | h | h
    · exact absurd ((hVS z hz).2.1 h) (disjoint_left.1 hdis hzS)
    · exact absurd ((hVS z hz).2.2 h) (hSrange z (Or.inl hzS))
    · exact h
  have hdn := key {w | w.im < 0} Sm (convex_halfSpace_im_lt 0) (fun z hz h => (hVS z hz).2.1 h) fun z hz hzS => by
    rcases lt_trichotomy (F.F z).im 0 with h | h | h
    · exact h
    · exact absurd ((hVS z hz).2.2 h) (hSrange z (Or.inr hzS))
    · exact absurd hzS (disjoint_left.1 hdis ((hVS z hz).1 h))
  rcases hS with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hE with rfl | rfl <;> assumption

/-- Translates which are near a point are finitely many, with times in a bounded set. -/
theorem local_finite {f : ℝ → ℂ} (hf : ProperLine f) (z : ℂ) :
    ∃ M : ℕ, ∀ (n : ℤ) (u : ℝ), deck n (f u) ∈ ball z 1 → n.natAbs ≤ M := by
  obtain ⟨Y, hY⟩ := hf.exists_im_bound (z.re - 1) (z.re + 1)
  refine ⟨⌈Y + |z.im| + 1⌉₊, fun n u hu => ?_⟩
  have h1 : ‖deck n (f u) - z‖ < 1 := by rwa [mem_ball, dist_eq_norm] at hu
  have hre : (deck n (f u)).re = (f u).re := by simp [deck, fullTurn]
  have him : (deck n (f u)).im = (f u).im + 2 * π * n := by simp [deck, fullTurn]
  have h2 := (Complex.abs_re_le_norm _).trans_lt h1
  have h3 := (Complex.abs_im_le_norm _).trans_lt h1
  rw [Complex.sub_re, hre, abs_lt] at h2
  rw [Complex.sub_im, him, abs_lt] at h3
  have h4 := abs_lt.1 (hY u ⟨by linarith, by linarith⟩)
  have h5 : |(n : ℝ)| ≤ Y + |z.im| + 1 := by
    have hz := abs_le.1 (le_refl |z.im|)
    have hp := Real.pi_gt_three
    have h6 : |2 * π * (n : ℝ)| ≤ Y + |z.im| + 1 := abs_le.2 ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_of_pos (by positivity)] at h6
    nlinarith [abs_nonneg (n : ℝ)]
  have h7 : ((n.natAbs : ℕ) : ℝ) ≤ (⌈Y + |z.im| + 1⌉₊ : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact h5.trans (Nat.le_ceil _)
  exact_mod_cast h7

theorem isClosed_deck {f : ℝ → ℂ} (hf : ProperLine f) (n : ℤ) (s : ℝ) :
    IsClosed ((deck n ∘ f) '' Iic s) := by
  have hp := proper_deck hf n
  have : IsClosedEmbedding (deck n ∘ f) := by
    refine Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap hp.cont hp.inj ?_
    refine IsProperMap.isClosedMap (isProperMap_iff_tendsto_cocompact.2 ⟨hp.cont, ?_⟩)
    rw [cocompact_eq_atBot_atTop, tendsto_sup, ← Metric.cobounded_eq_cocompact,
      ← tendsto_norm_atTop_iff_cobounded, ← tendsto_norm_atTop_iff_cobounded]
    exact ⟨hp.tendsto_norm_atBot, hp.tendsto_norm_atTop⟩
  exact this.isClosedMap _ isClosed_Iic

namespace Cuts

variable {f : ℝ → ℂ} (h : Cuts f)
include h

/-- **The free side.** -/
theorem free_side {s t : ℝ} (hst : s ≤ t) : ∃ E : Set ℂ, (E = upSet f ∨ E = downSet f) ∧ ∃ ρ > 0,
    ∀ z ∈ E ∩ ball (f t) ρ, ∀ (n : ℤ), ∀ u ≤ s, deck n (f u) ≠ z := by
  obtain ⟨M, hM⟩ := local_finite h.line (f t)
  -- translates which miss the point
  have h1 : ∀ n : ℤ, ∃ ρ > 0, f t ∉ (deck n ∘ f) '' Iic s →
      ∀ z ∈ ball (f t) ρ, z ∉ (deck n ∘ f) '' Iic s := fun n => by
    by_cases hn : f t ∈ (deck n ∘ f) '' Iic s
    · exact ⟨1, one_pos, fun h => absurd hn h⟩
    · obtain ⟨ρ, hρ, hb⟩ := Metric.mem_nhds_iff.1 ((isClosed_deck h.line n s).isOpen_compl.mem_nhds hn)
      exact ⟨ρ, hρ, fun _ z hz => hb hz⟩
  choose ρ hρ h2 using h1
  let I : Finset ℤ := Finset.Icc (-(M : ℤ)) M
  have hI : I.Nonempty := ⟨0, by simp [I]⟩
  let r := min 1 (I.inf' hI ρ)
  have hr : 0 < r := lt_min one_pos ((Finset.lt_inf'_iff hI).2 fun n _ => hρ n)
  have h3 : ∀ (n : ℤ) (u : ℝ), u ≤ s → deck n (f u) ∈ ball (f t) r → f t ∈ (deck n ∘ f) '' Iic s := by
    intro n u hu hz
    by_contra hn
    have h4 : n.natAbs ≤ M := hM n u (ball_subset_ball (min_le_left _ _) hz)
    have h5 : n ∈ I := Finset.mem_Icc.2 (by omega)
    exact h2 n hn _ (ball_subset_ball ((min_le_right _ _).trans (Finset.inf'_le _ h5)) hz) ⟨u, hu, rfl⟩
  have h0 : ∀ z : ℂ, deck 0 z = z := fun z => by simp [deck]
  by_cases hp : ∃ n : ℤ, 0 < n ∧ f t ∈ (deck n ∘ f) '' Iic s
  · obtain ⟨n, hn, u, hu, e⟩ := hp
    refine ⟨downSet f, Or.inr rfl, r, hr, ?_⟩
    rintro z ⟨hz1, hz2⟩ m v hv rfl
    rcases lt_trichotomy m 0 with hm | rfl | hm
    · obtain ⟨w, hw, e'⟩ := h3 m v hv hz2
      exact h.order (m := -m) hn (by omega) (hu.trans hst) (hw.trans hst) e.symm (by rw [neg_neg]; exact e'.symm)
    · rw [h0] at hz1
      exact (range_notMem_sides h.line v).2 hz1
    · exact (h.le0 hm.le).up (proper_deck h.line m) v hz1
  · refine ⟨upSet f, Or.inl rfl, r, hr, ?_⟩
    rintro z ⟨hz1, hz2⟩ m v hv rfl
    rcases lt_trichotomy m 0 with hm | rfl | hm
    · have := h.le (m := m) (n := 0) hm.le
      rw [deck_zero_comp] at this
      exact this.down (proper_deck h.line m) v hz1
    · rw [h0] at hz1
      exact (range_notMem_sides h.line v).1 hz1
    · exact hp ⟨m, hm, h3 m v hv hz2⟩

end Cuts

theorem exp_mem_seg {f : ℝ → ℂ} {s : ℝ} {z : ℂ} :
    Complex.exp z ∈ seg (Complex.exp ∘ f) s ↔ ∃ (n : ℤ), ∃ u ≤ s, deck n (f u) = z := by
  constructor
  · rintro (h | ⟨u, hu, h⟩)
    · exact absurd h (Complex.exp_ne_zero _)
    · obtain ⟨n, hn⟩ := exp_eq_deck h.symm
      exact ⟨n, u, hu, hn.symm⟩
  · rintro ⟨n, u, hu, rfl⟩
    exact Or.inr ⟨u, hu, (N29_5Fin.exp_deck n _).symm⟩

theorem seg_mono (γ : ℝ → ℂ) {s t : ℝ} (hst : s ≤ t) : seg γ s ⊆ seg γ t :=
  insert_subset_insert (image_mono (Iic_subset_Iic.2 hst))

theorem isCompact_seg {γ : ℝ → ℂ} (hc : Continuous γ) (h0 : Tendsto γ atBot (𝓝 0)) (s : ℝ) :
    IsCompact (seg γ s) := by
  refine isCompact_of_isClosed_isBounded ?_ ?_
  · refine isClosed_iff_frequently.2 fun z hz => ?_
    by_contra hn
    have hz0 : z ≠ 0 := fun h => hn (Or.inl h)
    obtain ⟨a, ha⟩ := eventually_atBot.1 (h0.eventually (isOpen_ball.mem_nhds
      (mem_ball_self (half_pos (norm_pos_iff.2 hz0)))))
    have hK : IsClosed (γ '' Icc a s) := (isCompact_Icc.image hc).isClosed
    have h1 : ∀ᶠ w in 𝓝 z, w ∉ γ '' Icc a s := hK.isOpen_compl.mem_nhds fun ⟨u, hu, e⟩ =>
      hn (Or.inr ⟨u, hu.2, e⟩)
    have h2 : ∀ᶠ w in 𝓝 z, ‖z‖ / 2 < ‖w‖ :=
      continuous_norm.continuousAt.eventually (Ioi_mem_nhds (half_lt_self (norm_pos_iff.2 hz0)))
    obtain ⟨w, hw, hw1, hw2⟩ := (hz.and_eventually (h1.and h2)).exists
    rcases hw with rfl | ⟨u, hu, rfl⟩
    · rw [norm_zero] at hw2; linarith [norm_nonneg z]
    · rcases le_total a u with h3 | h3
      · exact hw1 ⟨u, ⟨h3, hu⟩, rfl⟩
      · have := mem_ball_zero_iff.1 (ha u h3); linarith
  · obtain ⟨a, ha⟩ := eventually_atBot.1 (h0.eventually (isOpen_ball.mem_nhds (mem_ball_self one_pos)))
    refine ((isBounded_ball (x := (0 : ℂ)) (r := 1)).union (isCompact_Icc (a := a) (b := s) |>.image hc).isBounded).subset ?_
    rintro z (rfl | ⟨u, hu, rfl⟩)
    · exact Or.inl (mem_ball_self one_pos)
    · rcases le_total a u with h3 | h3
      · exact Or.inr ⟨u, ⟨h3, hu⟩, rfl⟩
      · exact Or.inl (ha u h3)

end IGBlueprint.Lib.N77_2Fin
