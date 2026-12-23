import IGBlueprint.Lib.N26_2R
import IGBlueprint.Lib.N43_5FinVan
import IGBlueprint.S26Reflection

/-!
# Node 79.1, `LevelStep`: a harmonic function of logarithmic growth with zero limits

`zero_of_growth`: a harmonic function on the half plane with logarithmic growth, also at infinity, and with limit 0 at all but finitely
many real points is 0.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N79_1Rul

open IGBlueprint

theorem mem_H {z : ℂ} : z ∈ H ↔ 0 < z.im := Iff.rfl

theorem ne_zero {z : ℂ} (hz : z ∈ H) : z ≠ 0 := fun h => by
  rw [h] at hz; exact lt_irrefl (0 : ℝ) hz

theorem inv_mem {z : ℂ} (hz : z ∈ H) : -z⁻¹ ∈ H := by
  show 0 < (-z⁻¹).im
  rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
  exact div_pos hz (Complex.normSq_pos.2 (ne_zero hz))

theorem neg_inv_neg_inv (z : ℂ) : -(-z⁻¹)⁻¹ = z := by rw [inv_neg, neg_neg, inv_inv]

/-- The growth of a translate. -/
theorem chartBound_translate {v : ℂ → ℝ} (h : ∀ r, chartBound v r) (s r : ℝ) : chartBound (fun z => v (z + s)) r := by
  intro u hu
  obtain ⟨C, hC, h1⟩ := h (u + |s| + 1) (u + |s|) ⟨by have := abs_nonneg s; linarith [hu.1], by linarith⟩
  refine ⟨C, hC, fun z hz => ?_⟩
  have h2 : z + (s : ℂ) ∈ halfDisk (u + |s|) := by
    refine ⟨?_, ?_⟩
    · show 0 < (z + (s : ℂ)).im
      rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hz.1
    · rw [mem_ball_zero_iff]
      have h3 : ‖z‖ < u := mem_ball_zero_iff.1 hz.2
      calc ‖z + (s : ℂ)‖ ≤ ‖z‖ + ‖(s : ℂ)‖ := norm_add_le _ _
        _ < u + |s| := by rw [Complex.norm_real, Real.norm_eq_abs]; linarith
  have h4 := h1 _ h2
  rwa [Complex.add_im, Complex.ofReal_im, add_zero] at h4

theorem tendsto_translate (s x : ℝ) : Tendsto (fun z : ℂ => z + s) (𝓝[H] (x : ℂ)) (𝓝[H] ((x + s : ℝ) : ℂ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h : Tendsto (fun z : ℂ => z + s) (𝓝 (x : ℂ)) (𝓝 ((x : ℂ) + s)) := (continuous_id.add continuous_const).tendsto _
    rw [Complex.ofReal_add]
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with z hz
    show 0 < (z + (s : ℂ)).im
    rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hz

/-- An isolated exception is removed. -/
theorem limit_at {v : ℂ → ℝ} (hv : Harmonic H v) (hg : ∀ r, chartBound v r) {s : ℝ}
    (h : ∀ᶠ x : ℝ in 𝓝[≠] s, Tendsto v (𝓝[H] (x : ℂ)) (𝓝 0)) : Tendsto v (𝓝[H] (s : ℂ)) (𝓝 0) := by
  obtain ⟨r, hr, h1⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 h)
  have h2 : Harmonic (halfDisk r) (fun z => v (z + s)) := by
    refine N43_5Fin.harmonic_comp hv (QuantumZipper.isOpen_H.inter Metric.isOpen_ball) (by fun_prop) fun z hz => ?_
    show 0 < (z + (s : ℂ)).im
    rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hz.1
  have h3 := (N26_2.removable_access r hr _ h2 (chartBound_translate hg s r) 0 ⟨by linarith, hr⟩ fun x hx hx0 => ?_).1
  · have h5 := tendsto_translate (-s) s
    rw [add_neg_cancel] at h5
    have h4 := h3.comp h5
    refine (h4.congr fun z => ?_).trans_eq ?_
    · show v (z + ((-s : ℝ) : ℂ) + s) = v z
      congr 1; push_cast; ring
    · rfl
  · refine (h1 (y := x + s) ?_ ?_).comp (tendsto_translate s x)
    · rw [Real.dist_eq, add_sub_cancel_right]; exact abs_lt.2 hx
    · intro he; exact hx0 (by simpa using he)

theorem tendsto_inv_H {x : ℝ} (hx : x ≠ 0) : Tendsto (fun z : ℂ => -z⁻¹) (𝓝[H] (x : ℂ)) (𝓝[H] ((-x⁻¹ : ℝ) : ℂ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h : Tendsto (fun z : ℂ => -z⁻¹) (𝓝 (x : ℂ)) (𝓝 (-(x : ℂ)⁻¹)) :=
      (tendsto_inv₀ (Complex.ofReal_ne_zero.2 hx)).neg
    rw [Complex.ofReal_neg, Complex.ofReal_inv]
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact inv_mem hz

/-- **Logarithmic growth and zero limits off a finite set: the function is 0.** -/
theorem zero_of_growth {v : ℂ → ℝ} (hv : Harmonic H v) (hg : ∀ r, chartBound v r) (hi : ∀ r, chartBound (fun z => v (-z⁻¹)) r)
    {S : Set ℝ} (hS : S.Finite) (h : ∀ x ∉ S, Tendsto v (𝓝[H] (x : ℂ)) (𝓝 0)) : EqOn v 0 H := by
  have near : ∀ s : ℝ, ∀ᶠ x : ℝ in 𝓝[≠] s, x ∉ S := fun s => by
    have h1 := (hS.subset (sdiff_subset : S \ {s} ⊆ S)).isClosed.isOpen_compl.mem_nhds (show s ∈ (S \ {s})ᶜ from fun h => h.2 rfl)
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with x h2 h3 h4
    exact h2 ⟨h4, h3⟩
  have k1 : ∀ s : ℝ, Tendsto v (𝓝[H] (s : ℂ)) (𝓝 0) := fun s => limit_at hv hg ((near s).mono h)
  have hv' : Harmonic H (fun z => v (-z⁻¹)) :=
    N43_5Fin.harmonic_comp hv QuantumZipper.isOpen_H (fun z hz => ((differentiableAt_inv (ne_zero hz)).neg).differentiableWithinAt)
      fun z hz => inv_mem hz
  have k2 : Tendsto (fun z => v (-z⁻¹)) (𝓝[H] ((0 : ℝ) : ℂ)) (𝓝 0) := by
    refine limit_at hv' hi ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (k1 _).comp (tendsto_inv_H hx)
  -- `v` is bounded
  have b1 : ∃ R : ℝ, 0 < R ∧ ∀ z ∈ H, R < ‖z‖ → |v z| ≤ 1 := by
    have h1 := k2 (Metric.ball_mem_nhds 0 one_pos)
    obtain ⟨ε, hε, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
    refine ⟨ε⁻¹, inv_pos.2 hε, fun z hz hR => ?_⟩
    have h3 : -z⁻¹ ∈ Metric.ball ((0 : ℝ) : ℂ) ε ∩ H := by
      refine ⟨?_, inv_mem hz⟩
      rw [Complex.ofReal_zero, mem_ball_zero_iff, norm_neg, norm_inv]
      exact inv_lt_of_inv_lt₀ hε hR
    have h4 := h2 h3
    rw [mem_preimage, neg_inv_neg_inv, mem_ball_zero_iff, Real.norm_eq_abs] at h4
    exact h4.le
  obtain ⟨R, hR, b1⟩ := b1
  have b2 : ∃ C : ℝ, ∀ z ∈ Metric.closedBall (0 : ℂ) R ∩ H, |v z| ≤ C := by
    refine (isCompact_closedBall (0 : ℂ) R).induction_on (p := fun s => ∃ C : ℝ, ∀ z ∈ s ∩ H, |v z| ≤ C)
      ⟨0, fun z hz => hz.1.elim⟩ (fun s t hst ⟨C, hC⟩ => ⟨C, fun z hz => hC z ⟨hst hz.1, hz.2⟩⟩)
      (fun s t ⟨C, hC⟩ ⟨C', hC'⟩ => ⟨max C C', fun z hz => hz.1.elim (fun h => (hC z ⟨h, hz.2⟩).trans (le_max_left _ _))
        fun h => (hC' z ⟨h, hz.2⟩).trans (le_max_right _ _)⟩) fun x _ => ?_
    have key : ∀ L : ℝ, Tendsto v (𝓝[H] x) (𝓝 L) → ∃ t ∈ 𝓝[Metric.closedBall (0 : ℂ) R] x, ∃ C : ℝ, ∀ z ∈ t ∩ H, |v z| ≤ C := fun L hL => by
      have h1 := hL (Metric.ball_mem_nhds L one_pos)
      obtain ⟨t, ht, h2⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h1
      refine ⟨t, nhdsWithin_le_nhds ht, |L| + 1, fun z hz => ?_⟩
      have h3 := h2 hz
      rw [mem_preimage, Metric.mem_ball, Real.dist_eq] at h3
      have h4 := abs_sub_abs_le_abs_sub (v z) L
      linarith
    rcases lt_trichotomy x.im 0 with hx | hx | hx
    · refine ⟨{z | z.im < 0}, nhdsWithin_le_nhds ((isOpen_lt Complex.continuous_im continuous_const).mem_nhds hx), 0, fun z hz => ?_⟩
      exact absurd (show 0 < z.im from hz.2) (not_lt.2 (le_of_lt hz.1))
    · refine key 0 ?_
      have h1 := k1 x.re
      rwa [show ((x.re : ℝ) : ℂ) = x from Complex.ext rfl (by simpa using hx.symm)] at h1
    · exact key (v x) ((hv x hx).1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  obtain ⟨C, b2⟩ := b2
  have hb : InteractingSLE.IsBoundedHarmonicExtension (fun _ => 0) (∅ : Set ℝ) v := by
    refine ⟨hv, ⟨max C 1, fun z hz => ?_⟩, fun x _ => k1 x⟩
    by_cases h1 : ‖z‖ ≤ R
    · exact (b2 z ⟨mem_closedBall_zero_iff.2 h1, hz⟩).trans (le_max_left _ _)
    · exact (b1 z hz (not_le.1 h1)).trans (le_max_right _ _)
  have h0 : InteractingSLE.IsBoundedHarmonicExtension (fun _ => 0) (∅ : Set ℝ) (0 : ℂ → ℝ) :=
    ⟨fun z _ => InnerProductSpace.harmonicAt_const 0, ⟨0, fun z _ => by simp⟩, fun x _ => tendsto_const_nhds⟩
  exact InteractingSLE.Impl.eqOn_of_isBoundedHarmonicExtension finite_empty h0 hb

end IGBlueprint.Lib.N79_1Rul
