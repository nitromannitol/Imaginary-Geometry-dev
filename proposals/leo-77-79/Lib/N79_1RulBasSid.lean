import IGBlueprint.Lib.N27_4FinFlat
import IGBlueprint.Lib.N79_1RulOrdTrn

/-!
# Step 1b of 79.1, `BaseStep`: the sides of a line near a point of the inner edge

A line of the strip runs, near a point of the edge, along the quarter turn of a proper curve `γ` of the half-plane. Then its upper side near this
point is the left side of `γ` (`near_sides`). So the starting points of the two lines lie on the same side of the point (`start_above`, `start_below`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N79_1RulBas

open IGBlueprint IGBlueprint.Lib InteractingSLE InteractingSLE.Supp9B
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet StraightChart)
open IGBlueprint.Lib.N79_1RulOrd (Tail)

variable {f : ℝ → ℂ} {γ : ℝ≥0 → ℂ} {u₀ d y : ℝ} {ρ : ℝ → ℝ≥0}

/-- A point with negative real part below the tail is below the line. -/
theorem below {a : ℂ} (h : Tail f a) (hf : ProperLine f) {z : ℂ} (hz : z.re < 0) (hi : z.im < a.im) : z ∈ downSet f := by
  refine hf.mem_downSet_of_ray fun t ht => ?_
  rintro ⟨u, hu⟩
  have h1 := congrArg Complex.re hu
  have h2 := congrArg Complex.im hu
  simp at h1 h2
  rcases lt_or_ge u 0 with h3 | h3
  · rw [h.left u h3] at h2; simp at h2; linarith
  · linarith [h.right u h3]

/-- The point of the half-plane read at a point of the strip, for a lift with shift `d`. -/
def back (d : ℝ) (z : ℂ) : ℂ := Complex.I * z + d

theorem back_sub (d : ℝ) (z w : ℂ) : back d z - back d w = Complex.I * (z - w) := by unfold back; ring

/-- The line runs along the quarter turn of `γ` near the time `u₀`. -/
structure Along (f : ℝ → ℂ) (γ : ℝ≥0 → ℂ) (u₀ d : ℝ) (ρ : ℝ → ℝ≥0) : Prop where
  proper : IsProperCurve γ
  real : (γ 0).im = 0
  mono : ∃ N ∈ 𝓝 u₀, StrictMonoOn ρ N ∧ ∀ t ∈ N, back d (f t) = γ (ρ t)

/-- **The sides near a common piece.** -/
theorem near_sides (hf : ProperLine f) (h : Along f γ u₀ d ρ) : ∃ F : ℂ → ℂ, (∀ t : ℝ, (F (seedLine γ t)).im = 0) ∧
    (∀ z ∈ leftSide γ, 0 < (F z).im) ∧ (∀ z ∈ rightSide γ, (F z).im < 0) ∧
    ∃ W ∈ 𝓝 (f u₀), ∀ z ∈ W, (0 < (F (back d z)).im ↔ z ∈ upSet f) ∧ ((F (back d z)).im < 0 ↔ z ∈ downSet f) := by
  obtain ⟨F, hP, h0, hm, hl, hr⟩ := N27_4Fin.exists_flat h.proper h.real
  obtain ⟨N, hN, hmono, hrun⟩ := h.mono
  refine ⟨F.F, h0, hl, hr, ?_⟩
  have hu := mem_of_mem_nhds hN
  set R : ℂ ≃ₜ ℂ := (Homeomorph.mulLeft₀ Complex.I Complex.I_ne_zero).trans (Homeomorph.addRight (d : ℂ)) with hR
  have hRe : ∀ z, R z = back d z := fun z => rfl
  set φ : ℂ ≃ₜ ℂ := (R.trans F.F).trans (Homeomorph.addRight (-F.F (back d (f u₀)))) with hφ
  have hφe : ∀ z, φ z = F.F (back d z) - F.F (back d (f u₀)) := fun z => (sub_eq_add_neg _ _).symm
  have him0 : ∀ t ∈ N, (F.F (back d (f t))).im = 0 := fun t ht => by rw [hrun t ht, ← seedLine_coe γ]; exact h0 _
  have him : ∀ z, (φ z).im = (F.F (back d z)).im := fun z => by rw [hφe, Complex.sub_im, him0 u₀ hu, sub_zero]
  have hchart : StraightChart f u₀ φ :=
    ⟨univ, isOpen_univ, mem_univ _, φ.continuous.continuousOn, φ.injective.injOn, fun W _ hW => φ.isOpenMap W hW,
      by rw [hφe, sub_self], N, hN, fun s hs t ht hst => by
        show (φ (f s)).re < (φ (f t)).re
        rw [hφe, hφe, Complex.sub_re, Complex.sub_re]
        refine sub_lt_sub_right ?_ _
        rw [hrun s hs, hrun t ht, ← seedLine_coe γ, ← seedLine_coe γ]
        exact hm (by exact_mod_cast hmono hs ht hst), fun t ht => by rw [him]; exact him0 t ht⟩
  have hinj : ∀ {u v : ℂ}, u ≠ v → back d u ≠ back d v := fun huv e => huv (R.injective e)
  have hc : Continuous (back d) := R.continuous
  have k1 : ContinuousOn (Function.uncurry fun u v => F.L (back d u) (back d v) + π / 2) {z | z.1 ∈ univ ∧ z.2 ∈ univ ∧ z.1 ≠ z.2} := by
    refine ContinuousOn.add ?_ continuousOn_const
    refine hP.1.comp (((hc.comp continuous_fst).prodMk (hc.comp continuous_snd)).continuousOn) fun z hz => ?_
    exact ⟨mem_univ _, mem_univ _, hinj hz.2.2⟩
  have k2 : ∀ u ∈ (univ : Set ℂ), ∀ v ∈ (univ : Set ℂ), u ≠ v → ArgOf (F.L (back d u) (back d v) + π / 2) ((φ v - φ u) / (v - u)) := by
    intro u _ v _ huv
    have h1 := (hP.2 (back d u) (mem_univ _) (back d v) (mem_univ _) (hinj huv)).1
    have h2 : ArgOf (π / 2) Complex.I := by
      refine ⟨Complex.I_ne_zero, ?_⟩
      have : cis (π / 2) = Complex.I := by unfold cis; push_cast; exact Complex.exp_pi_div_two_mul_I
      rw [this, Complex.norm_I, Complex.ofReal_one, one_mul]
    have h3 := N29_1.argOf_product h1 h2
    have e : (F.F (back d v) - F.F (back d u)) / (back d v - back d u) * Complex.I = (φ v - φ u) / (v - u) := by
      have h4 : v - u ≠ 0 := sub_ne_zero.2 huv.symm
      rw [back_sub, hφe, hφe, sub_sub_sub_cancel_right]
      field_simp
    rwa [e] at h3
  obtain ⟨W, hW, hs⟩ := N29_1.oriented_sides_of_turn hf hchart φ.continuous isOpen_univ (mem_univ _) k1 k2
  exact ⟨W, hW, fun z hz => by rw [← him]; exact hs z hz⟩

/-- **A line on the closed left side stays off the lower side.** -/
theorem off_down (hf : ProperLine f) (h : Along f γ u₀ d ρ) :
    ∀ᶠ z in 𝓝 (f u₀), back d z ∈ closedLeftSide γ → z ∉ downSet f := by
  obtain ⟨F, h0, hl, -, W, hW, hs⟩ := near_sides hf h
  filter_upwards [hW] with z hz hzl hzd
  have h1 := (hs z hz).2.2 hzd
  rcases hzl with h2 | h2
  · exact absurd (hl _ h2) (not_lt.2 h1.le)
  · obtain ⟨t, ht⟩ := seedLine_surj h.real h2
    rw [← ht, h0] at h1
    exact lt_irrefl _ h1

theorem edge_near (z : ℂ) {W : Set ℂ} (hW : W ∈ 𝓝 z) : ∃ η : ℝ, 0 < η ∧ z - η ∈ W := by
  have h1 : Tendsto (fun η : ℝ => z - η) (𝓝[>] 0) (𝓝 z) := by
    have : Continuous fun η : ℝ => z - (η : ℂ) := by fun_prop
    have h := this.tendsto 0
    rw [Complex.ofReal_zero, sub_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  obtain ⟨η, h2, h3⟩ := ((h1.eventually hW).and self_mem_nhdsWithin).exists
  exact ⟨η, h3, h2⟩

theorem back_edge {z : ℂ} (hz : z.re = 0) (d η : ℝ) : (back d (z - η)).re = d - z.im ∧ (back d (z - η)).im = -η := by
  unfold back
  constructor
  · simp; ring
  · simp [hz]

/-- A point of the edge above the start of the line is above the start of the curve. -/
theorem start_below {a : ℂ} (hf : ProperLine f) (ht : Tail f a) (h : Along f γ u₀ d ρ) (h0 : (f u₀).re = 0) (ha : a.im < (f u₀).im)
    (hy : γ 0 = ((-y : ℝ) : ℂ)) : y + d < (f u₀).im := by
  obtain ⟨F, hs0, -, hr, W, hW, hs⟩ := near_sides hf h
  obtain ⟨η, hη, hz⟩ := edge_near (f u₀) hW
  have h1 : 0 < (F (back d (f u₀ - η))).im := (hs _ hz).1.2 (ht.above hf (by simp [h0, hη]) (by simpa using ha))
  obtain ⟨b1, b2⟩ := back_edge h0 d η
  have g0 : (γ 0).re = -y := by rw [hy]; exact Complex.ofReal_re _
  by_contra hc
  rcases (not_lt.1 hc).lt_or_eq with h2 | h2
  · have h3 : back d (f u₀ - η) ∈ rightSide γ := lowerRight_subset_rightSide h.proper.2.2.1 h.real ⟨by rw [g0]; show -y < _; rw [b1]; linarith, by show _ < (0:ℝ); rw [b2]; linarith⟩
    exact absurd (hr _ h3) (not_lt.2 h1.le)
  · have h3 : back d (f u₀ - η) = seedLine γ (-η) := by
      rw [seedLine_of_neg γ (by linarith), hy]
      refine Complex.ext ?_ ?_
      · rw [b1]; simp; linarith
      · rw [b2]; simp
    rw [h3, hs0] at h1
    exact lt_irrefl _ h1

/-- A point of the edge below the start of the line is below the start of the curve. -/
theorem start_above {a : ℂ} (hf : ProperLine f) (ht : Tail f a) (h : Along f γ u₀ d ρ) (h0 : (f u₀).re = 0) (ha : (f u₀).im < a.im)
    (hy : γ 0 = ((-y : ℝ) : ℂ)) : (f u₀).im < y + d := by
  obtain ⟨F, hs0, hl, -, W, hW, hs⟩ := near_sides hf h
  obtain ⟨η, hη, hz⟩ := edge_near (f u₀) hW
  have h1 : (F (back d (f u₀ - η))).im < 0 := (hs _ hz).2.2 (below ht hf (by simp [h0, hη]) (by simpa using ha))
  obtain ⟨b1, b2⟩ := back_edge h0 d η
  have g0 : (γ 0).re = -y := by rw [hy]; exact Complex.ofReal_re _
  by_contra hc
  rcases (not_lt.1 hc).lt_or_eq with h2 | h2
  · have h3 : back d (f u₀ - η) ∈ leftSide γ := lowerLeft_subset_leftSide h.proper.2.2.1 h.real ⟨by rw [g0]; show _ < -y; rw [b1]; linarith, by show _ < (0:ℝ); rw [b2]; linarith⟩
    exact absurd (hl _ h3) (not_lt.2 h1.le)
  · have h3 : back d (f u₀ - η) = seedLine γ (-η) := by
      rw [seedLine_of_neg γ (by linarith), hy]
      refine Complex.ext ?_ ?_
      · rw [b1]; simp; linarith
      · rw [b2]; simp
    rw [h3, hs0] at h1
    exact lt_irrefl _ h1

end IGBlueprint.Lib.N79_1RulBas
