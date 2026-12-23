import IGBlueprint.Lib.N14_1FinTrcFwdCst
import IGBlueprint.Lib.N14_1FinTrcRomRay

/-!
# The upper bounds `UppR`, `UppB`

`uppB : UppB k`: the corridor goes through the line `re = -2` of the box of the model, and passes the ray at the level `1 / 2`.
`uppR : UppR k`: the corridor goes through the line `re = 1` of the box, and passes the ray at the level `-θ / 16`; it is used from the right wall.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N14_1FinTrcFwd
open IGBlueprint IGBlueprint.Lib.N14_1FinTst IGBlueprint.Lib.N14_1FinTrc IGBlueprint.Lib.N14_1FinTrcRom IGBlueprint.Lib.N11_3Fin
open IGBlueprint.Lib.N9_3Fin (ext)

attribute [-instance] curveTopology

local notation "I" => unitInterval

variable {a θ σ σ₁ t ℓ ε k : ℝ} {Γ : Curve} {G : EndBox} {β : ℝ → ℂ}

theorem ray_mid {p : Sph} (hp : p ∈ Mid (rayBox θ)) (h0 : 0 < θ) : ∃ ζ : ℂ, p = logPoint ζ ∧ 0 ≤ ζ.re ∧ ζ.re ≤ θ / 16 ∧ 7 * θ / 8 ≤ ζ.im ∧ ζ.im ≤ 9 * θ / 8 := by
  obtain ⟨z, hz, rfl⟩ := hp
  obtain ⟨-, h1, h2⟩ := hz
  have h1 := abs_le.1 h1
  exact ⟨_, ray_F θ z, mul_nonneg (by linarith) h2.1, by show θ / 32 * z.re ≤ _; nlinarith [h2.2], by show _ ≤ θ / 32 * z.im + θ; nlinarith [h1.1],
    by show θ / 32 * z.im + θ ≤ _; nlinarith [h1.2]⟩

theorem mid_core (G : EndBox) : Mid G ⊆ boxCore G := by
  rintro _ ⟨z, ⟨h0, h1, h2⟩, rfl⟩
  exact ⟨z, ⟨h0, ⟨by linarith [h2.1], by linarith [h2.2]⟩, h1.trans (by norm_num)⟩, rfl⟩

theorem area_closed (hG : G.valid) : IsClosed G.area := (frame_compact.image_of_continuousOn hG.1).isClosed

/-- **The corridor for the left chord.** -/
theorem cdrL (ha : 1 ≤ a) (h0 : 0 < θ) (h1 : θ < π / 8) (hf : Fits a θ G Γ) (hs : Γ.Simple) (h : Corr a θ G Γ ε (-2) (1 / 2) σ₁ β) (hσ₁ : 0 < σ₁)
    (hσ : σ ≤ σ₁ / 2) : ∃ (b c : ℝ) (u v : ℂ → ℝ) (E₁ E₂ : ℝ), Tfn u E₁ ∧ Tfn v E₂ ∧
      Cdr .left (rayT a θ) (lftT a σ Γ G) a (fun r => logPoint (β r)) b c u v := by
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_lt_four
  -- the function `u`
  obtain ⟨δ₁, d1, g1⟩ := corr_gap h (N10_9Fin.isClosed_not_low (5 * a / 4)) fun r hr hn =>
    hn (N10_9Fin.low_log.2 (by linarith [(abs_lt.1 (h.lev r hr)).2]))
  obtain ⟨u, E₁, tu, u1, u0⟩ := fun_u h (δ := min δ₁ (σ₁ / 2)) (lt_min d1 (by linarith))
  obtain ⟨b, hb, eb⟩ : logPoint (β 0) ∈ Side.left.physicalRay := N9_3Fin.logPoint_bank h.start
  -- the function `v`
  have cC : IsClosed ({p | ¬ low (3 * a / 2) p} ∪ pt '' (Complex.exp '' (Icc 0 (2 * a) ×ℂ Icc 0 (2 * θ)))) :=
    (N10_9Fin.isClosed_not_low _).union ((N14_1FinTrc.box_compact _ _ _ _).image OnePoint.continuous_coe).isClosed
  obtain ⟨v, E₂, tv, v1, v0⟩ := fun_v (c := 5 * a / 4) hb cC (by
    rintro r hr - h3 (h2 | ⟨_, ⟨ζ, hζ, rfl⟩, e⟩)
    · rw [wall_log hr] at h2 h3
      refine h2 (N10_9Fin.low_log.2 ?_)
      have := not_lt.1 fun h4 => h3 (N10_9Fin.high_log.2 h4)
      linarith
    · obtain ⟨-, i2⟩ := Complex.mem_reProdIm.1 hζ
      rw [wall_log hr] at e
      have h3 := N14_1FinTrcCor.exp_inj i2.1 (by linarith [i2.2]) (show (0 : ℝ) ≤ π from hpi.le) (show π ≤ π from le_rfl) (OnePoint.coe_injective e)
      have h4 : ζ.im = π := congrArg Complex.im h3
      linarith [i2.2])
  have uz : ∀ p, ¬ low (5 * a / 4) p → ext u p = 0 := fun p hp => u0 p fun r hr => (min_le_left _ _).trans (g1 p hp r hr)
  refine ⟨b, 5 * a / 4, u, v, E₁, E₂, tu, tv, corr_cont h, corr_inj h, hb, eb.symm, ?_, ?_, ?_, u1, ?_, ?_, by linarith, v1, ?_, .inl ?_⟩
  · show logPoint (β 1) ∈ _
    rw [h.stop]; exact N9_3Fin.logPoint_bank rfl
  · exact fun r hr => N14_1FinTrc.half_log.2 ⟨_, (h.strip r hr).1, (h.strip r hr).2, rfl⟩
  · rintro r hr (h2 | ⟨ζ, hζ, e⟩)
    · have := N10_9Fin.low_log.1 h2
      linarith [(abs_lt.1 (h.lev r hr)).1]
    · have h4 := abs_lt.1 hζ.2
      have h3 := N14_1FinTrcCor.exp_inj (by linarith) (by linarith) (corr_strip h hr).1 (corr_strip h hr).2 (OnePoint.coe_injective e)
      have h5 := h.ray r hr (by rw [← h3]; linarith)
      rw [← h3] at h5
      have : ζ.re < θ / 64 := hζ.1
      linarith
  · rintro p ((h2 | h2) | h2)
    · exact uz p fun h3 => N14_1FinTrc.high_low_false (by linarith) h2 h3
    · exact u0 p fun r hr => (min_le_right _ _).trans ((lft_off hf hs h hσ₁ hσ).2 (by norm_num) p h2 r hr)
    · refine u0 p fun r hr => (min_le_right _ _).trans ((by linarith : σ₁ / 2 ≤ σ₁).trans (corr_far h hr (.inr (mid_core G h2)) ?_))
      obtain ⟨z, ⟨i0, i1, i2⟩, rfl⟩ := h2
      exact gate_not hf.valid i0 (by rw [le_abs']; right; linarith [i2.1])
  · exact fun p hp => uz p fun h3 => N14_1FinTrc.high_low_false le_rfl hp h3
  · intro p hp
    obtain ⟨ζ, rfl, i1, i2, i3, i4⟩ := ray_mid hp h0
    exact v0 _ (.inr ⟨_, ⟨ζ, Complex.mem_reProdIm.2 ⟨⟨i1, by linarith⟩, ⟨by linarith, by linarith⟩⟩, rfl⟩, rfl⟩)
  · rintro p (h2 | ⟨ζ, hζ, rfl⟩)
    · exact v0 _ (.inl fun h3 => N14_1FinTrc.high_low_false le_rfl h2 h3)
    · have h3 : θ / 32 < ζ.re := hζ.1
      have h4 := abs_lt.1 hζ.2
      rcases le_or_gt ζ.re (2 * a) with h5 | h5
      · exact v0 _ (.inr ⟨_, ⟨ζ, Complex.mem_reProdIm.2 ⟨⟨by linarith, h5⟩, ⟨by linarith, by linarith⟩⟩, rfl⟩, rfl⟩)
      · exact v0 _ (.inl fun h6 => by linarith [N10_9Fin.low_log.1 h6])

/-- **The corridor for the right chord.** -/
theorem cdrR (ha : 1 ≤ a) (h0 : 0 < θ) (h1 : θ < π / 8) (hf : Fits a θ G Γ) (hs : Γ.Simple) (h : Corr a θ G Γ ε 1 (-(θ / 16)) σ₁ β) (hσ₁ : 0 < σ₁)
    (hσ : σ ≤ σ₁ / 2) : ∃ (b c : ℝ) (u v : ℂ → ℝ) (E₁ E₂ : ℝ), Tfn u E₁ ∧ Tfn v E₂ ∧
      Cdr .right (lftT a σ Γ G) (rayT a θ) a (fun r => logPoint (β (1 - r))) b c u v := by
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_lt_four
  have flip : ∀ {r : ℝ}, r ∈ I → 1 - r ∈ I := fun {r} hr => ⟨by linarith [hr.2], by linarith [hr.1]⟩
  -- the function `u`
  have cU : IsClosed ({p | ¬ low (5 * a / 4) p} ∪ pt '' (Complex.exp '' (Icc 0 (2 * a) ×ℂ Icc (7 * θ / 8) (9 * θ / 8)))) :=
    (N10_9Fin.isClosed_not_low _).union ((N14_1FinTrc.box_compact _ _ _ _).image OnePoint.continuous_coe).isClosed
  obtain ⟨δ₁, d1, g1⟩ := corr_gap h cU (by
    rintro r hr (hn | ⟨_, ⟨ζ, hζ, rfl⟩, e⟩)
    · exact hn (N10_9Fin.low_log.2 (by linarith [(abs_lt.1 (h.lev r hr)).2]))
    · obtain ⟨i1, i2⟩ := Complex.mem_reProdIm.1 hζ
      have h3 := N14_1FinTrcCor.exp_inj (by linarith [i2.1]) (by linarith [i2.2]) (corr_strip h hr).1 (corr_strip h hr).2 (OnePoint.coe_injective e)
      have h5 := h.ray r hr (by rw [← h3]; linarith [i2.2])
      rw [← h3] at h5
      linarith [i1.1])
  obtain ⟨u, E₁, tu, u1, u0⟩ := fun_u h (δ := min δ₁ (σ₁ / 2)) (lt_min d1 (by linarith))
  obtain ⟨b, hb, eb⟩ : logPoint (β 1) ∈ Side.right.physicalRay := by rw [h.stop]; exact N9_3Fin.logPoint_bank rfl
  -- the function `v`
  obtain ⟨v, E₂, tv, v1, v0⟩ := fun_v (c := 5 * a / 4) hb (area_closed hf.valid) (fun r hr _ _ => by
    rw [wall_log hr]; exact hf.off _ le_rfl (by show (0 : ℝ) ≤ _; linarith))
  have uz : ∀ p, p ∈ ({p | ¬ low (5 * a / 4) p} ∪ pt '' (Complex.exp '' (Icc 0 (2 * a) ×ℂ Icc (7 * θ / 8) (9 * θ / 8))) : Set Sph) → ext u p = 0 :=
    fun p hp => u0 p fun r hr => (min_le_left _ _).trans (g1 p hp r hr)
  have uh : ∀ {x : ℝ} {p : Sph}, 5 * a / 4 ≤ x → high x p → ext u p = 0 := fun {x p} hx hp => uz p (.inl fun h3 => N14_1FinTrc.high_low_false hx hp h3)
  refine ⟨b, 5 * a / 4, u, v, E₁, E₂, tu, tv, ?_, ?_, hb, ?_, ?_, ?_, ?_, fun r hr => u1 _ (flip hr), ?_, fun p hp => uh le_rfl hp, by linarith, v1, ?_, .inr ?_⟩
  · exact (corr_cont h).comp (by fun_prop) fun r hr => flip hr
  · intro r hr r' hr' e
    have := corr_inj h (flip hr) (flip hr') e
    linarith
  · show logPoint (β (1 - 0)) = _; rw [sub_zero]; exact eb.symm
  · show logPoint (β (1 - 1)) ∈ _
    rw [sub_self]; exact N9_3Fin.logPoint_bank h.start
  · intro r hr
    have hr' : 1 - r ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hr.2], by linarith [hr.1]⟩
    exact N14_1FinTrc.half_log.2 ⟨_, (h.strip _ hr').1, (h.strip _ hr').2, rfl⟩
  · exact fun r hr => (lft_off hf hs h hσ₁ hσ).1 (by norm_num) (by norm_num) _ (flip hr)
  · rintro p ((h2 | ⟨ζ, hζ, rfl⟩) | h2)
    · exact uh (by linarith) h2
    · have h3 : θ / 32 < ζ.re := hζ.1
      have h4 := abs_lt.1 hζ.2
      rcases le_or_gt ζ.re (2 * a) with h5 | h5
      · exact uz _ (.inr ⟨_, ⟨ζ, Complex.mem_reProdIm.2 ⟨⟨by linarith, h5⟩, ⟨by linarith, by linarith⟩⟩, rfl⟩, rfl⟩)
      · exact uz _ (.inl fun h6 => by linarith [N10_9Fin.low_log.1 h6])
    · obtain ⟨ζ, rfl, i1, i2, i3, i4⟩ := ray_mid h2 h0
      exact uz _ (.inr ⟨_, ⟨ζ, Complex.mem_reProdIm.2 ⟨⟨i1, by linarith⟩, ⟨i3, i4⟩⟩, rfl⟩, rfl⟩)
  · rintro _ ⟨z, hz, rfl⟩
    exact v0 _ ⟨z, hz.1, rfl⟩
  · rintro p (h2 | h2)
    · exact uh (by linarith) h2
    · exact u0 p fun r hr => (min_le_right _ _).trans ((lft_off hf hs h hσ₁ hσ).2 (by norm_num) p h2 r hr)

/-- **The upper bound for the left chord.** -/
theorem uppB (hk : ordinary k) : UppB k := by
  intro L B r hB _
  refine ⟨1, le_rfl, fun a ha θ h0 h1 e γ hγ G hG => ?_⟩
  obtain ⟨ε, -, hc⟩ := N14_1FinTrcCor.corridors a θ ha h0 h1 e γ hγ G hG
  obtain ⟨σ₁, β, hσ, hc⟩ := hc (-2) (by norm_num) (1 / 2) (by rw [abs_of_pos (by norm_num)]; linarith)
  refine ⟨σ₁ / 2, by linarith, fun σ _ i1 => ?_⟩
  obtain ⟨b, c, u, v, E₁, E₂, tu, tv, hC⟩ := cdrL ha h0 h1 hG (arm_turn hγ.toModel e).simple hc hσ i1
  exact uppC_of_cdr hk hB (rayT_ok a h0 h1) (lftT_ok hG) hC tu tv

/-- **The upper bound for the right chord.** -/
theorem uppR (hk : ordinary k) : UppR k := by
  intro L B r hB _
  refine ⟨1, le_rfl, fun a ha θ h0 h1 e γ hγ G hG => ?_⟩
  have hpi4 := Real.pi_lt_four
  obtain ⟨ε, -, hc⟩ := N14_1FinTrcCor.corridors a θ ha h0 h1 e γ hγ G hG
  obtain ⟨σ₁, β, hσ, hc⟩ := hc 1 (by norm_num) (-(θ / 16)) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)
  refine ⟨σ₁ / 2, by linarith, fun σ _ i1 => ?_⟩
  obtain ⟨b, c, u, v, E₁, E₂, tu, tv, hC⟩ := cdrR ha h0 h1 hG (arm_turn hγ.toModel e).simple hc hσ i1
  exact uppC_of_cdr hk hB (lftT_ok hG) (rayT_ok a h0 h1) hC tu tv

end IGBlueprint.Lib.N14_1FinTrcFwd
