import IGBlueprint.Lib.N14_1FinTrcFwdLwc
import IGBlueprint.Lib.N14_1FinTrcRomRay
import IGBlueprint.Lib.N14_1FinTrcTrfLowS

/-!
# The lower bounds `LowR`, `LowL`

`lowR_of`, `lowL_of`: from the room at the tip (`RoomVRS`, `RoomVLS`), by `lowC_of_room`. `lowR : LowR k`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N14_1FinTrcFwd
open IGBlueprint IGBlueprint.Lib.N14_1FinTst IGBlueprint.Lib.N14_1FinTrc IGBlueprint.Lib.N14_1FinTrcRom IGBlueprint.Lib.N11_3Fin

attribute [-instance] curveTopology

variable {k a θ σ b g h h' : ℝ} {Γ : Curve} {G : EndBox} {p : Sph}

theorem low_of_not_high (hh : h < h') (hp : ¬ high h p) : low h' p := by
  by_cases h0 : p = pt 0
  · exact .inl h0
  refine .inr ⟨fun e => hp (.inl e), ?_⟩
  by_contra h1
  exact hp (.inr ⟨h0, hh.trans_le (not_lt.1 h1)⟩)

theorem high_of_not_low (hh : h < h') (hp : ¬ low h' p) : high h p := by
  by_contra h1; exact hp (low_of_not_high hh h1)

theorem ang_open {S : Set ℂ} (hS : IsOpen S) (h : ∀ ζ ∈ S, 0 < ζ.im ∧ ζ.im < Real.pi) : IsOpen (logPoint '' S) := by
  have h1 := exp_open hS h
  have : logPoint '' S = pt '' (Complex.exp '' S) := by rw [image_image]; rfl
  rw [this]; exact OnePoint.isOpenEmbedding_coe.isOpenMap _ h1

theorem level_log {ζ : ℂ} (hp : logPoint ζ ∈ atLevel h) : ζ.re = h :=
  le_antisymm (not_lt.1 fun h1 => hp.1 (N10_9Fin.high_log.2 h1)) (not_lt.1 fun h1 => hp.2 (N10_9Fin.low_log.2 h1))

/-- The plane facts for the right chord. -/
theorem plcR (ha : 8 ≤ a) (h0 : 0 < θ) (h1 : θ < Real.pi / 8) :
    Plc .right (lftT a σ Γ G) (rayT a θ) (RoomP a θ) a (9 * a / 4) (5 * a / 8) (5 * θ / 4) (nearRay θ) := by
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_lt_four
  refine ⟨rayT_ok a h0 h1, ?_, ?_, ?_, ?_, ?_, by linarith⟩
  · refine ang_open ?_ fun ζ hζ => ⟨hζ.1, by linarith [hζ.2]⟩
    exact (isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const)
  · rintro p ((hp | ⟨ζ, hζ, rfl⟩) | ⟨z, hz, rfl⟩)
    · exact N10_8Fin.high_mono (by linarith) hp
    · refine N10_9Fin.high_log.2 ?_
      have : θ / 32 < ζ.re := hζ.1
      linarith
    · show high _ ((rayBox θ).F z)
      rw [ray_F]
      refine N10_9Fin.high_log.2 ?_
      show _ < θ / 32 * z.re
      have := hz.1.1
      nlinarith
  · rintro _ ⟨ζ, ⟨h2, h3⟩, rfl⟩ hp
    exact ⟨ζ, ⟨h2.le, h3.le⟩, h2, by linarith, level_log hp, rfl⟩
  · intro X _ _ hV ζ hζ h2 h3
    exact hV ζ hζ.1 (by linarith [hζ.2]) (abs_le.2 ⟨by linarith, by linarith⟩)
  · intro p hp
    refine ⟨.inl (low_of_not_high (by linarith) hp), ?_⟩
    rintro ⟨z, hz, rfl⟩
    apply hp
    show high _ ((rayBox θ).F z)
    rw [ray_F]
    refine N10_9Fin.high_log.2 ?_
    show _ < θ / 32 * z.re
    have : 0 ≤ θ / 32 * z.re := mul_nonneg (by linarith) (by linarith [hz.2])
    linarith

/-- The points of a right curve which passes the test, at the levels between `-3 a / 2` and `3 a / 2`, are near the ray. -/
theorem ray_near (h0 : 0 < θ) (h1 : θ < Real.pi / 8) {X : Curve} (hX : (rayT a θ).good X) {ζ : ℂ} (hp : logPoint ζ ∈ X.trace)
    (h2 : -(3 * a / 2) ≤ ζ.re) (h3 : ζ.re ≤ 3 * a / 2) (h4 : 0 ≤ ζ.im) (h5 : ζ.im ≤ Real.pi) : |ζ.im - θ| < θ / 8 := by
  have hpi := Real.pi_pos
  have key : ∀ w : ℂ, |w.im - θ| < θ / 8 → logPoint w = logPoint ζ → |ζ.im - θ| < θ / 8 := fun w hw e => by
    have h6 := abs_lt.1 hw
    rw [← N14_1FinTrcCor.exp_inj (by linarith) (by linarith) h4 h5 (OnePoint.coe_injective e)]; exact hw
  obtain ⟨T, hT, t1, t2⟩ := good_split (rayT_ok a h0 h1) hX
  obtain ⟨t, ht, e⟩ := hp
  rcases le_total t T with h6 | h6
  · rcases t1 t ⟨ht.1, h6⟩ with (h7 | ⟨w, hw, e'⟩) | ⟨z, hz, e'⟩
    · rw [e] at h7; have := N10_9Fin.low_log.1 h7; linarith
    · exact key w hw.2 (e'.trans e)
    · rw [show (rayT a θ).E.F z = _ from ray_F θ z] at e'
      refine key _ ?_ (e'.trans e)
      have := abs_le.1 hz.2.1
      show |θ / 32 * z.im + θ - θ| < _
      rw [add_sub_cancel_right]; exact abs_lt.2 ⟨by nlinarith [this.1], by nlinarith [this.2]⟩
  · rcases t2 t ⟨h6, ht.2⟩ with h7 | ⟨w, hw, e'⟩
    · rw [e] at h7; have := N10_9Fin.high_log.1 h7; linarith
    · exact key w hw.2 (e'.trans e)

/-- The plane facts for the left chord. -/
theorem plcL {e : End} {γ : Curve} (ha : 8 ≤ a) (h0 : 0 < θ) (h1 : θ < Real.pi / 8) (hγ : ModelIn a θ γ) (hG : Fits a θ G (turn e γ)) :
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ, 0 < σ → σ ≤ σ₀ →
      Plc .left (rayT a θ) (lftT a σ (turn e γ) G) (fun _ => True) a (11 * a / 8) (a / 4) (3 * θ / 2) (nearMod θ) := by
  have hpi := Real.pi_pos
  obtain ⟨σ₀, hσ, hS⟩ := N14_1FinTrcCor.slices a θ (by linarith) h0 h1 e γ hγ G hG
  have area : ∀ p ∈ G.area, high (-(a / 2)) p := fun p hp => high_of_not_low (h' := 0 - a / 4) (by linarith) (hG.low hp).2
  refine ⟨σ₀, hσ, fun σ i0 i1 => ⟨lftT_ok hG, ?_, ?_, ?_, ?_, ?_, by linarith⟩⟩
  · refine ang_open ?_ fun ζ hζ => ⟨by linarith [hζ.1], hζ.2⟩
    exact (isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const)
  · rintro p ((hp | h2 | h2) | h2)
    · exact N10_8Fin.high_mono (by linarith) hp
    · by_contra h3
      have h4 : low (-(17 * a / 16)) p := low_of_not_high (by linarith) h3
      obtain ⟨z, hz, hz'⟩ : ∃ z : ℂ, pt z ∈ nbr σ (G.fromW (turn e γ)) ∩ {p | low (-(17 * a / 16)) p} ∧ z ≠ 0 := by
        have ho : IsOpen (pt ⁻¹' (nbr σ (G.fromW (turn e γ)) ∩ {p | low (-(17 * a / 16)) p})) :=
          ((isOpen_nbr σ (G.fromW (turn e γ))).inter (N14_1.isOpen_low _)).preimage OnePoint.continuous_coe
        induction p using OnePoint.rec with
        | infty => exact (h3 (.inl rfl)).elim
        | coe z =>
          obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 ((dense_compl_singleton (0 : ℂ)) z) _ ho ⟨h2, h4⟩
          exact ⟨w, hw, hw'⟩
      have e1 : pt z = logPoint (Complex.log z) := by show pt z = pt _; rw [Complex.exp_log hz']
      rw [e1] at hz
      obtain ⟨⟨q, hq, hd⟩, hz2⟩ := hz
      exact ((hS _).2 (N10_9Fin.low_log.1 hz2).le).2 ⟨q, hq, hd.trans_le i1⟩
    · exact N10_8Fin.high_mono (by linarith) (area p (topZone_area G h2))
    · exact N10_8Fin.high_mono (by linarith) (area p h2)
  · rintro _ ⟨ζ, ⟨h2, h3⟩, rfl⟩ hp
    exact ⟨ζ, ⟨h2.le, h3.le⟩, by linarith, h3, level_log hp, rfl⟩
  · intro X _ hX _ ζ hζ h2 h3 hp
    have := abs_lt.1 (ray_near h0 h1 hX hp (by linarith) (by linarith) (by linarith [hζ.1]) hζ.2)
    linarith [hζ.1]
  · intro p hp
    refine ⟨.inl (.inl (low_of_not_high (by linarith) hp)), ?_⟩
    rintro ⟨z, hz, rfl⟩
    exact hp (N10_8Fin.high_mono (by linarith) (area _ ⟨z, hz.1, rfl⟩))

/-- **The lower bound for the right chord.** -/
theorem lowR_of (hk : ordinary k) (hR : RoomVRS) : LowR k := by
  intro L B r hB hr
  obtain ⟨a₁, b1, hR⟩ := hR
  obtain ⟨g₀, g1, hN⟩ := noRet hk L B r hB hr
  refine ⟨max a₁ (8 * g₀), b1.trans (le_max_left _ _), fun a ha θ h0 h1 e γ hγ G hG => ?_⟩
  have ha1 := (le_max_left _ _).trans ha
  have ha2 := (le_max_right _ _).trans ha
  obtain ⟨σ₀, hσ, hR⟩ := hR a ha1 θ h0 h1 e γ hγ G hG
  exact ⟨σ₀, hσ, fun σ i0 i1 => lowC_of_room hk hB hr (plcR (by linarith) h0 h1) (hR σ i0 i1) (hN (5 * a / 8) (by linarith))⟩

/-- **The lower bound for the left chord.** -/
theorem lowL_of (hk : ordinary k) (hR : RoomVLS) : LowL k := by
  intro L B r hB hr
  obtain ⟨a₁, b1, hR⟩ := hR
  obtain ⟨g₀, g1, hN⟩ := noRet hk L B r hB hr
  refine ⟨max a₁ (8 * g₀), b1.trans (le_max_left _ _), fun a ha θ h0 h1 e γ hγ G hG => ?_⟩
  have ha1 := (le_max_left _ _).trans ha
  have ha2 := (le_max_right _ _).trans ha
  obtain ⟨σ₀, hσ, hR⟩ := hR a ha1 θ h0 h1 e γ hγ G hG
  obtain ⟨σ₁, hσ', hP⟩ := plcL (by linarith) h0 h1 hγ hG
  exact ⟨min σ₀ σ₁, lt_min hσ hσ', fun σ i0 i1 => lowC_of_room hk hB hr (hP σ i0 (i1.trans (min_le_right _ _)))
    (hR σ i0 (i1.trans (min_le_left _ _))) (hN (a / 4) (by linarith))⟩

theorem lowR (hk : ordinary k) : LowR k := lowR_of hk roomVRS

end IGBlueprint.Lib.N14_1FinTrcFwd
