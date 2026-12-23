import IGBlueprint.Lib.N14_1FinTrcCorDefs
import IGBlueprint.Lib.N14_1FinTrcInn

/-!
# The slices of levels: `slices`

The model in the picture has no returns (`turn_up`, `turn_down`), so its exterior part is below the level `a` and the part after the
line `v` is above the level `-a`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N14_1FinTrcCor
open IGBlueprint IGBlueprint.Lib.N14_1FinTrc IGBlueprint.Lib.N14_1FinTst IGBlueprint.Lib.N14_1FinTrcInn IGBlueprint.Lib.N14_1FinTrcBox
open IGBlueprint.Lib.N11_3Fin

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

local notation "I" => unitInterval

variable {a θ : ℝ} {γ Γ : Curve} {G : EndBox}

/-- The reflected and reversed curve has no returns at the reflected level. -/
theorem noReturn_top {b d : ℝ} (h : noReturn (-b) d γ) : noReturn b d (turn .top γ) := by
  have hr := run_cont γ
  have hF : ContinuousOn (antiExchange ∘ γ.run) I := continuous_anti.comp_continuousOn hr
  have e : turn .top γ = seg (antiExchange ∘ γ.run) 1 0 := by
    conv_lhs => rw [show γ = seg γ.run 0 1 from seg_run γ]
    show ((seg γ.run 0 1).map antiExchange).rev = _
    rw [map_seg continuous_anti hr I0 I1, seg_rev hF I0 I1]
  obtain ⟨φ, g1, -, -, -, -, g5, g6⟩ := N11_1FinFin.clock_exists (seg_cont hF I1 I0)
  have g6 : ∀ x ∈ I, (seg (antiExchange ∘ γ.run) 1 0).run (φ x) = antiExchange (γ.run (1 + (0 - 1) * x)) := fun x hx => g6 x hx
  rw [e]
  intro u v hu huv hv h1 h2
  obtain ⟨x, hx, rfl⟩ := g5 u ⟨hu, huv.le.trans hv⟩
  obtain ⟨y, hy, rfl⟩ := g5 v ⟨hu.trans huv.le, hv⟩
  have hxy : x < y := not_le.1 fun h3 => huv.not_ge (g1 hy hx h3)
  rw [g6 x hx, high_anti] at h1
  rw [g6 y hy, low_anti] at h2
  refine h (1 + (0 - 1) * y) (1 + (0 - 1) * x) (by linarith [hy.2]) (by linarith) (by linarith [hx.1]) ?_ ?_
  · rwa [show -b + d = -(b - d) by ring]
  · rwa [show -b - d = -(b + d) by ring]

theorem turn_up (h : ModelIn a θ γ) (e : End) : noReturn (15 * a / 16) (a / 16) (turn e γ) := by
  cases e
  · exact h.up
  · exact noReturn_top h.down

theorem turn_down (h : ModelIn a θ γ) (e : End) : noReturn (-(15 * a / 16)) (a / 16) (turn e γ) := by
  cases e
  · exact h.down
  · exact noReturn_top (by rw [neg_neg]; exact h.up)

/-- **The model crosses its box once.** -/
theorem model_cross (hf : Fits a θ G Γ) (hs : Γ.Simple) : ∃ c0 c2 : ℝ, Cross G Γ.run c0 c2 ∧ c0 ≤ c2 ∧ Γ.run c0 ∈ G.area := by
  obtain ⟨u₀, v₀, q, hu₀, huv₀, hv₀, hm, hqc, qu, qv, hq, ho⟩ := axis_coord hf hs
  have hsub : Icc u₀ v₀ ⊆ I := fun r hr => ⟨hu₀.trans hr.1, hr.2.trans hv₀⟩
  have ex : ∀ c ∈ Icc (-4 : ℝ) 5, ∃ r ∈ Icc u₀ v₀, q r = c := fun c hc =>
    intermediate_value_Icc huv₀.le hqc (by rwa [qu, qv])
  obtain ⟨c0, j0, f0⟩ := ex 0 (by norm_num)
  obtain ⟨c2, j2, f2⟩ := ex 2 (by norm_num)
  have l2 : c0 < c2 := (hm.lt_iff_lt j0 j2).1 (by rw [f0, f2]; norm_num)
  have lineval : ∀ (F : ℝ → Sph) (s : ℝ) (z : ℂ) (c : ℝ), z ∈ EndBox.frame → F s = G.F z → (F s ∈ G.line c ↔ z.re = c) :=
    fun F s z c hz e => ⟨fun ⟨z', ⟨hz', h⟩, e'⟩ => by rw [← hf.valid.2.1 hz' hz (e'.trans e)]; exact h,
      fun h => ⟨z, ⟨hz, h⟩, e.symm⟩⟩
  have mline : ∀ r ∈ I, ∀ c, Γ.run r ∈ G.line c → r ∈ Icc u₀ v₀ ∧ q r = c := fun r hr c h => by
    have h1 : r ∈ Icc u₀ v₀ := by
      by_contra hn
      obtain ⟨z, hz, e⟩ := h
      exact ho r hr hn ⟨z, hz.1, e⟩
    exact ⟨h1, by simpa using (lineval Γ.run r _ c (ofReal_frame (hq r h1).1) (hq r h1).2).1 h⟩
  refine ⟨c0, c2, ⟨(hsub j0).1, l2.le, (hsub j2).2, ?_, fun s hs h => ?_, ?_, fun s hs h => ?_⟩, l2.le,
    ⟨_, ofReal_frame (hq c0 j0).1, (hq c0 j0).2.symm⟩⟩
  · exact (lineval Γ.run c2 _ 2 (ofReal_frame (hq c2 j2).1) (hq c2 j2).2).2 (by simpa using f2)
  · obtain ⟨h1, h2⟩ := mline s ⟨hs.1, hs.2.le.trans (hsub j2).2⟩ 2 h
    exact absurd (hm h1 j2 hs.2) (by rw [h2, f2]; exact lt_irrefl _)
  · exact (lineval Γ.run c0 _ 0 (ofReal_frame (hq c0 j0).1) (hq c0 j0).2).2 (by simpa using f0)
  · obtain ⟨h1, h2⟩ := mline s ⟨(hsub j0).1.trans hs.1.le, hs.2.trans (hsub j2).2⟩ 0 h
    exact absurd (hm j0 h1 hs.1) (by rw [h2, f0]; exact lt_irrefl _)

theorem slices : Slices := fun a θ ha hθ hθ' e γ hγ G hf => by
  have ha0 : 0 < a := by linarith
  have hs := (arm_turn hγ.toModel e).simple
  set Γ := turn e γ
  obtain ⟨c0, c2, hc, h02, hbox⟩ := model_cross hf hs
  have hrun := (N17_2Window.continuous_run Γ).continuousOn (s := I)
  have i0 : c0 ∈ I := ⟨hc.S0, hc.ST.trans hc.T1⟩
  have i2 : c2 ∈ I := ⟨hc.S0.trans hc.ST, hc.T1⟩
  obtain ⟨-, -, tv, tw, tv'⟩ := hc.pieces hf.valid hrun le_rfl hc.S0 hc.T1 le_rfl
  rw [← seg_run] at tv tw tv'
  have cp : ∀ α β : ℝ, IsCompact (Γ.run '' Icc α β) := fun α β => isCompact_Icc.image (N17_2Window.continuous_run Γ)
  have hb := hf.low hbox
  -- the exterior part is below the level `a`
  have l1 : ∀ p ∈ Γ.run '' Icc 0 c0, low (17 * a / 16) p := by
    rintro _ ⟨r, hr, rfl⟩
    refine N10_8Fin.not_high_low (ℓ := a) (by linarith) fun h1 => ?_
    rcases hr.2.eq_or_lt with h2 | h2
    · rw [h2] at h1; exact hb.1 (N10_8Fin.high_mono (by linarith) h1)
    · refine turn_up hγ e r c0 hr.1 h2 i0.2 (by rwa [show 15 * a / 16 + a / 16 = a by ring]) ?_
      exact N10_8Fin.not_high_low (by linarith) hb.1
  -- the part after `v` is above the level `-a`
  have l2 : ∀ p ∈ Γ.run '' Icc c0 1, high (-(17 * a / 16)) p := by
    rintro _ ⟨r, hr, rfl⟩
    refine N10_8Fin.not_low_high (ℓ' := -a) (by linarith) fun h1 => ?_
    rcases hr.1.eq_or_lt with h2 | h2
    · rw [← h2] at h1; exact hb.2 (N10_8Fin.low_mono (by linarith) h1)
    · refine turn_down hγ e c0 r i0.1 h2 hr.2 ?_ (by rwa [show -(15 * a / 16) - a / 16 = -a by ring])
      exact N10_8Fin.not_low_high (by linarith) hb.2
  obtain ⟨ρ₁, r1, g1⟩ := gap (cp 0 c0) (N10_9Fin.isClosed_not_low (17 * a / 16)) (disjoint_left.2 fun p hp hn => hn (l1 p hp))
  obtain ⟨ρ₂, r2, g2⟩ := gap (cp c0 1) (N10_9Fin.isClosed_not_high (-(17 * a / 16))) (disjoint_left.2 fun p hp hn => hn (l2 p hp))
  have near : ∀ {p q : Sph} {ρ : ℝ}, sdist p q < min ρ₁ ρ₂ → min ρ₁ ρ₂ ≤ ρ → dist p q < ρ := fun h h' =>
    ((CurveBorel.dist_le_sdist _ _).trans_lt h).trans_le h'
  refine ⟨min ρ₁ ρ₂, lt_min r1 r2, fun ζ => ⟨?_, fun hζ => ⟨?_, ?_⟩⟩⟩
  · rintro hζ ⟨p, hp, hd⟩
    rw [tv, seg_trace hrun I0 i0, uIcc_of_le i0.1] at hp
    exact g1 p hp _ (near hd (min_le_left _ _)) fun h => ((N14_1FinOvl.low_log _ _).1 h).not_ge hζ
  · rintro ⟨p, hp, hd⟩
    rw [tv', seg_trace hrun i0 I1, uIcc_of_le i0.2] at hp
    exact g2 p hp _ (near hd (min_le_right _ _)) fun h => ((N14_1FinOvl.high_log _ _).1 h).not_ge hζ
  · rintro ⟨p, hp, hd⟩
    rw [tw, seg_trace hrun i2 I1, uIcc_of_le i2.2] at hp
    exact g2 p (image_mono (Icc_subset_Icc_left h02) hp) _ (near hd (min_le_right _ _)) fun h => ((N14_1FinOvl.high_log _ _).1 h).not_ge hζ

end IGBlueprint.Lib.N14_1FinTrcCor
