import IGBlueprint.Lib.N14_1FinTrcLfiTip
import IGBlueprint.Lib.N14_1FinTrcBox

/-!
# Completions of a left record, part 7: the constants

`consts`: for a small distance `σ` the region of the exterior part and the region of the record have the properties which the
completion needs. `old_ext`: the old exterior part as a path.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N14_1FinTrcLfi
open IGBlueprint IGBlueprint.Lib.N14_1FinTst IGBlueprint.Lib.N14_1FinTrc IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N14_1FinOvl
open IGBlueprint.Lib.N14_1FinTrcInn (Cross pic tm oth)
open IGBlueprint.Lib.N14_1FinTrcBox (Arm)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

local notation "I" => unitInterval

variable {a θ : ℝ} {G : EndBox} {Γ γ : Curve}

theorem gap {K C : Set Sph} (hK : IsCompact K) (hC : IsClosed C) (h : Disjoint K C) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ p ∈ K, ∀ y, sdist p y < ρ → y ∉ C := by
  obtain ⟨ρ, hρ, h1⟩ := hK.exists_thickening_subset_open hC.isOpen_compl (disjoint_left.1 h)
  refine ⟨ρ, hρ, fun p hp y hy => h1 (mem_thickening_iff.2 ⟨p, hp, ?_⟩)⟩
  rw [dist_comm]; exact (CurveBorel.dist_le_sdist p y).trans_lt hy

theorem anti_high {h : ℝ} {p : Sph} (hp : high (-h) (antiExchange p)) : low h p := by
  rcases point_cases p with rfl | rfl | ⟨ζ, rfl⟩
  · exact Or.inl rfl
  · rw [N3_2.anti_pole] at hp; exact absurd hp (not_high_zero _)
  · rw [anti_log, high_log] at hp
    rw [low_log]; simp at hp; linarith

theorem anti_low {h : ℝ} {p : Sph} (hp : low (-h) (antiExchange p)) : high h p := by
  rcases point_cases p with rfl | rfl | ⟨ζ, rfl⟩
  · rw [N3_2.anti_zero] at hp; exact absurd hp (not_low_pole _)
  · exact Or.inl rfl
  · rw [anti_log, low_log] at hp
    rw [high_log]; simp at hp; linarith

/-- A model in a picture does not come back below the window. -/
theorem no_low (h : ModelIn a θ γ) (e : End) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1)
    (h1 : high (-(7 * a / 8)) ((turn e γ).run u)) : ¬ low (-a) ((turn e γ).run v) := by
  cases e
  · have := h.down u v hu huv hv (by rw [show -(15 * a / 16) + a / 16 = -(7 * a / 8) by ring]; exact h1)
    rwa [show -(15 * a / 16) - a / 16 = -a by ring] at this
  · intro h2
    have c := N17_2Window.continuous_run γ
    have c' : Continuous (antiExchange ∘ γ.run) := continuous_anti.comp c
    have e0 : turn .top γ = seg (antiExchange ∘ γ.run) 1 0 := by
      show (γ.map antiExchange).rev = _
      conv_lhs => rw [seg_run γ, N14_1FinTrcInn.map_seg continuous_anti c.continuousOn I0 I1, seg_rev c'.continuousOn I0 I1]
    obtain ⟨φ, c1, -, -, -, -, c4, c5⟩ := N11_1FinFin.clock_exists (seg_cont c'.continuousOn I1 I0)
    obtain ⟨s, hs, es⟩ := c4 u ⟨hu, huv.le.trans hv⟩
    obtain ⟨t, ht, et⟩ := c4 v ⟨hu.trans huv.le, hv⟩
    have hst : s < t := by
      by_contra h3
      have := c1 ht hs (not_lt.1 h3)
      rw [es, et] at this; linarith
    have h1' : high (-(7 * a / 8)) (antiExchange (γ.run (1 + (0 - 1) * s))) := by
      have k : (seg (antiExchange ∘ γ.run) 1 0).run (φ s) = antiExchange (γ.run (1 + (0 - 1) * s)) := c5 s hs
      rw [e0, ← es, k] at h1; exact h1
    have h2' : low (-a) (antiExchange (γ.run (1 + (0 - 1) * t))) := by
      have k : (seg (antiExchange ∘ γ.run) 1 0).run (φ t) = antiExchange (γ.run (1 + (0 - 1) * t)) := c5 t ht
      rw [e0, ← et, k] at h2; exact h2
    refine h.up (1 + (0 - 1) * t) (1 + (0 - 1) * s) (by linarith [ht.2]) (by linarith) (by linarith [hs.1]) ?_ ?_
    · rw [show 15 * a / 16 + a / 16 = a by ring]; exact anti_low h2'
    · rw [show 15 * a / 16 - a / 16 = 7 * a / 8 by ring]; exact anti_high h1'

/-- The points of a model in a picture. -/
theorem arm_sec (h : Arm (4 * a) (2 * θ) Γ) (hθ : 0 < θ) {p : Sph} (hp : p ∈ Γ.trace) :
    p ∈ Sec θ ∧ low (5 * a) p ∨ a ≤ 0 := by
  obtain ⟨ζ, h0, h1, h2, rfl⟩ := h.pts p hp
  by_cases ha : a ≤ 0
  · exact Or.inr ha
  refine Or.inl ⟨⟨ζ, ⟨?_, by linarith [Real.pi_pos]⟩, rfl⟩, ?_⟩
  · by_contra h3
    exact h.clear ζ h0 (by linarith [not_lt.1 h3]) hp
  · rw [low_log]; linarith [(abs_le.1 h2).2, not_le.1 ha]

theorem not_sec {ζ : ℂ} (h0 : 0 ≤ ζ.im) (h1 : ζ.im ≤ 3 * θ / 2) : logPoint ζ ∉ Sec θ := by
  rintro ⟨ξ, ⟨h2, h3⟩, h4⟩
  have h4 : Complex.exp ξ = Complex.exp ζ := OnePoint.coe_injective h4
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h4
  have h5 := congrArg Complex.im hm
  simp at h5
  have hp := Real.pi_pos
  have h6 : (0 : ℝ) < m := by by_contra h; nlinarith [not_lt.1 h]
  have h7 : (m : ℝ) < 1 := by by_contra h; nlinarith [not_lt.1 h]
  have h8 : 0 < m := by exact_mod_cast h6
  have h9 : m < 1 := by exact_mod_cast h7
  omega

/-- **The constants of one window.** -/
theorem consts (hB : Bx a θ G) (hγ : ModelIn a θ γ) (e : End) : ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ, σ ≤ σ₀ →
    Room a θ (lextS σ a (turn e γ) G) ∧ (∀ p ∈ lextS σ a (turn e γ) G, low (5 * a) p) ∧
      ∀ p ∈ lrec σ a (turn e γ) G, ¬ low (-(33 * a / 32)) p ∧ (p ∈ closure half → high (3 * a) p ∨ p ∈ Sec θ) := by
  have ha := hB.a1
  have arm := N14_1FinTrc.arm_turn hγ.toModel e
  set Γ := turn e γ with hΓ
  have pts : ∀ p ∈ Γ.trace, p ∈ Sec θ ∧ low (5 * a) p := fun p hp => (arm_sec arm hB.th hp).resolve_right (by linarith)
  obtain ⟨T, σ, c, cT, -⟩ := exists_cut hB.valid Γ
  have rc := run_cont Γ
  have hσ : σ ∈ I := ⟨c.σ_mem.1, c.σ_mem.2.trans c.T_mem.2⟩
  have sub1 : (G.toV Γ).trace ⊆ Γ.trace := by
    rw [c.toV, seg_trace rc I0 hσ]
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨s, (convex_Icc (0 : ℝ) 1).ordConnected.uIcc_subset I0 hσ hs, rfl⟩
  have fw : ∀ p ∈ (G.fromW Γ).trace, p ∈ Γ.trace ∧ ¬ low (-a) p := by
    intro p hp
    rw [c.fromW, seg_trace rc c.T_mem I1, uIcc_of_le c.T_mem.2] at hp
    obtain ⟨t, ht, rfl⟩ := hp
    refine ⟨⟨t, ⟨c.T_mem.1.trans ht.1, ht.2⟩, rfl⟩, ?_⟩
    rcases ht.2.eq_or_lt with h1 | h1
    · rw [h1]
      obtain ⟨ζ, -, -, h2, h3⟩ := arm.finish
      rw [show Γ.run 1 = logPoint ζ from h3, low_log, h2]; linarith
    · have hw := hB.high (area_of_w _ (Or.inl (cT (ht.1.trans_lt h1))))
      have hw' : high (-(7 * a / 8)) (Γ.run T) := by
        rcases point_cases (Γ.run T) with h | h | ⟨ζ, h⟩
        · rw [h] at hw; exact absurd hw (not_high_zero _)
        · rw [h]; exact Or.inl rfl
        · rw [h, high_log] at hw ⊢; linarith
      rcases ht.1.eq_or_lt with h2 | h2
      · rw [← h2]; exact fun h3 => N14_1FinTrc.low_high (by linarith) h3 hw'
      · exact no_low hγ e c.T_mem.1 h2 ht.2 hw'
  -- the two compact sets
  set mid := G.F '' {z ∈ EndBox.frame | -1 / 4 ≤ z.re ∧ z.re ≤ 7 / 16 ∧ |z.im| ≤ 1} with hmid
  have midA : mid ⊆ G.area := image_mono fun _ hz => hz.1
  have midc : IsCompact mid := by
    refine (frame_compact.of_isClosed_subset ?_ fun _ hz => hz.1).image_of_continuousOn (hB.valid.1.mono fun _ hz => hz.1)
    exact frame_compact.isClosed.inter ((isClosed_le continuous_const Complex.continuous_re).inter
      ((isClosed_le Complex.continuous_re continuous_const).inter (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const)))
  have K1 : IsCompact ((G.toV Γ).trace ∪ mid) := (trace_closed _).isCompact.union midc
  have K2 : IsCompact (G.fromW Γ).trace := (trace_closed _).isCompact
  have C1 : IsClosed (closure half ∩ (Sec θ)ᶜ) := isClosed_closure.inter (isOpen_sec θ).isClosed_compl
  have C2 : IsClosed {p | ¬ low (5 * a) p} := (N14_1.isOpen_low _).isClosed_compl
  have C3 : IsClosed {p | ¬ high (-(33 * a / 32)) p} := (N14_1.isOpen_high _).isClosed_compl
  have q1 : ∀ p ∈ (G.toV Γ).trace ∪ mid, p ∈ Sec θ ∧ low (5 * a) p := by
    rintro p (hp | hp)
    · exact pts p (sub1 hp)
    · refine ⟨hB.sec (midA hp), ?_⟩
      have h1 : ¬ high (0 + a / 4) p := (hB.low (midA hp)).1
      by_contra h2
      exact h1 (N10_9Fin.Ts.not_low_high (by linarith) h2)
  obtain ⟨ρ1, r1, g1⟩ := gap K1 C1 (disjoint_left.2 fun p h1 h2 => h2.2 (q1 p h1).1)
  obtain ⟨ρ2, r2, g2⟩ := gap K1 C2 (disjoint_left.2 fun p h1 h2 => h2 (q1 p h1).2)
  obtain ⟨ρ3, r3, g3⟩ := gap K2 C3 (disjoint_left.2 fun p h1 h2 => h2 (N10_9Fin.Ts.not_low_high (by linarith) (fw p h1).2))
  obtain ⟨ρ4, r4, g4⟩ := gap K2 C1 (disjoint_left.2 fun p h1 h2 => h2.2 (pts p (fw p h1).1).1)
  refine ⟨min (min ρ1 ρ2) (min ρ3 ρ4), by positivity, fun σ' hs => ?_⟩
  have s1 : σ' ≤ ρ1 := hs.trans ((min_le_left _ _).trans (min_le_left _ _))
  have s2 : σ' ≤ ρ2 := hs.trans ((min_le_left _ _).trans (min_le_right _ _))
  have s3 : σ' ≤ ρ3 := hs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have s4 : σ' ≤ ρ4 := hs.trans ((min_le_right _ _).trans (min_le_right _ _))
  have cs : ∀ p ∈ lextS σ' a Γ G, low (-(17 * a / 16)) p ∨ ∃ q ∈ (G.toV Γ).trace ∪ mid, q = p ∨ sdist q p < σ' := by
    rintro p ((hp | ⟨q, hq, h1⟩) | h1)
    · exact Or.inl hp
    · exact Or.inr ⟨q, Or.inl hq, Or.inr h1⟩
    · exact Or.inr ⟨p, Or.inr (interior_subset h1), Or.inl rfl⟩
  refine ⟨⟨isOpen_lextS _ _ _ _, fun p hp => Or.inl (Or.inl hp), fun p hp hh hl => ?_⟩, fun p hp => ?_, ?_⟩
  · obtain ⟨q, hq, h1⟩ := (cs p hp).resolve_left hl
    by_contra h2
    rcases h1 with rfl | h1
    · exact h2 (q1 q hq).1
    · exact g1 q hq p (h1.trans_le s1) ⟨hh, h2⟩
  · rcases cs p hp with h1 | ⟨q, hq, h1⟩
    · rcases point_cases p with rfl | rfl | ⟨ζ, rfl⟩
      · exact Or.inl rfl
      · exact absurd h1 (not_low_pole _)
      · rw [low_log] at h1 ⊢; linarith
    · by_contra h2
      rcases h1 with rfl | h1
      · exact h2 (q1 q hq).2
      · exact g2 q hq p (h1.trans_le s2) h2
  · rintro p (hp | ⟨q, hq, h1⟩ | hz)
    · have hp : high (3 * a) p := hp
      exact ⟨fun h2 => N14_1FinTrc.low_high (by linarith) h2 hp, fun _ => Or.inl hp⟩
    · refine ⟨fun h2 => g3 q hq p (h1.trans_le s3) fun h3 => N14_1FinTrc.low_high le_rfl h2 h3, fun hh => Or.inr ?_⟩
      by_contra h2
      exact g4 q hq p (h1.trans_le s4) ⟨hh, h2⟩
    · have hz := topZone_area G hz
      have h1 : ¬ high (0 + a / 4) p ∧ ¬ low (0 - a / 4) p := hB.low hz
      exact ⟨fun h2 => h1.2 (N10_8Fin.low_mono (by linarith) h2), fun _ => Or.inr (hB.sec hz)⟩

end IGBlueprint.Lib.N14_1FinTrcLfi
