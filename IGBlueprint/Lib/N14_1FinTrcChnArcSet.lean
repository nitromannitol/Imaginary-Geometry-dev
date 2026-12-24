import IGBlueprint.Lib.N14_1FinTrcChnArcPln

/-!
# The closed sets of the exterior parts and of the records

`S0 ⊇ rext, lextS`, `S1 ⊇ rrec, lrec` (up to `σ`), for one model and its box. They are closed and disjoint, and the corridor through the line `re = 1` of the box which
ends at the level `5 θ / 256` is off both.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N14_1FinTrc
open IGBlueprint IGBlueprint.Lib.N14_1FinTst
open IGBlueprint.Lib.N11_3Fin (seg run_cont v_closed seg_run seg_trace frame_compact)

attribute [-instance] curveTopology

local notation "I" => unitInterval

variable {a θ σ : ℝ} {G : EndBox} {Γ γ : Curve} {e : End}

/-- A closed box in the logarithmic coordinate. -/
def lbx (b₁ b₂ c₁ c₂ : ℝ) : Set Sph := pt '' (Complex.exp '' (Icc b₁ b₂ ×ℂ Icc c₁ c₂))

theorem lbx_closed (b₁ b₂ c₁ c₂ : ℝ) : IsClosed (lbx b₁ b₂ c₁ c₂) := ((box_compact _ _ _ _).image OnePoint.continuous_coe).isClosed

theorem mem_lbx {b₁ b₂ c₁ c₂ : ℝ} {ζ : ℂ} (h1 : b₁ ≤ ζ.re) (h2 : ζ.re ≤ b₂) (h3 : c₁ ≤ ζ.im) (h4 : ζ.im ≤ c₂) : logPoint ζ ∈ lbx b₁ b₂ c₁ c₂ :=
  ⟨_, ⟨ζ, Complex.mem_reProdIm.2 ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl⟩, rfl⟩

theorem lbx_out {b₁ b₂ c₁ c₂ : ℝ} {p : Sph} (h : p ∈ lbx b₁ b₂ c₁ c₂) : ∃ ζ : ℂ, p = logPoint ζ ∧ b₁ ≤ ζ.re ∧ ζ.re ≤ b₂ ∧ c₁ ≤ ζ.im ∧ ζ.im ≤ c₂ := by
  obtain ⟨_, ⟨ζ, hζ, rfl⟩, rfl⟩ := h
  obtain ⟨h1, h2⟩ := Complex.mem_reProdIm.1 hζ
  exact ⟨ζ, rfl, h1.1, h1.2, h2.1, h2.2⟩

/-- The closed zones around the tips. -/
def zone (G : EndBox) (x y : ℝ) : Set Sph := G.F '' {z ∈ EndBox.frame | x ≤ z.re ∧ z.re ≤ y ∧ |z.im| ≤ 1}

theorem zone_closed (hG : G.valid) (x y : ℝ) : IsClosed (zone G x y) := by
  have h1 : IsClosed {z : ℂ | x ≤ z.re ∧ z.re ≤ y ∧ |z.im| ≤ 1} :=
    (isClosed_le continuous_const Complex.continuous_re).inter ((isClosed_le Complex.continuous_re continuous_const).inter
      (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const))
  exact ((frame_compact.inter_right h1).image_of_continuousOn (hG.1.mono fun _ h => h.1)).isClosed

theorem zone_area {x y : ℝ} : zone G x y ⊆ G.area := image_mono fun _ h => h.1

def S0 (a θ : ℝ) (G : EndBox) (Γ : Curve) : Set Sph :=
  {p | ¬ high (-(17 * a / 16)) p} ∪ (lbx (-(2 * a)) (θ / 64) (7 * θ / 8) (9 * θ / 8) ∪ ((G.toV Γ).trace ∪ zone G (-1 / 4) (7 / 16)))

def S1 (a θ : ℝ) (G : EndBox) (Γ : Curve) : Set Sph :=
  {p | ¬ low (17 * a / 16) p} ∪ (lbx (θ / 32) (2 * a) (7 * θ / 8) (9 * θ / 8) ∪ ((G.fromW Γ).trace ∪ zone G (13 / 8) (19 / 8)))

theorem trace_closed (c : Curve) : IsClosed c.trace := (isCompact_Icc.image_of_continuousOn (run_cont c)).isClosed

theorem S0_closed (hG : G.valid) : IsClosed (S0 a θ G Γ) :=
  (N10_9Fin.isClosed_not_high _).union ((lbx_closed _ _ _ _).union ((trace_closed _).union (zone_closed hG _ _)))

theorem S1_closed (hG : G.valid) : IsClosed (S1 a θ G Γ) :=
  (N10_9Fin.isClosed_not_low _).union ((lbx_closed _ _ _ _).union ((trace_closed _).union (zone_closed hG _ _)))

/-- What is used of the two outer parts of the model. -/
structure Geo (a : ℝ) (G : EndBox) (Γ : Curve) : Prop where
  sub0 : (G.toV Γ).trace ⊆ Γ.trace
  sub1 : (G.fromW Γ).trace ⊆ Γ.trace
  low0 : ∀ p ∈ (G.toV Γ).trace, low (17 * a / 16) p
  high1 : ∀ p ∈ (G.fromW Γ).trace, high (-(17 * a / 16)) p
  box0 : ∀ z ∈ EndBox.frame, G.F z ∈ (G.toV Γ).trace → z.re ≤ 0
  box1 : ∀ z ∈ EndBox.frame, G.F z ∈ (G.fromW Γ).trace → 2 ≤ z.re
  dis : Disjoint (G.fromW Γ).trace (G.toV Γ).trace

theorem geo (ha : 1 ≤ a) (hγ : ModelIn a θ γ) (hf : Fits a θ G (turn e γ)) : Geo a G (turn e γ) := by
  have hs := (arm_turn hγ.toModel e).simple
  set Γ := turn e γ
  obtain ⟨c0, c2, hc, h02, hbox⟩ := N14_1FinTrcCor.model_cross hf hs
  have hrun := run_cont Γ
  have I0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have I1 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have i0 : c0 ∈ I := ⟨hc.S0, hc.ST.trans hc.T1⟩
  have i2 : c2 ∈ I := ⟨hc.S0.trans hc.ST, hc.T1⟩
  obtain ⟨-, -, tv, tw, -⟩ := hc.pieces hf.valid hrun le_rfl hc.S0 hc.T1 le_rfl
  rw [← seg_run] at tv tw
  have t0 : (G.toV Γ).trace = Γ.run '' Icc 0 c0 := by rw [tv, seg_trace hrun I0 i0, uIcc_of_le i0.1]
  have t1 : (G.fromW Γ).trace = Γ.run '' Icc c2 1 := by rw [tw, seg_trace hrun i2 I1, uIcc_of_le i2.2]
  have hb := hf.low hbox
  obtain ⟨u, v, q, hu, huv, hv, hm, -, -, -, hq, ho⟩ := N14_1FinTrcInn.axis_coord hf hs
  have rd : ∀ r ∈ I, ∀ z ∈ EndBox.frame, Γ.run r = G.F z → r ∈ Icc u v ∧ q r = z.re := fun r hr z hz h => by
    have h1 : r ∈ Icc u v := by
      by_contra hn; exact ho r hr hn ⟨z, hz, h.symm⟩
    refine ⟨h1, ?_⟩
    have h2 := hf.valid.2.1 (N14_1FinTrcInn.ofReal_frame (hq r h1).1) hz ((hq r h1).2.symm.trans h)
    rw [← h2]; simp
  obtain ⟨z0, ⟨hz0, e0⟩, f0⟩ := hc.v
  obtain ⟨z2, ⟨hz2, e2⟩, f2⟩ := hc.w
  obtain ⟨j0, g0⟩ := rd c0 i0 z0 hz0 f0.symm
  obtain ⟨j2, g2⟩ := rd c2 i2 z2 hz2 f2.symm
  have lt : c0 < c2 := (hm.lt_iff_lt j0 j2).1 (by rw [g0, g2, e0, e2]; norm_num)
  have l1 : ∀ r ∈ Icc 0 c0, low (17 * a / 16) (Γ.run r) := fun r hr => by
    refine N10_8Fin.not_high_low (ℓ := a) (by linarith) fun h1 => ?_
    rcases hr.2.eq_or_lt with h2 | h2
    · rw [h2] at h1; exact hb.1 (N10_8Fin.high_mono (by linarith) h1)
    · refine N14_1FinTrcCor.turn_up hγ e r c0 hr.1 h2 i0.2 (by rwa [show 15 * a / 16 + a / 16 = a by ring]) ?_
      exact N10_8Fin.not_high_low (by linarith) hb.1
  have l2 : ∀ r ∈ Icc c0 1, high (-(17 * a / 16)) (Γ.run r) := fun r hr => by
    refine N10_8Fin.not_low_high (ℓ' := -a) (by linarith) fun h1 => ?_
    rcases hr.1.eq_or_lt with h2 | h2
    · rw [← h2] at h1; exact hb.2 (N10_8Fin.low_mono (by linarith) h1)
    · refine N14_1FinTrcCor.turn_down hγ e c0 r i0.1 h2 hr.2 ?_ (by rwa [show -(15 * a / 16) - a / 16 = -a by ring])
      exact N10_8Fin.not_low_high (by linarith) hb.2
  refine ⟨?_, ?_, ?_, ?_, fun z hz h => ?_, fun z hz h => ?_, disjoint_left.2 fun p h h' => ?_⟩
  · rw [t0]; exact image_mono (Icc_subset_Icc_right i0.2)
  · rw [t1]; exact image_mono (Icc_subset_Icc_left i2.1)
  · rw [t0]; rintro _ ⟨r, hr, rfl⟩; exact l1 r hr
  · rw [t1]; rintro _ ⟨r, hr, rfl⟩; exact l2 r ⟨lt.le.trans hr.1, hr.2⟩
  · rw [t0] at h
    obtain ⟨r, hr, h⟩ := h
    obtain ⟨j, g⟩ := rd r ⟨hr.1, hr.2.trans i0.2⟩ z hz h
    have := (hm.le_iff_le j j0).2 hr.2
    rwa [g, g0, e0] at this
  · rw [t1] at h
    obtain ⟨r, hr, h⟩ := h
    obtain ⟨j, g⟩ := rd r ⟨i2.1.trans hr.1, hr.2⟩ z hz h
    have := (hm.le_iff_le j2 j).2 hr.1
    rwa [g, g2, e2] at this
  · rw [t1] at h
    rw [t0] at h'
    obtain ⟨r, hr, rfl⟩ := h
    obtain ⟨r', hr', h'⟩ := h'
    have := hs ⟨hr'.1, hr'.2.trans i0.2⟩ ⟨i2.1.trans hr.1, hr.2⟩ h'
    linarith [hr.1, hr'.2]

theorem lvl_dis (ha : 0 < a) {p : Sph} (h1 : ¬ low (17 * a / 16) p) : high (-(17 * a / 16)) p := N10_8Fin.not_low_high (by linarith) h1

/-- **The two sets are disjoint.** -/
theorem S_dis (ha : 1 ≤ a) (h0 : 0 < θ) (h1 : θ < π / 8) (hγ : ModelIn a θ γ) (hf : Fits a θ G (turn e γ)) :
    Disjoint (S1 a θ G (turn e γ)) (S0 a θ G (turn e γ)) := by
  have hπ := Real.pi_lt_four
  have hπ' := Real.pi_pos
  have hA := arm_turn hγ.toModel e
  have g := geo ha hγ hf
  set Γ := turn e γ
  have ar : ∀ {p}, p ∈ G.area → low (17 * a / 16) p ∧ high (-(17 * a / 16)) p := fun hp =>
    ⟨N10_8Fin.not_high_low (by linarith) (hf.low hp).1, N10_8Fin.not_low_high (by linarith) (hf.low hp).2⟩
  have lb : ∀ {p b₁ b₂}, p ∈ lbx b₁ b₂ (7 * θ / 8) (9 * θ / 8) → p ∉ Γ.trace ∧ p ∉ G.area := fun hp => by
    obtain ⟨ζ, rfl, -, -, i3, i4⟩ := lbx_out hp
    exact ⟨hA.clear ζ (by linarith) (by linarith), hf.off ζ (by linarith) (by linarith)⟩
  refine disjoint_left.2 ?_
  rintro p (p1 | p1 | p1 | p1) (p0 | p0 | p0 | p0)
  · exact p0 (lvl_dis (by linarith) p1)
  · obtain ⟨ζ, rfl, -, i2, -⟩ := lbx_out p0
    exact p1 (N10_9Fin.low_log.2 (by linarith))
  · exact p1 (g.low0 p p0)
  · exact p1 (ar (zone_area p0)).1
  · obtain ⟨ζ, rfl, i1, -⟩ := lbx_out p1
    exact p0 (N10_9Fin.high_log.2 (by linarith))
  · obtain ⟨ζ, rfl, i1, i2, i3, i4⟩ := lbx_out p1
    obtain ⟨ζ', e', j1, j2, j3, j4⟩ := lbx_out p0
    have := N14_1FinTrcCor.exp_inj (by linarith) (by linarith) (by linarith) (by linarith) (OnePoint.coe_injective e')
    rw [this] at i1; linarith
  · exact (lb p1).1 (g.sub0 p0)
  · exact (lb p1).2 (zone_area p0)
  · exact p0 (g.high1 p p1)
  · exact (lb p0).1 (g.sub1 p1)
  · exact disjoint_left.1 g.dis p1 p0
  · obtain ⟨z, hz, rfl⟩ := p0
    have := g.box1 z hz.1 p1
    linarith [hz.2.2.1]
  · exact p0 (ar (zone_area p1)).2
  · exact (lb p0).2 (zone_area p1)
  · obtain ⟨z, hz, rfl⟩ := p1
    have := g.box0 z hz.1 p0
    linarith [hz.2.1]
  · obtain ⟨z, hz, rfl⟩ := p1
    obtain ⟨z', hz', e'⟩ := p0
    have := hf.valid.2.1 hz'.1 hz.1 e'
    rw [this] at hz'
    linarith [hz.2.1, hz'.2.2.1]

/-- **The corridor is off both sets.** -/
theorem corr_off (ha : 1 ≤ a) (h0 : 0 < θ) (h1 : θ < π / 8) (hγ : ModelIn a θ γ) (hf : Fits a θ G (turn e γ)) {ε : ℝ} {β : ℝ → ℂ} (hσ : 0 < σ)
    (h : Corr a θ G (turn e γ) ε 1 (5 * θ / 256) σ β) : ∀ r ∈ I, logPoint (β r) ∉ S0 a θ G (turn e γ) ∪ S1 a θ G (turn e γ) := by
  intro r hr
  have hπ := Real.pi_pos
  have g := geo ha hγ hf
  set Γ := turn e γ
  obtain ⟨l1, l2⟩ := abs_lt.1 (h.lev r hr)
  have im : 0 ≤ (β r).im ∧ (β r).im ≤ π := by
    rcases hr.1.eq_or_lt with e | h1
    · rw [← e, h.start]; exact ⟨hπ.le, le_rfl⟩
    rcases hr.2.eq_or_lt with e | h2
    · rw [e, h.stop]; exact ⟨le_rfl, hπ.le⟩
    · exact ⟨(h.strip r ⟨h1, h2⟩).1.le, (h.strip r ⟨h1, h2⟩).2.le⟩
  obtain ⟨s₁, s₂, -, -, -, -, gt⟩ := h.gate
  have ga : logPoint (β r) ∈ Γ.trace ∪ boxCore G → ∃ z ∈ EndBox.frame, |z.re - 1| < 1 / 2 ∧ G.F z = logPoint (β r) := fun hp => by
    by_contra hn
    have := gt r hr _ hp (.inr fun ⟨z, hz, e⟩ => hn ⟨z, hz.1, hz.2, e⟩)
    rw [CurveBorel.sdist_self] at this; linarith
  have ray : ∀ {b₁ b₂}, logPoint (β r) ∈ lbx b₁ b₂ (7 * θ / 8) (9 * θ / 8) → b₁ ≤ 5 * θ / 256 ∧ 5 * θ / 256 ≤ b₂ := fun hp => by
    obtain ⟨ζ, e', i1, i2, i3, i4⟩ := lbx_out hp
    have := N14_1FinTrcCor.exp_inj im.1 im.2 (by linarith) (by linarith) (OnePoint.coe_injective e')
    rw [← this] at i1 i2 i4
    rw [h.ray r hr (by linarith)] at i1 i2
    exact ⟨i1, i2⟩
  have zn : ∀ {x y : ℝ}, -(7 / 2) ≤ x → y ≤ 9 / 2 → logPoint (β r) ∈ zone G x y → ∃ z : ℂ, |z.re - 1| < 1 / 2 ∧ x ≤ z.re ∧ z.re ≤ y := fun hx hy hp => by
    obtain ⟨z, hz, e'⟩ := hp
    obtain ⟨z', hz', i1, e2⟩ := ga (.inr ⟨z, ⟨hz.1, ⟨hx.trans hz.2.1, hz.2.2.1.trans hy⟩, by linarith [hz.2.2.2]⟩, e'⟩)
    rw [hf.valid.2.1 hz' hz.1 (e2.trans e'.symm)] at i1
    exact ⟨z, i1, hz.2.1, hz.2.2.1⟩
  rintro ((p | p | p | p) | (p | p | p | p))
  · exact p (N10_9Fin.high_log.2 (by linarith))
  · linarith [(ray p).2]
  · obtain ⟨z, hz, i1, e'⟩ := ga (.inl (g.sub0 p))
    linarith [g.box0 z hz (e' ▸ p), (abs_lt.1 i1).1]
  · obtain ⟨z, i1, -, i2⟩ := zn (by norm_num) (by norm_num) p
    linarith [(abs_lt.1 i1).1]
  · exact p (N10_9Fin.low_log.2 (by linarith))
  · linarith [(ray p).1]
  · obtain ⟨z, hz, i1, e'⟩ := ga (.inl (g.sub1 p))
    linarith [g.box1 z hz (e' ▸ p), (abs_lt.1 i1).2]
  · obtain ⟨z, i1, i2, -⟩ := zn (by norm_num) (by norm_num) p
    linarith [(abs_lt.1 i1).2]

/-! ### The regions of the tests are near the two sets -/

theorem rext_sub (ha : 1 ≤ a) : rext a θ ⊆ S0 a θ G Γ := by
  rintro _ (h | ⟨ζ, hζ, rfl⟩)
  · exact .inl fun h2 => high_low_false (by linarith) h2 h
  · by_cases h2 : ζ.re ≤ -(2 * a)
    · exact .inl fun h3 => by have := N10_9Fin.high_log.1 h3; linarith
    · obtain ⟨i1, i2⟩ := abs_lt.1 hζ.2
      exact .inr (.inl (mem_lbx (not_le.1 h2).le (le_of_lt hζ.1) (by linarith) (by linarith)))

theorem rrec_sub (ha : 1 ≤ a) : rrec a θ ⊆ S1 a θ G Γ := by
  rintro _ (h | ⟨ζ, hζ, rfl⟩)
  · exact .inl fun h2 => high_low_false (by linarith) h h2
  · by_cases h2 : 2 * a ≤ ζ.re
    · exact .inl fun h3 => by have := N10_9Fin.low_log.1 h3; linarith
    · obtain ⟨i1, i2⟩ := abs_lt.1 hζ.2
      exact .inr (.inl (mem_lbx (le_of_lt hζ.1) (not_le.1 h2).le (by linarith) (by linarith)))

theorem lextS_sub (hσ : 0 < σ) : lextS σ a Γ G ⊆ Nr σ (S0 a θ G Γ) := by
  rintro p ((h | ⟨q, hq, hd⟩) | h)
  · exact Nr.self hσ (.inl fun h2 => high_low_false le_rfl h2 h)
  · exact ⟨q, .inr (.inr (.inl hq)), hd⟩
  · exact Nr.self hσ (.inr (.inr (.inr (interior_subset h))))

theorem lrec_sub (ha : 1 ≤ a) (hσ : 0 < σ) : lrec σ a Γ G ⊆ Nr σ (S1 a θ G Γ) := by
  rintro p (h | ⟨q, hq, hd⟩ | h)
  · exact Nr.self hσ (.inl fun h2 => high_low_false (by linarith) h h2)
  · exact ⟨q, .inr (.inr (.inl hq)), hd⟩
  · exact Nr.self hσ (.inr (.inr (.inr (interior_subset h))))

end IGBlueprint.Lib.N14_1FinTrc
