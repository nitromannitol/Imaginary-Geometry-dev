import IGBlueprint.Lib.N29_14FinMid
import IGBlueprint.Lib.N5_3FinGap
import IGBlueprint.S29SpacingData

/-!
# Node 29.14: the two regions of the lens

`faces`: a simple chord inside the half-plane has exactly two complementary components, a left and a right pocket.
`regions`: for three disjoint rays in the order first, middle, last, the crossing of the middle ray is in the right
pocket of the crossing of the last ray.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_14Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin
  IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_8Geo
open IGBlueprint.Lib.N7_3Fin (Side1)

theorem comp_eq_of_mem {X : Type} [TopologicalSpace X] {A U V : Set X} (hU : IsComp A U) (hV : IsComp A V) {z : X}
    (h1 : z ∈ U) (h2 : z ∈ V) : U = V := by
  obtain ⟨u, -, rfl⟩ := hU
  obtain ⟨v, -, rfl⟩ := hV
  rw [connectedComponentIn_eq h1, connectedComponentIn_eq h2]

/-- Every pocket of a chord inside the half-plane is a pocket on the side which the chord avoids. -/
theorem side1_of {M : Curve} (hM : Middle M) {r : Pocket} (hr : r.ofChord M) (s : Side) (hs : r.side = s.opp) :
    Side1 s M r :=
  ⟨(N9_3Fin.middle_side1 hM s).walk, hM.2.1, hM.1.2.1, hr, hs⟩

/-- Two pockets on the same side are equal regions. -/
theorem same_side {M : Curve} {s : Side} {r r' : Pocket} (h : Side1 s M r) (h' : Side1 s M r') :
    points r.dom = points r'.dom := by
  have hv : s.sign * (-s.sign) < 0 := by cases s <;> norm_num [Side.sign]
  obtain ⟨ε, hε, h1⟩ := N9_3Fin.S1.near h hv
  obtain ⟨ε', hε', h2⟩ := N9_3Fin.S1.near h' hv
  set δ := min ε ε' / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hz : ∀ r : ℝ, δ < r → ((-s.sign : ℝ) : ℂ) + δ * Complex.I ∈ Metric.ball (((-s.sign : ℝ) : ℂ)) r ∩ H := by
    intro r hr
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg hδ0.le]
      exact hr
    · show 0 < (_ : ℂ).im
      simpa using hδ0
  have hm : 0 < min ε ε' := lt_min hε hε'
  exact comp_eq_of_mem h.chord.2.2.2.1 h'.chord.2.2.2.1
    (h1 (hz ε (by have := min_le_left ε ε'; linarith))) (h2 (hz ε' (by have := min_le_right ε ε'; linarith)))

/-- **The complement of a chord inside the half-plane has two components**, a left and a right pocket. -/
theorem faces {M : Curve} (hM : Middle M) : ∃ L R : Pocket, Side1 .right M L ∧ Side1 .left M R ∧
    componentsOf (H \ M.finiteTrace) = {points L.dom, points R.dom} := by
  refine ⟨_, _, N9_3Fin.middle_side1 hM .right, N9_3Fin.middle_side1 hM .left, ?_⟩
  have h1 := N9_3Fin.middle_side1 hM .right
  have h2 := N9_3Fin.middle_side1 hM .left
  ext U
  constructor
  · intro hU
    obtain ⟨z, hz, hUz⟩ := id hU
    obtain ⟨q, hq, w, hw, he⟩ := N5_3Fin.exists_pocket_at (c := M) ⟨hM.2.1, hM.1⟩ (z := pt z) ⟨⟨z, hz.1, rfl⟩, hz.2⟩
    have hzq : z ∈ points q.dom := OnePoint.coe_injective he ▸ hw
    have h3 : U = points q.dom :=
      comp_eq_of_mem hU hq.2.2.2.1 (hUz ▸ mem_connectedComponentIn hz) hzq
    rw [h3]
    rcases hs : q.side with _ | _
    · exact Or.inl (same_side (side1_of hM hq .right hs) h1)
    · exact Or.inr (same_side (side1_of hM hq .left hs) h2)
  · rintro (rfl | rfl)
    · exact h1.chord.2.2.2.1
    · exact h2.chord.2.2.2.1

/-- The left pocket is over the line, the right pocket is under the line. -/
theorem sides {a c : PlaneRay} {p : Seed} {θ φ : ℝ} {l : Lens} (hA : Solo a) (hP : Pair p θ φ a c)
    (hl : l.incident (sheets p θ a.sequence 0) (sheets p θ a.sequence 1)) (hD : Apart a c) {L R : Pocket}
    (hL : Side1 .right (l.transit p φ c.sequence) L) (hR : Side1 .left (l.transit p φ c.sequence) R) :
    (∀ z ∈ points L.dom, l.liftMap z ∈ upSet c.tipLog) ∧ ∀ z ∈ points R.dom, l.liftMap z ∈ downSet c.tipLog := by
  obtain ⟨hok, τ, σ, M⟩ := exists_cellmap hA.fine p θ hl
  obtain ⟨hU, hDo, hdis, hcov, -⟩ := hP.new.line.sides'
  have hHc : ∀ {z : ℂ}, z ∈ H → z ∈ closure H \ {0} := fun {z} hz => ⟨subset_closure hz, fun h => by
    have h1 : 0 < z.im := hz
    rw [mem_singleton_iff.1 h] at h1; exact lt_irrefl _ h1⟩
  -- the image of a pocket is connected and avoids the line
  have him : ∀ {q : Pocket}, q.ofChord (l.transit p φ c.sequence) → IsPreconnected (l.liftMap '' points q.dom) ∧
      l.liftMap '' points q.dom ⊆ upSet c.tipLog ∪ downSet c.tipLog := by
    intro q hq
    obtain ⟨z₀, hz₀, hq1⟩ := hq.2.2.2.1
    have hsub : points q.dom ⊆ H \ (l.transit p φ c.sequence).finiteTrace := by
      rw [hq1]; exact connectedComponentIn_subset _ _
    refine ⟨?_, ?_⟩
    · refine IsPreconnected.image ?_ _ (hok.cont.mono fun z hz => hHc (hsub hz).1)
      rw [hq1]; exact isPreconnected_connectedComponentIn
    · rintro _ ⟨z, hz, rfl⟩
      rw [hcov]
      exact fun h => (hsub hz).2 ((trace_iff hA hP hl (hsub hz).1).2 h)
  -- near a wall point the pocket has points on the side of the wall
  have near : ∀ {q : Pocket} {s : Side}, Side1 s (l.transit p φ c.sequence) q → ∀ {v : ℝ}, s.sign * v < 0 →
      ∀ {V : Set ℂ}, IsOpen V → l.liftMap (v : ℂ) ∈ V → (l.liftMap '' points q.dom ∩ V).Nonempty := by
    intro q s hq v hv V hV hvV
    have hv0 : (v : ℂ) ∈ closure H \ {0} := ⟨ofReal_clH v, fun h => by
      have : v = 0 := by exact_mod_cast mem_singleton_iff.1 h
      rw [this, mul_zero] at hv; exact lt_irrefl _ hv⟩
    obtain ⟨ε, hε, h1⟩ := N9_3Fin.S1.near hq hv
    have h2 : ∀ᶠ z in 𝓝[H] (v : ℂ), l.liftMap z ∈ V :=
      ((hok.cont _ hv0).mono fun z hz => hHc hz).eventually (hV.mem_nhds hvV)
    have h3 : ∀ᶠ z in 𝓝[H] (v : ℂ), z ∈ Metric.ball (v : ℂ) ε ∩ H :=
      inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds _ hε)) self_mem_nhdsWithin
    have h4 : (𝓝[H] (v : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (ofReal_clH v)
    obtain ⟨z, hz, hz'⟩ := (h2.and h3).exists
    exact ⟨_, ⟨z, h1 hz', rfl⟩, hz⟩
  constructor
  · obtain ⟨h1, h2⟩ := him hL.chord
    have h3 : l.liftMap ((-1 : ℝ) : ℂ) ∈ upSet c.tipLog := by
      rw [M.wall.left (-1) (by norm_num)]
      have h4 : (deck 1 ∘ a.tipLog) (σ (-1)) ∈ upSet c.tipLog ∪ downSet c.tipLog := by
        rw [hcov]
        rintro ⟨t, ht⟩
        exact hD _ _ (eta_of_exp (m := 1) (n := 0) hA.fine hP.new (by rw [deck_zero']; exact ht.symm))
      exact h4.resolve_right (hP.below.2.up (properLine_deck hA.fine) _)
    obtain ⟨w, hw, hw'⟩ := near hL (v := -1) (by norm_num [Side.sign]) hU h3
    have h5 := h1.subset_left_of_subset_union hU hDo hdis h2 ⟨w, hw, hw'⟩
    exact fun z hz => h5 ⟨z, hz, rfl⟩
  · obtain ⟨h1, h2⟩ := him hR.chord
    have h3 : l.liftMap ((1 : ℝ) : ℂ) ∈ downSet c.tipLog := by
      rw [M.wall.right 1 one_pos]
      have h4 : a.tipLog (τ 1) ∈ upSet c.tipLog ∪ downSet c.tipLog := by
        rw [hcov]
        rintro ⟨t, ht⟩
        exact hD _ _ (eta_of_exp (m := 0) (n := 0) hA.fine hP.new (by rw [deck_zero', deck_zero']; exact ht.symm))
      exact h4.resolve_left (hP.below.1.down hA.fine.line _)
    obtain ⟨w, hw, hw'⟩ := near hR (v := 1) (by norm_num [Side.sign]) hDo h3
    have h5 := h1.subset_right_of_subset_union hU hDo hdis h2 ⟨w, hw, hw'⟩
    exact fun z hz => h5 ⟨z, hz, rfl⟩

theorem mem_frontier_half {q : Sph} (h : q ∈ closure half) (h' : q ∉ half) : q ∈ frontier half :=
  ⟨h, fun hi => h' (interior_subset hi)⟩

/-- **The middle ray crosses the lens in the right region of the last ray.** -/
theorem regions {a b c : PlaneRay} {p : Seed} {θ φ ψ : ℝ} {l : Lens} (hA : Solo a) (hab : Pair p θ φ a b)
    (hac : Pair p θ ψ a c) (hl : l.incident (sheets p θ a.sequence 0) (sheets p θ a.sequence 1))
    (dab : Apart a b) (dac : Apart a c) (dbc : Apart b c) (hbc : Below b.tipLog c.tipLog) :
    twoRegions (l.transit p ψ c.sequence) (l.transit p φ b.sequence) := by
  have hM := middle_of hA hac hl dac
  have hN := middle_of hA hab hl dab
  have K := crossing hA hab hl
  obtain ⟨L, R, hL, hR, hF⟩ := faces hM
  obtain ⟨sL, sR⟩ := sides hA hac hl dac hL hR
  obtain ⟨-, -, hdis, hcov, -⟩ := hac.new.line.sides'
  have hb : ∀ t, b.tipLog t ∈ downSet c.tipLog := fun t => by
    have h4 : b.tipLog t ∈ upSet c.tipLog ∪ downSet c.tipLog := by
      rw [hcov]
      rintro ⟨s, hs⟩
      exact dbc _ _ (eta_of_exp (m := 0) (n := 0) hab.new hac.new (by rw [deck_zero', deck_zero']; exact hs.symm))
    exact h4.resolve_left (hbc.down hab.new.line t)
  have hLsub : points L.dom ⊆ H := by
    obtain ⟨z, -, hz⟩ := hL.chord.2.2.2.1
    rw [hz]; exact (connectedComponentIn_subset _ _).trans sdiff_subset
  have hy : ∀ z ∈ H, pt z ∈ (l.transit p φ b.sequence).trace → l.liftMap z ∈ downSet c.tipLog := fun z hz h => by
    obtain ⟨t, ht⟩ := (trace_iff hA hab hl hz).1 h
    rw [← ht]; exact hb t
  -- one point of the middle crossing
  obtain ⟨z, hz, he⟩ : ∃ z ∈ H, pt z = (l.transit p φ b.sequence).run (1 / 2) := by
    obtain ⟨z, h1, h2⟩ := hN.2.2 ⟨1 / 2, by norm_num, rfl⟩
    exact ⟨z, h1, h2⟩
  have hzt : pt z ∈ (l.transit p φ b.sequence).trace := ⟨1 / 2, by norm_num [unitInterval], he.symm⟩
  have hzd := hy z hz hzt
  have hzL : z ∉ points L.dom := fun h => disjoint_left.1 hdis (sL z h) hzd
  have hzR : z ∈ points R.dom := by
    have h1 : z ∈ H \ (l.transit p ψ c.sequence).finiteTrace := ⟨hz, fun h => by
      have h2 := (trace_iff hA hac hl hz).1 h
      have h3 : l.liftMap z ∈ upSet c.tipLog ∪ downSet c.tipLog := Or.inr hzd
      rw [hcov] at h3; exact h3 h2⟩
    have h2 : connectedComponentIn (H \ (l.transit p ψ c.sequence).finiteTrace) z ∈
        ({points L.dom, points R.dom} : Set (Set ℂ)) := by rw [← hF]; exact ⟨z, h1, rfl⟩
    have h3 := mem_connectedComponentIn h1
    rcases h2 with h2 | h2
    · exact absurd (h2 ▸ h3) hzL
    · exact mem_singleton_iff.1 h2 ▸ h3
  have hst : (l.transit p ψ c.sequence).start = pt 0 := hM.1.1
  have hfi : (l.transit p ψ c.sequence).finish = pole := hM.1.2.1
  refine ⟨⟨hM.2.1, hM.2.2, ?_, ?_⟩, hst, hfi, L, R, hL.chord, hL.side, hR.chord, hR.side,
    fun h => hzL (h ▸ hzR), hF, hL.ends.1, hR.ends.1, hL.ends.2, hR.ends.2, ?_, ⟨z, hzt, hzR⟩⟩
  · rw [hst]
    refine mem_frontier_half (N4_5.pt_mem_closure_half (by simp)) ?_
    rintro ⟨w, hw, h⟩
    have h1 : 0 < w.im := hw
    rw [OnePoint.coe_injective h] at h1; exact lt_irrefl _ h1
  · rw [hfi]
    refine mem_frontier_half N4_5.pole_mem_closure_half ?_
    rintro ⟨w, -, h⟩
    exact OnePoint.coe_ne_infty _ h
  · exact disjoint_left.2 fun w hw hwL => disjoint_left.1 hdis (sL w hwL) (hy w (hLsub hwL) hw)

end IGBlueprint.Lib.N29_14Fin
