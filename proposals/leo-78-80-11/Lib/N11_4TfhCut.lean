import IGBlueprint.Lib.N11_4AwgSid
import IGBlueprint.Lib.N11_4TfaDefs

/-! # Node 11.4, the third gate, room for a gate: the core and what the gate keeps off

`net_fn`: test functions of bounded energy which tell any set in a disc from what is farther than `η` from it. `core_fn`: the same for the core of two
flanks. `cl_lev`, `core_cl`, `front_facts`: levels. `tri_of`: no small disc meets both places of the central arcs. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric

namespace IGBlueprint.Lib.N11_4Tfh

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Tfa
open IGBlueprint.Lib.N11_4F (turnHomeo)
open IGBlueprint.Lib.N14_1FinTrcFwd (Tfn)
open IGBlueprint.Lib.N9_3Fin (ext)
open IGBlueprint.Lib.N11_4Awg (turn_turn Tri)

/-- **Finitely many test functions tell every set in a disc from its surroundings.** -/
theorem net_fn (R : ℝ) {η : ℝ} (hη : 0 < η) : ∃ E : ℝ, ∀ S : Set ℂ, S ⊆ closedBall 0 R →
    ∃ u : ℂ → ℝ, Tfn u E ∧ (∀ z ∈ S, u z = 1) ∧ ∀ z, (∀ s ∈ S, η ≤ ‖z - s‖) → u z = 0 := by
  obtain ⟨N, -, hNf, hN⟩ := finite_approx_of_totallyBounded (isCompact_closedBall (0 : ℂ) R).totallyBounded (η / 4) (by linarith)
  have hfin : Finite (Set.powerset N) := hNf.finite_subsets
  have h1 : ∀ T : Set.powerset N, ∃ (u : ℂ → ℝ) (E : ℝ), Tfn u E ∧ (∀ z ∈ ⋃ x ∈ (T : Set ℂ), closedBall x (η / 4), u z = 1) ∧
      ∀ z, z ∉ ⋃ x ∈ (T : Set ℂ), ball x (η / 2) → u z = 0 := fun T => by
    obtain ⟨u, E, h1, h2, h3, -⟩ := N14_1FinTrcCor.smooth_cut
      (K := ⋃ x ∈ (T : Set ℂ), closedBall x (η / 4)) (V := ⋃ x ∈ (T : Set ℂ), ball x (η / 2))
      ((hNf.subset T.2).isCompact_biUnion fun x _ => isCompact_closedBall _ _) (isOpen_biUnion fun x _ => isOpen_ball)
      (iUnion₂_mono fun x _ => closedBall_subset_ball (by linarith))
    exact ⟨u, E, h1, h2, h3⟩
  choose u E hu h2 h3 using h1
  obtain ⟨M, -, hM⟩ : ∃ c : ℝ, 1 ≤ c ∧ ∀ i, E i ≤ c := by
    cases isEmpty_or_nonempty (Set.powerset N)
    · exact ⟨1, le_rfl, fun i => isEmptyElim i⟩
    · obtain ⟨i, hi⟩ := Finite.exists_max E
      exact ⟨max 1 (E i), le_max_left _ _, fun j => (hi j).trans (le_max_right _ _)⟩
  refine ⟨M, fun S hS => ?_⟩
  set T : Set.powerset N := ⟨{x ∈ N | ∃ s ∈ S, ‖s - x‖ ≤ η / 4}, fun x hx => hx.1⟩ with hT
  refine ⟨u T, ⟨(hu T).smooth, (hu T).supp, (hu T).cost.trans (hM T)⟩, fun z hz => h2 T z ?_, fun z hz => h3 T z fun h => ?_⟩
  · obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 (hN (hS hz))
    have h4 := (mem_ball_iff_norm.1 hzx).le
    exact mem_iUnion₂.2 ⟨x, ⟨hx, z, hz, h4⟩, mem_closedBall_iff_norm.2 h4⟩
  · obtain ⟨x, ⟨-, s, hs, h4⟩, h5⟩ := mem_iUnion₂.1 h
    have h6 := hz s hs
    have h7 := mem_ball_iff_norm.1 h5
    have h8 : ‖z - s‖ ≤ ‖z - x‖ + ‖s - x‖ := by
      rw [show z - s = (z - x) - (s - x) by ring]; exact norm_sub_le _ _
    linarith

variable {J : Junction} {N : Set Sph} {Q : Side → Set Sph} {ε : ℝ} {g : Side → Curve}

/-! ### Levels -/

theorem lev_mono (hL : 0 < J.L) {a b : ℝ} (h : a ≤ b) : lev J a ⊆ lev J b :=
  N11_4Rdn.near_mono (neg_le_neg (mul_le_mul_of_nonneg_right h hL.le))

theorem lev_pt {a : ℝ} {z : ℂ} : J.e.turn (pt z) ∈ lev J a ↔ ‖z‖ < Real.exp (a * J.L) := N11_4Avg.turn_near

theorem cl_lev {a : ℝ} {p : Sph} (h : p ∈ closure (lev J a)) : ∃ z : ℂ, J.e.turn p = pt z ∧ ‖z‖ ≤ Real.exp (a * J.L) := by
  have hc : IsClosed ((J.e.turn) ⁻¹' (pt '' closedBall (0 : ℂ) (Real.exp (a * J.L)))) :=
    ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed.preimage (turnHomeo J.e).continuous
  have h1 : lev J a ⊆ (J.e.turn) ⁻¹' (pt '' closedBall (0 : ℂ) (Real.exp (a * J.L))) := fun q hq => by
    show J.e.turn q ∈ pt '' closedBall (0 : ℂ) (Real.exp (a * J.L))
    obtain ⟨r, hr⟩ : ∃ r, J.e.turn q = r := ⟨_, rfl⟩
    have e : q = J.e.turn r := by rw [← hr, turn_turn]
    rw [hr]
    induction r using OnePoint.rec with
    | infty =>
      have hq : low (-(-(a * J.L))) (J.e.turn q) := hq
      rw [hr] at hq
      rcases hq with h | h
      · exact absurd h (OnePoint.infty_ne_coe _)
      · exact absurd rfl h.1
    | coe z =>
      rw [e] at hq
      exact ⟨z, mem_closedBall_zero_iff.2 (lev_pt.1 hq).le, rfl⟩
  obtain ⟨z, hz, e⟩ := closure_minimal h1 hc h
  exact ⟨z, e.symm, mem_closedBall_zero_iff.1 hz⟩

/-- What holds before a time holds in the limit. -/
theorem before_cl {c : Curve} {S : Set Sph} (h0 : c.run 0 ∈ S) {u : ℝ} (hu : u ∈ unitInterval) (h : ∀ v ∈ Ico 0 u, c.run v ∈ S) : c.run u ∈ closure S := by
  rcases hu.1.eq_or_lt with rfl | h1
  · exact subset_closure h0
  have h2 : ContinuousWithinAt c.run (Ico 0 u) u := ((N11_3Fin.run_cont c) u hu).mono fun v hv => ⟨hv.1, hv.2.le.trans hu.2⟩
  have h3 : u ∈ closure (Ico (0 : ℝ) u) := by rw [closure_Ico h1.ne]; exact ⟨h1.le, le_rfl⟩
  exact h2.mem_closure h3 h

theorem start_lev (hL : 0 < J.L) (hF : Fat J N Q) (hg : Flk J N Q ε g) (t : Side) {a : ℝ} (ha : 5 ≤ a) : (g t).run 0 ∈ lev J a := by
  have e : (g t).run 0 = endPt J := hg.start t
  rw [e]; exact lev_mono hL ha (hF.near hF.base)

theorem core_cl (hL : 0 < J.L) (hF : Fat J N Q) (hg : Flk J N Q ε g) : core J N g ⊆ closure (lev J 8) := by
  rintro p (hp | hp)
  · exact subset_closure (lev_mono hL (by norm_num) (hF.near hp))
  · obtain ⟨t, u, hu, rfl, h⟩ := mem_iUnion.1 hp
    exact before_cl (start_lev hL hF hg t (by norm_num)) hu h

/-- A point of a front lies on the central arc, off the fixed set, and below the level `11L`. -/
theorem front_facts (hL : 0 < J.L) (hF : Fat J N Q) (hg : Flk J N Q ε g) {t : Side} {p : Sph} (hp : p ∈ front J (g t)) :
    p ∈ Q t ∧ p ∉ N ∧ p ∈ closure (lev J 11) := by
  obtain ⟨u, hu, rfl, h1, v, hv, h2⟩ := hp
  obtain ⟨h3, h4⟩ := hg.late t v ⟨hv.1, hv.2.trans hu.2⟩ u hu hv.2 h2
  exact ⟨h3, fun h => h4 (lev_mono hL (by norm_num) (hF.near h)), before_cl (start_lev hL hF hg t (by norm_num)) hu h1⟩

theorem off_N (hL : 0 < J.L) (hF : Fat J N Q) (hε : 0 < ε) {p : Sph} (hp : p ∈ off J N ε g) : p ∉ N := fun h => by
  rcases hp with h1 | ⟨η, hη, h1⟩
  · exact h1 (subset_closure (lev_mono hL (by norm_num) (hF.near h)))
  · have := h1 p (Or.inl h)
    unfold rdist at this
    rw [sub_self, norm_zero] at this
    linarith

/-- **One bound of the energy** for all pairs of flanks. -/
theorem core_fn (hL : 0 < J.L) (hε : 0 < ε) (hF : Fat J N Q) : ∃ E : ℝ, ∀ g : Side → Curve, Flk J N Q ε g → ∃ u : ℂ → ℝ, Tfn u E ∧
    (∀ p ∈ core J N g, ext u (J.e.turn p) = 1) ∧ ∀ p ∈ off J N ε g, ext u (J.e.turn p) = 0 := by
  have hgap : 0 < Real.exp (11 * J.L) - Real.exp (8 * J.L) := sub_pos.2 (Real.exp_lt_exp.2 (by linarith))
  obtain ⟨E, hE⟩ := net_fn (Real.exp (8 * J.L)) (lt_min hε hgap)
  refine ⟨E, fun g hg => ?_⟩
  obtain ⟨u, hu, h1, h0⟩ := hE {z | pt z ∈ J.e.turn '' core J N g} (by
    rintro z ⟨p, hp, e⟩
    obtain ⟨w, e1, hw⟩ := cl_lev (core_cl hL hF hg hp)
    rw [e] at e1
    rw [show z = w from OnePoint.coe_injective e1]
    exact mem_closedBall_zero_iff.2 hw)
  refine ⟨u, hu, fun p hp => ?_, fun p hp => ?_⟩
  · obtain ⟨w, e1, -⟩ := cl_lev (core_cl hL hF hg hp)
    rw [e1]; exact h1 w ⟨p, hp, e1⟩
  · obtain ⟨r, hr⟩ : ∃ r, J.e.turn p = r := ⟨_, rfl⟩
    have e : p = J.e.turn r := by rw [← hr, turn_turn]
    rw [hr]
    induction r using OnePoint.rec with
    | infty => rfl
    | coe z =>
      refine h0 z ?_
      rintro s ⟨q, hq, es⟩
      rcases hp with hp | ⟨η, hη, hp⟩
      · obtain ⟨w, e1, hw⟩ := cl_lev (core_cl hL hF hg hq)
        rw [es] at e1
        rw [show s = w from OnePoint.coe_injective e1]
        have h2 : Real.exp (11 * J.L) ≤ ‖z‖ := by
          by_contra h
          exact hp (subset_closure (e ▸ lev_pt.2 (not_le.1 h)))
        refine (min_le_right _ _).trans ?_
        have := norm_sub_norm_le z w
        linarith
      · have h2 : η ≤ ‖value (J.e.turn p) - value (J.e.turn q)‖ := hp q hq
        rw [hr, es] at h2
        exact (min_le_left _ _).trans (hη.le.trans h2)

/-- No small disc meets both places. -/
theorem tri_of (hF : Fat J N Q) (R : ℝ) {s t : Side} (hst : Disjoint (Q s) (Q t)) : ∃ η > (0 : ℝ), ∀ w : ℂ, ‖w‖ ≤ R →
    Tri (J.e.turn ⁻¹' Q s) (J.e.turn ⁻¹' Q t) ∅ η w := by
  have hc : ∀ t, IsClosed (J.e.turn ⁻¹' Q t) := fun t => (hF.qClosed t).preimage (turnHomeo J.e).continuous
  set G : Bool → Set ℂ := fun b => if b then {z | pt z ∉ J.e.turn ⁻¹' Q s} else {z | pt z ∉ J.e.turn ⁻¹' Q t} with hG
  have hGo : ∀ i, IsOpen (G i) := fun i => by
    cases i
    · exact (hc t).isOpen_compl.preimage OnePoint.continuous_coe
    · exact (hc s).isOpen_compl.preimage OnePoint.continuous_coe
  obtain ⟨η, hη, h⟩ := lebesgue_number_lemma_of_metric (isCompact_closedBall (0 : ℂ) R) hGo fun w _ => by
    by_cases h1 : pt w ∈ J.e.turn ⁻¹' Q s
    · exact mem_iUnion.2 ⟨false, fun h2 => disjoint_left.1 hst h1 h2⟩
    · exact mem_iUnion.2 ⟨true, h1⟩
  refine ⟨η, hη, fun w hw => ?_⟩
  obtain ⟨i, hi⟩ := h w (mem_closedBall_zero_iff.2 hw)
  have hb : ∀ z : ℂ, ‖z - w‖ < η → z ∈ G i := fun z hz => hi (mem_ball_iff_norm.2 hz)
  cases i
  · exact Or.inr (Or.inr hb)
  · exact Or.inr (Or.inl hb)

end IGBlueprint.Lib.N11_4Tfh
