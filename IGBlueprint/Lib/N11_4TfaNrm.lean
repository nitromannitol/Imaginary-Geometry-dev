import IGBlueprint.Lib.N11_4TfaLev
import IGBlueprint.Lib.N14_1FinTrcRfi

/-! # Node 11.4, the third gate: the levels as norms

`rad J p`: the distance from the end, read towards the end. `mem_lev`: `lev J a` is `rad < exp (a L)` without the far end. `cap J a`: the closed levels.
`gap`: pairs of different points in a closed set have a distance bounded below. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tfa
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg

variable (J : Junction)

/-- The distance from the end, read towards the end. -/
def rad (p : Sph) : ℝ := ‖value (J.e.turn p)‖

theorem turn_turn (e : End) (p : Sph) : e.turn (e.turn p) = p := by
  cases e
  · rfl
  · exact N3_2.exchange_exchange p

theorem turn_inj (e : End) : Function.Injective e.turn := fun p q h => by rw [← turn_turn e p, h, turn_turn]

theorem turn_pole_iff {p : Sph} : J.e.turn p = pole ↔ p = farPt J :=
  ⟨fun h => by rw [farPt, ← h, turn_turn], fun h => by rw [h, farPt, turn_turn]⟩

theorem turn_pt {p : Sph} (hp : p ≠ farPt J) : J.e.turn p = pt (value (J.e.turn p)) := by
  have h : J.e.turn p ≠ pole := fun h => hp ((turn_pole_iff J).1 h)
  generalize J.e.turn p = q at h
  induction q using OnePoint.rec with
  | infty => exact absurd rfl h
  | coe z => rfl

theorem rad_cont : ContinuousOn (rad J) {p | p ≠ farPt J} :=
  (N14_1FinTrc.value_cont.comp (N11_4Rfl.turn_cont J.e).continuousOn fun p (hp : p ≠ farPt J) h => hp ((turn_pole_iff J).1 h)).norm

theorem mem_near {d : ℝ} {p : Sph} : p ∈ J.e.near d ↔ p ≠ farPt J ∧ rad J p < Real.exp (-d) := by
  show low (-d) (J.e.turn p) ↔ _
  rw [Ne, ← turn_pole_iff, rad]
  generalize J.e.turn p = q
  induction q using OnePoint.rec with
  | infty => exact ⟨fun h => h.elim (fun h => absurd h (OnePoint.infty_ne_coe 0)) fun h => absurd rfl h.1, fun h => absurd rfl h.1⟩
  | coe z =>
    by_cases hz : z = 0
    · subst hz
      exact ⟨fun _ => ⟨OnePoint.coe_ne_infty _, by show ‖(0 : ℂ)‖ < _; rw [norm_zero]; exact Real.exp_pos _⟩, fun _ => Or.inl rfl⟩
    · refine ⟨fun h => ⟨OnePoint.coe_ne_infty _, ?_⟩, fun h => Or.inr ⟨OnePoint.coe_ne_infty _, ?_⟩⟩
      · rcases h with h | h
        · exact absurd (OnePoint.coe_injective h) hz
        · exact (Real.log_lt_iff_lt_exp (norm_pos_iff.2 hz)).1 h.2
      · exact (Real.log_lt_iff_lt_exp (norm_pos_iff.2 hz)).2 h.2

theorem mem_lev {a : ℝ} {p : Sph} : p ∈ lev J a ↔ p ≠ farPt J ∧ rad J p < Real.exp (a * J.L) := by
  unfold lev; rw [mem_near, neg_neg]

/-- The closed levels. -/
def cap (a : ℝ) : Set Sph := {p | p ≠ farPt J ∧ rad J p ≤ Real.exp (a * J.L)}

theorem lev_cap (a : ℝ) : lev J a ⊆ cap J a := fun _ h => ⟨((mem_lev J).1 h).1, ((mem_lev J).1 h).2.le⟩

theorem lev_open (a : ℝ) : IsOpen (lev J a) := N10_9Fin.isOpen_near _ _

variable {J}

theorem lev_mono (hL : 0 < J.L) {a b : ℝ} (h : a ≤ b) : lev J a ⊆ lev J b := fun _ hp =>
  (mem_lev J).2 ⟨((mem_lev J).1 hp).1, ((mem_lev J).1 hp).2.trans_le (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h hL.le))⟩

theorem cap_lev (hL : 0 < J.L) {a b : ℝ} (h : a < b) : cap J a ⊆ lev J b := fun _ hp =>
  (mem_lev J).2 ⟨hp.1, hp.2.trans_lt (Real.exp_lt_exp.2 (mul_lt_mul_of_pos_right h hL))⟩

theorem cap_far (a : ℝ) : farPt J ∉ cap J a := fun h => h.1 rfl

theorem not_lev {a : ℝ} {p : Sph} (h : p ∉ lev J a) (hp : p ≠ farPt J) : Real.exp (a * J.L) ≤ rad J p :=
  not_lt.1 fun k => h ((mem_lev J).2 ⟨hp, k⟩)

variable (J)

theorem cap_closed (a : ℝ) : IsClosed (cap J a) := by
  have h : cap J a = J.e.turn ⁻¹' (pt '' Metric.closedBall 0 (Real.exp (a * J.L))) := by
    ext p
    constructor
    · intro h
      exact ⟨_, by rw [mem_closedBall_zero_iff]; exact h.2, (turn_pt J h.1).symm⟩
    · rintro ⟨z, hz, h⟩
      refine ⟨fun k => ?_, ?_⟩
      · rw [(turn_pole_iff J).2 k] at h
        exact OnePoint.coe_ne_infty _ h
      · show ‖value (J.e.turn p)‖ ≤ _
        rw [← h]; exact mem_closedBall_zero_iff.1 hz
  rw [h]
  exact ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed.preimage (N11_4Rfl.turn_cont J.e)

theorem high_iff {h : ℝ} {p : Sph} : high h (J.e.turn p) ↔ p = farPt J ∨ Real.exp h < rad J p := by
  rw [← turn_pole_iff, rad]
  generalize J.e.turn p = q
  induction q using OnePoint.rec with
  | infty => exact ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl⟩
  | coe z =>
    have hp : (pt z : Sph) ≠ pole := OnePoint.coe_ne_infty _
    by_cases hz : z = 0
    · subst hz
      refine ⟨fun k => ?_, fun k => ?_⟩
      · exact absurd rfl (k.resolve_left hp).1
      · have h2 : Real.exp h < ‖(0 : ℂ)‖ := k.resolve_left hp
        rw [norm_zero] at h2
        exact absurd h2 (not_lt.2 (Real.exp_pos _).le)
    · have h0 : (pt z : Sph) ≠ pt 0 := fun h => hz (OnePoint.coe_injective h)
      refine ⟨fun h => Or.inr ?_, fun h => Or.inr ⟨h0, ?_⟩⟩
      · exact (Real.lt_log_iff_exp_lt (norm_pos_iff.2 hz)).1 (h.resolve_left hp).2
      · exact (Real.lt_log_iff_exp_lt (norm_pos_iff.2 hz)).2 (h.resolve_left hp)

theorem mem_level {a : ℝ} {p : Sph} : p ∈ extendedLevel J.e (-(a * J.L)) ↔ p ≠ farPt J ∧ rad J p = Real.exp (a * J.L) := by
  have h : p ∈ extendedLevel J.e (-(a * J.L)) ↔ ¬ high (a * J.L) (J.e.turn p) ∧ ¬ low (a * J.L) (J.e.turn p) := by
    show ¬ high (J.e.sign * -(a * J.L)) p ∧ ¬ low (J.e.sign * -(a * J.L)) p ↔ _
    cases J.e
    · simp only [End.sign, neg_mul_neg, one_mul]; rfl
    · simp only [End.sign, one_mul]
      rw [show End.top.turn p = exchange p from rfl, N10_8Fin.high_exch, N10_8Fin.low_exch, and_comm]
  have h2 : low (a * J.L) (J.e.turn p) ↔ p ∈ lev J a := by unfold lev End.near; rw [mem_ofPred_eq, neg_neg]
  rw [h, h2, high_iff, mem_lev]
  constructor
  · rintro ⟨h1, h3⟩
    push Not at h1 h3
    exact ⟨h1.1, le_antisymm h1.2 (h3 h1.1)⟩
  · rintro ⟨h1, h3⟩
    exact ⟨fun k => k.elim h1 fun k => k.ne' h3, fun k => k.2.ne h3⟩

/-- Distances read towards the end are continuous off the far end. -/
theorem rdist_cont : ContinuousOn (fun z : Sph × Sph => rdist J z.1 z.2) {z | z.1 ≠ farPt J ∧ z.2 ≠ farPt J} := by
  have h : ContinuousOn (fun p => value (J.e.turn p)) {p | p ≠ farPt J} :=
    N14_1FinTrc.value_cont.comp (N11_4Rfl.turn_cont J.e).continuousOn fun p (hp : p ≠ farPt J) h => hp ((turn_pole_iff J).1 h)
  exact ((h.comp continuousOn_fst fun z hz => hz.1).sub (h.comp continuousOn_snd fun z hz => hz.2)).norm

theorem rdist_pos {p q : Sph} (hp : p ≠ farPt J) (hq : q ≠ farPt J) (h : p ≠ q) : 0 < rdist J p q := by
  refine norm_pos_iff.2 (sub_ne_zero.2 fun k => h (turn_inj J.e ?_))
  rw [turn_pt J hp, turn_pt J hq, k]

/-- **Pairs of different points in a closed set have a distance bounded below.** -/
theorem gap {C : Set (Sph × Sph)} (hC : IsClosed C) (h : ∀ z ∈ C, z.1 ≠ farPt J ∧ z.2 ≠ farPt J ∧ z.1 ≠ z.2) :
    ∃ δ > 0, ∀ p q, (p, q) ∈ C → δ ≤ rdist J p q := by
  rcases C.eq_empty_or_nonempty with rfl | hn
  · exact ⟨1, one_pos, fun _ _ h => h.elim⟩
  · obtain ⟨z, hz, hm⟩ := hC.isCompact.exists_isMinOn hn ((rdist_cont J).mono fun z hz => ⟨(h z hz).1, (h z hz).2.1⟩)
    exact ⟨_, rdist_pos J (h z hz).1 (h z hz).2.1 (h z hz).2.2, fun p q hp => hm hp⟩

theorem gap_prod {A B : Set Sph} (hA : IsClosed A) (hB : IsClosed B) (fA : farPt J ∉ A) (fB : farPt J ∉ B) (h : Disjoint A B) :
    ∃ δ > 0, ∀ p ∈ A, ∀ q ∈ B, δ ≤ rdist J p q := by
  obtain ⟨δ, hδ, k⟩ := gap J (hA.prod hB) fun z hz => ⟨fun e => fA (e ▸ hz.1), fun e => fB (e ▸ hz.2), fun e => disjoint_left.1 h hz.1 (e ▸ hz.2)⟩
  exact ⟨δ, hδ, fun p hp q hq => k p q ⟨hp, hq⟩⟩

end IGBlueprint.Lib.N11_4Tfa
