import IGBlueprint.Lib.N53_1FinKPas
import IGBlueprint.Lib.N53_1FinKDefs

/-!
# Node 53.1, `HostStep`: the past of a label from the pasts of marks close to it

`near_tr`: the pasts of two labels close to each other differ only near the labels. `Nr`: the clauses of `PastC` up to a small set `V`. `past_lim`: if the flow paths of
the label bound the pasts of marks close to it up to small sets, they bound the past of the label.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N36_2Fin (Once times_of_once near)
open IGBlueprint.Lib.N48_2Fin (Rv exch_pt exch_exch inv_H)

variable {A₀ B : Curve} {x : ℂ}

/-- **The pasts of close labels.** -/
theorem near_tr (R : Rv A₀ B) (hx : x ∈ H) (hO : Once B (-x⁻¹)) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ y ∈ H, dist y x < δ → ∀ p : Sph, p ∉ pt '' ball x ε →
    (exchange p ∈ (B.byLabel (-x⁻¹)).trace ↔ exchange p ∈ (B.byLabel (-y⁻¹)).trace) := by
  have x0 := N43_5Fin.ne_zero_of_H hx
  have hℓ := inv_H hx
  obtain ⟨-, hτ⟩ := R.time hℓ
  set τ := B.firstTime {pt (-x⁻¹)} with hτd
  have hW : IsOpen (exchange ⁻¹' (pt '' ball x ε)) := (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).preimage N17_2Rev.continuous_exchange
  have hm : B.run τ ∈ exchange ⁻¹' (pt '' ball x ε) := by
    rw [hτ, ← exch_pt x0]
    show exchange (exchange (pt x)) ∈ pt '' ball x ε
    rw [exch_exch]; exact ⟨x, mem_ball_self hε, rfl⟩
  obtain ⟨ε', hε', h1⟩ := Metric.eventually_nhds_iff_ball.1 ((N17_2Window.continuous_run B).continuousAt.eventually_mem (hW.mem_nhds hm))
  obtain ⟨O, hOo, hOm, -, h2⟩ := near hℓ (times_of_once hO) hε'
  have h3 : ContinuousAt (fun y : ℂ => -y⁻¹) x := (continuousAt_inv₀ x0).neg
  obtain ⟨δ, hδ, h4⟩ := Metric.eventually_nhds_iff_ball.1 (h3.eventually_mem (hOo.mem_nhds hOm))
  refine ⟨δ, hδ, fun y hy hyx p hp => ?_⟩
  have hy' := inv_H hy
  obtain ⟨ht, hr⟩ := R.time hy'
  have h5 : |B.firstTime {pt (-y⁻¹)} - τ| < ε' := h2 _ (h4 y hyx) _ ⟨⟨ht.1.le, ht.2.le⟩, hr⟩
  rw [abs_lt] at h5
  have key : ∀ t, |t - τ| < ε' → B.run t ≠ exchange p := fun t h e => hp (by
    have := h1 t (by rwa [mem_ball, Real.dist_eq])
    rwa [e, mem_preimage, exch_exch] at this)
  rw [R.tr_eq hℓ, R.tr_eq hy']
  constructor
  · rintro ⟨t, ht', e⟩
    refine ⟨t, ⟨ht'.1, not_lt.1 fun h => key t ?_ e⟩, e⟩
    rw [abs_lt]; constructor <;> linarith [ht'.2]
  · rintro ⟨t, ht', e⟩
    refine ⟨t, ⟨ht'.1, not_lt.1 fun h => key t ?_ e⟩, e⟩
    rw [abs_lt]; constructor <;> linarith [ht'.2]

/-- The frontier is a local notion. -/
theorem frontier_loc {X : Type} [TopologicalSpace X] {a a' U : Set X} {p : X} (hU : IsOpen U) (hp : p ∈ U) (h : ∀ y ∈ U, y ∈ a ↔ y ∈ a') (hf : p ∈ frontier a) :
    p ∈ frontier a' := by
  rw [frontier_eq_closure_inter_closure] at hf ⊢
  constructor
  · refine mem_closure_iff.2 fun O hO hpO => ?_
    obtain ⟨y, hy, hya⟩ := mem_closure_iff.1 hf.1 (O ∩ U) (hO.inter hU) ⟨hpO, hp⟩
    exact ⟨y, hy.1, (h y hy.2).1 hya⟩
  · refine mem_closure_iff.2 fun O hO hpO => ?_
    obtain ⟨y, hy, hya⟩ := mem_closure_iff.1 hf.2 (O ∩ U) (hO.inter hU) ⟨hpO, hp⟩
    exact ⟨y, hy.1, fun h' => hya ((h y hy.2).2 h')⟩

/-- The two paths bound the past `A` up to the set `V`. -/
structure Nr (A : Curve) (β : Side → ℝ → ℂ) (T : Side → ℝ) (V : Set ℂ) : Prop where
  sub : ∀ e, ∀ t ∈ Icc 0 (T e), β e t ∈ V ∨ exchange (pt (β e t)) ∈ A.trace
  rim : ∀ z ∈ H, exchange (pt z) ∈ frontier A.trace → z ∈ V ∨ ∃ e, ∃ t ∈ Icc 0 (T e), z = β e t
  side : ∀ e, ∀ x ∈ e.ray, exchange (realPt x) ∈ A.trace ↔ e.sign * (β e (T e)).re ≤ e.sign * x

/-- **The past of the label.** -/
theorem past_lim (R : Rv A₀ B) (hx : x ∈ H) (hO : Once B (-x⁻¹)) {β : Side → ℝ → ℂ} {T : Side → ℝ} (hT : ∀ e, 0 ≤ T e) (h0 : ∀ e, β e 0 = x)
    (h : ∀ ε > 0, ∃ y ∈ H, dist y x < ε ∧ ∃ V ⊆ ball x ε, ∃ (β' : Side → ℝ → ℂ) (T' : Side → ℝ), (∀ e, β e '' Icc 0 (T e) = β' e '' Icc 0 (T' e)) ∧
      (∀ e, β e (T e) = β' e (T' e)) ∧ Nr (B.byLabel (-y⁻¹)) β' T' V) : PastC (B.byLabel (-x⁻¹)) β T := by
  -- a good mark for each scale
  have key : ∀ ε > 0, ∃ y, ∃ V ⊆ ball x ε, ∃ (β' : Side → ℝ → ℂ) (T' : Side → ℝ), (∀ e, β e '' Icc 0 (T e) = β' e '' Icc 0 (T' e)) ∧ (∀ e, β e (T e) = β' e (T' e)) ∧
      Nr (B.byLabel (-y⁻¹)) β' T' V ∧ ∀ p : Sph, p ∉ pt '' ball x ε → (exchange p ∈ (B.byLabel (-x⁻¹)).trace ↔ exchange p ∈ (B.byLabel (-y⁻¹)).trace) := fun ε hε => by
    obtain ⟨δ, hδ, h1⟩ := near_tr R hx hO hε
    obtain ⟨y, hy, hyx, V, hV, β', T', a1, a2, a3⟩ := h (min ε δ) (lt_min hε hδ)
    exact ⟨y, V, hV.trans (ball_subset_ball (min_le_left _ _)), β', T', a1, a2, a3, h1 y hy (hyx.trans_le (min_le_right _ _))⟩
  have hoff : ∀ {z : ℂ}, z ≠ x → 0 < dist z x / 2 ∧ z ∉ ball x (dist z x / 2) := fun hz => by
    have := dist_pos.2 hz
    exact ⟨half_pos this, fun h => by rw [mem_ball] at h; linarith⟩
  have hpt : ∀ {z : ℂ} {ε : ℝ}, z ∉ ball x ε → pt z ∉ pt '' ball x ε := fun hz ⟨w, hw, e⟩ => hz (OnePoint.coe_injective e ▸ hw)
  refine ⟨fun e t ht => ?_, fun z hz hf => ?_, fun e y hy => ?_⟩
  · by_cases hz : β e t = x
    · obtain ⟨ht', hr⟩ := R.time (inv_H hx)
      rw [hz, exch_pt (N43_5Fin.ne_zero_of_H hx), R.tr_eq (inv_H hx)]
      exact ⟨_, ⟨ht'.1.le, le_rfl⟩, hr⟩
    · obtain ⟨h1, h2⟩ := hoff hz
      obtain ⟨y, V, hV, β', T', a1, a2, a3, a4⟩ := key _ h1
      obtain ⟨t', ht', e'⟩ := (a1 e).le ⟨t, ht, rfl⟩
      rw [a4 _ (hpt h2)]
      rcases a3.sub e t' ht' with h3 | h3
      · rw [e'] at h3; exact absurd (hV h3) h2
      · rwa [e'] at h3
  · by_cases hzx : z = x
    · exact ⟨.left, 0, ⟨le_rfl, hT _⟩, by rw [h0, hzx]⟩
    · obtain ⟨h1, h2⟩ := hoff hzx
      obtain ⟨y, V, hV, β', T', a1, a2, a3, a4⟩ := key _ h1
      have hcl : IsClosed (exchange ⁻¹' (pt '' closedBall x (dist z x / 2))) :=
        ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed.preimage N17_2Rev.continuous_exchange
      have h3 : exchange (pt z) ∈ frontier (B.byLabel (-y⁻¹)).trace := by
        refine frontier_loc hcl.isOpen_compl (fun h3 => ?_) (fun p hp => ?_) hf
        · rw [mem_preimage, exch_exch] at h3
          obtain ⟨w, hw, e⟩ := h3
          rw [OnePoint.coe_injective e, mem_closedBall] at hw
          linarith [dist_pos.2 hzx]
        · have := a4 (exchange p) fun h4 => hp (image_mono ball_subset_closedBall h4)
          rwa [exch_exch] at this
      rcases a3.rim z hz h3 with h4 | ⟨e, t', ht', e'⟩
      · exact absurd (hV h4) h2
      · obtain ⟨t, ht, e2⟩ := (a1 e).ge ⟨t', ht', rfl⟩
        exact ⟨e, t, ht, e'.trans e2.symm⟩
  · have hne : (y : ℂ) ≠ x := fun e' => by
      have h1 : 0 < x.im := hx
      rw [← e', Complex.ofReal_im] at h1; exact lt_irrefl _ h1
    obtain ⟨h1, h2⟩ := hoff hne
    obtain ⟨y', V, hV, β', T', a1, a2, a3, a4⟩ := key _ h1
    have h3 := a4 _ (hpt h2)
    rw [a2 e]
    exact h3.trans (a3.side e y hy)

end IGBlueprint.Lib.N53_1Fin
