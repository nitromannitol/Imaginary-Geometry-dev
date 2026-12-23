import IGBlueprint.Lib.N44_1FinSub
import IGBlueprint.Lib.N7_1Curve
import IGBlueprint.Lib.N17_2Ends

/-!
# Node 44.1: the exchanged arms give the reversed curve

In the disc the exchange is `w ↦ -w`. So the side of the opening of the exchanged arms of `z j` is, in the first picture, the
component of the point `1` in the complement of the arms, and the side of the opening of the arms is the component of `-1`.
For each `j` these two components are disjoint or equal (`dicho`). No plane topology is used to exclude the second case: if it
holds for one `j`, it holds for all later seeds of both orders, and the two orders agree there (`late_seed`); so some seed near the
pole has an exchanged seed near the pole, which is false (`no_same`). Hence the orders are opposite, and `raw_eq` applies.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N44_1Fin

namespace Cod

open IGBlueprint

/-! ### The exchange in the disc -/

theorem cayley_exchange (p : Sph) : cayley (exchange p) = -cayley p := by
  induction p using OnePoint.rec with
  | infty =>
    show cayley (exchange pole) = -cayley pole
    rw [N17_2Ends.exchange_pole]
    show (0 - Complex.I) / (0 + Complex.I) = -1
    rw [zero_sub, zero_add, neg_div, div_self Complex.I_ne_zero]
  | coe v =>
    show cayley (exchange (pt v)) = -cayley (pt v)
    by_cases hv : v = 0
    · subst hv
      rw [N17_2Ends.exchange_pt_zero]
      show (1 : ℂ) = -((0 - Complex.I) / (0 + Complex.I))
      rw [zero_sub, zero_add, neg_div, div_self Complex.I_ne_zero, neg_neg]
    · rw [N6_3.exchange_pt hv]
      show (-v⁻¹ - Complex.I) / (-v⁻¹ + Complex.I) = -((v - Complex.I) / (v + Complex.I))
      rw [← mul_div_mul_left _ _ (neg_ne_zero.2 (mul_ne_zero Complex.I_ne_zero hv)), ← neg_div]
      congr 1
      · field_simp
        linear_combination v * Complex.I_sq
      · field_simp
        linear_combination (-v) * Complex.I_sq

theorem mem_ext_map (c : Curve) {u : ℂ} (h : u ∈ ext (c.map exchange)) : -u ∈ ext c := by
  rcases h with ⟨p, hp, rfl⟩ | ⟨r, hr, rfl⟩
  · rw [N7_1C.trace_map c N17_2Rev.continuous_exchange] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact Or.inl ⟨q, hq, by rw [cayley_exchange, neg_neg]⟩
  · refine Or.inr ⟨r, hr, ?_⟩
    show r * cayley c.finish = -(r * cayley (c.map exchange).finish)
    rw [N6_3Fin.map_finish_of N17_2Rev.continuous_exchange, cayley_exchange, mul_neg, neg_neg]

theorem mem_ext_map_iff (c : Curve) (u : ℂ) : u ∈ ext (c.map exchange) ↔ -u ∈ ext c := by
  refine ⟨mem_ext_map c, fun h => ?_⟩
  rcases h with ⟨q, hq, h⟩ | ⟨r, hr, h⟩
  · refine Or.inl ⟨exchange q, ?_, by rw [cayley_exchange, h, neg_neg]⟩
    rw [N7_1C.trace_map c N17_2Rev.continuous_exchange]
    exact ⟨q, hq, rfl⟩
  · refine Or.inr ⟨r, hr, ?_⟩
    show r * cayley (c.map exchange).finish = u
    rw [N6_3Fin.map_finish_of N17_2Rev.continuous_exchange, cayley_exchange, mul_neg]
    exact neg_eq_iff_eq_neg.2 h

/-- The complement of the prolonged arms in the disc of radius two. -/
def room (l r : Curve) : Set ℂ := Metric.ball (0 : ℂ) 2 \ (ext l ∪ ext r)

theorem room_map (l r : Curve) (u : ℂ) : u ∈ room (r.map exchange) (l.map exchange) ↔ -u ∈ room l r := by
  unfold room
  rw [Set.mem_sdiff, Set.mem_sdiff, mem_union, mem_union, mem_ext_map_iff, mem_ext_map_iff, or_comm, mem_ball_zero_iff, mem_ball_zero_iff,
    norm_neg]

/-- **The opening of the exchanged arms** is the component of `1`. -/
theorem early_map (l r : Curve) (u : ℂ) : u ∈ early (r.map exchange) (l.map exchange) ↔ -u ∈ connectedComponentIn (room l r) 1 := by
  constructor
  · intro h
    have h1 : (-1 : ℂ) ∈ room (r.map exchange) (l.map exchange) := connectedComponentIn_nonempty_iff.1 ⟨u, h⟩
    refine (isPreconnected_connectedComponentIn.image Neg.neg continuous_neg.continuousOn).subset_connectedComponentIn
      ⟨-1, mem_connectedComponentIn h1, neg_neg 1⟩ ?_ ⟨u, h, rfl⟩
    rintro _ ⟨v, hv, rfl⟩
    exact (room_map l r v).1 (connectedComponentIn_subset _ _ hv)
  · intro h
    have h1 : (1 : ℂ) ∈ room l r := connectedComponentIn_nonempty_iff.1 ⟨_, h⟩
    refine (isPreconnected_connectedComponentIn.image Neg.neg continuous_neg.continuousOn).subset_connectedComponentIn
      ⟨1, mem_connectedComponentIn h1, rfl⟩ ?_ ⟨-u, h, neg_neg u⟩
    rintro _ ⟨v, hv, rfl⟩
    refine (room_map l r (-v)).2 ?_
    rw [neg_neg]
    exact connectedComponentIn_subset _ _ hv

/-- **The two sides are disjoint or equal.** -/
theorem dicho {z z' : SeedList} {a a' : Side → ℕ → Curve} (hz : ∀ i, z i ∈ H) (hz' : ∀ i, z' i ∈ H) (h1 : ∀ i, z' i = -(z i)⁻¹)
    (h2 : ∀ s i, a' s i = (a s.opp i).map exchange) (j : ℕ) :
    (∀ i, ¬(before z a i j ∧ before z' a' i j)) ∨ ∀ i, before z a i j ↔ before z' a' i j := by
  have e1 : ∀ i, before z a i j ↔ cayley (pt (z i)) ∈ connectedComponentIn (room (a .left j) (a .right j)) (-1) := fun i =>
    ⟨fun h => h.2, fun h => ⟨⟨_, hz i, rfl⟩, h⟩⟩
  have e2 : ∀ i, before z' a' i j ↔ cayley (pt (z i)) ∈ connectedComponentIn (room (a .left j) (a .right j)) 1 := fun i => by
    have h3 : before z' a' i j ↔ cayley (pt (z' i)) ∈ early (a' .left j) (a' .right j) :=
      ⟨fun h => h.2, fun h => ⟨⟨_, hz' i, rfl⟩, h⟩⟩
    rw [h3, h2, h2, h1, ← N6_3.exchange_pt (ne_zero_of_H (hz i)), cayley_exchange]
    exact (early_map _ _ _).trans (by rw [neg_neg]; exact Iff.rfl)
  by_cases h : ∃ i, before z a i j ∧ before z' a' i j
  · obtain ⟨i, h3, h4⟩ := h
    have h5 := (connectedComponentIn_eq ((e1 i).1 h3)).trans (connectedComponentIn_eq ((e2 i).1 h4)).symm
    exact Or.inr fun k => by rw [e1, e2, h5]
  · exact Or.inl fun i hi => h ⟨i, hi⟩

/-! ### Two orders which are disjoint or equal below each seed -/

section Orders

variable {t t' : ℕ → ℝ}

/-- The two orders agree below `j`. -/
def Same (t t' : ℕ → ℝ) (j : ℕ) : Prop := ∀ i, t i < t j ↔ t' i < t' j

theorem Same.up (hd : ∀ j, (∀ i, ¬(t i < t j ∧ t' i < t' j)) ∨ Same t t' j) (hi : Function.Injective t)
    (hi' : Function.Injective t') {j k : ℕ} (h : Same t t' j) (hk : t j < t k ∨ t' j < t' k) : Same t t' k := by
  refine (hd k).resolve_left fun h1 => ?_
  have hjk : j ≠ k := by rintro rfl; rcases hk with hk | hk <;> exact lt_irrefl _ hk
  rcases hk with hk | hk
  · have h2 := (not_lt.1 fun h' => h1 j ⟨hk, h'⟩).lt_of_ne fun e => hjk (hi' e).symm
    exact lt_asymm hk ((h k).2 h2)
  · have h2 := (not_lt.1 fun h' => h1 j ⟨h', hk⟩).lt_of_ne fun e => hjk (hi e).symm
    exact lt_asymm hk ((h k).1 h2)

/-- **A late seed of both orders.** -/
theorem late_seed (hd : ∀ j, (∀ i, ¬(t i < t j ∧ t' i < t' j)) ∨ Same t t' j) (hi : Function.Injective t) (hi' : Function.Injective t')
    (hT : ∀ i, t i < 1) (hT' : ∀ i, t' i < 1) (hu : ∀ x < (1 : ℝ), ∃ i, x < t i) (hu' : ∀ x < (1 : ℝ), ∃ i, x < t' i)
    {j : ℕ} (h : Same t t' j) {x : ℝ} (hx : x < 1) : ∃ k, x < t k ∧ x < t' k := by
  obtain ⟨m, hm⟩ := hu' (max x (t' j)) (max_lt hx (hT' j))
  have h1 : Same t t' m := h.up hd hi hi' (Or.inr ((le_max_right _ _).trans_lt hm))
  obtain ⟨k, hk⟩ := hu (max x (t m)) (max_lt hx (hT m))
  have h2 : t m < t k := (le_max_right _ _).trans_lt hk
  have h3 : Same t t' k := h1.up hd hi hi' (Or.inl h2)
  exact ⟨k, (le_max_left _ _).trans_lt hk, ((le_max_left _ _).trans_lt hm).trans ((h3 m).1 h2)⟩

theorem opposite (hd : ∀ j, ∀ i, ¬(t i < t j ∧ t' i < t' j)) (hi : Function.Injective t) (hi' : Function.Injective t') (i j : ℕ) :
    t i < t j ↔ t' j < t' i := by
  constructor <;> intro h
  · exact (not_lt.1 fun h' => hd j i ⟨h, h'⟩).lt_of_ne fun e => by rw [hi' e] at h; exact lt_irrefl _ h
  · exact (not_lt.1 fun h' => hd i j ⟨h', h⟩).lt_of_ne fun e => by rw [hi e] at h; exact lt_irrefl _ h

end Orders

/-- **The orders do not agree**: near the end, a seed and its exchange would both be near the pole. -/
theorem no_same {c c' : Curve} (hc : c.finish = pole) (hc' : c'.finish = pole)
    (h : ∀ x < (1 : ℝ), ∃ s s' : ℝ, (x < s ∧ s ≤ 1) ∧ (x < s' ∧ s' ≤ 1) ∧ c.run s = exchange (c'.run s')) : False := by
  obtain ⟨A, B, hA, hB, hpA, hpB, hAB⟩ := t2_separation (show pole ≠ exchange pole by
    rw [N17_2Ends.exchange_pole]; exact OnePoint.infty_ne_coe _)
  have h1 : ∀ᶠ s in 𝓝 (1 : ℝ), c.run s ∈ A :=
    (N17_2Window.continuous_run c).continuousAt.eventually_mem (hA.mem_nhds (by rw [show c.run 1 = pole from hc]; exact hpA))
  have h2 : ∀ᶠ s in 𝓝 (1 : ℝ), exchange (c'.run s) ∈ B :=
    (N17_2Rev.continuous_exchange.comp (N17_2Window.continuous_run c')).continuousAt.eventually_mem
      (hB.mem_nhds (by show exchange (c'.run 1) ∈ B; rw [show c'.run 1 = pole from hc']; exact hpB))
  obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff.1 (h1.and h2)
  obtain ⟨s, s', ⟨h4, h5⟩, ⟨h6, h7⟩, h8⟩ := h (1 - ε) (by linarith)
  have h9 := (h3 (y := s) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)).1
  have h10 := (h3 (y := s') (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)).2
  rw [h8] at h9
  exact disjoint_left.1 hAB h9 h10

end Cod

open Cod

/-- **The exchanged arms give the reversed curve.** -/
theorem turnStep : TurnStep := by
  intro z a c z' a' c' L F L' F' h1 h2
  have hzH : ∀ i, z i ∈ H := fun i => L.seeds.1.1 ⟨i, rfl⟩
  have hzH' : ∀ i, z' i ∈ H := fun i => L'.seeds.1.1 ⟨i, rfl⟩
  have hex : ∀ i, exchange (pt (z' i)) = pt (z i) := fun i => by
    rw [N6_3.exchange_pt (ne_zero_of_H (hzH' i)), h1, inv_neg, inv_inv, neg_neg]
  set t : ℕ → ℝ := fun i => c.firstTime {pt (z i)} with ht
  set t' : ℕ → ℝ := fun i => c'.firstTime {pt (z' i)} with ht'
  have hr : ∀ i j, before z a i j ↔ t i < t j := fun i j => iff_of_eq (congrFun (congrFun F.order i) j).symm
  have hr' : ∀ i j, before z' a' i j ↔ t' i < t' j := fun i j => iff_of_eq (congrFun (congrFun F'.order i) j).symm
  have hi : Function.Injective t := fun i j h => time_inj F.visits L.seeds h
  have hi' : Function.Injective t' := fun i j h => time_inj F'.visits L'.seeds h
  have hd : ∀ j, (∀ i, ¬(t i < t j ∧ t' i < t' j)) ∨ Same t t' j := fun j => by
    have := dicho hzH hzH' h1 h2 j
    simp only [hr, hr'] at this
    exact this
  have hu : ∀ {y : SeedList} {d : Curve}, d.denseVisits y → ∀ x < (1 : ℝ), ∃ i, x < d.firstTime {pt (y i)} := fun hv x hx => by
    obtain ⟨i, h3, -⟩ := time_between hv.2 (le_max_right x 0) (max_lt hx one_pos) le_rfl
    exact ⟨i, (le_max_left _ _).trans_lt h3⟩
  have hn : ∀ j, ¬ Same t t' j := fun j hj => no_same F.cross.2.1 F'.cross.2.1 fun x hx => by
    obtain ⟨k, h3, h4⟩ := late_seed hd hi hi' (fun i => (time_pos F.cross F.visits L.seeds i).2)
      (fun i => (time_pos F'.cross F'.visits L'.seeds i).2) (hu F.visits) (hu F'.visits) hj hx
    exact ⟨t k, t' k, ⟨h3, (visit_mem c _).2⟩, ⟨h4, (visit_mem c' _).2⟩, by
      rw [visit_run F.visits, visit_run F'.visits, hex]⟩
  have ho := opposite (fun j => (hd j).resolve_right (hn j)) hi hi'
  rw [N17_2Rev.rev_eq, N17_2Chart.map_eq isCompact_univ (subset_univ _) N17_2Rev.continuous_exchange.continuousOn]
  refine raw_eq (dense_times (fun i => visit_mem c' (z' i)) F'.visits.2)
    (unitInterval.symm_bijective.surjective.denseRange.comp (dense_times (fun i => visit_mem c (z i)) F.visits.2)
      unitInterval.continuous_symm) (fun i j => ?_) fun i => ?_
  · refine (ho j i).symm.trans ?_
    show t j < t i ↔ 1 - t i < 1 - t j
    constructor <;> intro h <;> linarith
  · show exchange (c'.rep ⟨t' i, _⟩) = c.rep (unitInterval.symm (unitInterval.symm ⟨t i, _⟩))
    rw [unitInterval.symm_symm, ← N17_2Chart.run_coe, ← N17_2Chart.run_coe]
    show exchange (c'.run (t' i)) = c.run (t i)
    rw [visit_run F'.visits, visit_run F.visits, hex]

end IGBlueprint.Lib.N44_1Fin
