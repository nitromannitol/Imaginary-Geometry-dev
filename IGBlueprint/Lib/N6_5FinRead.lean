import IGBlueprint.Lib.N6_5FinBranch
import IGBlueprint.Lib.N7_1Check
import IGBlueprint.Lib.N15_2
import IGBlueprint.Lib.N5_2FinL

/-!
# Node 6.5: the word read by a pocket after the end exchange

* `check_left`: the cumulative of the reversed word is the left limit of the original one;
* `Mate.reads`: if `p` reads `u` from `v`, then the exchanged pocket reads `u.check` from `v.check`;
* `reads_chordal`: two words read by one pocket have the same law;
* `flat`, `pin`: the words without and with one mark at unit distance; `reads_flat`, `reads_pin`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N6_5Fin

open IGBlueprint IGBlueprint.Lib.N5_3Fin
open N9_8 (ispec)

variable {c : Curve} {x : ℝ} {p q : Pocket} {σ : Side} {w u v : Word} {b : ℝ}

theorem check_opp (w : Word) (s : Side) {r : ℝ} (hr : 0 ≤ r) : w.check.cum s.opp r =
    ((w.atSide s).map fun m => if m.1 = 0 ∨ r < |m.1|⁻¹ then m.2 else 0).sum := by
  have e : w.check.atSide s.opp = w.checkSide s := by cases s <;> rfl
  rw [N6_3.cum_eq', e, N7_1K.cum_checkSide w s hr]

theorem check_left (w : Word) (s : Side) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ t in 𝓝[<] r⁻¹, w.cum s t = w.check.cum s.opp r := by
  rw [check_opp w s hr.le]
  simp only [N5_3Fin.cum_list]
  have h0 : ∀ᶠ t in 𝓝[<] r⁻¹, 0 < t := by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (inv_pos.2 hr))] with t ht using ht
  generalize w.atSide s = l
  induction l with
  | nil => simp
  | cons m l ih =>
    have h1 : ∀ᶠ t in 𝓝[<] r⁻¹, (|m.1| ≤ t ↔ (m.1 = 0 ∨ r < |m.1|⁻¹)) := by
      by_cases hm : m.1 = 0
      · filter_upwards [h0] with t ht
        simp [hm, ht.le]
      · have hp := abs_pos.2 hm
        by_cases h : r < |m.1|⁻¹
        · have h2 : |m.1| < r⁻¹ := (lt_inv_comm₀ hr hp).1 h
          filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds h2)] with t ht
          exact ⟨fun _ => Or.inr h, fun _ => (mem_Ioi.1 ht).le⟩
        · have h2 : r⁻¹ ≤ |m.1| := (inv_le_comm₀ hp hr).1 (not_lt.1 h)
          filter_upwards [self_mem_nhdsWithin] with t ht
          exact ⟨fun h3 => absurd (h2.trans h3) (not_le.2 ht), fun h3 =>
            (h3.elim hm h).elim⟩
    filter_upwards [h1, ih] with t h2 h3
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, h3]
    congr 1
    exact if_congr h2 rfl rfl

theorem reach_left (hp : p.ofChord c) {r : ℝ} (hr : 0 < r) :
    Tendsto (reach p) (𝓝[<] r) (𝓝[<] (reach p r)) := by
  have h1 : ContinuousAt (reach p) r := (reach_cont hp).continuousAt (Ioi_mem_nhds hr)
  refine tendsto_nhdsWithin_iff.2 ⟨h1.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hr), self_mem_nhdsWithin] with t h2 h3
  exact reach_mono hp h2 hr h3

theorem reach_pos (hp : p.ofChord c) {r : ℝ} (hr : 0 < r) : 0 < reach p r :=
  (ray_eq p.side (N14_1.pocket_atReal_mem_ray hp (sign_ray p.side hr))).2

theorem reads_reach (h : p.readsWord w v b) {r : ℝ} (hr : 0 < r) :
    v.cum p.side r = w.cum p.side (reach p r) := by
  have := h.2.2 (p.side.sign * r) (sign_ray p.side hr)
  rwa [abs_mul, abs_sign, one_mul, abs_of_pos hr] at this

/-- The boundary maps correspond. -/
theorem Mate.atReal (h : Mate c x p q) {t : ℝ} (ht : t ∈ q.side.ray) :
    |q.atReal t| = (reach p |t|⁻¹)⁻¹ := by
  obtain ⟨ht1, ht2⟩ := ray_eq q.side ht
  have ht0 : t ≠ 0 := abs_pos.1 ht2
  have hr : 0 < |t|⁻¹ := inv_pos.2 ht2
  have e1 : -t⁻¹ = p.side.sign * |t|⁻¹ := by
    have h1 : q.side.sign * q.side.sign = 1 := N6_6.sign_mul_self _
    have h2 : p.side.sign = -q.side.sign := by rw [h.side, N6_6.opp_sign, neg_neg]
    have h3 : t⁻¹ = q.side.sign * |t|⁻¹ := by
      conv_lhs => rw [ht1]
      rw [mul_inv, inv_eq_of_mul_eq_one_left h1]
    rw [h2, h3]; ring
  have hray := sign_ray p.side hr
  have hb := N5_2Fin.base_atReal h.fst.1 hray
  have hm := N14_1.pocket_atReal_mem_ray h.fst.1 hray
  have hy0 : p.atReal (p.side.sign * |t|⁻¹) ≠ 0 := abs_pos.1 (ray_eq p.side hm).2
  obtain ⟨-, -, -, -, hS⟩ := N5_2L.pocket_chart h.fst.1
  have e2 : q.chart (realPt t) = realPt (-(p.atReal (p.side.sign * |t|⁻¹))⁻¹) := by
    rw [h.chart (N9_8.realPt_mem_closure_half t)]
    show exchange (p.chart (exchange (realPt t))) = _
    rw [sym_exchange.real t ht0, e1, hS _ hray, sym_exchange.real _ hy0]
  have e3 : q.atReal t = -(p.atReal (p.side.sign * |t|⁻¹))⁻¹ := by
    unfold Pocket.atReal at e2 ⊢
    rw [e2]
    rfl
  rw [e3, abs_neg, abs_inv]
  rfl

/-- The constant cumulative after the exchange. -/
theorem check_const {s : Side} {m : ℝ} (h : ∀ r, 0 ≤ r → u.cum s r = m) {r : ℝ} (hr : 0 ≤ r) :
    u.check.cum s.opp r = m := by
  obtain ⟨t, ht, e⟩ := N7_1K.cum_check u s hr
  rw [e, h t ht]

/-- **Reading after the exchange.** -/
theorem Mate.reads (h : Mate c x p q) (hr : p.readsWord v u b) : q.readsWord v.check u.check b := by
  have hs := h.side
  refine ⟨N7_1K.ordered_check hr.1, fun r hr0 => ?_, fun t ht => ?_⟩
  · rw [hs]
    exact check_const hr.2.1 hr0
  · have ht2 := (ray_eq q.side ht).2
    have hi := inv_pos.2 ht2
    show _ = v.check.cum q.side |q.atReal t|
    rw [h.atReal ht, hs]
    have h1 := check_left u p.side ht2
    have h2 := (reach_left h.fst.1 hi).eventually
      (by have := check_left v p.side (inv_pos.2 (reach_pos h.fst.1 hi)); rwa [inv_inv] at this)
    have h3 : ∀ᶠ r in 𝓝[<] |t|⁻¹, 0 < r := nhdsWithin_le_nhds (Ioi_mem_nhds hi)
    obtain ⟨r, e1, e2, e3⟩ := (h1.and (h2.and h3)).exists
    rw [← e1, ← e2, reads_reach hr e3]

/-- Agreement of cumulatives at positive distances. -/
theorem cum_eq_of_pos {s : Side} (h : ∀ r, 0 < r → u.cum s r = v.cum s r) {r : ℝ} (hr : 0 ≤ r) :
    u.cum s r = v.cum s r := by
  rcases hr.lt_or_eq with h1 | h1
  · exact h r h1
  · subst h1
    obtain ⟨r, ⟨e1, e2⟩, e3⟩ := (((N5_3.eventually_cum u s 0).and
      (N5_3.eventually_cum v s 0)).and self_mem_nhdsWithin).exists
    rw [← e1, ← e2, h r e3]

theorem side_or (s σ : Side) : s = σ ∨ s = σ.opp := by cases s <;> cases σ <;> simp [Side.opp]

theorem reads_cum (h : p.readsWord w u b) (h' : p.readsWord w v b) (s : Side) {r : ℝ}
    (hr : 0 ≤ r) : u.cum s r = v.cum s r := by
  rcases side_or s p.side with rfl | rfl
  · exact cum_eq_of_pos (fun r hr => by rw [reads_reach h hr, reads_reach h' hr]) hr
  · rw [h.2.1 r hr, h'.2.1 r hr]

theorem reads_chordal {k : ℝ} (hk : 0 < k) (h : p.readsWord w u b) (h' : p.readsWord w v b) :
    chordal k u = chordal k v :=
  N14_1.chordal_eq_of_cum hk h.1 h'.1 fun s _ hr => reads_cum h h' s hr

/-! ### Normal forms -/

/-- The cumulative `b` on the holder side and `m` on the side `σ`. -/
def flat (σ : Side) (b m : ℝ) : Word := σ.select (Word.adjacent m b) (Word.adjacent b m)

/-- The same with a mark of weight `ρ` at unit distance on the side `σ`. -/
def pin (σ : Side) (b m ρ : ℝ) : Word :=
  σ.select ⟨[(0, m), (-1, ρ)], [(0, b)]⟩ ⟨[(0, b)], [(0, m), (1, ρ)]⟩

theorem flat_cum (σ : Side) (b m : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (flat σ b m).cum σ r = m ∧ (flat σ b m).cum σ.opp r = b := by
  cases σ
  · exact ⟨N15_2.cum_adj m b .left hr, N15_2.cum_adj m b .right hr⟩
  · exact ⟨N15_2.cum_adj b m .right hr, N15_2.cum_adj b m .left hr⟩

theorem pin_cum (σ : Side) (b m ρ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (pin σ b m ρ).cum σ r = m + (if 1 ≤ r then ρ else 0) ∧ (pin σ b m ρ).cum σ.opp r = b := by
  cases σ
  · refine ⟨?_, ?_⟩
    · rw [N5_3Fin.cum_list]
      show ([((0 : ℝ), m), (-1, ρ)].map _).sum = _
      simp [hr]
    · rw [N5_3Fin.cum_list]
      show ([((0 : ℝ), b)].map _).sum = _
      simp [hr]
  · refine ⟨?_, ?_⟩
    · rw [N5_3Fin.cum_list]
      show ([((0 : ℝ), m), (1, ρ)].map _).sum = _
      simp [hr]
    · rw [N5_3Fin.cum_list]
      show ([((0 : ℝ), b)].map _).sum = _
      simp [hr]

theorem flat_ordered (σ : Side) (b m : ℝ) : (flat σ b m).ordered := by
  cases σ
  · exact N3_2.ordered_adj m b
  · exact N3_2.ordered_adj b m

theorem pin_ordered (σ : Side) (b m ρ : ℝ) : (pin σ b m ρ).ordered := by
  refine ordered_of_sorted (fun s => ?_) fun s => ?_ <;> cases σ <;> cases s <;>
    simp [pin, Side.select, Word.atSide, Side.sign]

theorem flat_legal {σ : Side} {b m : ℝ} (hb : -2 < b) (hm : -2 < m) : (flat σ b m).legal := by
  cases σ
  · exact N7_1.legal_adj hm hb
  · exact N7_1.legal_adj hb hm

theorem pin_legal {σ : Side} {b m ρ : ℝ} (hb : -2 < b) (hm : -2 < m) (hρ : -2 < m + ρ) :
    (pin σ b m ρ).legal := by
  refine ⟨pin_ordered σ b m ρ, fun s r hr => ?_⟩
  obtain ⟨h1, h2⟩ := pin_cum σ b m ρ hr
  rcases side_or s σ with rfl | rfl
  · rw [h1]; split_ifs
    · exact hρ
    · rwa [add_zero]
  · rwa [h2]

/-- The cumulatives of a side with one site. -/
theorem one_site {l : Marks} {a : ℝ} (ha : a ≠ 0) (h : ∀ m ∈ l, m.1 = 0 ∨ m.1 = a) {r : ℝ}
    (hr : 0 ≤ r) : (l.map fun m => if |m.1| ≤ r then m.2 else 0).sum =
      (l.map fun m => if m.1 = 0 then m.2 else 0).sum +
        if |a| ≤ r then (l.map fun m => if m.1 = 0 then 0 else m.2).sum else 0 := by
  induction l with
  | nil => simp
  | cons m l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih fun m hm => h m (List.mem_cons_of_mem _ hm)]
    rcases h m List.mem_cons_self with h1 | h1
    · simp only [h1, abs_zero, hr, ite_true, zero_add]; ring
    · simp only [h1, ha, ite_false]
      split_ifs <;> ring

end IGBlueprint.Lib.N6_5Fin
