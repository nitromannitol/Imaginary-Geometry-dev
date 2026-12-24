import IGBlueprint.PlaneGrowth
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.MetricSpace.Thickening

/-! # Node 78.1: the lowest bad point of a set function on the plane, measurably in a parameter

`lowest` and `exists_lowest_bad` are the words of the other group (commit 8e0a8bb3a3db, `IGBlueprint/QScratch/LowestBad.lean`), unchanged.

A compact set meets the bad points iff all its thickenings have infinite value (`meets_iff`), so for boxes with rational corners this is an event. The height of the
lowest bad point and then its first coordinate are infima over the rationals of such events (`inf_rat`, `low_point`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

/-- The lowest, then leftmost, point of a set in the period `0 ≤ Im < 2π`. -/
def lowest (K : Set ℂ) : ℂ :=
  Classical.epsilon fun w => w ∈ K ∧ w.im ∈ Ico 0 fullTurn ∧
    ∀ w' ∈ K, w'.im ∈ Ico 0 fullTurn → w.im < w'.im ∨ (w.im = w'.im ∧ w.re ≤ w'.re)

namespace Mxe

/-- The bad points. -/
def bad (Λ : Set ℂ → ℝ≥0∞) : Set ℂ := {z | ∀ ε > 0, Λ (Metric.ball z ε) = ∞}

theorem bad_closed {Λ : Set ℂ → ℝ≥0∞} (hmono : Monotone Λ) : IsClosed (bad Λ) := by
  refine isClosed_of_closure_subset fun z hz ε hε => ?_
  obtain ⟨w, hw, hd⟩ := Metric.mem_closure_iff.1 hz (ε / 2) (by positivity)
  refine top_unique ((hw (ε / 2) (by positivity)).symm.le.trans (hmono (Metric.ball_subset_ball' ?_)))
  rw [dist_comm]; linarith

/-- **A compact set meets the bad points iff its thickenings have infinite value.** -/
theorem meets_iff {Λ : Set ℂ → ℝ≥0∞} (h0 : Λ ∅ = 0) (hmono : Monotone Λ) (hadd : ∀ U V, Λ (U ∪ V) ≤ Λ U + Λ V) {Q : Set ℂ} (hQ : IsCompact Q) :
    (∃ z ∈ bad Λ, z ∈ Q) ↔ ∀ n : ℕ, Λ (Metric.thickening (1 / ((n : ℝ) + 1)) Q) = ∞ := by
  constructor
  · rintro ⟨z, hz, hq⟩ n
    exact top_unique ((hz _ Nat.one_div_pos_of_nat).symm.le.trans (hmono (Metric.ball_subset_thickening hq _)))
  · intro h
    by_contra hn
    push Not at hn
    obtain ⟨U, hU, hs, hf⟩ : ∃ U, IsOpen U ∧ Q ⊆ U ∧ Λ U ≠ ∞ := by
      refine hQ.induction_on (p := fun s => ∃ U, IsOpen U ∧ s ⊆ U ∧ Λ U ≠ ∞) ⟨∅, isOpen_empty, subset_rfl, by simp [h0]⟩ ?_ ?_ fun z hz => ?_
      · rintro s t hst ⟨U, h1, h2, h3⟩; exact ⟨U, h1, hst.trans h2, h3⟩
      · rintro s t ⟨U, h1, h2, h3⟩ ⟨V, g1, g2, g3⟩
        exact ⟨U ∪ V, h1.union g1, union_subset_union h2 g2, ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h3, g3⟩) (hadd U V)⟩
      · have : ∃ ε > 0, Λ (Metric.ball z ε) ≠ ∞ := by
          by_contra k; push Not at k; exact hn z k hz
        obtain ⟨ε, he, hf⟩ := this
        exact ⟨Metric.ball z ε, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z he), _, Metric.isOpen_ball, subset_rfl, hf⟩
    obtain ⟨δ, hδ, hsub⟩ := hQ.exists_thickening_subset_open hU hs
    obtain ⟨n, hlt⟩ := exists_nat_one_div_lt hδ
    exact hf (top_unique ((h n).symm.le.trans (hmono ((Metric.thickening_mono hlt.le Q).trans hsub))))

/-- The infimum of a set of rationals. -/
def rinf (P : ℚ → Prop) : ℝ := (⨅ q : ℚ, if P q then (((q : ℝ)) : EReal) else ⊤).toReal

theorem rinf_meas {α : Type*} [MeasurableSpace α] {P : ℚ → α → Prop} (h : ∀ q, MeasurableSet {a | P q a}) : Measurable fun a => rinf fun q => P q a :=
  (Measurable.iInf fun q => Measurable.ite (h q) measurable_const measurable_const).ereal_toReal

theorem inf_rat {P : ℚ → Prop} {m b : ℝ} (hb : m < b) (h1 : ∀ q, P q → m ≤ q) (h2 : ∀ q : ℚ, m ≤ q → (q : ℝ) < b → P q) :
    rinf P = m := by
  have : (⨅ q : ℚ, if P q then (((q : ℝ)) : EReal) else ⊤) = (m : EReal) := by
    refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun c hc => ?_) (le_iInf fun q => ?_)
    · obtain ⟨x, hx, hxc⟩ := EReal.lt_iff_exists_real_btwn.1 hc
      obtain ⟨q, q1, q2⟩ := exists_rat_btwn (lt_min (EReal.coe_lt_coe_iff.1 hx) hb)
      refine (iInf_le _ q).trans ?_
      rw [ite_eq_left (h2 q q1.le (q2.trans_le (min_le_right _ _)))]
      exact (EReal.coe_le_coe_iff.2 (q2.le.trans (min_le_left _ _))).trans hxc.le
    · split_ifs with h
      · exact EReal.coe_le_coe_iff.2 (h1 q h)
      · exact le_top
  rw [rinf, this, EReal.toReal_coe]

/-- The box with the corners `0` and `r + iq`. -/
def box (r q : ℝ) : Set ℂ := Icc 0 r ×ℂ Icc 0 q

theorem box_cpt (r q : ℝ) : IsCompact (box r q) := isCompact_Icc.reProdIm isCompact_Icc

theorem mem_box {r q : ℝ} {z : ℂ} : z ∈ box r q ↔ (0 ≤ z.re ∧ z.re ≤ r) ∧ 0 ≤ z.im ∧ z.im ≤ q := Iff.rfl

section
variable {B : Set ℂ} {M η T : ℝ}

/-- The lowest, then leftmost point exists. -/
theorem low_exists (hB : IsClosed B) (hη : 0 < η) (h : ∀ z ∈ B, 0 ≤ z.re ∧ (z.re < M → z.re ≤ M - η)) {w : ℂ} (hw : w ∈ B) (hM : w.re < M) (hT : w.im ∈ Ico 0 T) :
    ∃ p ∈ B, p.re < M ∧ p.im ∈ Ico 0 T ∧ ∀ w' ∈ B, w'.re < M → w'.im ∈ Ico 0 T → p.im < w'.im ∨ (p.im = w'.im ∧ p.re ≤ w'.re) := by
  have hc : IsCompact (B ∩ box (M - η) w.im) := (box_cpt _ _).inter_left hB
  obtain ⟨a, ⟨a1, a2⟩, a3⟩ := hc.exists_isMinOn ⟨w, hw, mem_box.2 ⟨⟨(h w hw).1, (h w hw).2 hM⟩, hT.1, le_rfl⟩⟩ Complex.continuous_im.continuousOn
  have hc' : IsCompact (B ∩ box (M - η) w.im ∩ {z | z.im = a.im}) := hc.inter_right (isClosed_eq Complex.continuous_im continuous_const)
  obtain ⟨p, ⟨⟨p1, p2⟩, p3⟩, p4⟩ := hc'.exists_isMinOn ⟨a, ⟨a1, a2⟩, rfl⟩ Complex.continuous_re.continuousOn
  have p3 : p.im = a.im := p3
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := mem_box.1 p2
  refine ⟨p, p1, by linarith, ⟨b3, b4.trans_lt hT.2⟩, fun w' k1 k2 k3 => ?_⟩
  rcases lt_or_ge p.im w'.im with q | q
  · exact Or.inl q
  · have m : w' ∈ B ∩ box (M - η) w.im := ⟨k1, mem_box.2 ⟨⟨(h w' k1).1, (h w' k1).2 k2⟩, k3.1, q.trans b4⟩⟩
    have e : w'.im = a.im := le_antisymm (q.trans p3.le) (a3 m)
    exact Or.inr ⟨p3.trans e.symm, p4 ⟨m, e⟩⟩

/-- **The two coordinates of the lowest point** from the boxes with rational corners which meet `B`. -/
theorem low_point (hB : IsClosed B) (h : ∀ z ∈ B, 0 ≤ z.re) {p : ℂ} (hp : p ∈ B) (hM : p.re < M) (hT : p.im ∈ Ico 0 T)
    (hl : ∀ w' ∈ B, w'.re < M → w'.im ∈ Ico 0 T → p.im < w'.im ∨ (p.im = w'.im ∧ p.re ≤ w'.re)) :
    (rinf fun q => (0 : ℝ) ≤ q ∧ (q : ℝ) < T ∧ ∃ c : ℚ, (c : ℝ) < M ∧ ∃ z ∈ B, z ∈ box c q) = p.im ∧
      (rinf fun r => (r : ℝ) < M ∧ ∀ q : ℚ, p.im < q → ∃ z ∈ B, z ∈ box r q) = p.re := by
  have hr := h p hp
  constructor
  · refine inf_rat hT.2 ?_ fun q h1 h2 => ?_
    · rintro q ⟨-, q2, c, hc, z, hz, k⟩
      obtain ⟨⟨-, k2⟩, k3, k4⟩ := mem_box.1 k
      rcases hl z hz (k2.trans_lt hc) ⟨k3, k4.trans_lt q2⟩ with g | g
      exacts [g.le.trans k4, g.1.le.trans k4]
    · obtain ⟨c, c1, c2⟩ := exists_rat_btwn hM
      exact ⟨hT.1.trans h1, h2, c, c2, p, hp, mem_box.2 ⟨⟨hr, c1.le⟩, hT.1, h1⟩⟩
  · refine inf_rat hM ?_ fun r h1 h2 => ⟨h2, fun q hq => ⟨p, hp, mem_box.2 ⟨⟨hr, h1⟩, hT.1, hq.le⟩⟩⟩
    rintro r ⟨r1, r2⟩
    obtain ⟨q₁, hq₁⟩ := exists_rat_gt p.im
    obtain ⟨z, z1, z2⟩ := r2 q₁ hq₁
    obtain ⟨a, ⟨a1, a2⟩, a3⟩ := ((box_cpt r q₁).inter_left hB).exists_isMinOn ⟨z, z1, z2⟩ Complex.continuous_im.continuousOn
    obtain ⟨⟨-, b2⟩, b3, b4⟩ := mem_box.1 a2
    have le : a.im ≤ p.im := by
      by_contra k
      obtain ⟨q, k1, k2⟩ := exists_rat_btwn (not_le.1 k)
      obtain ⟨y, y1, y2⟩ := r2 q k1
      obtain ⟨y3, y4, y5⟩ := mem_box.1 y2
      have : a.im ≤ y.im := a3 ⟨y1, mem_box.2 ⟨y3, y4, by linarith⟩⟩
      linarith
    rcases hl a a1 (b2.trans_lt r1) ⟨b3, le.trans_lt hT.2⟩ with g | g
    exacts [absurd le (not_le.2 g), g.2.trans b2]

end

/-- The lowest point is unique. -/
theorem lowest_eq {K : Set ℂ} {p : ℂ} (hp : p ∈ K) (hT : p.im ∈ Ico 0 fullTurn)
    (hl : ∀ w' ∈ K, w'.im ∈ Ico 0 fullTurn → p.im < w'.im ∨ (p.im = w'.im ∧ p.re ≤ w'.re)) : lowest K = p := by
  obtain ⟨h1, h2, h3⟩ := Classical.epsilon_spec (p := fun w => w ∈ K ∧ w.im ∈ Ico 0 fullTurn ∧
    ∀ w' ∈ K, w'.im ∈ Ico 0 fullTurn → w.im < w'.im ∨ (w.im = w'.im ∧ w.re ≤ w'.re)) ⟨p, hp, hT, hl⟩
  change lowest K ∈ K at h1
  rcases hl _ h1 h2 with a | ⟨a, a'⟩ <;> rcases h3 p hp hT with b | ⟨b, b'⟩
  · exact absurd (a.trans b) (lt_irrefl _)
  · exact absurd b a.ne'
  · exact absurd a b.ne'
  · exact Complex.ext (le_antisymm b' a') a.symm

/-- Without a point in the period the choice does not depend on the set. -/
theorem lowest_none {K : Set ℂ} (h : ∀ w ∈ K, w.im ∉ Ico 0 fullTurn) : lowest K = lowest ∅ := by
  unfold lowest
  congr 1
  funext w
  exact propext ⟨fun k => absurd k.2.1 (h w k.1), fun k => absurd k.1 (notMem_empty w)⟩

end Mxe

open Mxe

/-- Deterministic measurable selection. `Λ a` is a monotone, finitely subadditive set function; the bad points of
`a` are those all of whose balls have infinite value (a closed set). If they lie in `0 ≤ re`, and those left of `M a`
stay `η` away from `M a`, then the lowest of those left of `M a` is a measurable function of `a`, a.e. where `G`
holds. -/
theorem exists_lowest_bad {α : Type*} [MeasurableSpace α] (τ : Measure α) (G : α → Prop)
    (Λ : α → Set ℂ → ℝ≥0∞) (h0 : ∀ a, Λ a ∅ = 0) (hmono : ∀ a, Monotone (Λ a))
    (hadd : ∀ a U V, Λ a (U ∪ V) ≤ Λ a U + Λ a V)
    (hm : ∀ V, IsOpen V → ∃ l : α → ℝ≥0∞, Measurable l ∧ ∀ᵐ a ∂τ, G a → Λ a V = l a)
    (M : α → ℝ) (hM : Measurable M) :
    ∃ s : α → ℂ, Measurable s ∧ ∀ᵐ a ∂τ, G a → ∀ η > 0,
      (∀ z : ℂ, (∀ ε > 0, Λ a (Metric.ball z ε) = ∞) → 0 ≤ z.re ∧ (z.re < M a → z.re ≤ M a - η)) →
        s a = lowest {z | (∀ ε > 0, Λ a (Metric.ball z ε) = ∞) ∧ z.re < M a} := by
  choose l lm le using fun (x : ℚ × ℚ × ℕ) => hm (Metric.thickening (1 / ((x.2.2 : ℝ) + 1)) (box x.1 x.2.1)) Metric.isOpen_thickening
  -- the event that the box meets the bad points
  set H : ℚ → ℚ → α → Prop := fun r q a => ∀ n : ℕ, l (r, q, n) a = ∞ with hH
  have mH : ∀ r q, MeasurableSet {a | H r q a} := fun r q => by
    rw [show {a | H r q a} = ⋂ n : ℕ, {a | l (r, q, n) a = ∞} by ext; simp [hH]]
    exact MeasurableSet.iInter fun n => lm _ (measurableSet_singleton _)
  set P : ℚ → α → Prop := fun q a => (0 : ℝ) ≤ q ∧ (q : ℝ) < fullTurn ∧ ∃ c : ℚ, (c : ℝ) < M a ∧ H c q a with hP
  have mP : ∀ q, MeasurableSet {a | P q a} := fun q => by
    refine (MeasurableSet.const _).inter ((MeasurableSet.const _).inter (?_ : MeasurableSet {a | ∃ c : ℚ, (c : ℝ) < M a ∧ H c q a}))
    rw [show {a | ∃ c : ℚ, (c : ℝ) < M a ∧ H c q a} = ⋃ c : ℚ, {a | (c : ℝ) < M a} ∩ {a | H c q a} by ext; simp]
    exact MeasurableSet.iUnion fun c => (measurableSet_lt measurable_const hM).inter (mH c q)
  set v : α → ℝ := fun a => rinf fun q => P q a with hv
  have mv : Measurable v := rinf_meas mP
  set R : ℚ → α → Prop := fun r a => (r : ℝ) < M a ∧ ∀ q : ℚ, v a < q → H r q a with hR
  have mR : ∀ r, MeasurableSet {a | R r a} := fun r => by
    refine (measurableSet_lt measurable_const hM).inter (?_ : MeasurableSet {a | ∀ q : ℚ, v a < q → H r q a})
    rw [show {a | ∀ q : ℚ, v a < q → H r q a} = ⋂ q : ℚ, {a | v a < q}ᶜ ∪ {a | H r q a} by ext; simp [imp_iff_not_or]]
    exact MeasurableSet.iInter fun q => (measurableSet_lt mv measurable_const).compl.union (mH r q)
  set u : α → ℝ := fun a => rinf fun r => R r a with hu
  have mu : Measurable u := rinf_meas mR
  have mE : MeasurableSet {a | ∃ q, P q a} := by
    rw [show {a | ∃ q, P q a} = ⋃ q, {a | P q a} by ext; simp]
    exact MeasurableSet.iUnion mP
  refine ⟨fun a => if ∃ q, P q a then (u a : ℂ) + (v a : ℂ) * Complex.I else lowest ∅, Measurable.ite mE (by fun_prop) measurable_const, ?_⟩
  filter_upwards [ae_all_iff.2 le] with a ha hG η hη hz
  have hz : ∀ z ∈ bad (Λ a), 0 ≤ z.re ∧ (z.re < M a → z.re ≤ M a - η) := hz
  have hc := bad_closed (hmono a)
  have eH : ∀ r q, H r q a ↔ ∃ z ∈ bad (Λ a), z ∈ box r q := fun r q => by
    rw [meets_iff (h0 a) (hmono a) (hadd a) (box_cpt _ _)]
    exact forall_congr' fun n => by rw [← ha (r, q, n) hG]
  change _ = lowest {z | z ∈ bad (Λ a) ∧ z.re < M a}
  by_cases hK : ∃ w ∈ bad (Λ a), w.re < M a ∧ w.im ∈ Ico 0 fullTurn
  · obtain ⟨w, w1, w2, w3⟩ := hK
    obtain ⟨p, p1, p2, p3, p4⟩ := low_exists hc hη hz w1 w2 w3
    obtain ⟨e1, e2⟩ := low_point hc (fun z k => (hz z k).1) p1 p2 p3 p4
    have ev : v a = p.im := by simp only [hv, hP, eH]; exact e1
    have eu : u a = p.re := by simp only [hu, hR, eH, ev]; exact e2
    have hE : ∃ q, P q a := by
      obtain ⟨q, q1, q2⟩ := exists_rat_btwn p3.2
      obtain ⟨c, c1, c2⟩ := exists_rat_btwn p2
      exact ⟨q, p3.1.trans q1.le, q2, c, c2, (eH _ _).2 ⟨p, p1, mem_box.2 ⟨⟨(hz p p1).1, c1.le⟩, p3.1, q1.le⟩⟩⟩
    rw [ite_eq_left hE, ev, eu, Complex.re_add_im]
    exact (lowest_eq (K := {z | z ∈ bad (Λ a) ∧ z.re < M a}) ⟨p1, p2⟩ p3 fun w' k => p4 w' k.1 k.2).symm
  · have hE : ¬∃ q, P q a := by
      rintro ⟨q, -, q2, c, hc', k⟩
      obtain ⟨z, z1, z2⟩ := (eH _ _).1 k
      obtain ⟨⟨-, k2⟩, k3, k4⟩ := mem_box.1 z2
      exact hK ⟨z, z1, k2.trans_lt hc', k3, k4.trans_lt q2⟩
    rw [ite_eq_right hE]
    exact (lowest_none fun w k k' => hK ⟨w, k.1, k.2, k'⟩).symm

end IGBlueprint.E3
