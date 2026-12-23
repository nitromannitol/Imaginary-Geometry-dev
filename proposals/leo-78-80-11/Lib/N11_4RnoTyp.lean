import IGBlueprint.Lib.N11_4RnoStp

/-! # Node 11.4, `NearOrd`: the four kinds of boundary points of a component

A good point is seen to the left of the path (`n`), on its left side (`l`), on its right side (`r`) or to the right of it (`p`). The kind does not
change with the time, and on one kind the boundary value is injective. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N11_4Rno

open IGBlueprint
open IGBlueprint.Lib.N11_1Rep (off bm bp Last tail driver_cont driver_zero bm_nonpos bp_nonneg)
open IGBlueprint.Lib.N11_1FinDefs (Fine)
open IGBlueprint.Lib.N11_1FinGeo (pt_inj pt_open)
open IGBlueprint.Lib.N11_1FinCur (cutE)

variable {w : Word} {a : Stage} {T τ : ℝ≥0∞} {O : Set ℂ} {Y : ℂ → ℂ} {l : ℂ → ℝ} {v c : ℝ≥0 → ℝ}

/-- One component with all that is known on it. -/
structure Site (w : Word) (a : Stage) (T τ : ℝ≥0∞) (O : Set ℂ) (Y : ℂ → ℂ) (l : ℂ → ℝ) (v c : ℝ≥0 → ℝ) : Prop where
  fine : Fine w a
  le : T ≤ a.life
  opn : IsOpen O
  half : O ⊆ H
  last : Last a T O τ
  frame : IGBlueprint.Lib.N11_1Rep.Frame a O τ Y l v c
  stand : StandStep
  flow : Flow a O Y τ v c
  shore : Shore a T O Y τ

/-- The four kinds. -/
inductive Kind
  | n | l | r | p

def Kd (a : Stage) : Kind → ℝ≥0 → ℝ → Prop
  | .n, s, q => q < lo a s
  | .l, s, q => lo a s < q ∧ q < 0
  | .r, s, q => 0 < q ∧ q < hi a s
  | .p, s, q => hi a s < q

/-- `x` is of the kind `j`. -/
def Is (a : Stage) (O : Set ℂ) (Y : ℂ → ℂ) (τ : ℝ≥0∞) (j : Kind) (x : ℝ) : Prop :=
  ∃ (s : ℝ≥0) (q : ℝ), 0 < s ∧ (s : ℝ≥0∞) < τ ∧ View a O Y s x q ∧ Kd a j s q

theorem View.uniq {s : ℝ≥0} {x q q' : ℝ} (h : View a O Y s x q) (h' : View a O Y s x q') : q = q' := by
  have : (𝓝[H] (x : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot x
  exact_mod_cast tendsto_nhds_unique h.back h'.back

namespace Site

variable (h : Site w a T τ O Y l v c)

include h

theorem lo_le (s : ℝ≥0) : lo a s ≤ 0 := bm_nonpos (driver_cont h.fine) s.coe_nonneg
theorem le_hi (s : ℝ≥0) : 0 ≤ hi a s := bp_nonneg (driver_cont h.fine) s.coe_nonneg

theorem kd_uniq {j j' : Kind} {s : ℝ≥0} {q : ℝ} (h1 : Kd a j s q) (h2 : Kd a j' s q) : j = j' := by
  have a1 := h.lo_le s; have a2 := h.le_hi s
  cases j <;> cases j' <;> first | rfl | (exfalso; simp only [Kd] at h1 h2; linarith)

/-- The order of two kinds. -/
theorem kd_lt {s : ℝ≥0} {q q' : ℝ} : (Kd a .n s q → (Kd a .l s q' ∨ Kd a .r s q' ∨ Kd a .p s q') → q < q') ∧
    (Kd a .l s q → (Kd a .r s q' ∨ Kd a .p s q') → q < q') ∧ (Kd a .r s q → Kd a .p s q' → q < q') := by
  have a1 := h.lo_le s; have a2 := h.le_hi s
  refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_⟩ <;> simp only [Kd] at h1 h2
  · rcases h2 with h2 | h2 | h2 <;> linarith
  · rcases h2 with h2 | h2 <;> linarith [h1.1, h1.2]
  · linarith [h1.1, h1.2]

omit h in
theorem of_good {x : ℝ} (hx : Good a O Y τ x) : ∃ j, Is a O Y τ j x := by
  obtain ⟨s, q, h1, h2, h3, h4, h5, h6⟩ := hx
  rcases lt_or_gt_of_ne h4 with h7 | h7
  · exact ⟨.n, s, q, h1, h2, h3, h7⟩
  rcases lt_or_gt_of_ne h5 with h8 | h8
  · exact ⟨.l, s, q, h1, h2, h3, h7, h8⟩
  rcases lt_or_gt_of_ne h6 with h9 | h9
  · exact ⟨.r, s, q, h1, h2, h3, h8, h9⟩
  · exact ⟨.p, s, q, h1, h2, h3, h9⟩

/-- The kind does not change. -/
theorem keep {j : Kind} {s s' : ℝ≥0} {x q : ℝ} (hs : s ≤ s') (hs' : (s' : ℝ≥0∞) < τ) (h1 : View a O Y s x q) (h2 : Kd a j s q) :
    ∃ q', View a O Y s' x q' ∧ Kd a j s' q' := by
  obtain ⟨q', b1, b2, b3, b4, b5, b6, b7⟩ := h.flow.keep s s' x q hs hs' h1
  refine ⟨q', b1, ?_⟩
  cases j <;> simp only [Kd] at h2 ⊢
  · exact b2 h2
  · exact ⟨b3 h2.1, b4 h2.2⟩
  · exact ⟨b5 h2.1, b6 h2.2⟩
  · exact b7 h2

/-- Two points seen at one time. -/
theorem two {j j' : Kind} {x x' : ℝ} (h1 : Is a O Y τ j x) (h2 : Is a O Y τ j' x') : ∃ (s : ℝ≥0) (q q' : ℝ), 0 < s ∧ (s : ℝ≥0∞) < τ ∧
    View a O Y s x q ∧ Kd a j s q ∧ View a O Y s x' q' ∧ Kd a j' s q' := by
  obtain ⟨s, q, a1, a2, a3, a4⟩ := h1
  obtain ⟨s', q', b1, b2, b3, b4⟩ := h2
  have hm : ((max s s' : ℝ≥0) : ℝ≥0∞) < τ := by rw [ENNReal.coe_max]; exact max_lt a2 b2
  obtain ⟨p, c1, c2⟩ := h.keep (le_max_left s s') hm a3 a4
  obtain ⟨p', d1, d2⟩ := h.keep (le_max_right s s') hm b3 b4
  exact ⟨max s s', p, p', a1.trans_le (le_max_left _ _), hm, c1, c2, d1, d2⟩

theorem is_uniq {j j' : Kind} {x : ℝ} (h1 : Is a O Y τ j x) (h2 : Is a O Y τ j' x) : j = j' := by
  obtain ⟨s, q, q', -, -, a1, a2, a3, a4⟩ := h.two h1 h2
  rw [← a1.uniq a3] at a4
  exact h.kd_uniq a2 a4

/-- Two points of different kinds are in the order of the kinds. -/
theorem lt_of {j j' : Kind} {x x' : ℝ} (h1 : Is a O Y τ j x) (h2 : Is a O Y τ j' x')
    (hlt : ∀ (s : ℝ≥0) (q q' : ℝ), Kd a j s q → Kd a j' s q' → q < q') : x < x' := by
  obtain ⟨s, q, q', -, a0, a1, a2, a3, a4⟩ := h.two h1 h2
  have a5 := hlt s q q' a2 a4
  rcases lt_trichotomy x x' with h3 | h3 | h3
  · exact h3
  · subst h3; exact absurd (a1.uniq a3) a5.ne
  · exact absurd (h.flow.ord s x' x q' q a0 a3 a1 h3) a5.not_gt

/-- The kinds are open. -/
theorem is_open {j : Kind} (hj : j = .l ∨ j = .r) : IsOpen {x | Is a O Y τ j x} := by
  rw [Metric.isOpen_iff]
  rintro x ⟨s, q, a1, a2, a3, a4⟩
  obtain ⟨ε, hε, hq⟩ : ∃ ε > 0, ∀ q', |q' - q| < ε → Kd a j s q' := by
    rcases hj with rfl | rfl <;> simp only [Kd] at a4 ⊢
    · refine ⟨min (q - lo a s) (-q), lt_min (by linarith [a4.1]) (by linarith [a4.2]), fun q' hq' => ?_⟩
      have := abs_lt.1 hq'
      constructor <;> linarith [min_le_left (q - lo a s) (-q), min_le_right (q - lo a s) (-q), this.1, this.2]
    · refine ⟨min q (hi a s - q), lt_min a4.1 (by linarith [a4.2]), fun q' hq' => ?_⟩
      have := abs_lt.1 hq'
      constructor <;> linarith [min_le_left q (hi a s - q), min_le_right q (hi a s - q), this.1, this.2]
  obtain ⟨δ, hδ, hb⟩ := h.flow.near s x q a2 a3 ε hε
  refine ⟨δ, hδ, fun x' hx' => ?_⟩
  obtain ⟨q', b1, b2⟩ := hb x' (by rw [mem_ball, Real.dist_eq] at hx'; exact hx')
  exact ⟨s, q', a1, a2, b2, hq q' b1⟩

/-! ### The boundary values -/

variable {G : ℝ → Sph} (hG : ∀ x : ℝ, Tendsto (fun ζ => pt (invFunOn Y O ζ)) (𝓝[H] (x : ℂ)) (𝓝 (G x)))

include hG

theorem at_lim {s : ℝ≥0} {x q : ℝ} (hs : (s : ℝ≥0∞) < τ) (h1 : View a O Y s x q) {g : ℂ} (h2 : Tendsto (Inv a s) (𝓝[H] (q : ℂ)) (𝓝 g)) :
    G x = pt g := by
  have : (𝓝[H] (x : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot x
  have hW := driver_cont h.fine
  have hm : ∀ ζ ∈ H, invFunOn Y O ζ ∈ QuantumZipper.H \ QuantumZipper.fwdHull a.toDrive.realDriver s := fun ζ hζ => by
    have h3 := invFunOn_mem (h.frame.bij.surjOn hζ)
    exact ⟨h.half h3, disjoint_left.1 (h.last.off s hs) h3⟩
  have h3 : Tendsto (fun ζ => a.toDrive.centered s (invFunOn Y O ζ)) (𝓝[H] (x : ℂ)) (𝓝[H] (q : ℂ)) :=
    tendsto_nhdsWithin_iff.2 ⟨h1.back, by
      filter_upwards [self_mem_nhdsWithin] with ζ hζ using QuantumZipper.FwdHolo.mapsTo_fwdMap hW s.coe_nonneg (hm ζ hζ)⟩
  refine tendsto_nhds_unique (hG x) (Tendsto.congr' ?_ (pt_open.continuous.continuousAt.tendsto.comp (h2.comp h3)))
  filter_upwards [self_mem_nhdsWithin] with ζ hζ
  show pt (QuantumZipper.fwdMapInv a.toDrive.realDriver s (QuantumZipper.fwdMap a.toDrive.realDriver s (invFunOn Y O ζ))) = _
  rw [QuantumZipper.RS.fwdMapInv_fwdMap hW (driver_zero h.fine) s.coe_nonneg (hm ζ hζ)]

omit hG in
theorem eta_inj {u u' : ℝ≥0} (h1 : (u : ℝ≥0∞) < T) (h2 : (u' : ℝ≥0∞) < T) (e : a.η u = a.η u') : u = u' :=
  h.fine.simple.1 (show _ < a.life from h1.trans_le h.le) (show _ < a.life from h2.trans_le h.le) e

omit hG in
theorem lt_T {u s : ℝ≥0} (h1 : u < s) (hs : (s : ℝ≥0∞) < τ) : (u : ℝ≥0∞) < T := (ENNReal.coe_lt_coe.2 h1).trans (hs.trans_le h.last.le)

omit hG in
theorem st {s : ℝ≥0} (h0 : 0 < s) (hs : (s : ℝ≥0∞) < τ) : ∃ t V, Stand a s t V :=
  h.stand w a s h.fine h0 (hs.trans_le (h.last.le.trans h.le))

/-- A point on a side of the path. -/
theorem path_at {t : ℝ → ℝ≥0} {V : ℝ → ℝ} {j : Kind} (hj : j = .l ∨ j = .r) {s : ℝ≥0} (hs : (s : ℝ≥0∞) < τ) (hS : Stand a s t V) {x q : ℝ}
    (h1 : View a O Y s x q) (h2 : Kd a j s q) : G x = pt (a.η (t q)) ∧ 0 < t q ∧ t q < s := by
  have a1 := h.lo_le s; have a2 := h.le_hi s
  obtain ⟨b1, b2, b3⟩ := hS.path q (by rcases hj with rfl | rfl <;> simp only [Kd] at h2 <;> constructor <;> linarith [h2.1, h2.2])
    (by rcases hj with rfl | rfl <;> simp only [Kd] at h2 <;> intro h3 <;> linarith [h2.1, h2.2])
  exact ⟨h.at_lim hG hs h1 b3, b1, b2⟩

/-- A free point. -/
theorem free_at {t : ℝ → ℝ≥0} {V : ℝ → ℝ} {j : Kind} (hj : j = .n ∨ j = .p) {s : ℝ≥0} (hs : (s : ℝ≥0∞) < τ) (hS : Stand a s t V) {x q : ℝ}
    (h1 : View a O Y s x q) (h2 : Kd a j s q) : G x = realPt (V q) ∧ (∀ u ≤ s, a.η u ≠ (V q : ℂ)) ∧
      ∀ u : ℝ≥0, (u : ℝ≥0∞) ≤ T → a.η u = (V q : ℂ) → (u : ℝ≥0∞) = T ∨ (u : ℝ≥0∞) = τ := by
  have a1 := h.lo_le s; have a2 := h.le_hi s
  obtain ⟨b1, b2⟩ := hS.free q (by rcases hj with rfl | rfl <;> simp only [Kd] at h2 <;> intro h3 <;> linarith [h3.1, h3.2])
  exact ⟨h.at_lim hG hs h1 b1, b2, fun u hu hu' => h.shore.miss s x q (V q) u hs h1 b1 b2 hu hu'⟩

/-- On one kind the boundary values are different. -/
theorem inj {j : Kind} {x x' : ℝ} (h1 : Is a O Y τ j x) (h2 : Is a O Y τ j x') (hlt : x < x') : G x ≠ G x' := fun e => by
  obtain ⟨s, q, q', a0, a1, a2, a3, a4, a5⟩ := h.two h1 h2
  obtain ⟨t, V, hS⟩ := h.st a0 a1
  have hq := h.flow.ord s x x' q q' a1 a2 a4 hlt
  have side : ∀ {j : Kind}, (j = .l ∨ j = .r) → Kd a j s q → Kd a j s q' → t q = t q' := fun hj k1 k2 => by
    obtain ⟨b1, -, b2⟩ := h.path_at hG hj a1 hS a2 k1
    obtain ⟨b1', -, b2'⟩ := h.path_at hG hj a1 hS a4 k2
    exact h.eta_inj (h.lt_T b2 a1) (h.lt_T b2' a1) (pt_inj (b1.symm.trans (e.trans b1')))
  have free : ∀ {j : Kind}, (j = .n ∨ j = .p) → Kd a j s q → Kd a j s q' → V q = V q' := fun hj k1 k2 => by
    have b1 := (h.free_at hG hj a1 hS a2 k1).1
    have b2 := (h.free_at hG hj a1 hS a4 k2).1
    have := pt_inj (show pt ((V q : ℝ) : ℂ) = pt ((V q' : ℝ) : ℂ) from b1.symm.trans (e.trans b2))
    exact_mod_cast this
  cases j
  · exact (hS.monoL a3 a5 hq).ne (free (Or.inl rfl) a3 a5)
  · exact (hS.incL a3 a5 hq).ne (side (Or.inl rfl) a3 a5)
  · exact (hS.decR a3 a5 hq).ne' (side (Or.inr rfl) a3 a5)
  · exact (hS.monoR a3 a5 hq).ne (free (Or.inr rfl) a3 a5)

theorem fib (g : Sph) : {x | (∃ j, Is a O Y τ j x) ∧ G x = g}.Finite := by
  have h1 : ∀ j : Kind, {x | Is a O Y τ j x ∧ G x = g}.Finite := fun j => Subsingleton.finite fun x hx y hy => by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h2 | h2
    · exact h.inj hG hx.1 hy.1 h2 (hx.2.trans hy.2.symm)
    · exact h.inj hG hy.1 hx.1 h2 (hy.2.trans hx.2.symm)
  refine ((((h1 .n).union (h1 .l)).union (h1 .r)).union (h1 .p)).subset ?_
  rintro x ⟨⟨j, hj⟩, hx⟩
  cases j
  · exact Or.inl (Or.inl (Or.inl ⟨hj, hx⟩))
  · exact Or.inl (Or.inl (Or.inr ⟨hj, hx⟩))
  · exact Or.inl (Or.inr ⟨hj, hx⟩)
  · exact Or.inr ⟨hj, hx⟩

/-- A point whose limit is a real point is free, or the limit is on the path. -/
theorem real_on {x r : ℝ} (hx : ¬ Good a O Y τ x) (hr : G x = realPt r) : realPt r ∈ (cutE a T).trace := by
  have : (𝓝[H] (x : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot x
  obtain ⟨g, h1, h2⟩ := h.shore.land x
  rw [tendsto_nhds_unique (hG x) h1] at hr
  rcases h2 with h2 | ⟨s, q, a0, a1, a2⟩
  · exact h2 r hr
  obtain ⟨t, V, hS⟩ := h.st a0 a1
  obtain ⟨u, hu, hu'⟩ := hS.ends q (by
    by_contra hn
    push Not at hn
    exact hx ⟨s, q, a0, a1, a2, hn.1, hn.2.1, hn.2.2⟩)
  have h3 := h.at_lim hG a1 a2 hu'
  rw [tendsto_nhds_unique (hG x) h1, hr] at h3
  rw [h3]
  exact (N11_1Rep.pt_mem_cut h.fine h.le _).2 ⟨u, (ENNReal.coe_le_coe.2 hu).trans (a1.le.trans h.last.le), rfl⟩

end Site

end IGBlueprint.Lib.N11_4Rno
