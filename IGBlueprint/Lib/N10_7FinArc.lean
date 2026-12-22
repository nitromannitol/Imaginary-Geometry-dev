import IGBlueprint.Lib.N10_7FinSts
import IGBlueprint.Lib.N10_7FinFst
import IGBlueprint.Lib.N10_7FinVis
import IGBlueprint.Lib.N10_7FinThr

/-!
# Node 10.7: the arc of a pass at low points

At the points where the outer chart is low, the arc of a pass away from the tested end is its first piece, the
arc of a pass toward the tested end is its last piece, and a connector there is the whole bank.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_7Fin

open IGBlueprint
open IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N9_3Fin (Cht pieceOf Rim rim_cases rim_real rim_sub)

variable {p : Pass} {Φ : SphereMap} {r : ℝ} {m : ℕ} {q : Sph}

/-- The arc of a pass away from the tested end. -/
theorem arc_first (hk : ordinary p.k) (hu : p.data.valid) (hR : Regular p)
    (h0 : (p.cursor m).done = false) (h1 : (p.cursor (m + 1)).done = true)
    (h : ∀ n ≤ m, 0 < n → PieceHigh p Φ r n) (hq : Φ q ∈ lowC r) :
    q ∈ p.arc.trace ↔ q ∈ (pieceOf p.k p.side (p.cursor 0)).trace := by
  rw [arc_pieces hk hu hR h0 h1]
  constructor
  · rintro ⟨n, hn, z, hz, rfl⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · exact hz
    · exact absurd hq (h n hn hn0 z hz)
  · exact fun h2 => ⟨0, Nat.zero_le _, q, h2, rfl⟩

theorem past_mono (hk : ordinary p.k) (hu : p.data.valid) (hR : Regular p)
    (h0 : (p.cursor m).done = false) {n : ℕ} (hn : n < m) :
    (p.cursor n).chart '' (pieceOf p.k p.side (p.cursor n)).trace ⊆ (p.cursor m).past.trace := by
  induction m with
  | zero => exact absurd hn (Nat.not_lt_zero n)
  | succ m ih =>
    have h2 := nd_le h0 (Nat.le_succ m)
    rw [(N12_1Fin.past_next hk hu hR h2).2.2]
    rcases (Nat.lt_succ_iff.1 hn).lt_or_eq with h3 | rfl
    · exact (ih h2 h3).trans subset_union_left
    · exact subset_union_right

/-- The arc of a pass toward the tested end. -/
theorem arc_last (hk : ordinary p.k) (hu : p.data.valid) (hR : Regular p)
    (h0 : (p.cursor m).done = false) (h1 : (p.cursor (m + 1)).done = true)
    (h : PastHigh p Φ r m) (hq : Φ q ∈ lowC r) :
    q ∈ p.arc.trace ↔ q ∈ (p.cursor m).chart '' (pieceOf p.k p.side (p.cursor m)).trace := by
  rw [arc_pieces hk hu hR h0 h1]
  constructor
  · rintro ⟨n, hn, h2⟩
    rcases hn.lt_or_eq with h3 | rfl
    · exact absurd hq (h q (past_mono hk hu hR h0 h3 h2))
    · exact h2
  · exact fun h2 => ⟨m, le_rfl, h2⟩

/-- A connector is part of the bank. -/
theorem line_rim (hr : ¬ (p.cursor 0).w.ready) :
    (pieceOf p.k p.side (p.cursor 0)).trace ⊆ Rim p.side := by
  intro q hq
  unfold pieceOf at hq
  rw [ite_eq_right hr] at hq
  split_ifs at hq with hE
  · rwa [rim_trace] at hq
  · rw [(trav_translate (mem_ahead.1 (nextMark_spec hE).1).2).2.2] at hq
    obtain ⟨x, hx, rfl⟩ := hq
    exact rim_real hx.1

/-- The first connector is the bank at low points. -/
theorem first_rim (hu : p.data.valid) (hr : ¬ (p.cursor 0).w.ready) (hF : FarHigh p Φ r)
    (hq : Φ q ∈ lowC r) : q ∈ (pieceOf p.k p.side (p.cursor 0)).trace ↔ q ∈ Rim p.side := by
  refine ⟨fun h => line_rim hr h, fun h => ?_⟩
  rcases rim_cases h with rfl | ⟨x, hx, rfl⟩
  · exact absurd hq hF.1
  · have e : x = p.side.sign * (p.side.sign * x) := (sgn _ _).symm
    rw [e] at hq ⊢
    refine line_first hu hr hx fun i hi => ?_
    by_contra h2
    exact hF.2 i hi _ (not_le.1 h2).le hq

/-- The last connector is the bank at low points. -/
theorem last_rim (hk : ordinary p.k) (hu : p.data.valid) (hR : Regular p)
    (h0 : (p.cursor m).done = false) (h1 : (p.cursor (m + 1)).done = true) (hr : ¬ (p.cursor m).w.ready)
    {t : ℝ} (hp : Pos p m t) (ht : ∀ x, 0 ≤ x → x ≤ t → Φ (realPt (p.side.sign * x)) ∉ lowC r)
    (hq : Φ q ∈ lowC r) :
    q ∈ (p.cursor m).chart '' (pieceOf p.k p.side (p.cursor m)).trace ↔ q ∈ Rim p.side := by
  have hl := last_of_done hk hu hR h0 h1
  have hT := (st_all hk hu hR m h0).1.trav
  have e : (pieceOf p.k p.side (p.cursor m)).trace = Rim p.side := by
    unfold isLast at hl
    unfold pieceOf
    rw [ite_eq_right hr] at hl ⊢
    rw [ite_eq_left hl, rim_trace]
  rw [e]
  obtain ⟨g, g1, g2, g3, g4⟩ := order_onto hT
  have hg0 : g 0 = t := by
    have h2 := g1 0 le_rfl
    rw [mul_zero, realPt_zero, hp.tip] at h2
    have h3 : p.side.sign * t = p.side.sign * g 0 := by
      exact (N7_3Fin.realPt_inj h2.symm).symm
    rw [← sgn p.side t, h3, sgn]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rcases rim_beyond hk hu hR h0 hp hz with h2 | ⟨y, hy, h2⟩
    · rw [h2]; exact Or.inr (Or.inl rfl)
    · rw [h2]; exact rim_real (by rw [sgn]; exact hp.nn.trans hy)
  · intro h
    rcases rim_cases h with rfl | ⟨x, hx, rfl⟩
    · exact ⟨pole, Or.inr (Or.inl rfl), hT.emb.inf⟩
    · have e2 : x = p.side.sign * (p.side.sign * x) := (sgn _ _).symm
      rw [e2] at hq ⊢
      have h3 : t ≤ p.side.sign * x := by
        by_contra h3
        exact ht _ hx (not_le.1 h3).le hq
      obtain ⟨y, hy, hgy⟩ := g4 _ (hg0.le.trans h3)
      exact ⟨realPt (p.side.sign * y), rim_real (by rw [sgn]; exact hy), by rw [g1 y hy, hgy]⟩

/-! ### The readiness of the last cursor -/

theorem ready_of_total {k : ℝ} {s : Side} {u : Wall} {h : HField} {c : Cursor} (hk : ordinary k)
    (hS : St k s u h c) (hE : c.w.sites s ∩ s.ray = ∅) (hu : 0 < u.top)
    (hopp : avoid k ≤ c.w.cum s.opp 0) : c.w.ready := by
  refine N42_1Fin.ready_iff.2 ⟨hS.ord, fun σ => ?_⟩
  rcases side_cases σ s with rfl | rfl
  · have h1 : c.w.cum σ 0 = c.w.total σ := by
      refine N10_6Fin.cum_far fun m hm => ?_
      by_contra h2
      have h3 : m.1 ∈ c.w.sites σ := ⟨m.2, hm⟩
      refine (eq_empty_iff_forall_notMem.1 hE) m.1 ⟨h3, ?_⟩
      have h4 := N7_3Fin.signs hS.ord σ m hm
      have h5 : m.1 ≠ 0 := fun h => h2 (by rw [h, abs_zero])
      exact lt_of_le_of_ne h4 (mul_ne_zero (sign_ne σ) h5).symm
    rw [h1, (total_eq hk hS).1]; linarith
  · refine lt_of_lt_of_le ?_ hopp
    unfold avoid; linarith [hk.1]

/-- With a positive last value the last piece is complete. -/
theorem last_ready {B : ℝ} (hk : ordinary p.k) (hu : p.data.valid) (hR : Regular p) (hB : 0 ≤ B)
    (hv : ∀ t, 0 ≤ t → p.data.val t ≤ B) (h0 : (p.cursor m).done = false)
    (h1 : (p.cursor (m + 1)).done = true) (ht : 0 < p.data.top) :
    (p.cursor m).w.ready ∧ (stg p m).life = ⊤ := by
  have hl := last_of_done hk hu hR h0 h1
  have hS := (st_all hk hu hR m h0).1
  have h2 : (p.cursor m).w.ready := by
    by_contra hr
    refine hr (ready_of_total hk hS ?_ ht ?_)
    · unfold isLast at hl
      rwa [ite_eq_right hr] at hl
    · exact (N9_3Fin.cursor_facts hk hu hR hB hv h0).2.1 0 le_rfl
  unfold isLast at hl
  rw [ite_eq_left h2] at hl
  exact ⟨h2, hl⟩

variable {Ω X₀ : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace X₀]
  {k : ℝ} {s : Side} {B : ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {prior : Ω → X₀} {F : Ω → Pass}

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

/-- With a last value of at most `0` no piece is complete. -/
theorem never_complete (hk : ordinary k) (hF : Pass.fresh P k prior F) (hFk : ∀ ω, (F ω).k = k)
    (hFs : ∀ ω, (F ω).side = s) (hB : 0 ≤ B)
    (hg : ∀ᵐ ω ∂P, Regular (F ω) ∧ (F ω).data.valid ∧ ∀ t, 0 ≤ t → (F ω).data.val t ≤ B)
    (ht : ∀ᵐ ω ∂P, (F ω).data.top ≤ 0) :
    ∀ᵐ ω ∂P, ∀ m, Act (F ω) m → (stg (F ω) m).life ≠ ⊤ := by
  refine ae_all_iff.2 fun m => ?_
  have hU : MeasurableSet {q : (Unit × N8_1Fin.St) × Curve | q.2.finish = pole} :=
    ((measurableSet_singleton pole).preimage N17_2Ends.continuous_finish.measurable).preimage measurable_snd
  have h1 := piece_le hk hF hFk hFs (e := fun _ => ()) measurable_const hU (ε := 0) m (by
    filter_upwards [hg, ht] with ω ⟨a1, a2, a3⟩ a4
    refine ⟨a1, fun hact => ?_⟩
    have hk' : ordinary (F ω).k := by rw [hFk]; exact hk
    have hS := (st_all hk' a2 a1 m hact.1).1
    have h2 := ends_ae hk (s := (F ω).side) hact.2 (by
      have := (N9_3Fin.cursor_facts hk' a2 a1 hB a3 hact.1).2.1
      rwa [hFk] at this) (by rw [(total_eq hk' hS).1]; linarith)
    have h3 := ae_iff.1 h2
    simp only [not_not] at h3
    exact h3.le)
  have h2 : ∀ᵐ ω ∂P, ¬ (Act (F ω) m ∧ (stg (F ω) m).path.finish = pole) :=
    ae_iff.2 (le_antisymm (by simp only [not_not]; exact h1) bot_le)
  filter_upwards [h2, hg] with ω h3 ⟨a1, a2, a3⟩ hact hl
  refine h3 ⟨hact, ?_⟩
  have := finish_eq (a1 m hact.1 hact.2).gen
  exact this.trans (ite_eq_left hl)

end IGBlueprint.Lib.N10_7Fin
