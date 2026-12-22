import IGBlueprint.Lib.N9_3FinPiece
import IGBlueprint.Lib.N7_3FinRuns

/-!
# Node 9.3: the pieces of a pass

For a pass with regular stages: the outer cumulative weights are bounded by the bound of the wall
(`St.cum_out`), the charts keep the outer rim outside (`Trav.rim`), the number of pieces is bounded by
the number of steps of the wall (`count_le`), and the arc is covered by the outer rim and the images
of the active pieces (`arc_cover`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Classical

namespace IGBlueprint.Lib.N9_3Fin

open IGBlueprint
open IGBlueprint.Lib.N7_3Fin

/-- The closed outer ray with both ends. -/
def Rim (s : Side) : Set Sph := {p | p = pt 0 ∨ p = pole ∨ p ∈ s.physicalRay}

theorem rim_real {s : Side} {x : ℝ} (h : 0 ≤ s.sign * x) : realPt x ∈ Rim s := by
  rcases h.eq_or_lt with h | h
  · left
    rw [(mul_eq_zero.1 h.symm).resolve_left (sign_ne s), realPt_zero]
  · exact Or.inr (Or.inr ⟨x, h, rfl⟩)

theorem rim_cases {s : Side} {p : Sph} (h : p ∈ Rim s) :
    p = pole ∨ ∃ x : ℝ, 0 ≤ s.sign * x ∧ p = realPt x := by
  rcases h with rfl | rfl | ⟨x, hx, rfl⟩
  · exact Or.inr ⟨0, by simp, realPt_zero.symm⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨x, (show 0 < s.sign * x from hx).le, rfl⟩

theorem rim_sub (s : Side) : Rim s ⊆ closure half := by
  intro p hp
  rcases rim_cases hp with rfl | ⟨x, -, rfl⟩
  · exact N17_2Chart.pole_mem
  · exact realPt_mem x

/-- The charts of a walk keep the outer rim. -/
theorem _root_.IGBlueprint.Lib.N7_3Fin.Trav.rim {s : Side} {f : SphereMap} {P : Curve}
    (h : Trav s f P) : MapsTo f (Rim s) (Rim s) := by
  intro p hp
  rcases rim_cases hp with rfl | ⟨x, hx, rfl⟩
  · exact Or.inr (Or.inl h.emb.inf)
  · obtain ⟨g, hg, -⟩ := h.real
    rw [hg x hx]
    refine rim_real (not_lt.1 fun hn => ?_)
    have h1 : f (realPt x) ∈ s.opp.physicalRay := by rw [hg x hx]; exact mem_opp.2 hn
    have h2 := mem_opp.1 (h.of_opp (realPt_mem x) h1)
    linarith

variable {k : ℝ} {s : Side} {u : Wall} {f : SphereMap} {w : Word}

/-- **The cumulative weights on the outer side.** -/
theorem _root_.IGBlueprint.Lib.N7_3Fin.Hgt.cum_out {P : Curve} (hb : Hgt k s u f (w.heights k))
    (hT : Trav s f P) (hk : ordinary k) (hw : w.ordered) {B : ℝ} (hB : 0 ≤ B)
    (hu : ∀ r, 0 ≤ r → u.val r ≤ B) {r : ℝ} (hr : 0 ≤ r) : w.cum s r ≤ B := by
  obtain ⟨S, hS, h⟩ := hb
  have hne : ∀ᶠ z in 𝓝[>] r, s.sign * z ∉ S ∪ spots w s := by
    have h1 : ((fun z => s.sign * z) ⁻¹' (S ∪ spots w s : Set ℝ)).Finite :=
      (hS.union (Finset.finite_toSet _)).preimage fun x _ y _ e => mul_left_cancel₀ (sign_ne s) e
    have h2 : ((fun z => s.sign * z) ⁻¹' (S ∪ spots w s : Set ℝ) \ {r})ᶜ ∈ 𝓝 r :=
      (h1.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    filter_upwards [nhdsWithin_le_nhds h2, self_mem_nhdsWithin] with z hz hz' hm
    exact hz ⟨hm, (show r < z from hz').ne'⟩
  obtain ⟨z, h1, h2, h3⟩ := ((cum_right_cont hw s r).and (hne.and self_mem_nhdsWithin)).exists
  have hz : 0 < z := lt_of_le_of_lt hr h3
  rw [mem_union, not_or] at h2
  have h4 : s.sign * (s.sign * z) = z := by rw [← mul_assoc, sign_sq, one_mul]
  have h5 := heights_cum (k := k) hw s (x := s.sign * z) (by rw [h4]; exact hz) (not_spot h2.2)
  rw [h4, h1] at h5
  have hno : f (realPt (s.sign * z)) ∉ s.opp.physicalRay := fun hm => by
    have := mem_opp.1 (hT.of_opp (realPt_mem _) hm)
    rw [h4] at this
    linarith
  have h6 := (h _ h2.1).2.1 hno
  rw [h5] at h6
  have h7 := mul_left_cancel₀ (mul_ne_zero (sign_ne s) (lam_pos hk.1).ne') h6
  have h8 : seen s u f (s.sign * z) ≤ B := by
    unfold seen
    split_ifs
    · exact hu _ (abs_nonneg _)
    · exact hB
  linarith

/-! ### The number of pieces -/

theorem count_le (k : ℝ) (s : Side) {u : Wall} (hu : u.valid) :
    (ahead (passWord k s u) s).card ≤ u.steps.length + 1 := by
  have h1 : (passWord k s u).atSide s = (u.change fun x => -2 + x).marks s := by
    cases s <;> rfl
  have h2 : (spots (passWord k s u) s).card ≤ u.steps.length + 1 := by
    unfold spots
    rw [h1, change_steps hu]
    refine (List.toFinset_card_le _).trans (le_of_eq ?_)
    simp [Wall.marks]
  exact (Finset.card_filter_le _ _).trans h2

/-- The piece appended by a cursor. -/
def pieceOf (k : ℝ) (s : Side) (c : Cursor) : Curve :=
  if c.w.ready then (sampleStage (k, c.w, c.h)).path
  else if c.w.sites s ∩ s.ray = ∅ then alongRay s else linePiece 0 (nextMark c.w s)

theorem step_past {c : Cursor} (hc : c.done = false) :
    (c.step k s).past = c.past.join ((pieceOf k s c).map c.chart) := by
  unfold Cursor.step pieceOf
  rw [hc]
  simp only [Bool.false_eq_true, ite_false]
  by_cases hr : c.w.ready
  · simp only [hr, ite_true]
    unfold Cursor.activeStep
    by_cases hl : (sampleStage (k, c.w, c.h)).life = ⊤
    · simp only [hl, ite_true]
      rfl
    · simp only [hl, ite_false]
  · simp only [hr, ite_false]
    unfold Cursor.connect
    by_cases hE : c.w.sites s ∩ s.ray = ∅
    · simp only [hE, ite_true]
      rfl
    · simp only [hE, ite_false]
      rfl

theorem piece_facts {c : Cursor}
    (hfit : c.w.ready → Fit s c.w (sampleStage (k, c.w, c.h))) :
    (pieceOf k s c).start = pt 0 ∧ (pieceOf k s c).trace ⊆ closure half ∧
      (¬ c.w.ready → (pieceOf k s c).trace ⊆ Rim s) := by
  unfold pieceOf
  by_cases hr : c.w.ready
  · simp only [hr, ite_true]
    exact ⟨(hfit hr).walk.start, (hfit hr).walk.sub, fun h => absurd trivial h⟩
  · simp only [hr, ite_false]
    by_cases hE : c.w.sites s ∩ s.ray = ∅
    · simp only [hE, ite_true]
      have h1 : (alongRay s).trace ⊆ Rim s := by
        rw [alongRay_trace]
        rintro _ (rfl | ⟨x, hx, rfl⟩)
        · exact Or.inr (Or.inl rfl)
        · exact rim_real hx
      exact ⟨N14_1.alongRay_start s, h1.trans (rim_sub s), fun _ => h1⟩
    · simp only [hE, ite_false]
      have hpos : 0 < s.sign * nextMark c.w s :=
        (Finset.mem_filter.1 (nextMark_spec hE).1).2
      obtain ⟨h3, -, h5⟩ := trav_translate hpos
      have h1 : (linePiece 0 (nextMark c.w s)).trace ⊆ Rim s := by
        rw [h5]
        rintro _ ⟨x, hx, rfl⟩
        exact rim_real hx.1
      exact ⟨h3.walk.start, h1.trans (rim_sub s), fun _ => h1⟩

variable {p : Pass}

/-- The point `q` lies on the image of the active piece number `m`. -/
def OnPiece (p : Pass) (m : ℕ) (q : Sph) : Prop :=
  (p.cursor m).done = false ∧ (p.cursor m).w.ready ∧
    ∃ y ∈ (sampleStage (p.k, (p.cursor m).w, (p.cursor m).h)).path.trace, (p.cursor m).chart y = q

theorem past_succ (hk : ordinary p.k) (hu : p.data.valid) (hR : Regular p) {n : ℕ}
    (h : (p.cursor n).done = false) {q : Sph} (hq : q ∈ (p.cursor (n + 1)).past.trace) :
    q ∈ (p.cursor n).past.trace ∨ q ∈ Rim p.side ∨ OnPiece p n q := by
  have hS := (st_all hk hu hR n h).1
  obtain ⟨h1, h2, h3⟩ := piece_facts (hR n h)
  obtain ⟨h4, -, h5⟩ := map_facts h2 hS.trav.emb.cont
  rw [cursor_succ, step_past h, trace_join (by rw [h4, h1, hS.trav.tip]), h5] at hq
  rcases hq with hq | ⟨y, hy, rfl⟩
  · exact Or.inl hq
  · by_cases hr : (p.cursor n).w.ready
    · refine Or.inr (Or.inr ⟨h, hr, y, ?_, rfl⟩)
      unfold pieceOf at hy
      rwa [ite_eq_left hr] at hy
    · exact Or.inr (Or.inl (hS.trav.rim (h3 hr hy)))

theorem past_cover (hk : ordinary p.k) (hu : p.data.valid) (hR : Regular p) :
    ∀ n, (∀ m < n, (p.cursor m).done = false) → ∀ q ∈ (p.cursor n).past.trace,
      q ∈ Rim p.side ∨ ∃ m < n, OnPiece p m q := by
  intro n
  induction n with
  | zero =>
    intro _ q hq
    have h1 : (p.cursor 0).past.trace = {pt 0} := DefectA06.trace_const _
    rw [h1] at hq
    exact Or.inl (Or.inl hq)
  | succ n ih =>
    intro hn q hq
    rcases past_succ hk hu hR (hn n (Nat.lt_succ_self n)) hq with h | h | h
    · rcases ih (fun m hm => hn m (hm.trans (Nat.lt_succ_self n))) q h with h | ⟨m, hm, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨m, hm.trans (Nat.lt_succ_self n), h⟩
    · exact Or.inl h
    · exact Or.inr ⟨n, Nat.lt_succ_self n, h⟩

/-- **The arc is covered by the outer rim and the active pieces.** -/
theorem arc_cover (hk : ordinary p.k) (hu : p.data.valid) (hR : Regular p) {N : ℕ}
    (hN : p.data.steps.length + 2 ≤ N) {q : Sph} (hq : q ∈ p.arc.trace) :
    q ∈ Rim p.side ∨ ∃ m < N, OnPiece p m q := by
  obtain ⟨n, h0, h1⟩ := exists_end hk hu hR
  have h2 := (st_all hk hu hR n h0).2
  have h3 := h2.trans' (Nat.le_add_right _ _) |>.trans (count_le p.k p.side hu)
  unfold Pass.arc at hq
  rw [length_eq h0 h1] at hq
  have h4 : ∀ m < n + 1, (p.cursor m).done = false := fun m hm => by
    by_contra hc
    rw [Bool.not_eq_false] at hc
    rw [cursor_done hc n (by omega), hc] at h0
    exact Bool.noConfusion h0
  rcases past_cover hk hu hR (n + 1) h4 q hq with h | ⟨m, hm, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨m, by omega, h⟩

/-- The conditions of the estimate of one piece, at every cursor. -/
theorem cursor_facts (hk : ordinary p.k) (hu : p.data.valid) (hR : Regular p) {B : ℝ} (hB : 0 ≤ B)
    (hub : ∀ r, 0 ≤ r → p.data.val r ≤ B) {n : ℕ} (h : (p.cursor n).done = false) :
    (∀ z, 0 ≤ z → (p.cursor n).w.cum p.side z ≤ B) ∧
      (∀ z, 0 ≤ z → avoid p.k ≤ (p.cursor n).w.cum p.side.opp z) ∧
      Emb (p.cursor n).chart ∧ MapsTo (p.cursor n).chart (Rim p.side) (Rim p.side) := by
  have hS := (st_all hk hu hR n h).1
  exact ⟨fun z hz => hS.hgt.cum_out hS.trav hk hS.ord hB hub hz,
    fun z hz => hS.hgt.cum_opp hk hS.ord hz, hS.trav.emb, hS.trav.rim⟩

end IGBlueprint.Lib.N9_3Fin
