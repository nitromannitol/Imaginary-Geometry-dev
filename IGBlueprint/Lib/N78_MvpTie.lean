import IGBlueprint.Lib.N78_MvpWal
import IGBlueprint.Lib.N78_MvpGlu
import IGBlueprint.Lib.N59_1FinTrkClk

/-!
# Node 78.1, `PathSidesStep`: all clauses for one stage, without probability

`pathSides_det`: the limit of the means of a stage has the values of `PathSides` at the path. `wideSides_det`: the same when the runs may touch the walls.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mvp

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib
open IGBlueprint.Lib.N78_Kmv (drv)
open IGBlueprint.Lib.N78_Mva (bar PathSides)
open IGBlueprint.Lib.N78_Mvc (OnWide WideFwd WideBwd WideSides)

variable {k : ℝ} {w : Word} {a : Stage} {G : ℂ → ℝ} {φ : ℂ → ℂ} {A : ℂ → ℝ} {s t : ℝ} {θ : ℝ → ℝ≥0}

theorem bL_le (E : Env k w a G) (T : ℝ≥0) : bL (drv a) T ≤ 0 := N11_1Rep.bm_nonpos (drv_c E.reg) T.coe_nonneg
theorem le_bR (E : Env k w a G) (T : ℝ≥0) : 0 ≤ bR (drv a) T := N11_1Rep.bp_nonneg (drv_c E.reg) T.coe_nonneg

/-! ### The four corners -/

/-- A wall of the left half line, then a run forward. -/
theorem wall_fwd (E : Env k w a G) (C : Ch a φ A s t) {s' x0 : ℝ} (hs' : s ≤ s') (h0 : s' < x0) (h1 : x0 < t) {n : ℤ} (hw : OnWall φ A s' x0 n)
    (hneg : ∀ x ∈ Ioo s' x0, (φ x).re < 0) (hθ : Tme a φ θ x0 t) (hm : StrictMonoOn θ (Ioo x0 t)) :
    HasVal k G φ A x0 t (-lam k - 2 * π * chi k * (n : ℝ)) := fun x hx => by
  obtain ⟨x', h2, h3⟩ := exists_between hx.2
  have C' := C.sub (hs'.trans h0.le) le_rfl
  obtain ⟨m, n', V⟩ := fwd_frame E C' hθ hm (x₀ := x') ⟨hx.1.trans h2, h3⟩
  obtain ⟨x₁, h4, M, h5, h6⟩ := (wall_seen E C V.lt V.alive h0 (Ioo_subset_Ioo hs' h1.le) hw).2 hneg
  have h7 := (pins E C V.alive (h4.2.trans hx.1) h6 (V.fr.pin ⟨hx.1, h2⟩)).1 (h5.trans_lt (V.mem x ⟨hx.1, h2⟩).1)
  rw [← h7]
  exact V.left E C' x ⟨hx.1, h2⟩

/-- A wall, then a run backward. -/
theorem wall_bwd (E : Env k w a G) (C : Ch a φ A s t) {s' x0 : ℝ} (hs' : s ≤ s') (h0 : s' < x0) (h1 : x0 < t) {n : ℤ} (hw : OnWall φ A s' x0 n)
    (hθ : Tme a φ θ x0 t) (hm : StrictAntiOn θ (Ioo x0 t)) :
    ((∀ x ∈ Ioo s' x0, 0 < (φ x).re) → HasVal k G φ A x0 t (lam k - 2 * π * chi k * ((n : ℝ) + 1))) ∧
    ((∀ x ∈ Ioo s' x0, (φ x).re < 0) → HasVal k G φ A x0 t (lam k - 2 * π * chi k * (n : ℝ))) := by
  have C' := C.sub (hs'.trans h0.le) le_rfl
  constructor <;> intro hsgn x hx <;> obtain ⟨x', h2, h3⟩ := exists_between hx.1 <;>
    obtain ⟨m, n', V⟩ := bwd_frame E C' hθ hm (x₀ := x') ⟨h2, h3.trans hx.2⟩
  · obtain ⟨x₁, h4, M, h5, h6⟩ := (wall_seen E C V.lt V.alive h0 (Ioo_subset_Ioo hs' h1.le) hw).1 hsgn
    have h7 := (pins E C V.alive (h4.2.trans hx.1) h6 (V.fr.pin ⟨h3, hx.2⟩)).2 ((V.mem x ⟨h3, hx.2⟩).2.trans_le h5)
    have h8 := V.right E C' x ⟨h3, hx.2⟩
    rw [h7] at h8
    push_cast at h8
    exact h8
  · obtain ⟨x₁, h4, M, h5, h6⟩ := (wall_seen E C V.lt V.alive h0 (Ioo_subset_Ioo hs' h1.le) hw).2 hsgn
    have h7 := (pins E C V.alive (h4.2.trans hx.1) h6 (V.fr.pin ⟨h3, hx.2⟩)).1 ((h5.trans (bL_le E _)).trans_lt (V.mem x ⟨h3, hx.2⟩).1)
    rw [← h7]
    exact V.right E C' x ⟨h3, hx.2⟩

/-- A run forward, then a wall. -/
theorem fwd_wall (E : Env k w a G) (C : Ch a φ A s t) {t' x0 : ℝ} (ht' : t' ≤ t) (h0 : s < x0) (h1 : x0 < t') {n : ℤ} (hw : OnWall φ A x0 t' n)
    (hθ : Tme a φ θ s x0) (hm : StrictMonoOn θ (Ioo s x0)) :
    ((∀ x ∈ Ioo x0 t', 0 < (φ x).re) → HasVal k G φ A s x0 (-lam k - 2 * π * chi k * (n : ℝ))) ∧
    ((∀ x ∈ Ioo x0 t', (φ x).re < 0) → HasVal k G φ A s x0 (-lam k - 2 * π * chi k * ((n : ℝ) - 1))) := by
  have C' := C.sub le_rfl (h1.le.trans ht')
  constructor <;> intro hsgn x hx <;> obtain ⟨x', h2, h3⟩ := exists_between hx.2 <;>
    obtain ⟨m, n', V⟩ := fwd_frame E C' hθ hm (x₀ := x') ⟨hx.1.trans h2, h3⟩
  · obtain ⟨x₁, h4, M, h5, h6⟩ := (wall_seen E C V.lt V.alive h1 (Ioo_subset_Ioo h0.le ht') hw).1 hsgn
    have h7 := (pins E C V.alive (hx.2.trans h4.1) (V.fr.pin ⟨hx.1, h2⟩) h6).1 ((V.mem x ⟨hx.1, h2⟩).2.trans_le ((le_bR E _).trans h5))
    rw [h7]
    exact V.left E C' x ⟨hx.1, h2⟩
  · obtain ⟨x₁, h4, M, h5, h6⟩ := (wall_seen E C V.lt V.alive h1 (Ioo_subset_Ioo h0.le ht') hw).2 hsgn
    have h7 := (pins E C V.alive (hx.2.trans h4.1) (V.fr.pin ⟨hx.1, h2⟩) h6).2 (h5.trans_lt (V.mem x ⟨hx.1, h2⟩).1)
    rw [h7]
    push_cast
    rw [add_sub_cancel_right]
    exact V.left E C' x ⟨hx.1, h2⟩

/-- A run backward, then a wall of the right half line. -/
theorem bwd_wall (E : Env k w a G) (C : Ch a φ A s t) {t' x0 : ℝ} (ht' : t' ≤ t) (h0 : s < x0) (h1 : x0 < t') {n : ℤ} (hw : OnWall φ A x0 t' n)
    (hpos : ∀ x ∈ Ioo x0 t', 0 < (φ x).re) (hθ : Tme a φ θ s x0) (hm : StrictAntiOn θ (Ioo s x0)) :
    HasVal k G φ A s x0 (lam k - 2 * π * chi k * (n : ℝ)) := fun x hx => by
  have C' := C.sub le_rfl (h1.le.trans ht')
  obtain ⟨x', h2, h3⟩ := exists_between hx.1
  obtain ⟨m, n', V⟩ := bwd_frame E C' hθ hm (x₀ := x') ⟨h2, h3.trans hx.2⟩
  obtain ⟨x₁, h4, M, h5, h6⟩ := (wall_seen E C V.lt V.alive h1 (Ioo_subset_Ioo h0.le ht') hw).1 hpos
  have h7 := (pins E C V.alive (hx.2.trans h4.1) (V.fr.pin ⟨h3, hx.2⟩) h6).1 ((V.mem x ⟨h3, hx.2⟩).2.trans_le h5)
  rw [h7]
  exact V.right E C' x ⟨h3, hx.2⟩

/-! ### The clauses, with runs which may touch the walls -/

theorem run_zero (E : Env k w a G) : a.path.run 0 = pt 0 := by
  obtain ⟨κ, R, hrun⟩ := N62_8Fin.stage_clock E.reg E.pos 0
  rw [hrun 0 ⟨le_rfl, one_pos⟩, R.zero, E.facts.gen.1.1]

theorem fwd_times (E : Env k w a G) (h : WideFwd φ a.path s t) : ∃ θ, Tme a φ θ s t ∧ StrictMonoOn θ (Ioo s t) := by
  obtain ⟨τ, h1, h2⟩ := h; exact (times E.reg E.pos h1.1 h1.2).1 h2

theorem bwd_times (E : Env k w a G) (h : WideBwd φ a.path s t) : ∃ θ, Tme a φ θ s t ∧ StrictAntiOn θ (Ioo s t) := by
  obtain ⟨τ, h1, h2⟩ := h; exact (times E.reg E.pos h1.1 h1.2).2 h2

/-- The sign next to a point of the wall. -/
theorem near_sign (C : Ch a φ A s t) {x0 y : ℝ} (hx : x0 ∈ Ioo s t) (h : φ x0 = (y : ℂ)) (hy : y ≠ 0) : ∃ l r, s ≤ l ∧ l < x0 ∧ x0 < r ∧ r ≤ t ∧
    ∀ x ∈ Ioo l r, (0 < y → 0 < (φ x).re) ∧ (y < 0 → (φ x).re < 0) := by
  have h1 := real_tendsto C hx
  have h2 : (φ x0).re = y := by rw [h, Complex.ofReal_re]
  have h3 : ∀ᶠ x : ℝ in 𝓝 x0, (0 < y → 0 < (φ x).re) ∧ (y < 0 → (φ x).re < 0) := by
    rcases lt_or_gt_of_ne hy with h4 | h4
    · filter_upwards [h1.tendsto.eventually (gt_mem_nhds (show (φ x0).re < 0 by rwa [h2]))] with x hx using ⟨fun h => absurd h4 (lt_asymm h), fun _ => hx⟩
    · filter_upwards [h1.tendsto.eventually (lt_mem_nhds (show 0 < (φ x0).re by rwa [h2]))] with x hx using ⟨fun _ => hx, fun h => absurd h4 (lt_asymm h)⟩
  obtain ⟨l, r, h4, h5⟩ := mem_nhds_iff_exists_Ioo_subset.1 h3
  exact ⟨max s l, min t r, le_max_left _ _, max_lt hx.1 h4.1, lt_min hx.2 h4.2, min_le_left _ _, fun x hx =>
    h5 ⟨(le_max_right _ _).trans_lt hx.1, hx.2.trans_le (min_le_right _ _)⟩⟩

theorem OnWall.sub {n : ℤ} (h : OnWall φ A s t n) {s' t' : ℝ} (hs : s ≤ s') (ht : t' ≤ t) : OnWall φ A s' t' n := fun x hx => h x (Ioo_subset_Ioo hs ht hx)

/-- **The clauses for the runs which may touch the walls.** -/
theorem wideSides_det (E : Env k w a G) : WideSides k a.path.finiteTrace G a.path := by
  refine ⟨fun φ A hch s t hst hφ => ?_, fun φ A hch s x0 t h1 h2 hφ hx n => ?_, fun y hy φ A hch s x0 t h1 h2 hφ hx n => ?_⟩
  · have C := ch_of hch hφ
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨θ, hθ, hm⟩ := fwd_times E h; exact fwd_val E C hθ hm hst
    · obtain ⟨θ, hθ, hm⟩ := bwd_times E h; exact bwd_val E C hθ hm hst
  · have C := ch_of hch hφ
    have h0 : φ x0 = 0 := OnePoint.coe_injective (hx.trans (run_zero E))
    refine ⟨fun hw h => ?_, fun h hw => ?_⟩
    · obtain ⟨θ, hθ, hm⟩ := fwd_times E h
      refine wall_fwd E C le_rfl h1 h2 hw (fun x hx => ?_) hθ hm
      have := wall_before C ⟨h1, h2⟩ (fun x hx => (hw x hx).1) hx
      rwa [h0, Complex.zero_re] at this
    · obtain ⟨θ, hθ, hm⟩ := bwd_times E h
      refine bwd_wall E C le_rfl h1 h2 hw (fun x hx => ?_) hθ hm
      have := wall_after C ⟨h1, h2⟩ (fun x hx => (hw x hx).1) hx
      rwa [h0, Complex.zero_re] at this
  · have C := ch_of hch hφ
    obtain ⟨l, r, h3, h4, h5, h6, h7⟩ := near_sign C ⟨h1, h2⟩ hx hy
    refine ⟨fun hw h => ?_, fun h hw => ?_⟩
    · obtain ⟨θ, hθ, hm⟩ := bwd_times E h
      have h8 := wall_bwd E C h3 h4 h2 (OnWall.sub hw h3 le_rfl) hθ hm
      rcases lt_or_gt_of_ne hy with h9 | h9
      · rw [ite_eq_right (not_lt.2 h9.le), add_zero]
        exact h8.2 fun x hx => (h7 x ⟨hx.1, hx.2.trans h5⟩).2 h9
      · rw [ite_eq_left h9]
        exact h8.1 fun x hx => (h7 x ⟨hx.1, hx.2.trans h5⟩).1 h9
    · obtain ⟨θ, hθ, hm⟩ := fwd_times E h
      have h8 := fwd_wall E C h6 h1 h5 (OnWall.sub hw le_rfl h6) hθ hm
      rcases lt_or_gt_of_ne hy with h9 | h9
      · rw [ite_eq_right (not_lt.2 h9.le)]
        exact h8.2 fun x hx => (h7 x ⟨h4.trans hx.1, hx.2⟩).2 h9
      · rw [ite_eq_left h9, sub_zero]
        exact h8.1 fun x hx => (h7 x ⟨h4.trans hx.1, hx.2⟩).1 h9

/-! ### The clauses of `PathSides` -/

theorem wide_fwd {c : Curve} (h : RunsFwd φ c s t) : WideFwd φ c s t := by
  obtain ⟨τ, h1, h2⟩ := h; exact ⟨τ, ⟨h1.1, fun x hx => (h1.2 x hx).2⟩, h2⟩

theorem wide_bwd {c : Curve} (h : RunsBwd φ c s t) : WideBwd φ c s t := by
  obtain ⟨τ, h1, h2⟩ := h; exact ⟨τ, ⟨h1.1, fun x hx => (h1.2 x hx).2⟩, h2⟩

theorem HasVal.sub {v : ℝ} (h : HasVal k G φ A s t v) {s' t' : ℝ} (hs : s ≤ s') (ht : t' ≤ t) : HasVal k G φ A s' t' v :=
  fun x hx => h x (Ioo_subset_Ioo hs ht hx)

/-- The clauses of `PathSides` from those with contacts, for a simple curve. -/
theorem pathSides_of {T : Set ℂ} {c : Curve} (hs : c.Simple) (h : WideSides k T G c) : PathSides k T G c := by
  refine ⟨?_, fun φ A hch s x0 t h1 h2 hφ hx n => ?_, fun y hy => ⟨fun φ A hch s x0 t h1 h2 hφ hx n => ?_, fun φ A hch s x0 t h1 h2 hφ hx => ?_⟩⟩
  · intro z₀ hz φ h1 h2 h3 A h4 s t hst hφ τ hτ hτc
    have h5 := h.side φ A ⟨z₀, hz, h1, h2, h3, h4⟩ s t hst hφ
    refine ⟨fun hm => ?_, fun hm => ?_⟩
    · obtain ⟨n, hn⟩ := h5.1 ⟨τ, ⟨hτc, fun x hx => (hτ x hx).2⟩, hm⟩
      refine ⟨-n, fun x hx => (hn x hx).trans (by push_cast; rw [zero_mul, sub_zero, mul_neg, ← sub_eq_add_neg])⟩
    · obtain ⟨n, hn⟩ := h5.2 ⟨τ, ⟨hτc, fun x hx => (hτ x hx).2⟩, hm⟩
      refine ⟨-n, fun x hx => (hn x hx).trans (by push_cast; rw [zero_mul, sub_zero, mul_neg, ← sub_eq_add_neg])⟩
  · have h5 := h.start φ A hch s x0 t h1 h2 hφ hx n
    rw [zero_mul, sub_zero, sub_zero]
    exact ⟨fun hw hr => h5.1 hw (wide_fwd hr), fun hr hw => h5.2 (wide_bwd hr) hw⟩
  · have h5 := h.land y hy φ A hch s x0 t h1 h2 hφ hx n
    rw [zero_mul, sub_zero, sub_zero]
    exact ⟨fun hw hr => h5.1 hw (wide_bwd hr), fun hr hw => h5.2 (wide_fwd hr) hw⟩
  · have h5 := h.side φ A hch s t (h1.trans h2) hφ
    refine ⟨fun hr₁ hr₂ => ?_, fun hr₁ hr₂ => ?_⟩
    · obtain ⟨τ₁, a1, m1⟩ := wide_fwd hr₁
      obtain ⟨τ₂, a2, m2⟩ := wide_fwd hr₂
      obtain ⟨n, hn⟩ := h5.1 (glue_run (N62_6Fin.run_c c) hs hφ h1 h2 a1 m1 a2 m2)
      exact ⟨n, HasVal.sub hn le_rfl h2.le, HasVal.sub hn h1.le le_rfl⟩
    · obtain ⟨τ₁, a1, m1⟩ := wide_bwd hr₁
      obtain ⟨τ₂, a2, m2⟩ := wide_bwd hr₂
      have hi : InjOn (fun r => c.run (-r)) (Icc (-1) 0) := fun r hr r' hr' e =>
        neg_injective (hs ⟨by linarith [hr.2], by linarith [hr.1]⟩ ⟨by linarith [hr'.2], by linarith [hr'.1]⟩ e)
      obtain ⟨τ, a3, m3⟩ := glue_run ((N62_6Fin.run_c c).comp continuous_neg) hi hφ h1 h2 (GRun.neg a1) m1.neg (GRun.neg a2) m2.neg
      obtain ⟨n, hn⟩ := h5.2 ⟨fun x => -τ x, GRun.neg' a3, m3.neg⟩
      exact ⟨n, HasVal.sub hn le_rfl h2.le, HasVal.sub hn h1.le le_rfl⟩

/-- **`PathSides` for one stage.** -/
theorem pathSides_det (E : Env k w a G) : PathSides k a.path.finiteTrace G a.path :=
  pathSides_of (N59_1Fin.reg_simple E.reg E.pos) (wideSides_det E)

end IGBlueprint.Lib.N78_Mvp
