import IGBlueprint.Lib.N10_7FinRem
import IGBlueprint.Lib.N8_1FinLaw

/-!
# Node 10.7: the bank of the second pass

`Dsk`: the chart of the side disk along its shore. `CutAt`: a part of the completed arc at the tested end
between two levels. `lad_of_cuts`: such parts give the ladder of the second pass.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_7Fin

open IGBlueprint
open IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N8_1Fin (reO reO_apply sign_mv0 exists_theta mvU mvM)
open IGBlueprint.Lib.N9_3Fin (Cht pieceOf Rim rim_cases rim_real rim_sub)

/-- The chart of the side disk along its shore. -/
structure Dsk (s : Side) (D : SphereMap) (T : ℝ ≃o ℝ) : Prop where
  cht : Cht D
  zero : D (pt 0) = pt 0
  inf : D pole = pole
  t0 : T 0 = 0
  bank : ∀ x, 0 ≤ x → D (realPt (s.sign * T x)) = realPt (s.sign * x)

theorem exists_disk {M : Curve} (hM : Middle M) (s : Side) : ∃ T : ℝ ≃o ℝ,
    Dsk s (incident M s.sign).chart T ∧ ∀ u : Wall, u.valid → u.inSide (incident M s.sign) = mvU T u := by
  have h1 := N9_3Fin.middle_side1 hM s.opp
  rw [N9_3Fin.opp_opp] at h1
  obtain ⟨Θ, h0, hΘ⟩ := exists_theta h1
  rw [N9_3Fin.opp_opp] at hΘ
  have h0' : Θ.symm 0 = 0 := by rw [← h0, Θ.symm_apply_apply, h0]
  have hb : ∀ x, 0 ≤ x → (incident M s.sign).chart (realPt (s.sign * reO s Θ.symm x)) =
      realPt (s.sign * x) := by
    intro x hx
    have h3 : 0 ≤ s.sign * Θ.symm (s.sign * x) := (sign_mv0 h0' s _).2 (by rwa [sgn])
    rw [reO_apply, sgn, hΘ _ h3, Θ.apply_symm_apply]
  refine ⟨reO s Θ.symm, ⟨h1.emb.cht, h1.ends.1, h1.ends.2,
    by rw [reO_apply, mul_zero, h0', mul_zero], hb⟩, fun u hu => ?_⟩
  unfold Wall.inSide mvU mvM
  congr 1
  refine List.map_congr_left fun m hm => Prod.ext ?_ rfl
  have hm0 : 0 < m.1 := ((valid_iff u).1 hu).2 m hm
  have h3 : 0 ≤ s.sign * Θ.symm (s.sign * m.1) := (sign_mv0 h0' s _).2 (by rw [sgn]; exact hm0.le)
  show |(incident M s.sign).realInv ((incident M s.sign).side.sign * m.1)| = reO s Θ.symm m.1
  rw [h1.side, N9_3Fin.opp_opp]
  unfold Pocket.realInv
  rw [← hb _ hm0.le, N6_4Fin.inverseOn_eq h1.emb.inj (realPt_mem _)]
  show |s.sign * reO s Θ.symm m.1| = _
  rw [abs_sgn, abs_of_nonneg]
  rw [reO_apply]; exact h3

variable {s : Side} {D : SphereMap} {T : ℝ ≃o ℝ} {p : Pass}

theorem Dsk.pos (h : Dsk s D T) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ T x := by
  rw [← h.t0]; exact T.monotone hx

theorem Dsk.of (h : Dsk s D T) {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ T.symm y ∧ D (realPt (s.sign * y)) = realPt (s.sign * T.symm y) := by
  have h1 : 0 ≤ T.symm y := by
    have : T.symm 0 = 0 := by rw [← h.t0, T.symm_apply_apply, h.t0]
    rw [← this]; exact T.symm.monotone hy
  exact ⟨h1, by rw [← h.bank _ h1, T.apply_symm_apply]⟩

theorem real_low {s : Side} {x r : ℝ} (hx : 0 ≤ x) : realPt (s.sign * x) ∈ lowC r ↔ x ≤ r := by
  show pt ((s.sign * x : ℝ) : ℂ) ∈ _ ↔ _
  rw [mem_lowC, Complex.norm_real, Real.norm_eq_abs, abs_sgn, abs_of_nonneg hx]

theorem nd_le {m n : ℕ} (h0 : (p.cursor m).done = false) (hn : n ≤ m) : (p.cursor n).done = false := by
  induction m, hn using Nat.le_induction with
  | base => exact h0
  | succ m hm ih => exact ih (not_done_of_succ h0)

/-- **The pieces of the arc.** -/
theorem arc_pieces (hk : ordinary p.k) (hu : p.data.valid) (hR : Regular p) {m : ℕ}
    (h0 : (p.cursor m).done = false) (h1 : (p.cursor (m + 1)).done = true) {q : Sph} :
    q ∈ p.arc.trace ↔ ∃ n ≤ m, q ∈ (p.cursor n).chart '' (pieceOf p.k p.side (p.cursor n)).trace := by
  have hnd : ∀ n ≤ m, (p.cursor n).done = false := fun n hn => nd_le h0 hn
  have hstep : ∀ n ≤ m, (p.cursor (n + 1)).past.trace = (p.cursor n).past.trace ∪
      (p.cursor n).chart '' (pieceOf p.k p.side (p.cursor n)).trace := by
    intro n hn
    have hT := (st_all hk hu hR n (hnd n hn)).1
    have key : Walk p.side (pieceOf p.k p.side (p.cursor n)) ∧ (pieceOf p.k p.side (p.cursor n)).Simple := by
      rcases hn.lt_or_eq with h2 | rfl
      · obtain ⟨ζ, x, hs⟩ := exists_step hk hu hR (hnd (n + 1) h2)
        exact ⟨hs.trav.walk, hs.simple⟩
      · have hl := last_of_done hk hu hR h0 h1
        have hL := (last_facts hk hT (hR n h0) hl).1
        have e : pieceOf p.k p.side (p.cursor n) = lastCurve p.k p.side (p.cursor n) := by
          unfold isLast at hl
          unfold pieceOf lastCurve
          by_cases hr : (p.cursor n).w.ready
          · simp only [hr, ite_true]
          · simp only [hr, ite_false] at hl ⊢
            simp only [hl, ite_true]
        rw [e]; exact ⟨hL.walk, hL.simple⟩
    rw [cursor_succ, N9_3Fin.step_past (hnd n hn)]
    exact (hT.trav.ext key.1 key.2).2.2.2
  have hall : ∀ n ≤ m + 1, ∀ q, q ∈ (p.cursor n).past.trace ↔ q = pt 0 ∨
      ∃ i < n, q ∈ (p.cursor i).chart '' (pieceOf p.k p.side (p.cursor i)).trace := by
    intro n
    induction n with
    | zero =>
      intro _ q
      have h2 : (p.cursor 0).past.trace = {pt 0} := DefectA06.trace_const _
      rw [h2, mem_singleton_iff]
      exact ⟨Or.inl, fun h => h.resolve_right fun ⟨i, hi, _⟩ => absurd hi (Nat.not_lt_zero i)⟩
    | succ n ih =>
      intro hn q
      rw [hstep n (by omega), mem_union, ih (by omega) q, or_assoc]
      refine or_congr_right ⟨?_, ?_⟩
      · rintro (⟨i, hi, h2⟩ | h2)
        · exact ⟨i, hi.trans (Nat.lt_succ_self n), h2⟩
        · exact ⟨n, Nat.lt_succ_self n, h2⟩
      · rintro ⟨i, hi, h2⟩
        rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with h3 | rfl
        · exact Or.inl ⟨i, h3, h2⟩
        · exact Or.inr h2
  unfold Pass.arc
  rw [length_eq h0 h1, hall (m + 1) le_rfl q]
  constructor
  · rintro (rfl | ⟨i, hi, h2⟩)
    · refine ⟨0, Nat.zero_le _, pt 0, ?_, rfl⟩
      have h3 := (N9_3Fin.piece_facts (k := p.k) (s := p.side) (fun hr => hR 0 (hnd 0 (Nat.zero_le _)) hr)).1
      rw [← h3]; exact start_mem _
    · exact ⟨i, Nat.lt_succ_iff.1 hi, h2⟩
  · rintro ⟨i, hi, h2⟩
    exact Or.inr ⟨i, Nat.lt_succ_iff.2 hi, h2⟩

/-- A part of the arc at the tested end, between two levels. -/
structure CutAt (p : Pass) (Φ : SphereMap) (a b v : ℝ) (S : Set Sph) : Prop where
  closed : IsClosed S
  conn : IsPreconnected S
  sub : S ⊆ p.arc.trace
  zero : pt 0 ∈ S
  more : ∃ q ∈ S, q ≠ pt 0
  low : ∀ q ∈ S, Φ q ∈ lowC a
  high : ∀ q ∈ p.arc.trace, q ∉ S → Φ q ∉ lowC b
  shows : Shows p S v

/-- **The ladder of the second pass.** -/
theorem lad_of_cuts (hg : p.good) (hD : Cht D) (hinf : D pole = pole) {ρ L v : ℝ} (hρ : 0 < ρ) (hL : 0 < L)
    {N : ℕ} (h : ∀ j ≤ N + 1, ∃ S, CutAt p D (lev ρ L (8 * j + 1)) (lev ρ L (8 * j + 4)) v S) :
    ∃ y : ℕ → ℝ, Lad p.side.opp (D ∘ p.retained.chart ∘ exchange) (lev ρ L 8) L N y ∧
      (∀ i ∈ p.remaining.flip.steps, i.1 ≤ y 0) ∧ p.remaining.bottom = v := by
  obtain ⟨hrv, hrd, hS1⟩ := data_of_remaining hg
  choose! S hS using h
  have hx : ∀ j ≤ N + 1, ∃ x₀ : ℝ, 0 < x₀ ∧ (∀ x, 0 ≤ x →
      (p.retained.chart (exchange (realPt (p.side.opp.sign * x))) ∈ S j ↔ x₀ ≤ x)) ∧
      (∀ i ∈ p.remaining.flip.steps, i.1 ≤ x₀) ∧ p.remaining.bottom = v := fun j hj =>
    zero_end hg (hS j hj).closed (hS j hj).conn (hS j hj).sub (hS j hj).zero
      (fun hc => pole_lowC _ (hinf ▸ (hS j hj).low _ hc)) (hS j hj).more (hS j hj).shows
  choose! x hx0 hx1 hx2 hx3 using hx
  have hE : Cht (D ∘ p.retained.chart ∘ exchange) :=
    hD.comp (hS1.emb.cht.comp N9_3Fin.cht_exchange)
  have harc : ∀ z, 0 ≤ z → p.retained.chart (exchange (realPt (p.side.opp.sign * z))) ∈ p.arc.trace := by
    intro z hz
    rw [← side_image hS1]
    exact ⟨_, N9_3Fin.exchange_rim (rim_real (by rwa [sgn])), rfl⟩
  have hlt : ∀ j ≤ N, x j < x (j + 1) := by
    intro j hj
    by_contra hc
    have h1 := (hx1 (j + 1) (by omega) (x j) (hx0 j (by omega)).le).2 (not_lt.1 hc)
    -- a point just before `x j` would be low and high
    have h2 : D (p.retained.chart (exchange (realPt (p.side.opp.sign * x j)))) ∈
        lowC (lev ρ L (8 * ((j + 1 : ℕ) : ℝ) + 1)) := (hS (j + 1) (by omega)).low _ h1
    have hcont : ContinuousAt (fun z : ℝ => (D ∘ p.retained.chart ∘ exchange)
        (realPt (p.side.opp.sign * z))) (x j) := by
      have h3 : Continuous fun z : ℝ => realPt (p.side.opp.sign * z) :=
        ChartChoice.continuous_realPt.comp (continuous_const.mul continuous_id)
      exact (hE.cont.comp_continuous h3 fun z => realPt_mem _).continuousAt
    have hopen : {q : Sph | q ∈ pt '' Metric.ball (0 : ℂ) (lev ρ L (8 * j + 4))} ∈
        𝓝 ((D ∘ p.retained.chart ∘ exchange) (realPt (p.side.opp.sign * x j))) := by
      refine (OnePoint.isOpenMap_coe _ Metric.isOpen_ball).mem_nhds ?_
      obtain ⟨w, hw, e⟩ := h2
      refine ⟨w, ?_, e⟩
      rw [mem_closedBall_zero_iff] at hw
      rw [mem_ball_zero_iff]
      refine hw.trans_lt (mul_lt_mul_of_pos_right (Real.exp_lt_exp.2 ?_) hρ)
      push_cast
      nlinarith
    obtain ⟨l, hl, hl'⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' (hx0 j (by omega))).1
      (nhdsWithin_le_nhds (hcont hopen))
    obtain ⟨z, hz1, hz2⟩ := exists_between (max_lt hl (hx0 j (by omega)))
    have hz0 : 0 ≤ z := (le_max_right _ _).trans hz1.le
    refine (hS j (by omega)).high _ (harc z hz0) (fun hc => ?_)
      (image_mono Metric.ball_subset_closedBall (hl' ⟨(le_max_left _ _).trans_lt hz1, hz2⟩))
    exact absurd ((hx1 j (by omega) z hz0).1 hc) (not_le.2 hz2)
  -- points slightly before the position of the cut
  have hy : ∀ j ≤ N, ∃ y : ℝ, x j < y ∧ y < x (j + 1) ∧ ∀ z, y ≤ z →
      (D ∘ p.retained.chart ∘ exchange) (realPt (p.side.opp.sign * z)) ∈
        lowC (lev ρ L (8 * ((j + 1 : ℕ) : ℝ))) := by
    intro j hj
    have hxp := hx0 (j + 1) (by omega)
    have h2 : ∀ z, x (j + 1) ≤ z → D (p.retained.chart (exchange (realPt (p.side.opp.sign * z)))) ∈
        lowC (lev ρ L (8 * ((j + 1 : ℕ) : ℝ) + 1)) := fun z hz =>
      (hS (j + 1) (by omega)).low _ ((hx1 (j + 1) (by omega) z (hxp.le.trans hz)).2 hz)
    have hcont : ContinuousAt (fun z : ℝ => (D ∘ p.retained.chart ∘ exchange)
        (realPt (p.side.opp.sign * z))) (x (j + 1)) := by
      have h3 : Continuous fun z : ℝ => realPt (p.side.opp.sign * z) :=
        ChartChoice.continuous_realPt.comp (continuous_const.mul continuous_id)
      exact (hE.cont.comp_continuous h3 fun z => realPt_mem _).continuousAt
    have hopen : {q : Sph | q ∈ pt '' Metric.ball (0 : ℂ) (lev ρ L (8 * ((j + 1 : ℕ) : ℝ)))} ∈
        𝓝 ((D ∘ p.retained.chart ∘ exchange) (realPt (p.side.opp.sign * x (j + 1)))) := by
      refine (OnePoint.isOpenMap_coe _ Metric.isOpen_ball).mem_nhds ?_
      obtain ⟨w, hw, e⟩ := h2 _ le_rfl
      refine ⟨w, ?_, e⟩
      rw [mem_closedBall_zero_iff] at hw
      rw [mem_ball_zero_iff]
      refine hw.trans_lt (mul_lt_mul_of_pos_right (Real.exp_lt_exp.2 ?_) hρ)
      nlinarith
    obtain ⟨l, hl, hl'⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hxp).1
      (nhdsWithin_le_nhds (hcont hopen))
    obtain ⟨y, hy1, hy2⟩ := exists_between (max_lt hl (hlt j hj))
    refine ⟨y, (le_max_right _ _).trans_lt hy1, hy2, fun z hz => ?_⟩
    rcases lt_or_ge z (x (j + 1)) with h3 | h3
    · exact image_mono Metric.ball_subset_closedBall
        (hl' ⟨((le_max_left _ _).trans_lt hy1).trans_le hz, h3⟩)
    · exact lowC_mono (lev_mono hρ.le hL.le (by linarith)) (h2 z h3)
  choose! y hy1 hy2 hy3 using hy
  have hlev : ∀ a : ℝ, lev (lev ρ L 8) L a = lev ρ L (8 + a) := fun a => by
    rw [← lev_add]; rfl
  refine ⟨y, ⟨fun j hj => ((hx0 j (by omega)).trans (hy1 j hj)).le, fun j hj z hz hzy => ?_,
    fun j hj z hz => ?_⟩, fun i hi => (hx2 0 (by omega) i hi).trans (hy1 0 (by omega)).le,
    hx3 0 (by omega)⟩
  · rw [hlev, show 8 + (8 * (j : ℝ) + 4) = 8 * ((j + 1 : ℕ) : ℝ) + 4 by push_cast; ring]
    refine (hS (j + 1) (by omega)).high _ (harc z hz) fun hc => ?_
    exact absurd ((hx1 (j + 1) (by omega) z hz).1 hc) (not_le.2 (hzy.trans_lt (hy2 j hj)))
  · rw [hlev, show 8 + 8 * (j : ℝ) = 8 * ((j + 1 : ℕ) : ℝ) by push_cast; ring]
    exact hy3 j hj z hz

end IGBlueprint.Lib.N10_7Fin
