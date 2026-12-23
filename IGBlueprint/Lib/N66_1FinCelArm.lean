import IGBlueprint.Lib.N67_1FinGlu
import IGBlueprint.Lib.N65_4FinPTrk

/-!
# Node 66.1, the cells: a bank which runs along the real line

`P` is the image of a bank, `RealTurn` its local description at a real point (`N67_1Fin.LapRule'`). Inside a piece of `P` on the line there are no turns, and the
reading of the data is at most `-2` (`turn_in`). At the end of such a piece there are no turns, and the reading is larger than `-2` (`turn_end`). The samples in `C`
leave the line at once (`Leaves`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N66_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_1Fin (LandsAt LineAt AccAt Meet Ahead Near Restart)
open IGBlueprint.Lib.N62_8Fin (Sample)
open IGBlueprint.Lib.N65_4Fin (Spot turnAngle turn_none)
open IGBlueprint.Lib.N67_1Fin (RealTurn arc_cut' fwd_cut len_simple)

/-- The curve is on the real line between the times `a` and `b`. -/
def RealOn (P : Curve) (a b : ℝ) : Prop := ∀ r ∈ Ioo a b, P.run r ∈ range realPt

/-- The samples leave the line at once. -/
def Leaves (C : Set Sample) : Prop := ∀ p ∈ C, ∀ t : ℝ, 0 < t → ∃ v ∈ Ioo 0 t, v < 1 ∧ p.2.1.run v ∈ half

theorem not_half {x : Sph} (h : x ∈ range realPt) : x ∉ half := by obtain ⟨r, rfl⟩ := h; exact N7_3Fin.realPt_not_half r

variable {P A S : Curve} {t t' a y r : ℝ}

theorem back_real (hP : 0 < N1_1.Lc P) (ht : t ≤ 1) (ht' : t' ≤ 1) (h : Meet P A t t') (ha : a < t) (hr : RealOn P a t) (h0 : P.run t ∈ range realPt) :
    ∃ b ∈ Ico 0 t', RealOn A b t' := by
  obtain ⟨a₀, ha₀, b₀, hb₀, e⟩ := h
  obtain ⟨c', hc', -, e', -⟩ := arc_cut' hP hb₀.2 ha₀.1 ha₀.2 ht e.symm (c := max a₀ ((a + t) / 2)) ⟨le_max_left _ _, max_lt ha₀.2 (by linarith)⟩
  refine ⟨c', ⟨hb₀.1.trans hc'.1, hc'.2⟩, fun v hv => ?_⟩
  have hc0 : 0 ≤ max a₀ ((a + t) / 2) := ha₀.1.trans (le_max_left _ _)
  have hct : max a₀ ((a + t) / 2) ≤ t := (max_lt ha₀.2 (by linarith)).le
  have h1 : A.run v ∈ (A.part c' t').trace := by
    rw [N47_3Fin.trace_part A (hb₀.1.trans hc'.1) hc'.2.le ht']; exact ⟨v, Ioo_subset_Icc_self hv, rfl⟩
  rw [e', N47_3Fin.trace_part P hc0 hct ht] at h1
  obtain ⟨u, hu, e2⟩ := h1
  rw [← e2]
  rcases hu.2.eq_or_lt with h3 | h3
  · rw [h3]; exact h0
  · exact hr u ⟨lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans hu.1), h3⟩

theorem fwd_real (hP : 0 < N1_1.Lc P) (ht : 0 ≤ t) (ht' : 0 ≤ t') (h : Ahead P A t t') (ha : t < a) (hr : RealOn P t a) (h0 : P.run t ∈ range realPt) :
    ∃ e ∈ Ioc t' 1, RealOn A t' e := by
  obtain ⟨p, hp, q, hq, e⟩ := h
  have hc : min p ((t + a) / 2) ∈ Ioc t p := ⟨lt_min hp.1 (by linarith), min_le_left _ _⟩
  obtain ⟨c', hc', e'⟩ := fwd_cut hP ht hq hp e.symm hc
  refine ⟨c', ⟨hc'.1, hc'.2.trans hq.2⟩, fun v hv => ?_⟩
  have h1 : A.run v ∈ (A.part t' c').trace := by
    rw [N47_3Fin.trace_part A ht' hc'.1.le (hc'.2.trans hq.2)]; exact ⟨v, Ioo_subset_Icc_self hv, rfl⟩
  rw [e', N47_3Fin.trace_part P ht hc.1.le (hc.2.trans hp.2)] at h1
  obtain ⟨u, hu, e2⟩ := h1
  rw [← e2]
  rcases hu.1.eq_or_lt with h3 | h3
  · rw [← h3]; exact h0
  · exact hr u ⟨h3, lt_of_le_of_lt (hu.2.trans (min_le_right _ _)) (by linarith)⟩

theorem not_lands (hA : A.Simple) (ht : t ≤ 1) (ha : a < t) (hr : RealOn A a t) : ¬ LandsAt A t := by
  rintro ⟨c, hc, h⟩
  rw [N59_1Fin.arc_open hA hc.1 hc.2 ht] at h
  have h1 : max a c < t := max_lt ha hc.2
  have h2 := le_max_left a c
  have h3 := le_max_right a c
  exact not_half (hr ((max a c + t) / 2) ⟨by linarith, by linarith⟩) (h ⟨_, ⟨by linarith, by linarith⟩, rfl⟩)

variable {C : Set Sample} {k φ : ℝ} {b : Steps} {g : HField} {σ : Side}

theorem spot_line (h : Spot C k φ b g r S A σ t y) (ha : a < t) (hr : RealOn A a t) : LineAt A r t y := by
  rcases h.arr with h1 | h1 | h1
  · exact absurd h1 (not_lands h.simple h.time.2.le ha hr)
  · exact h1
  · obtain ⟨u, hu, h2, -⟩ := h1 a ha
    exact absurd h2 (not_lands h.simple (hu.2.le.trans h.time.2.le) hu.1 fun v hv => hr v ⟨hv.1, hv.2.trans hu.2⟩)

/-- **A sample which leaves the line does not run along it.** -/
theorem no_restart (hC : Leaves C) (h : Spot C k φ b g r S A σ t y) {e q : ℝ} (he : t < e) (hr : RealOn A t e) (hq : q ∈ Ioc t 1) :
    ¬ Restart C k b g r S A σ t y q := by
  rintro ⟨f, θ, v, c, h', F, hT, hm, -, hc0, hcs, hF, hFc, -, hcm, -⟩
  have ht0 : (0 : ℝ) ≤ t := h.time.1.le
  have hr0 : A.run t ∈ range realPt := ⟨y, h.real.symm⟩
  have hTc : IsClosed (A.run '' Icc e q) := (isCompact_Icc.image (N17_2Window.continuous_run A)).isClosed
  have hy : A.run t ∉ A.run '' Icc e q := by
    rintro ⟨u, hu, h1⟩
    exact absurd (h.simple ⟨ht0.trans (he.le.trans hu.1), hu.2.trans hq.2⟩ ⟨ht0, h.time.2.le⟩ h1) (he.trans_le hu.1).ne'
  have hFr : ContinuousOn (F ∘ c.run) (Icc 0 1) := hFc.comp (N17_2Window.continuous_run c).continuousOn fun s hs => hcs ⟨s, hs, rfl⟩
  have h0 : F (c.run 0) = A.run t := by
    rw [show c.run 0 = pt 0 from hc0, hF 0 (show (0 : ℝ) ≤ (0 : ℂ).im by simp), hT.tip, h.real]; rfl
  have h1 : ∀ᶠ s in 𝓝[Icc 0 1] (0 : ℝ), F (c.run s) ∈ (A.run '' Icc e q)ᶜ := (hFr 0 ⟨le_rfl, zero_le_one⟩).eventually_mem (by
    show _ ∈ 𝓝 (F (c.run 0))
    rw [h0]; exact hTc.isOpen_compl.mem_nhds hy)
  obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
  obtain ⟨s, hs, hs1, hsh⟩ := hC _ hm δ hδ
  have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs1.le⟩
  have h3 := h2 ⟨by rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩, hsI⟩
  have h4 : F (c.run s) ∈ half := by
    obtain ⟨z, hz, h5⟩ := hsh
    rw [← h5, hF z (show (0 : ℝ) ≤ z.im from le_of_lt hz)]
    exact ⟨f z, hT.plate.up hz, rfl⟩
  have h5 : F (c.run s) ∈ (A.part t q).trace := by
    rw [← hcm, N4_1.trace_map_compact (N4_1.isCompact_trace c) subset_rfl (hFc.mono hcs)]
    exact ⟨_, ⟨s, hsI, rfl⟩, rfl⟩
  rw [N47_3Fin.trace_part A ht0 hq.1.le hq.2] at h5
  obtain ⟨u, hu, h6⟩ := h5
  replace h3 : F (c.run s) ∉ A.run '' Icc e q := h3
  rw [← h6] at h3 h4
  rcases hu.1.eq_or_lt with h7 | h7
  · rw [← h7] at h4; exact not_half hr0 h4
  · by_cases h8 : u < e
    · exact not_half (hr u ⟨h7, h8⟩) h4
    · exact h3 ⟨u, ⟨not_lt.1 h8, hu.2⟩, rfl⟩

variable {K : ℝ} {s : Side} {m : ℕ}

/-- **Inside a piece on the line.** -/
theorem turn_in (hC : Leaves C) (h : RealTurn C K b s g P t y m σ) (hP : 0 < N1_1.Lc P) (ht : t ∈ Ioo (0 : ℝ) 1) (hy : P.run t = realPt y) {a' : ℝ} (ha : a < t)
    (hr : RealOn P a t) (ha' : t < a') (hr' : RealOn P t a') : m = 0 ∧ Near b (dual K) s.θ σ y (fun v => v ≤ -2) := by
  obtain ⟨r, S, A, t', h1, h2, h3, h4, -⟩ := h
  have h0 : P.run t ∈ range realPt := ⟨y, hy.symm⟩
  obtain ⟨c, hc, hc'⟩ := back_real hP ht.2.le h3.time.2.le h1 ha hr h0
  obtain ⟨e, he, he'⟩ := fwd_real hP ht.1.le h3.time.1.le h2 ha' hr' h0
  have hl := spot_line h3 hc.2 hc'
  obtain rfl : m = 0 := by by_contra hm; exact h4 hm hl
  rw [turn_none] at h3
  rcases h3.go with h5 | ⟨-, q, hq, h5, -⟩
  · exact ⟨rfl, h5.1⟩
  · exact absurd (h5 (Or.inr hl)) (no_restart hC h3 he.1 he' hq)

/-- **At the end of a piece on the line.** -/
theorem turn_end (h : RealTurn C K b s g P t y m σ) (hP : 0 < N1_1.Lc P) (ht : t ∈ Ioo (0 : ℝ) 1) (hy : P.run t = realPt y) (ha : a < t)
    (hr : RealOn P a t) (hr' : ∀ a' > t, ¬ RealOn P t a') : m = 0 ∧ Near b (dual K) s.θ σ y (fun v => -2 < v) := by
  obtain ⟨r, S, A, t', h1, h2, h3, h4, -⟩ := h
  have h0 : P.run t ∈ range realPt := ⟨y, hy.symm⟩
  obtain ⟨c, hc, hc'⟩ := back_real hP ht.2.le h3.time.2.le h1 ha hr h0
  have hl := spot_line h3 hc.2 hc'
  obtain rfl : m = 0 := by by_contra hm; exact h4 hm hl
  rw [turn_none] at h3
  rcases h3.go with ⟨-, y', hy', h5⟩ | ⟨h5, -⟩
  · obtain ⟨q, hq, h6⟩ := h5 y' hy' (by rw [sub_self, mul_zero])
    have h7 : RealOn A t' q := fun v hv => by
      have h8 : A.run v ∈ (A.part t' q).trace := by
        rw [N47_3Fin.trace_part A h3.time.1.le hq.1.le hq.2]; exact ⟨v, Ioo_subset_Icc_self hv, rfl⟩
      rw [h6] at h8
      have h9 : Continuous fun t : ℝ => realPt (y + t * (y' - y)) := (OnePoint.continuous_coe.comp Complex.continuous_ofReal).comp (by fun_prop)
      rw [show linePiece y y' = Curve.ofFun fun t => realPt (y + t * (y' - y)) from rfl, N5_2.trace_ofFun h9.continuousOn] at h8
      obtain ⟨u, -, h10⟩ := h8
      exact ⟨_, h10⟩
    obtain ⟨e, he, he'⟩ := fwd_real (len_simple h3.simple) h3.time.1.le ht.1.le (N67_1Fin.Ahead.symm h2) hq.1 h7 ⟨y, h3.real.symm⟩
    exact absurd he' (hr' e he.1)
  · exact ⟨rfl, h5⟩

end IGBlueprint.Lib.N66_1Fin
