import IGBlueprint.Lib.N11_4SriCnd
import IGBlueprint.Lib.N11_4SqfReg

/-! # Node 11.4, `CodeStep`: the states and their codes

`Cde`: the conditions on a code, each of them Borel or analytic. `rdy_iff`: they say that the state of the code is about to draw a stroke. `rdy_congr`: a state is known
from its chart on the closed half plane; so every state has a code (`code_of`). -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sri
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2 IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sdm IGBlueprint.Lib.N11_4Sda
open IGBlueprint.Lib.N11_4Scw (Rdy Neat)
open IGBlueprint.Lib.N11_4Shk (wc wc_trace meas_wc)

variable {A : Scheme} {Φ : Strand A} {Dm : ℝ} {N₀ : ℕ} {B₀ : ℝ}

variable (Φ) in
/-- The curves and the charts which the lane is asked for. -/
def ln (q : Cds) : Lnd := ((wc Φ q.1.1.2, q.1.1.1), (wy q, q.2.2.1))

variable (Φ N₀ B₀) in
/-- **The conditions on a code.** -/
structure Cde (q : Cds) : Prop where
  around : Around Φ q.1.1.1 q.1.1.2
  way : Way Φ q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2
  apart : Disjoint (wc Φ q.1.1.2).trace q.1.1.1.openTrace
  lane : ∃ F, Wit Φ.a (N11_4Sdp.chartSide Φ.i Φ.s) (ln Φ q) F
  ready : q.2.1.ready
  chart : Extended (fillChart q.2.2.1) half (fillChart q.2.2.1 '' half) ∧ fillChart q.2.2.1 '' half ⊆ half
  bounded : ∀ s, (q.2.1.atSide s).length ≤ N₀ ∧ ∀ r : ℝ, 0 ≤ r → |q.2.1.cum s r| ≤ B₀
  goal : fillChart q.2.2.1 pole = Φ.b.turn (pt 0)
  tip : (wy q).finish = fillChart q.2.2.1 (pt 0)
  mis : Mis Φ q
  bnk : Bnk Φ q
  rds : q.2.1.ordered ∧ Rds Φ q
  clean : ∀ v ∈ q.2.1.marks, v ≠ 0 → Cln Φ q v
  link : q.1.2.2.start = q.1.2.1.1.finish
  thin : Boxed Φ.i Φ.a Φ.u → Thin Φ q
  fresh : q.2.2.2 = true → Boxed Φ.i Φ.a Φ.u ∧ q.1.2.2 = Curve.const q.1.2.1.1.finish ∧ fillChart q.2.2.1 (pt 0) = q.1.2.1.1.finish
  launch : q.2.2.2 = false → fillChart q.2.2.1 (pt 0) = q.1.2.2.finish ∧ q.1.2.2.finish ∈ (wc Φ q.1.1.2).trace ∧ q.1.2.2.finish ∉ wnd Φ Φ.a ∪ wnd Φ Φ.b ∧
    Sofar Φ q.1.1.2 q.1.2.1 q.1.2.2 ∧ Disjoint q.1.2.2.trace (core Φ Φ.b)

theorem side_eq (Φ : Strand A) : departSide Φ.a (N11_4Sdp.chartSide Φ.i Φ.s) = Φ.s := by
  unfold Strand.a N11_4Sdp.chartSide endA departSide
  cases Φ.i <;> cases Φ.s <;> rfl

theorem wc_flk (x y : Curve) : flk Φ x y Φ.s = wc Φ y := ite_eq_left rfl

theorem wc_good {x y : Curve} (h : Around Φ x y) : (wc Φ y).Simple ∧ halfChord (wc Φ y) := by
  unfold wc
  by_cases hi : Φ.i = true
  · rw [ite_eq_left hi]; exact ⟨N11_4Sdy.ray_simple _, N11_4Sdy.ray_half _⟩
  · rw [ite_eq_right hi]
    have := h.first (by simpa using hi)
    exact ⟨this.1, this.2.1⟩

/-- The lanes of a code. -/
theorem lane_code {q : Cds} (h : Around Φ q.1.1.1 q.1.1.2) (hd : Disjoint (wc Φ q.1.1.2).trace q.1.1.1.openTrace)
    (hE : Extended (fillChart q.2.2.1) half (fillChart q.2.2.1 '' half) ∧ fillChart q.2.2.1 '' half ⊆ half) (hM : Mis Φ q) :
    (∃ φ V, N11_4Sdp.Lane Φ.a Φ.s (flk Φ q.1.1.1 q.1.1.2 Φ.s) q.1.1.1 (N11_4Sdp.chartSide Φ.i Φ.s) φ V ∧ (wy q).trace ⊆ closure V ∧ fillChart q.2.2.1 '' half ⊆ V) ↔
      ∃ F, Wit Φ.a (N11_4Sdp.chartSide Φ.i Φ.s) (ln Φ q) F := by
  obtain ⟨g1, g2⟩ := wc_good h
  rw [wc_flk]
  refine lane_iff (side_eq Φ) g1 g2 h.mid.1 hd hE.1 ?_
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨hE.2 (mem_image_of_mem _ hp), fun h => h.elim (hM.1 p hp) (hM.2.1 p hp)⟩

/-- **The state of a code.** -/
theorem rdy_iff {q : Cds} : Rdy Φ N₀ B₀ (dec q) ↔ Cde Φ N₀ B₀ q := by
  have hi := dec_mode q
  constructor
  · rintro ⟨h, hn⟩
    obtain ⟨hP, hf⟩ := N11_4Sqf.P_eq h hi
    have h2 : (q.1.2.1.2.join q.1.2.1.1).finish = q.1.2.2.start := (N1_1.join_finish _ _ (N11_4Scw.linked_u h)).trans h.link.symm
    have hE : Extended (fillChart q.2.2.1) half (fillChart q.2.2.1 '' half) ∧ fillChart q.2.2.1 '' half ⊆ half := h.good.2
    have ht : (wy q).finish = fillChart q.2.2.1 (pt 0) := (N1_1.join_finish _ _ h2).trans hf
    have hB : Bnk Φ q := fun t => by have := h.banks t; rw [hP] at this; exact this
    have hM : Mis Φ q := (region_iff hE.1 hE.2 hB (ht ▸ N7_3Fin.finish_mem _) h.goal).1 (by have := h.region; rw [hP] at this; exact this)
    have hd : Disjoint (wc Φ q.1.1.2).trace q.1.1.1.openTrace := by
      obtain ⟨φ, V, L, -⟩ := h.lane
      have := L.apart; rwa [wc_flk] at this
    have hR : Readings Φ univ (dec q) := by have := h.readings; rwa [ite_eq_right hi] at this
    refine ⟨h.around, h.way, hd, (lane_code h.around hd hE hM).1 h.lane, h.good.1, hE, h.bounded, h.goal, ht, hM, hB,
      ⟨h.good.1.1, (rds_iff h.around.mid.1.2.1 hP).1 hR⟩, fun v hv h0 => ⟨?_, fun hb => hn hb v hv h0⟩, h.link, fun hb v w hvw hr => ?_, fun hb => ?_, fun hb => ?_⟩
    · have := h.clean v hv h0; rw [hP] at this; exact this
    · have := h.thin hb v w hvw hr; rw [hP] at this; exact this
    · exact h.fresh (ite_eq_left hb)
    · have := h.launch (ite_eq_right (by simp [hb])); rw [wc_trace]; exact this
  · intro h
    have hP : (dec q).P = wy q := by
      show (wy q).through {fillChart q.2.2.1 (pt 0)} = _
      rw [← h.tip]; exact N11_4Ssn.thr_finish h.way.simple
    have hR := (rds_iff h.around.mid.1.2.1 hP).2 h.rds.2
    refine ⟨⟨h.around, h.way, (lane_code h.around h.apart h.chart h.mis).2 h.lane, ⟨h.ready, h.chart⟩, h.bounded, h.goal, ?_, fun t => ?_, ?_, fun v hv h0 => ?_, h.link,
      fun hb v w hvw hr => ?_, fun hm => ?_, fun hm => ?_, fun hm => absurd hm hi⟩, fun hb v hv h0 => (h.clean v hv h0).2 hb⟩
    · rw [hP]; exact (region_iff h.chart.1 h.chart.2 h.bnk (h.tip ▸ N7_3Fin.finish_mem _) h.goal).2 h.mis
    · rw [hP]; exact h.bnk t
    · rw [ite_eq_right hi]; exact hR
    · rw [hP]; exact (h.clean v hv h0).1
    · rw [hP]; exact h.thin hb v w hvw hr
    · refine h.fresh ?_
      by_contra hb
      rw [show (dec q).μ = .launch from ite_eq_right hb] at hm; exact absurd hm (by decide)
    · have := h.launch (by
        by_contra hb
        rw [show (dec q).μ = .fresh from ite_eq_left (by simpa using hb)] at hm; exact absurd hm (by decide))
      rw [wc_trace] at this; exact this

/-- **A state is known from its chart on the closed half plane.** -/
theorem rdy_congr {z : Pt} {g : SphereMap} (e : EqOn g z.d.f (closure half)) (h : Rdy Φ N₀ B₀ z) : Rdy Φ N₀ B₀ { z with d := ⟨z.d.w, g⟩ } := by
  obtain ⟨h, hn⟩ := h
  have er : ∀ v : ℝ, g (realPt v) = z.d.f (realPt v) := fun v => e (N9_8.realPt_mem_closure_half v)
  have e0 : g (pt 0) = z.d.f (pt 0) := by have := er 0; rwa [N7_3Fin.realPt_zero] at this
  have ep : g pole = z.d.f pole := e N17_2Chart.pole_mem
  have eR : g '' half = z.d.f '' half := image_congr fun p hp => e (subset_closure hp)
  have eB : ∀ t, bank g t = bank z.d.f t := fun t => image_congr (by rintro _ ⟨v, -, rfl⟩; exact er v)
  have eP : ({ z with d := ⟨z.d.w, g⟩ } : Pt).P = z.P := by show (N11_4Sda.way z.u z.m).through {g (pt 0)} = _; rw [e0]; rfl
  have eG : (⟨z.d.w, g⟩ : ChordData).region = z.d.region := eR
  have eL : (⟨z.d.w, g⟩ : ChordData).launch = z.d.launch := e0
  refine ⟨⟨h.around, h.way, ?_, ⟨h.good.1, ?_, ?_⟩, h.bounded, ep.trans h.goal, ?_, fun t => ?_, ⟨?_, ?_, ?_, ?_⟩, ?_, h.link, ?_, ?_, ?_, ?_⟩, ?_⟩
  · dsimp only; rw [eG]; exact h.lane
  · dsimp only; rw [eG]; exact ext_congr h.good.2.1 e
  · dsimp only; rw [eG]; exact h.good.2.2
  · rw [eP]; dsimp only; rw [eG]; exact h.region
  · rw [eP]; dsimp only; rw [eB]; exact h.banks t
  · dsimp only; simp only [er]; exact h.readings.mid
  · rw [eP]; dsimp only; simp only [er]; exact h.readings.flank
  · rw [eP]; dsimp only; simp only [er]; exact h.readings.path
  · rw [eP]; dsimp only; simp only [er]; exact h.readings.both
  · rw [eP]; dsimp only; simp only [er]; exact h.clean
  · rw [eP]; dsimp only; simp only [er]; exact h.thin
  · dsimp only; rw [eL]; exact h.fresh
  · dsimp only; rw [eL]; exact h.launch
  · dsimp only; rw [eL]; exact h.idle
  · unfold Neat; dsimp only; simp only [er]; exact hn

/-- **Every state has a code.** -/
theorem code_of {z : Pt} (h : Rdy Φ N₀ B₀ z) (hi : z.μ ≠ .idle) : ∃ q, Rdy Φ N₀ B₀ (dec q) ∧ (dec q).rf Φ = z.rf Φ := by
  refine ⟨(((z.x, z.y), (z.u, z.m)), (z.d.w, (N8_1Fin.bk z.d.f, decide (z.μ = .fresh)))), ?_, rfl⟩
  have e := rdy_congr (N8_1Fin.fill_bk h.1.good.2.1.2) h
  refine (congrArg (Rdy Φ N₀ B₀) ?_).mp e
  unfold dec
  have : (if decide (z.μ = .fresh) = true then Mode.fresh else .launch) = z.μ := by
    cases hm : z.μ with
    | fresh => rfl
    | launch => rfl
    | idle => exact absurd hm hi
  dsimp only
  rw [this]

end IGBlueprint.Lib.N11_4Sri
