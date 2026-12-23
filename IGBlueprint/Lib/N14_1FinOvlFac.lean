import IGBlueprint.Lib.N14_1FinOvlReg
import IGBlueprint.Lib.N77_3FinFac
import IGBlueprint.Lib.N77_3FinMul

/-!
# Node 14.1, the overlap: the chart of a graph through the chart of `z`

Let the graph of `h` separate `z` from the right wall over `(-M, M)`. `fac`: the chart of the region of the graph is the chart
of the region of `z` after an embedding `φ` which is real off one compact interval `G` of the left half-line, the preimage of
the middle part of the graph. `rel`: the comparison of the chords of the two words through `φ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N14_1FinOvl
open IGBlueprint IGBlueprint.Lib.N14_1FinTst
open IGBlueprint.Lib.N17_2Chart (mem_half pt_zero_mem pole_mem)
open IGBlueprint.Lib.N7_3Fin (Emb realPt_mem realPt_inj realPt_not_half closed_cases realPt_zero)
open IGBlueprint.Lib.N77_3Fin.Sup (Rgn Md OffS ng Fits Rel)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {h : ℝ → ℝ} {M k : ℝ} {z : Curve} {Φ Φ₀ φ : SphereMap} {w : Word}

/-- The preimage of the middle part of the graph. -/
def Gap (Φ₀ : SphereMap) (h : ℝ → ℝ) (M : ℝ) : Set ℝ := {x | Φ₀ (realPt x) ∈ mid h M}

/-- The chart of the region of the graph through the chart of the region of `z`. -/
structure Fac (h : ℝ → ℝ) (M : ℝ) (z : Curve) (Φ₀ Φ φ : SphereMap) : Prop where
  pro : Pro h M z
  c0 : Cfg .right (gph h) Φ₀
  c1 : Cfg .right z Φ
  emb : Emb φ
  eq : ∀ q ∈ closure half, Φ (φ q) = Φ₀ q

theorem fac (hp : Pro h M z) (C₀ : Cfg .right (gph h) Φ₀) (C : Cfg .right z Φ) : ∃ φ, Fac h M z Φ₀ Φ φ := by
  have hsub : opn h ⊆ Φ '' half := opn_sub hp.ang C (disjoint_left.2 fun _ ⟨ζ, h1, e⟩ h2 =>
    hp.below ζ h1.1.le h1.2.le (Or.inr h1.2) (e ▸ h2))
  obtain ⟨U, hU⟩ := C.strip
  obtain ⟨U₀, hU₀⟩ := C₀.strip
  have hs : U₀ ⊆ U := by
    rw [← hU.1.1.1.2.2.1.image_eq, ← hU₀.1.1.1.2.2.1.image_eq, img_open hp.ang C₀]; exact hsub
  obtain ⟨φ, S, e⟩ := N77_3Fin.Sup.factor hU.1.1 hU₀.1.1 hs
  have hm : MapsTo φ (closure half) (closure half) := fun p hp =>
    closure_mono S.up.image_subset (S.cont.image_closure ⟨p, hp, rfl⟩)
  refine ⟨φ, hp, C₀, C, ⟨S.cont, fun a ha b hb h1 => C₀.inj ha hb (by rw [← e a ha, ← e b hb, h1]), ?_, S.up, S.diff⟩, e⟩
  exact C.inj (hm pole_mem) pole_mem (by rw [e _ pole_mem, C₀.pole, C.pole])

namespace Fac

variable (F : Fac h M z Φ₀ Φ φ)
include F

theorem zero : φ (pt 0) = pt 0 :=
  F.c1.inj (F.emb.maps pt_zero_mem) pt_zero_mem (by rw [F.eq _ pt_zero_mem, F.c0.zero, F.c1.zero])

/-- The positive half-line. -/
theorem rgt {x : ℝ} (hx : 0 < x) : ∃ y, 0 < y ∧ φ (realPt x) = realPt y := by
  have h1 : Φ₀ (realPt x) ∈ bank Φ₀ .right := ⟨_, ⟨x, by show 0 < 1 * x; linarith, rfl⟩, rfl⟩
  rw [F.c0.wall, ← F.c1.wall] at h1
  obtain ⟨_, ⟨y, hy, rfl⟩, e⟩ := h1
  have hy' : 0 < 1 * y := hy
  exact ⟨y, by linarith, F.c1.inj (F.emb.maps (realPt_mem x)) (realPt_mem y) (by rw [F.eq _ (realPt_mem x), e])⟩

/-- The negative half-line is the graph. -/
theorem lft {x : ℝ} (hx : x < 0) : ∃ t : ℝ, Φ₀ (realPt x) = logPoint ⟨t, h t⟩ := by
  have h1 : Φ₀ (realPt x) ∈ bank Φ₀ (Side.opp .right) := ⟨_, ⟨x, by show 0 < -1 * x; linarith, rfl⟩, rfl⟩
  rw [F.c0.crv, gph_open F.pro.ang.cont] at h1
  obtain ⟨t, ht⟩ := h1
  exact ⟨t, ht.symm⟩

/-- The point of the half-line under a point of the graph. -/
theorem under (t : ℝ) : ∃ x : ℝ, x < 0 ∧ Φ₀ (realPt x) = logPoint ⟨t, h t⟩ := by
  have h1 : logPoint ⟨t, h t⟩ ∈ (gph h).openTrace := by rw [gph_open F.pro.ang.cont]; exact ⟨t, rfl⟩
  rw [← F.c0.crv] at h1
  obtain ⟨_, ⟨x, hx, rfl⟩, e⟩ := h1
  have hx' : 0 < -1 * x := hx
  exact ⟨x, by linarith, e⟩

/-- **The gap is a compact interval of the negative half-line.** -/
theorem gap : ∃ (a b c : ℝ), a < b ∧ b < 0 ∧ Gap Φ₀ h M = Icc a b ∧ c < 0 ∧ Φ₀ (realPt c) = logPoint ⟨0, h 0⟩ := by
  choose g hg0 hg using F.under
  have hinv : ContinuousOn (InverseOn Φ₀ (closure half)) (Φ₀ '' closure half) :=
    N14_1.continuousOn_inverseOn N6_4Fin.cpt_half F.c0.cont F.c0.inj
  have e1 : ∀ t, realPt (g t) = InverseOn Φ₀ (closure half) (logPoint ⟨t, h t⟩) := fun t => by
    rw [← hg t]; exact (N10_9Fin.inv_left F.c0.inj (realPt_mem _)).symm
  have hc1 : Continuous fun t : ℝ => logPoint ⟨t, h t⟩ := by
    refine N14_1FinTst.continuous_logPoint.comp ?_
    have h1 : (fun t : ℝ => (⟨t, h t⟩ : ℂ)) = fun t : ℝ => (t : ℂ) + (h t : ℂ) * Complex.I := by
      funext x; apply Complex.ext <;> simp
    rw [h1]
    exact Complex.continuous_ofReal.add ((Complex.continuous_ofReal.comp F.pro.ang.cont).mul continuous_const)
  have hc2 : Continuous fun t : ℝ => realPt (g t) := by
    simp_rw [e1]
    exact hinv.comp_continuous hc1 fun t => ⟨_, realPt_mem (g t), hg t⟩
  have hc : Continuous g := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    have h1 : ContinuousAt value (realPt (g t)) := N4_5.continuousAt_value (OnePoint.coe_ne_infty _)
    exact Complex.continuous_re.continuousAt.comp (h1.comp (f := fun t => realPt (g t)) hc2.continuousAt)
  have eG : Gap Φ₀ h M = g '' Icc (-M) M := by
    ext x
    constructor
    · rintro ⟨ζ, ⟨h1, h2⟩, h3⟩
      refine ⟨ζ.re, abs_le.1 h1, realPt_inj (F.c0.inj (realPt_mem _) (realPt_mem _) ?_)⟩
      rw [hg, ← h3, ← h2]
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, h t⟩, ⟨abs_le.2 ht, rfl⟩, (hg t).symm⟩
  have hM := F.pro.pos
  have hne : (Icc (-M) M).Nonempty := nonempty_Icc.2 (by linarith)
  have h1 : IsConnected (Gap Φ₀ h M) := by
    rw [eG]; exact (isConnected_Icc (by linarith)).image g hc.continuousOn
  have h2 : IsCompact (Gap Φ₀ h M) := by rw [eG]; exact isCompact_Icc.image hc
  have h3 := eq_Icc_of_connected_compact h1 h2
  have m1 : g (-M) ∈ Gap Φ₀ h M := by rw [eG]; exact ⟨_, ⟨le_rfl, by linarith⟩, rfl⟩
  have m2 : g M ∈ Gap Φ₀ h M := by rw [eG]; exact ⟨_, ⟨by linarith, le_rfl⟩, rfl⟩
  have hneq : g (-M) ≠ g M := fun e => by
    have h4 := congrArg level ((hg (-M)).symm.trans ((congrArg (fun x => Φ₀ (realPt x)) e).trans (hg M)))
    rw [N10_7Fin.level_logPoint, N10_7Fin.level_logPoint] at h4
    have h5 : -M = M := h4
    linarith
  refine ⟨_, _, g 0, ?_, ?_, h3, hg0 0, hg 0⟩
  · rw [h3] at m1 m2
    refine lt_of_le_of_ne (m1.1.trans m1.2) fun e => hneq ?_
    exact le_antisymm ((m1.2.trans e.ge).trans m2.1) ((m2.2.trans e.ge).trans m1.1)
  · obtain ⟨t, -, ht⟩ := eG.subset (h2.sSup_mem h1.1)
    rw [← ht]; exact hg0 t

/-- Off the gap the embedding is real. -/
theorem real {x : ℝ} (hx : x ∉ Gap Φ₀ h M) : ∃ y, φ (realPt x) = realPt y := by
  rcases lt_trichotomy x 0 with h1 | rfl | h1
  · obtain ⟨t, ht⟩ := F.lft h1
    have h2 : M < |t| := by
      by_contra h2
      exact hx ⟨⟨t, h t⟩, ⟨not_lt.1 h2, rfl⟩, ht.symm⟩
    have h3 : Φ (φ (realPt x)) ∈ z.trace := by
      rw [F.eq _ (realPt_mem x), ht, F.pro.top t h2.le]; exact F.pro.ax t h2.le
    rw [← F.c1.crv'] at h3
    obtain ⟨q, hq, e⟩ := h3
    rw [N10_7Fin.closure_ray] at hq
    rcases hq with rfl | rfl | ⟨y, -, rfl⟩
    · exact ⟨0, by rw [realPt_zero]; exact (F.c1.inj pt_zero_mem (F.emb.maps (realPt_mem x)) e).symm⟩
    · rw [F.c1.pole, F.eq _ (realPt_mem x), ht] at e
      exact absurd e.symm log_ne.2
    · exact ⟨y, (F.c1.inj (realPt_mem y) (F.emb.maps (realPt_mem x)) e).symm⟩
  · exact ⟨0, by rw [realPt_zero, F.zero]⟩
  · obtain ⟨y, -, e⟩ := F.rgt h1
    exact ⟨y, e⟩

/-- One point of the gap goes into the half-plane. -/
theorem deep {c : ℝ} (hc : Φ₀ (realPt c) = logPoint ⟨0, h 0⟩) : φ (realPt c) ∈ half := by
  have e : Φ (φ (realPt c)) = logPoint ⟨0, h 0⟩ := by rw [F.eq _ (realPt_mem c), hc]
  have h1 : logPoint ⟨0, h 0⟩ ∉ z.trace :=
    F.pro.below ⟨0, h 0⟩ (F.pro.ang.pos 0).le le_rfl (Or.inl (by simpa using F.pro.pos))
  rcases closed_cases (F.emb.maps (realPt_mem c)) with h2 | h2 | ⟨x, h2⟩
  · exact h2
  · rw [h2, F.c1.pole] at e; exact absurd e.symm log_ne.2
  rw [h2] at e
  rcases eq_or_ne x 0 with rfl | hx
  · rw [realPt_zero, F.c1.zero] at e; exact absurd e.symm log_ne.1
  rcases N4_5H.ray_cases .right hx with ht | ht
  · have h3 : Φ (realPt x) ∈ bank Φ .right := ⟨_, ⟨x, ht, rfl⟩, rfl⟩
    rw [F.c1.wall, e] at h3
    exact absurd (F.pro.ang.half 0) (ray_not_half h3)
  · refine absurd ?_ h1
    rw [← e, ← F.c1.crv']
    exact ⟨_, subset_closure ⟨x, ht, rfl⟩, rfl⟩

/-- The partial sums agree. -/
theorem fits (hw : w.legal) : Fits φ (Gap Φ₀ h M) (sw .right w Φ₀) (sw .right w Φ) := by
  obtain ⟨U, hU⟩ := F.c1.strip
  obtain ⟨U₀, hU₀⟩ := F.c0.strip
  intro e r hr _
  cases e
  · exact (sw_opp .right w Φ _).trans (sw_opp .right w Φ₀ _).symm
  rcases hr.eq_or_lt with rfl | hr
  · have h1 : N6_4Fin.rl φ (Side.right.sign * 0) = 0 := by
      rw [mul_zero]; exact N77_3Fin.Sup.rl_of (by rw [realPt_zero, F.zero])
    rw [h1, abs_zero, (sw_spec hU F.c1.wall hw).2, (sw_spec hU₀ F.c0.wall hw).2]
  · obtain ⟨y, hy, e⟩ := F.rgt hr
    have h1 : N6_4Fin.rl φ (Side.right.sign * r) = y := by
      rw [show Side.right.sign * r = r from one_mul r]; exact N77_3Fin.Sup.rl_of e
    rw [h1, abs_of_pos hy]
    refine (N14_1.cum_rechart_right hU F.c1.wall hw.1 hy).trans
      (Eq.trans ?_ (N14_1.cum_rechart_right hU₀ F.c0.wall hw.1 hr).symm)
    have h2 : N14_1.phiL Φ y = N14_1.phiL Φ₀ r := by
      show (value (Φ (realPt y))).re = (value (Φ₀ (realPt r))).re
      rw [← e, F.eq _ (realPt_mem r)]
    rw [h2]

/-- **The comparison of the two chords.** -/
theorem rel (hk : ordinary k) (hw : w.legal) :
    Rel k φ (φ '' OffS (Gap Φ₀ h M)) (sw .right w Φ₀) (sw .right w Φ) := by
  obtain ⟨U, hU⟩ := F.c1.strip
  obtain ⟨U₀, hU₀⟩ := F.c0.strip
  obtain ⟨a, b, c, h1, h2, h3, h4, h5⟩ := F.gap
  have H1 : Rgn 0 {c} (Gap Φ₀ h M) := fun x hx => by
    rw [h3] at hx; exact hx.2.trans_lt h2
  have H2 : Rgn 1 (ng {c}) (ng (Gap Φ₀ h M)) := by
    have m : ∀ x, x ∈ ng (Gap Φ₀ h M) ↔ x ∈ Icc (-b) (-a) := fun x => by
      show -x ∈ Gap Φ₀ h M ↔ _
      rw [h3]
      constructor <;> intro h <;> exact ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩
    exact ⟨0, -b, -a, le_rfl, fun h => by linarith [((m 0).1 h).1], by linarith, by linarith, fun x _ => m x,
      ⟨-c, show -(-c) = c from neg_neg c, by linarith⟩, fun x hx => hx.2⟩
  refine N77_3Fin.Sup.multi hk H1 H2 ⟨F.emb, F.zero, fun x hx => F.real hx, fun x hx => ?_, ?_, ?_, F.fits hw⟩
  · rw [show x = c from hx]; exact F.deep h5
  · exact N5_2.ready_of_legal (sw_spec hU₀ F.c0.wall hw).1
  · exact N5_2.ready_of_legal (sw_spec hU F.c1.wall hw).1

end Fac
end IGBlueprint.Lib.N14_1FinOvl
