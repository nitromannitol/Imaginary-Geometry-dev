import IGBlueprint.Lib.S2_N11_4GateMarkov
import IGBlueprint.Lib.N17_2Window

/-! # Node 11.4, the strokes: the inner curves are a Borel set -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N11_4Sqe
open IGBlueprint IGBlueprint.Lib

local notation "I" => unitInterval

/-- In every rational interval there is a rational time in the half plane. -/
def Den (c : Curve) : Prop := ∀ p q : ℚ, 0 ≤ (p:ℝ) → p < q → (q:ℝ) ≤ 1 → ∃ r : ℚ, p < r ∧ r < q ∧ c.run r ∈ half

theorem Den.ex {c : Curve} (h : Den c) {x y : ℝ} (h0 : 0 ≤ x) (hxy : x < y) (h1 : y ≤ 1) : ∃ r ∈ Ioo x y, c.run r ∈ half := by
  obtain ⟨p, p1, p2⟩ := exists_rat_btwn hxy
  obtain ⟨q, q1, q2⟩ := exists_rat_btwn p2
  obtain ⟨r, r1, r2, r3⟩ := h p q (h0.trans p1.le) (by exact_mod_cast q1) (q2.le.trans h1)
  exact ⟨r, ⟨p1.trans (by exact_mod_cast r1), lt_trans (by exact_mod_cast r2) q2⟩, r3⟩

theorem inner_iff (c : Curve) : c ∈ N11_4Gate.Inner ↔ (c.Simple ∧ c.start = pt 0) ∧ Den c := by
  have hc := N17_2Window.continuous_run c
  constructor
  · intro h
    refine ⟨⟨h.1, h.2.1⟩, fun p q hp hpq hq => ?_⟩
    have hpq' : (p:ℝ) < q := by exact_mod_cast hpq
    have hm : ((p:ℝ) + q) / 2 ∈ Ioo (p:ℝ) q := ⟨by linarith, by linarith⟩
    have hmI : ((p:ℝ) + q) / 2 ∈ I := ⟨by linarith [hm.1], by linarith [hm.2]⟩
    have hC : IsClosed (c.run '' (I \ Ioo (p:ℝ) q)) := ((isCompact_Icc.diff isOpen_Ioo).image hc).isClosed
    have hn : c.run (((p:ℝ) + q) / 2) ∉ c.run '' (I \ Ioo (p:ℝ) q) := by
      rintro ⟨s, hs, e⟩
      exact hs.2 (h.1 hs.1 hmI e ▸ hm)
    obtain ⟨x, hx1, ⟨⟨s, hs, rfl⟩, hx2⟩, -⟩ := mem_closure_iff.1 (h.2.2 pole ⟨_, hmI, rfl⟩) _ hC.isOpen_compl hn
    have hs' : s ∈ Ioo (p:ℝ) q := by
      by_contra h1; exact hx1 ⟨s, ⟨hs, h1⟩, rfl⟩
    have hO : IsOpen (Ioo (p:ℝ) q ∩ c.run ⁻¹' half) := isOpen_Ioo.inter (N1_2.isRegion_half.1.preimage hc)
    obtain ⟨_, h1, r, rfl⟩ := Rat.denseRange_cast.inter_open_nonempty _ hO ⟨s, hs', hx2⟩
    exact ⟨r, by exact_mod_cast h1.1.1, by exact_mod_cast h1.1.2, h1.2⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, h2, fun z => ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    refine mem_closure_iff.2 fun O hO hvO => ?_
    have hO' : IsOpen (c.run ⁻¹' O) := hO.preimage hc
    obtain ⟨u, hu1, hu2⟩ : ((c.run ⁻¹' O) ∩ Ioo 0 1).Nonempty := by
      have : v ∈ closure (Ioo (0:ℝ) 1) := by rw [closure_Ioo zero_ne_one]; exact hv
      exact mem_closure_iff.1 this _ hO' hvO
    obtain ⟨x, y, hxy, hs⟩ := mem_nhds_iff_exists_Ioo_subset.1 ((hO'.inter isOpen_Ioo).mem_nhds ⟨hu1, hu2⟩)
    have hsI : ∀ s ∈ Ioo x y, s ∈ I := fun s hs' => Ioo_subset_Icc_self (hs hs').2
    set x' := max x 0
    set y' := min y 1
    have a1 : x' < u := max_lt hxy.1 hu2.1
    have a2 : u < y' := lt_min hxy.2 hu2.2
    obtain ⟨r, hr1, hr2⟩ := h3.ex (le_max_right x 0) a1 hu2.2.le
    obtain ⟨s, hs1, hs2⟩ := h3.ex hu2.1.le a2 (min_le_right y 1)
    have b1 : r ∈ Ioo x y := ⟨(le_max_left _ _).trans_lt hr1.1, hr1.2.trans hxy.2⟩
    have b2 : s ∈ Ioo x y := ⟨hxy.1.trans hs1.1, hs1.2.trans_le (min_le_left _ _)⟩
    by_cases e : c.run r = z
    · refine ⟨c.run s, (hs b2).1, ⟨⟨s, hsI s b2, rfl⟩, hs2⟩, fun e' => ?_⟩
      have := h1 (hsI r b1) (hsI s b2) (e.trans (show c.run s = z from e').symm)
      linarith [hr1.2, hs1.1]
    · exact ⟨c.run r, (hs b1).1, ⟨⟨r, hsI r b1, rfl⟩, hr2⟩, e⟩

section
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel

theorem meas_inner : MeasurableSet N11_4Gate.Inner := by
  have e : N11_4Gate.Inner = ({c : Curve | c.Simple} ∩ {c | c.start = pt 0}) ∩ {c | Den c} := Set.ext fun c => inner_iff c
  rw [e]
  refine (N4_5I.measurableSet_simple.inter (measurableSet_eq_fun N1_1.measurable_start measurable_const)).inter ?_
  unfold Den
  simp only [ofPred_forall, ofPred_exists]
  refine MeasurableSet.iInter fun p => MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    MeasurableSet.iUnion fun r => ?_
  exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter ((N1_1.measurable_run (r:ℝ)) N1_2.isRegion_half.1.measurableSet))
end

end IGBlueprint.Lib.N11_4Sqe
