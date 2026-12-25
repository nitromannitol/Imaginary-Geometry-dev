import IGBlueprint.Lib.N56_3FinStrand
import IGBlueprint.Lib.N69_3FinJhl
import IGBlueprint.Lib.N77_3FinSecond
import IGBlueprint.Lib.N79_1FstGen
import IGBlueprint.Lib.N80_4FinChn
import MoT.S28C3A

/-!
# 13.K, part D: the two parts of a chord which does not touch the real line

`Nice c`: `c` runs from `0` to `∞` and touches neither ray, so that its complement in `ℍ` has exactly two components `part c .left`, `part c .right`.
* `part_of_touch`: a connected set off the curve which comes near a point of the ray `s` lies in the part on the side `s`.
* `part_mono`: a chord which runs on the right of `c` has more on its left, and conversely.
* `chart_part`: the parts in a chart of one part.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S13K

/-- A chord from `0` to `∞` which touches neither ray; on each side there is one component, and it lasts for the whole time. -/
structure Nice (c : Curve) : Prop where
  good : N5_3Fin.Good c
  disj : ∀ s : Side, Disjoint c.trace s.physicalRay
  one : ∀ s : Side, ∃ p : Pocket, p.ofChord c ∧ p.side = s ∧ p.first = 0 ∧ p.last = 1 ∧ p.base = s.physicalRay
  uniq : ∀ p q : Pocket, p.ofChord c → q.ofChord c → p.side = q.side → p.dom = q.dom

/-- What lies on the side `s` of the chord. -/
def part (c : Curve) (s : Side) : Region := {z | ∃ p : Pocket, p.ofChord c ∧ p.side = s ∧ z ∈ onSphere p.dom}

variable {c W : Curve} {p : Pocket} {s : Side}

theorem Nice.part_eq (h : Nice c) (hp : p.ofChord c) : part c p.side = onSphere p.dom := by
  refine Subset.antisymm ?_ fun z hz => ⟨p, hp, rfl, hz⟩
  rintro z ⟨q, hq, hs, hz⟩
  rwa [h.uniq p q hp hq hs.symm]

theorem part_sub (c : Curve) (s : Side) : part c s ⊆ half \ c.trace := by
  rintro z ⟨p, hp, -, hz⟩
  exact N6_6Region.dom_in hp hz

/-- Off the curve every point is on one of the sides. -/
theorem Nice.cover (h : Nice c) {z : Sph} (hz : z ∈ half \ c.trace) : ∃ s, z ∈ part c s := by
  obtain ⟨p, hp, e⟩ := S28C3.comp_pocket h.good ⟨z, hz, rfl⟩
  exact ⟨p.side, p, hp, rfl, e ▸ mem_connectedComponentIn hz⟩

theorem Nice.disjoint (h : Nice c) : Disjoint (part c .left) (part c .right) := by
  rw [Set.disjoint_left]
  rintro z ⟨p, hp, hs, hz⟩ ⟨q, hq, hs', hz'⟩
  have e : onSphere p.dom = onSphere q.dom := N6_6Region.region_eq (N6_6Region.dom_region hp) (N6_6Region.dom_region hq) (N6_6Region.dom_in hp) (N6_6Region.dom_in hq)
    (N6_6Region.dom_closed hp) (N6_6Region.dom_closed hq) ⟨z, hz, hz'⟩
  have e' : p.dom = q.dom := TopologicalSpace.Opens.ext (OnePoint.coe_injective.image_injective e)
  have := (S12G.same_pocket h.good hp hq e').1
  rw [hs, hs'] at this
  cases this

theorem Nice.region (h : Nice c) (s : Side) : IsRegion (part c s) := by
  obtain ⟨p, hp, rfl, -⟩ := h.one s
  rw [h.part_eq hp]
  exact N6_6Region.dom_region hp

/-- The ray `s` lies on the boundary of the part on the side `s`. -/
theorem Nice.ray_closure (h : Nice c) (s : Side) : s.physicalRay ⊆ closure (part c s) := by
  obtain ⟨p, hp, rfl, -, -, hb⟩ := h.one s
  rw [h.part_eq hp, ← hb]
  exact N6_6Region.base_closure hp

/-- The curve lies on the boundary of both parts. -/
theorem Nice.run_closure (h : Nice c) (s : Side) : c.trace ⊆ closure (part c s) := by
  obtain ⟨p, hp, rfl, h0, h1, -⟩ := h.one s
  rw [h.part_eq hp]
  rintro _ ⟨t, ht, rfl⟩
  rw [N6_6Region.run_mem hp h.good.1 ht, h0, h1]
  exact ht

/-- **A connected set off the curve which comes near the ray `s` lies on the side `s`.** -/
theorem Nice.part_of_touch (h : Nice c) {D : Region} (hD : IsPreconnected D) (hs : D ⊆ half \ c.trace) {z : Sph} (hz : z ∈ s.physicalRay)
    (hzD : z ∈ closure D) : D ⊆ part c s := by
  have hr := h.region s
  obtain ⟨x, hx, rfl⟩ := id hz
  have hcl : closure (part c s) ∩ (half \ c.trace) ⊆ part c s := by
    obtain ⟨p, hp, rfl, -⟩ := h.one s
    rw [h.part_eq hp]
    exact N6_6Region.dom_closed hp
  obtain ⟨U, hU, hxU, hUs⟩ := N6_6Region.half_near hr.1 hcl (fun h' => disjoint_left.1 (h.disj s) h' hz) (h.ray_closure s hz) ((part_sub c s).trans sdiff_subset)
  obtain ⟨y, hyU, hyD⟩ := mem_closure_iff.1 hzD U hU hxU
  exact hD.subset_of_closure_inter_subset hr.1 ⟨y, hyD, hUs ⟨hyU, (hs hyD).1⟩⟩ ((inter_subset_inter_right _ hs).trans hcl)

theorem Nice.closure_part (h : Nice c) (s : Side) : closure (part c s) ∩ (half \ c.trace) ⊆ part c s := by
  obtain ⟨p, hp, rfl, -⟩ := h.one s
  rw [h.part_eq hp]
  exact N6_6Region.dom_closed hp

/-- The other curve runs in the closed part on its side. -/
theorem trace_sub (h : Pasted c W s) : W.trace ⊆ closure (part c s) := by
  refine h.2.2.2.2.2.trans (closure_minimal (iUnion_subset fun p => iUnion_subset fun hp => ?_) isClosed_closure)
  exact (h.2.2.2.1 p hp.1 hp.2).2.trans (closure_mono fun z hz => ⟨p, hp.1, hp.2, hz⟩)

theorem Nice.disjoint' (h : Nice c) (s : Side) : Disjoint (part c s.opp) (part c s) := by
  cases s
  · exact h.disjoint.symm
  · exact h.disjoint

/-- **If `W` runs on the side `s` of `c`, then it has more than `c` on the other side.** -/
theorem part_mono (h : Nice c) (h' : Nice W) (hW : Pasted c W s) : part c s.opp ⊆ part W s.opp := by
  have hd : Disjoint (part c s.opp) (closure (part c s)) := (h.disjoint' s).closure_right (h.region _).1
  have hx : realPt (s.opp.sign : ℝ) ∈ s.opp.physicalRay := ⟨_, by cases s <;> simp [Side.ray, Side.sign, Side.opp], rfl⟩
  exact h'.part_of_touch (h.region _).2.isPreconnected (fun z hz => ⟨(part_sub _ _ hz).1, fun hz' => disjoint_left.1 hd hz (trace_sub hW hz')⟩) hx
    (h.ray_closure _ hx)

/-- Between its ends the chord lies in the open half-plane. -/
theorem Nice.mem_half (h : Nice c) {z : Sph} (hz : z ∈ c.trace) (h0 : z ≠ c.run 0) (h1 : z ≠ c.run 1) : z ∈ half := by
  have hcl := h.good.2.2.2 hz
  have e0 : c.run 0 = pt 0 := h.good.2.1
  have e1 : c.run 1 = pole := h.good.2.2.1
  induction z using OnePoint.rec with
  | infty => exact absurd e1.symm h1
  | coe w =>
    have hw : 0 ≤ w.im := by
      by_contra hn
      push Not at hn
      obtain ⟨y, ⟨v, hv, rfl⟩, ⟨u, hu, e⟩⟩ := mem_closure_iff.1 hcl _ (OnePoint.isOpenMap_coe _ (isOpen_lt Complex.continuous_im continuous_const)) ⟨w, hn, rfl⟩
      obtain rfl : u = v := OnePoint.coe_injective e
      exact absurd (show 0 < u.im from hu) (not_lt.2 (le_of_lt (show u.im < 0 from hv)))
    rcases hw.lt_or_eq with h2 | h2
    · exact ⟨w, h2, rfl⟩
    · exfalso
      have ew : w = (w.re : ℂ) := Complex.ext (by simp) (by simp [← h2])
      rcases lt_trichotomy w.re 0 with h3 | h3 | h3
      · exact disjoint_left.1 (h.disj .left) hz ⟨w.re, by show 0 < (-1 : ℝ) * w.re; linarith, congrArg pt ew.symm⟩
      · rw [h3] at ew
        exact h0 (by rw [e0, ew]; simp [pt])
      · exact disjoint_left.1 (h.disj .right) hz ⟨w.re, by show 0 < (1 : ℝ) * w.re; linarith, congrArg pt ew.symm⟩

/-- The whole of a simple chord is between its ends. -/
theorem between_trace (h : N5_3Fin.Good W) (hp : p.ofChord c) (hc : N5_3Fin.Good c) (h0 : p.first = 0) (h1 : p.last = 1) :
    (W.between p.entry p.exit).trace = W.trace := by
  have e0 : p.entry = W.run 0 := by
    have := hp.2.2.2.2.1.1.2.1
    rw [h0] at this
    exact (this.trans hc.2.1).trans h.2.1.symm
  have e1 : p.exit = W.run 1 := by
    have := hp.2.2.2.2.1.1.2.2
    rw [h1] at this
    exact (this.trans hc.2.2.1).trans h.2.2.1.symm
  have hf : ∀ t ∈ unitInterval, W.firstTime {W.run t} = t := fun t ht => by
    obtain ⟨h2, h3⟩ := N17_2Step.firstTime_spec (N9_8.run_mem_trace W t)
    exact h.1 h2 ht h3
  rw [Curve.between, e0, e1, hf 0 (by simp), hf 1 (by simp), N15_1.trace_part W le_rfl zero_le_one le_rfl]
  rfl

/-- **The parts in a chart.** Let `W` run on the side of the pocket `p` of `c`, and let its piece in the chart of `p` touch neither ray. Then the
chart carries the two parts of the piece into the two parts of `W`. -/
theorem chart_part (h : Nice c) (h' : Nice W) (hp : p.ofChord c) (h0 : p.first = 0) (h1 : p.last = 1) (hb : p.base = p.side.physicalRay)
    (hW : Pasted c W p.side) (hn : Nice (p.branch W)) (s : Side) : p.chart '' part (p.branch W) s ⊆ part W s := by
  have hF := hp.2.2.2.2.1
  have hcF : ContinuousOn p.chart (closure half) := hF.1.1.2
  have hi : InjOn p.chart (closure half) := hF.2
  have hf := hW.2.2.2.1 p hp rfl
  have ht := (N6_6Branch.branch_geometry hp h'.good.1 hf).2.2.2.2
  rw [between_trace h'.good hp h.good h0 h1] at ht
  have hbs := (N6_6Branch.branch_geometry hp h'.good.1 hf).2.2.2.1
  have off : ∀ z ∈ closure half, z ∉ (p.branch W).trace → p.chart z ∉ W.trace := fun z hz hn' hz' => by
    rw [← ht] at hz'
    obtain ⟨w, hw, e⟩ := hz'
    exact hn' (hi (hbs hw) hz e ▸ hw)
  have hsub : p.chart '' part (p.branch W) s ⊆ half \ W.trace := by
    rintro _ ⟨z, hz, rfl⟩
    have h2 := part_sub _ _ hz
    refine ⟨(N6_6Region.dom_in hp ?_).1, off z (subset_closure h2.1) h2.2⟩
    rw [← N9_8.image_half hp]
    exact mem_image_of_mem _ h2.1
  have hconn : IsPreconnected (p.chart '' part (p.branch W) s) :=
    (hn.region s).2.isPreconnected.image _ (hcF.mono fun z hz => subset_closure (part_sub _ _ hz).1)
  have hxs : realPt (s.sign : ℝ) ∈ s.physicalRay := ⟨_, by cases s <;> simp [Side.ray, Side.sign], rfl⟩
  have hx : realPt (s.sign : ℝ) ∈ closure half := N9_8.realPt_mem_closure_half _
  have hcl : p.chart (realPt s.sign) ∈ closure (p.chart '' part (p.branch W) s) := by
    have h3 : realPt (s.sign : ℝ) ∈ closure (part (p.branch W) s) := hn.ray_closure s hxs
    exact ((hcF _ hx).mono fun z hz => subset_closure (part_sub _ _ hz).1).mem_closure_image h3
  by_cases hs : s = p.side
  · subst hs
    refine h'.part_of_touch hconn hsub (z := p.chart (realPt p.side.sign)) ?_ hcl
    rw [← hb]
    exact ⟨_, hxs, rfl⟩
  · have hs' : s = p.side.opp := by cases s <;> cases h5 : p.side <;> simp_all [Side.opp]
    subst hs'
    have hm : p.chart (realPt p.side.opp.sign) ∈ c.trace := by
      have h4 : p.chart (realPt p.side.opp.sign) ∈ (p.arc c).openTrace := by
        rw [← hp.2.2.2.2.2.2.2.1]
        exact ⟨_, hxs, rfl⟩
      exact N9_8.openTrace_part_subset _ _ _ h4
    have hW' : p.chart (realPt p.side.opp.sign) ∉ W.trace := off _ hx fun h5 => disjoint_left.1 (hn.disj _) h5 hxs
    have hne : (p.side.opp.sign : ℝ) ≠ 0 := by cases p.side <;> simp [Side.opp, Side.sign]
    have hh : p.chart (realPt p.side.opp.sign) ∈ half := by
      refine h.mem_half hm (fun e => ?_) fun e => ?_
      · rw [← h0, ← hF.1.2.1] at e
        have := hi hx N6_6.pt_zero_mem_closure_half e
        exact hne (by exact_mod_cast OnePoint.coe_injective this)
      · rw [← h1, ← hF.1.2.2] at e
        exact OnePoint.coe_ne_infty _ (hi hx N4_5.pole_mem_closure_half e)
    have h7 : p.chart (realPt p.side.opp.sign) ∈ part W p.side.opp :=
      h'.closure_part _ ⟨closure_mono (part_mono h h' hW) (h.run_closure _ hm), hh, hW'⟩
    obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 hcl _ (h'.region _).1 h7
    exact hconn.subset_of_closure_inter_subset (h'.region _).1 ⟨y, hy', hy⟩ ((inter_subset_inter_right _ hsub).trans (h'.closure_part _))

end MoT.S13K
