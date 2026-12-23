import IGBlueprint.Lib.S2_N11_4Access
import IGBlueprint.Lib.N11_4ChartChange
import IGBlueprint.Lib.N11_4RrdOrd
import IGBlueprint.Lib.N42_1FinCum
import IGBlueprint.Lib.S2_N11_4LineValues

/-! # Node 11.4: the boundary of a chord between two flanks after a path

`Site F P d tip ρ`: the chord `d` lives between the two simple flanks `F left`, `F right`, off the closed connected set `P` (the path so far), which
meets the flanks at most at `0`; it starts at the tip of `P`; its reading is `ρ` on the flanks and zero on `P`.

`shape`: on each side of the line there is a threshold `h`: up to `h` the chart is in `P` and the reading is zero; beyond `h` it runs along the
flank, in the order of the time of the flank, and the reading is `ρ`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex
open scoped Real Classical

namespace IGBlueprint.Lib.N11_4Rtw
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4
open IGBlueprint.R11w.Rrd (below below_conn below_half compl_below)

/-- A chord between two flanks after the path `P`. -/
structure Site (F : Side → Curve) (P : Set Sph) (d : ChordData) (tip : Sph) (ρ : Side → ℝ) : Prop where
  good : d.good
  simple : ∀ s, (F s).Simple
  chord : ∀ s, halfChord (F s)
  meet : ∀ s t, s ≠ t → ∀ q ∈ (F s).trace, q ∈ (F t).trace → q = pt 0 ∨ q = pole
  comp : IsComp (half \ ((⋃ s, (F s).trace) ∪ P)) d.region
  closed : IsClosed P
  conn : IsPreconnected P
  sub : P ⊆ {pt 0} ∪ half
  off : ∀ s, ∀ q ∈ P, q ∈ (F s).trace → q = pt 0
  launch : d.launch = tip
  tipP : tip ∈ P
  tip0 : tip ≠ pt 0
  tipc : IsPreconnected (P \ {tip})
  goal : d.goal = pole
  banks : ∀ s, bank d.f s ⊆ (F s).trace ∪ P
  read : ∀ s, ∀ u ∈ s.ray, d.f (realPt u) ∉ P → d.w.cum s |u| = ρ s
  zero : ∀ s, ∀ u ∈ s.ray, d.f (realPt u) ∉ ⋃ t, (F t).trace → d.w.cum s |u| = 0

/-- The time of a simple curve is a continuous function on its trace. -/
theorem exists_pos {c : Curve} (hc : c.Simple) : ∃ τ : Sph → ℝ, ContinuousOn τ c.trace ∧ ∀ t ∈ Icc (0 : ℝ) 1, τ (c.run t) = t := by
  have hi : Function.Injective c.rep := fun a b h => by
    have := hc a.2 b.2 (by rw [N17_2Chart.run_coe, N17_2Chart.run_coe]; exact h)
    exact Subtype.ext this
  have hE : IsClosedEmbedding c.rep := c.rep.continuous.isClosedEmbedding hi
  let φ := hE.isEmbedding.toHomeomorph
  have e : c.trace = range c.rep := by
    ext q
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, ht⟩, (N17_2Chart.run_coe c ⟨t, ht⟩).symm⟩
    · rintro ⟨t, rfl⟩
      exact N17_2Chart.rep_mem_trace c t
  refine ⟨fun q => if h : q ∈ range c.rep then (φ.symm ⟨q, h⟩ : ℝ) else 0, ?_, fun t ht => ?_⟩
  · rw [e, continuousOn_iff_continuous_domRestrict]
    have : Continuous fun q : range c.rep => ((φ.symm q : unitInterval) : ℝ) := continuous_subtype_val.comp φ.symm.continuous
    refine this.congr fun q => ?_
    show _ = dite _ _ _
    rw [dite_eq_left q.2]
  · have h1 : c.run t = c.rep ⟨t, ht⟩ := N17_2Chart.run_coe c ⟨t, ht⟩
    have h2 : c.run t ∈ range c.rep := ⟨_, h1.symm⟩
    show dite _ _ _ = t
    rw [dite_eq_left h2]
    have h3 : φ ⟨t, ht⟩ = ⟨c.run t, h2⟩ := Subtype.ext h1.symm
    rw [← h3, Homeomorph.symm_apply_apply]

theorem real_cl (x : ℝ) : realPt x ∈ closure half := N9_8.realPt_mem_closure_half x

theorem zero_real : pt 0 = realPt 0 := by
  show pt 0 = pt ((0 : ℝ) : ℂ)
  rw [ofReal_zero]

theorem zero_off : pt 0 ∉ half := by
  rintro ⟨z, hz, h⟩
  have := OnePoint.coe_injective h
  rw [this] at hz
  exact absurd (show (0:ℝ) < (0:ℂ).im from hz) (by simp)

theorem pole_off : pole ∉ half := N17_2Comp.pole_not_mem_half

theorem run_on (c : Curve) : ContinuousOn c.run (Icc 0 1) := (N17_2Window.continuous_run c).continuousOn

theorem line_pole (s : Side) : Tendsto (fun m : ℝ => realPt (s.sign * m)) atTop (𝓝 pole) := by
  refine OnePoint.tendsto_coe_infty.comp ?_
  rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
  refine tendsto_atTop_mono (fun t => ?_) tendsto_id
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
  have : |s.sign| = 1 := by cases s <;> norm_num [Side.sign]
  rw [this, one_mul]
  exact le_abs_self t

namespace Site
variable {F : Side → Curve} {P : Set Sph} {d : ChordData} {tip : Sph} {ρ : Side → ℝ} (h : Site F P d tip ρ)
include h

theorem cont : ContinuousOn d.f (closure half) := h.good.2.1.2

theorem contg (s : Side) : Continuous fun m : ℝ => d.f (realPt (s.sign * m)) :=
  h.cont.comp_continuous (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))
    fun _ => real_cl _

theorem pole_P : pole ∉ P := fun hp => (h.sub hp).elim (fun e => OnePoint.infty_ne_coe _ e) pole_off

theorem far (s : Side) : ∀ᶠ m : ℝ in atTop, d.f (realPt (s.sign * m)) ∉ P := by
  have hp : pole ∈ closure half := N17_2Chart.pole_mem
  have h1 := h.cont pole hp
  have h2 : Tendsto (fun m : ℝ => realPt (s.sign * m)) atTop (𝓝[closure half] pole) :=
    tendsto_nhdsWithin_iff.2 ⟨line_pole s, Eventually.of_forall fun _ => real_cl _⟩
  refine (h1.tendsto.comp h2) (h.closed.isOpen_compl.mem_nhds ?_)
  have : d.f pole = pole := h.goal
  rw [this]
  exact h.pole_P

theorem at_zero (s : Side) : d.f (realPt (s.sign * 0)) = tip := by
  rw [mul_zero, ← zero_real]; exact h.launch

theorem places (s : Side) {m : ℝ} (hm : 0 < m) : d.f (realPt (s.sign * m)) ∈ (F s).trace ∪ P := by
  refine h.banks s ⟨_, ⟨s.sign * m, ?_, rfl⟩, rfl⟩
  show 0 < s.sign * (s.sign * m)
  have : s.sign * s.sign = 1 := by cases s <;> norm_num [Side.sign]
  rwa [← mul_assoc, this, one_mul]

theorem run_zero (s : Side) : (F s).run 0 = pt 0 := (h.chord s).1
theorem run_one (s : Side) : (F s).run 1 = pole := (h.chord s).2.1

theorem zero_mem : pt 0 ∈ P := by
  by_contra h0
  obtain ⟨M, hM, hM0⟩ := ((h.far .left).and (eventually_gt_atTop 0)).exists
  have c := isPreconnected_Icc (a := (0 : ℝ)) (b := M) |>.image _ (h.contg .left).continuousOn
  obtain ⟨q, -, q1, q2⟩ := isPreconnected_closed_iff.1 c (F .left).trace P (N4_1.isCompact_trace _).isClosed h.closed (by
      rintro _ ⟨m, hm, rfl⟩
      rcases hm.1.eq_or_lt with h1 | h1
      · subst h1; right; show d.f _ ∈ P; rw [h.at_zero]; exact h.tipP
      · exact h.places _ h1)
    ⟨_, ⟨M, ⟨hM0.le, le_rfl⟩, rfl⟩, (h.places .left hM0).resolve_right hM⟩
    ⟨_, ⟨0, ⟨le_rfl, hM0.le⟩, rfl⟩, by show d.f _ ∈ P; rw [h.at_zero]; exact h.tipP⟩
  exact h0 (h.off _ q q2 q1 ▸ q2)

/-- What the region is cut out by. -/
theorem comp' : IsComp (halfᶜ ∪ ((⋃ s, (F s).trace) ∪ P))ᶜ d.region := by
  have e : (halfᶜ ∪ ((⋃ s, (F s).trace) ∪ P))ᶜ = half \ ((⋃ s, (F s).trace) ∪ P) := by
    rw [compl_union, compl_compl]; rfl
  rw [e]; exact h.comp

omit h in
theorem closedF : IsClosed (⋃ s, (F s).trace) := isClosed_iUnion_of_finite fun _ => (N4_1.isCompact_trace _).isClosed

theorem closedK : IsClosed (halfᶜ ∪ ((⋃ s, (F s).trace) ∪ P)) :=
  (OnePoint.isOpenEmbedding_coe.isOpenMap _ N1_1.isOpen_H).isClosed_compl.union (closedF.union h.closed)

omit h in
theorem line_conn {p : Sph} (hp : p ∈ closure half) : IsPreconnected (halfᶜ \ {p}) :=
  below_conn.subset_closure (fun _ hq => ⟨fun h1 => disjoint_left.1 below_half hq (subset_closure h1),
    fun h1 => disjoint_left.1 below_half hq (h1 ▸ hp)⟩) fun _ hq => compl_below hq.1

/-- A point of a flank is seen once. -/
theorem uniq {s : Side} {p : Sph} (hp : p ∈ (F s).trace) (p0 : p ≠ pt 0) (p1 : p ≠ pole) {u v : Sph} (hu : u ∈ closure half)
    (hv : v ∈ closure half) (eu : d.f u = p) (ev : d.f v = p) : u = v := by
  have hpP : p ∉ P := fun h1 => p0 (h.off s p h1 hp)
  have hl := line_conn ((h.chord s).2.2 hp)
  have m0 : pt 0 ∈ halfᶜ \ {p} := ⟨zero_off, fun h1 => p0 h1.symm⟩
  refine N11_4.preimage_unique h.closedK h.comp' h.good.2.1 (Or.inr (Or.inl (mem_iUnion.2 ⟨s, hp⟩))) ?_ hu hv eu ev
  refine isPreconnected_of_forall (pt 0) fun y hy => ?_
  rcases hy.1 with h1 | h1 | h1
  · exact ⟨halfᶜ \ {p}, fun q hq => ⟨Or.inl hq.1, hq.2⟩, m0, ⟨h1, hy.2⟩, hl⟩
  · obtain ⟨t, ht⟩ := mem_iUnion.1 h1
    have sub : ∀ q ∈ (F t).trace, q ∈ halfᶜ ∪ ((⋃ s, (F s).trace) ∪ P) := fun q hq => Or.inr (Or.inl (mem_iUnion.2 ⟨t, hq⟩))
    by_cases hts : s = t
    · subst hts
      obtain ⟨r₀, hr₀, rfl⟩ := hp
      obtain ⟨r, hr, rfl⟩ := ht
      rcases lt_trichotomy r r₀ with h2 | h2 | h2
      · refine ⟨(F s).run '' Icc 0 r, ?_, ⟨0, ⟨le_rfl, hr.1⟩, h.run_zero s⟩, ⟨r, ⟨hr.1, le_rfl⟩, rfl⟩,
          isPreconnected_Icc.image _ ((run_on _).mono (Icc_subset_Icc le_rfl hr.2))⟩
        rintro _ ⟨x, hx, rfl⟩
        refine ⟨sub _ ⟨x, ⟨hx.1, hx.2.trans hr.2⟩, rfl⟩, fun e => ?_⟩
        have := h.simple s ⟨hx.1, hx.2.trans hr.2⟩ hr₀ e
        linarith [hx.2]
      · exact absurd (h2 ▸ rfl) hy.2
      · refine ⟨(halfᶜ \ {(F s).run r₀}) ∪ (F s).run '' Icc r 1, ?_, Or.inl m0, Or.inr ⟨r, ⟨le_rfl, hr.2⟩, rfl⟩,
          hl.union pole ⟨pole_off, fun h3 => p1 h3.symm⟩ ⟨1, ⟨hr.2, le_rfl⟩, h.run_one s⟩
            (isPreconnected_Icc.image _ ((run_on _).mono (Icc_subset_Icc hr.1 le_rfl)))⟩
        rintro _ (hq | ⟨x, hx, rfl⟩)
        · exact ⟨Or.inl hq.1, hq.2⟩
        · refine ⟨sub _ ⟨x, ⟨hr.1.trans hx.1, hx.2⟩, rfl⟩, fun e => ?_⟩
          have := h.simple s ⟨hr.1.trans hx.1, hx.2⟩ hr₀ e
          linarith [hx.1]
    · refine ⟨(F t).trace, fun q hq => ⟨sub q hq, fun e => ?_⟩, ⟨0, ⟨le_rfl, zero_le_one⟩, h.run_zero t⟩, ht,
        isPreconnected_Icc.image _ (run_on _)⟩
      rw [mem_singleton_iff] at e
      subst e
      exact (h.meet s t hts q hp hq).elim p0 p1
  · exact ⟨P, fun q hq => ⟨Or.inr (Or.inr hq), fun e => hpP (e ▸ hq)⟩, h.zero_mem, h1, h.conn⟩

/-- The tip is seen once. -/
theorem uniq_tip {u : Sph} (hu : u ∈ closure half) (eu : d.f u = tip) : u = pt 0 := by
  have hF : ∀ s, tip ∉ (F s).trace := fun s h1 => h.tip0 (h.off s _ h.tipP h1)
  have hh : tip ∈ half := (h.sub h.tipP).resolve_left h.tip0
  refine N11_4.preimage_unique h.closedK h.comp' h.good.2.1 (Or.inr (Or.inr h.tipP)) ?_ hu (zero_real ▸ real_cl 0) eu h.launch
  refine isPreconnected_of_forall (pt 0) fun y hy => ?_
  rcases hy.1 with h1 | h1 | h1
  · exact ⟨halfᶜ \ {tip}, fun q hq => ⟨Or.inl hq.1, hq.2⟩, ⟨zero_off, fun h1 => h.tip0 h1.symm⟩, ⟨h1, hy.2⟩, line_conn (subset_closure hh)⟩
  · obtain ⟨t, ht⟩ := mem_iUnion.1 h1
    exact ⟨(F t).trace, fun q hq => ⟨Or.inr (Or.inl (mem_iUnion.2 ⟨t, hq⟩)), fun e => hF t (e ▸ hq)⟩, ⟨0, ⟨le_rfl, zero_le_one⟩, h.run_zero t⟩,
      ht, isPreconnected_Icc.image _ (run_on _)⟩
  · exact ⟨P \ {tip}, fun q hq => ⟨Or.inr (Or.inr hq.1), hq.2⟩, ⟨h.zero_mem, fun h1 => h.tip0 h1.symm⟩, ⟨h1, hy.2⟩, h.tipc⟩

/-- The far end is seen once. -/
theorem uniq_pole {u : Sph} (hu : u ∈ closure half) (eu : d.f u = pole) : u = pole := by
  refine N11_4.preimage_unique h.closedK h.comp' h.good.2.1 (Or.inl pole_off) ?_ hu N17_2Chart.pole_mem eu h.goal
  have m0 : (pt 0 : Sph) ≠ pole := fun e => OnePoint.infty_ne_coe _ e.symm
  refine isPreconnected_of_forall (pt 0) fun y hy => ?_
  rcases hy.1 with h1 | h1 | h1
  · exact ⟨halfᶜ \ {pole}, fun q hq => ⟨Or.inl hq.1, hq.2⟩, ⟨zero_off, m0⟩, ⟨h1, hy.2⟩, line_conn N17_2Chart.pole_mem⟩
  · obtain ⟨t, r, hr, rfl⟩ := mem_iUnion.1 h1
    have r1 : r < 1 := hr.2.lt_of_ne fun e => hy.2 (by rw [e]; exact h.run_one t)
    refine ⟨(F t).run '' Icc 0 r, ?_, ⟨0, ⟨le_rfl, hr.1⟩, h.run_zero t⟩, ⟨r, ⟨hr.1, le_rfl⟩, rfl⟩,
      isPreconnected_Icc.image _ ((run_on _).mono (Icc_subset_Icc le_rfl hr.2))⟩
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨Or.inr (Or.inl (mem_iUnion.2 ⟨t, x, ⟨hx.1, hx.2.trans hr.2⟩, rfl⟩)), fun e => ?_⟩
    have := h.simple t ⟨hx.1, hx.2.trans hr.2⟩ ⟨zero_le_one, le_rfl⟩ (e.trans (h.run_one t).symm)
    linarith [hx.2]
  · exact ⟨P, fun q hq => ⟨Or.inr (Or.inr hq), fun e => h.pole_P (e ▸ hq)⟩, h.zero_mem, h1, h.conn⟩

theorem not_pole (x : ℝ) : d.f (realPt x) ≠ pole := fun e => OnePoint.infty_ne_coe _ (h.uniq_pole (real_cl x) e).symm

/-- **The shape of one side of the line.** -/
theorem shape (s : Side) : ∃ t : ℝ, 0 < t ∧ (∀ m, 0 ≤ m → m ≤ t → d.f (realPt (s.sign * m)) ∈ P) ∧
    (∀ m, t < m → d.f (realPt (s.sign * m)) ∉ P ∧ d.f (realPt (s.sign * m)) ∈ (F s).trace) ∧ d.f (realPt (s.sign * t)) = pt 0 ∧
    (∀ m, 0 < m → m < t → d.w.cum s m = 0) ∧ (∀ m, t ≤ m → d.w.cum s m = ρ s) ∧
    ∀ r ∈ Icc (0 : ℝ) 1, ∀ r' ∈ Icc (0 : ℝ) 1, ∀ m m', t ≤ m → m < m' → d.f (realPt (s.sign * m)) = (F s).run r →
      d.f (realPt (s.sign * m')) = (F s).run r' → r < r' := by
  set g : ℝ → Sph := fun m => d.f (realPt (s.sign * m)) with hg
  have gc : Continuous g := h.contg s
  have ss : s.sign * s.sign = 1 := by cases s <;> norm_num [Side.sign]
  have ray : ∀ {m : ℝ}, 0 < m → s.sign * m ∈ s.ray := fun {m} hm => by
    show 0 < s.sign * (s.sign * m)
    rwa [← mul_assoc, ss, one_mul]
  have abs' : ∀ {m : ℝ}, 0 < m → |s.sign * m| = m := fun {m} hm => by
    have : |s.sign| = 1 := by cases s <;> norm_num [Side.sign]
    rw [abs_mul, this, one_mul, abs_of_pos hm]
  have ginj : ∀ {m m' : ℝ}, realPt (s.sign * m) = realPt (s.sign * m') → m = m' := fun {m m'} e => by
    have e1 := Complex.ofReal_injective (OnePoint.coe_injective e)
    have : s.sign * (s.sign * m) = s.sign * (s.sign * m') := by rw [e1]
    rwa [← mul_assoc, ← mul_assoc, ss, one_mul, one_mul] at this
  have g0 : g 0 = tip := h.at_zero s
  obtain ⟨τ, τc, τr⟩ := exists_pos (h.simple s)
  have fl : ∀ {m}, 0 ≤ m → g m ∉ P → g m ∈ (F s).trace := fun {m} hm hP => by
    rcases hm.eq_or_lt with rfl | h1
    · exact absurd (g0 ▸ h.tipP) hP
    · exact (h.places s h1).resolve_right hP
  -- the threshold
  let S : Set ℝ := {m | 0 ≤ m ∧ g m ∈ P}
  have Sc : IsClosed S := isClosed_Ici.inter (h.closed.preimage gc)
  obtain ⟨M, hM⟩ := eventually_atTop.1 (h.far s)
  have Sb : BddAbove S := ⟨M, fun m hm => not_lt.1 fun h1 => hM m h1.le hm.2⟩
  have Sn : S.Nonempty := ⟨0, le_rfl, by rw [g0]; exact h.tipP⟩
  have hS : sSup S ∈ S := Sc.csSup_mem Sn Sb
  set t := sSup S with ht
  have beyond : ∀ m, t < m → g m ∉ P := fun m hm hP => absurd (le_csSup Sb ⟨hS.1.trans hm.le, hP⟩) (not_le.2 hm)
  -- both ends of a stretch off `P` are at zero
  have edge : ∀ {m : ℝ} {l : Filter ℝ} [l.NeBot], l ≤ 𝓝 m → (∀ᶠ x in l, g x ∈ (F s).trace) → g m ∈ P → g m = pt 0 := fun {m l} _ hl h1 h2 =>
    h.off s _ h2 ((N4_1.isCompact_trace _).isClosed.mem_of_tendsto (gc.continuousAt.tendsto.mono_left hl) h1)
  have gt0 : g t = pt 0 := edge (l := 𝓝[>] t) nhdsWithin_le_nhds
    (eventually_mem_nhdsWithin.mono fun x hx => fl (hS.1.trans (le_of_lt hx)) (beyond x hx)) hS.2
  have t0 : 0 < t := hS.1.lt_of_ne fun e => h.tip0 (by rw [← g0, e, gt0])
  have τ0 : τ (pt 0) = 0 := by rw [← h.run_zero s]; exact τr 0 ⟨le_rfl, zero_le_one⟩
  -- values of the time
  have τg : ∀ {m}, g m ∈ (F s).trace → τ (g m) ∈ Icc (0 : ℝ) 1 ∧ (F s).run (τ (g m)) = g m := fun {m} hm => by
    obtain ⟨r, hr, e⟩ := hm
    rw [← e, τr r hr]; exact ⟨hr, rfl⟩
  have once : ∀ {m m' : ℝ}, 0 < τ (g m) → g m ∈ (F s).trace → g m ≠ pole → g m = g m' → m = m' := fun {m m'} h1 h2 h3 e =>
    ginj (h.uniq h2 (fun e0 => by rw [e0, τ0] at h1; exact lt_irrefl _ h1) h3 (real_cl _) (real_cl _) rfl e.symm)
  have τ1 : ∀ {m}, g m ∈ (F s).trace → τ (g m) < 1 → g m ≠ pole := fun {m} hm h1 e => by
    rw [e, ← h.run_one s, τr 1 ⟨zero_le_one, le_rfl⟩] at h1; exact lt_irrefl _ h1
  -- below the threshold
  have inP : ∀ m, 0 ≤ m → m ≤ t → g m ∈ P := by
    intro m hm hmt
    by_contra hP
    let A : Set ℝ := {x | x ∈ Icc 0 m ∧ g x ∈ P}
    let B : Set ℝ := {x | x ∈ Icc m t ∧ g x ∈ P}
    have Ab : BddAbove A := ⟨m, fun x hx => hx.1.2⟩
    have Bb : BddBelow B := ⟨m, fun x hx => hx.1.1⟩
    have hA : sSup A ∈ A := (isClosed_Icc.inter (h.closed.preimage gc)).csSup_mem ⟨0, ⟨le_rfl, hm⟩, by show g 0 ∈ P; rw [g0]; exact h.tipP⟩ Ab
    have hB : sInf B ∈ B := (isClosed_Icc.inter (h.closed.preimage gc)).csInf_mem ⟨t, ⟨hmt, le_rfl⟩, hS.2⟩ Bb
    set a := sSup A; set b := sInf B
    have am : a < m := hA.1.2.lt_of_ne fun e => hP (e ▸ hA.2)
    have mb : m < b := hB.1.1.lt_of_ne fun e => hP (e ▸ hB.2)
    have ab : ∀ x ∈ Ioo a b, g x ∉ P := fun x hx hxP => by
      rcases le_total x m with h1 | h1
      · exact absurd (le_csSup Ab ⟨⟨hA.1.1.trans hx.1.le, h1⟩, hxP⟩) (not_le.2 hx.1)
      · exact absurd (csInf_le Bb ⟨⟨h1, hx.2.le.trans hB.1.2⟩, hxP⟩) (not_le.2 hx.2)
    have ga : g a = pt 0 := edge (l := 𝓝[>] a) nhdsWithin_le_nhds
      (Filter.mem_of_superset (Ioo_mem_nhdsGT (am.trans mb)) fun x hx => fl (hA.1.1.trans hx.1.le) (ab x hx)) hA.2
    have gb : g b = pt 0 := edge (l := 𝓝[<] b) nhdsWithin_le_nhds
      (Filter.mem_of_superset (Ioo_mem_nhdsLT (am.trans mb)) fun x hx => fl (hA.1.1.trans hx.1.le) (ab x hx)) hB.2
    have z : pt 0 ∈ (F s).trace := ⟨0, ⟨le_rfl, zero_le_one⟩, h.run_zero s⟩
    have tr : ∀ x ∈ Icc a b, g x ∈ (F s).trace := fun x hx => by
      rcases hx.1.eq_or_lt with e | h1
      · rw [← e, ga]; exact z
      rcases hx.2.eq_or_lt with e | h2
      · rw [e, gb]; exact z
      exact fl (hA.1.1.trans hx.1) (ab x ⟨h1, h2⟩)
    have cc : ContinuousOn (fun x => τ (g x)) (Icc a b) := τc.comp gc.continuousOn tr
    have mt := tr m ⟨am.le, mb.le⟩
    have pos : 0 < τ (g m) := (τg mt).1.1.lt_of_ne fun e => hP (by
      rw [← (τg mt).2, ← e, h.run_zero s]; exact h.zero_mem)
    have half1 : τ (g m) / 2 ∈ Icc 0 (τ (g m)) := ⟨by linarith, by linarith⟩
    obtain ⟨x, hx, ex⟩ := intermediate_value_Icc am.le (cc.mono (Icc_subset_Icc le_rfl mb.le)) (by
      show _ ∈ Icc (τ (g a)) _; rw [ga, τ0]; exact half1)
    obtain ⟨y, hy, ey⟩ := intermediate_value_Icc' mb.le (cc.mono (Icc_subset_Icc am.le le_rfl)) (by
      show _ ∈ Icc (τ (g b)) _; rw [gb, τ0]; exact half1)
    have hx' := tr x ⟨hx.1, hx.2.trans mb.le⟩
    have hy' := tr y ⟨am.le.trans hy.1, hy.2⟩
    have ex' : τ (g x) = τ (g m) / 2 := ex
    have ey' : τ (g y) = τ (g m) / 2 := ey
    have exy : g x = g y := by rw [← (τg hx').2, ← (τg hy').2, ex', ey']
    have := once (by rw [ex']; linarith) hx' (τ1 hx' (by rw [ex']; linarith [(τg mt).1.2])) exy
    have e : x = m := le_antisymm hx.2 (this ▸ hy.1)
    rw [e] at ex'; linarith
  -- the readings
  have rc := fun m => N42_1Fin.cum_right d.w s m
  have cR : ∀ m, t < m → d.w.cum s m = ρ s := fun m hm => by
    have := h.read s _ (ray (t0.trans hm)) (beyond m hm)
    rwa [abs' (t0.trans hm)] at this
  refine ⟨t, t0, inP, fun m hm => ⟨beyond m hm, fl (t0.trans hm).le (beyond m hm)⟩, gt0, fun m h0 hm => ?_, fun m hm => ?_, ?_⟩
  · obtain ⟨e, he, h1⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (show m < t from hm)).1 ((rc m).and (Ioo_mem_nhdsGT hm))
    have hem : 0 < e - m := sub_pos.2 he
    obtain ⟨x, hx, hx0⟩ := N11_4.fibre_no_interval h.good.2.1 h.good.2.2 (pt 0) (x₀ := s.sign * ((m + e) / 2)) (ρ := (e - m) / 2) (by linarith)
    have hx1 : s.sign * x ∈ Ioo m e := by
      have h2 := abs_lt.1 (show |s.sign * x - (m + e) / 2| < (e - m) / 2 by
        have h3 : s.sign * x - (m + e) / 2 = s.sign * (x - s.sign * ((m + e) / 2)) := by rw [mul_sub, ← mul_assoc s.sign s.sign, ss, one_mul]
        have h4 : |s.sign| = 1 := by cases s <;> norm_num [Side.sign]
        rw [h3, abs_mul, h4, one_mul, abs_lt]
        constructor <;> linarith [hx.1, hx.2])
      constructor <;> linarith [h2.1, h2.2]
    obtain ⟨h2, h3⟩ := h1 hx1
    have ex : s.sign * (s.sign * x) = x := by rw [← mul_assoc, ss, one_mul]
    have pos : 0 < s.sign * x := h0.trans hx1.1
    have hP := inP _ pos.le h3.2.le
    have : d.w.cum s |s.sign * (s.sign * x)| = 0 := h.zero s _ (ray pos) fun h4 => by
      obtain ⟨u, hu⟩ := mem_iUnion.1 h4
      exact hx0 (by rw [← ex]; exact h.off u _ hP hu)
    rw [abs' pos] at this
    exact h2.symm.trans this
  · rcases hm.eq_or_lt with rfl | h1
    · obtain ⟨x, h2, h3⟩ := ((rc t).and self_mem_nhdsWithin).exists
      exact h2.symm.trans (cR x h3)
    · exact cR m h1
  · intro r hr r' hr' m m' hm hmm e e'
    have z : pt 0 ∈ (F s).trace := ⟨0, ⟨le_rfl, zero_le_one⟩, h.run_zero s⟩
    have tr : ∀ x ∈ Icc t m', g x ∈ (F s).trace := fun x hx => by
      rcases hx.1.eq_or_lt with e | h1
      · rw [← e, gt0]; exact z
      · exact fl (t0.trans h1).le (beyond x h1)
    have npole : ∀ x, g x ≠ pole := fun x => h.not_pole _
    have cc : ContinuousOn (fun x => τ (g x)) (Icc t m') := τc.comp gc.continuousOn tr
    have pos : ∀ x ∈ Icc t m', x ≠ t → 0 < τ (g x) := fun x hx hxt => (τg (tr x hx)).1.1.lt_of_ne fun e => by
      refine beyond x (hx.1.lt_of_ne (Ne.symm hxt)) ?_
      rw [← (τg (tr x hx)).2, ← e, h.run_zero s]; exact h.zero_mem
    have inj : InjOn (fun x => τ (g x)) (Icc t m') := fun x hx y hy exy => by
      have exy' : τ (g x) = τ (g y) := exy
      have e1 : g x = g y := by rw [← (τg (tr x hx)).2, ← (τg (tr y hy)).2, exy']
      by_cases hxt : x = t
      · by_contra hne
        have := pos y hy fun h1 => hne (hxt.trans h1.symm)
        rw [← exy', hxt, gt0, τ0] at this
        exact lt_irrefl _ this
      · exact once (pos x hx hxt) (tr x hx) (npole x) e1
    have mono := cc.strictMonoOn_of_injOn_Icc (hm.trans hmm.le) (by
      show τ (g t) ≤ τ (g m')
      rw [gt0, τ0]; exact (τg (tr m' ⟨hm.trans hmm.le, le_rfl⟩)).1.1) inj
    have := mono ⟨hm, hmm.le⟩ ⟨hm.trans hmm.le, le_rfl⟩ hmm
    have e1 : g m = (F s).run r := e
    have e2 : g m' = (F s).run r' := e'
    show r < r'
    have h3 : τ (g m) < τ (g m') := this
    rwa [e1, e2, τr r hr, τr r' hr'] at h3

end Site

end IGBlueprint.Lib.N11_4Rtw
