import IGBlueprint.Lib.N6_4FinFollow
import IGBlueprint.Lib.N6_4FinCleft
import IGBlueprint.Lib.N6_4FinJoin
import IGBlueprint.Lib.N7_3FinJoin
import IGBlueprint.Lib.N31_6
import IGBlueprint.Lib.N3_2Subcurve
import IGBlueprint.Boundary

/-!
# Node 15.8: simple paths and paths which join

* `ext_trace`: a simple path is determined by its trace and its start;
* `Joined x y σ τ`: the paths are disjoint before `x σ = y τ` and equal afterwards;
* `joined_of_first`: the first visit of `x` by `y` is the join of node 5.2;
* `map_eq_part`: a path whose image is followed by a simple path is a part of this path.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N15_8Fin

open IGBlueprint IGBlueprint.Lib

local notation "I" => unitInterval

theorem run_cont (c : Curve) : ContinuousOn c.run I := N1_2.continuousOn_run c

theorem start_mem (c : Curve) : c.start ∈ c.trace := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
theorem finish_mem (c : Curve) : c.finish ∈ c.trace := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩

theorem conn_part (c : Curve) {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ 1) :
    IsPreconnected (c.run '' Icc u v) :=
  isPreconnected_Icc.image _ ((run_cont c).mono (Icc_subset_Icc hu hv))

/-- **A simple path is determined by its trace and its start.** -/
theorem ext_trace {c d : Curve} (hc : c.Simple) (hd : d.Simple) (h0 : c.start = d.start)
    (ht : c.trace = d.trace) : c = d := by
  have h1 : c.finish = d.finish := by
    obtain ⟨u, hu, he⟩ : c.finish ∈ d.run '' I := (show c.finish ∈ d.trace from ht ▸ finish_mem c)
    have h2 := N6_4Fin.arc_sub hc (conn_part d le_rfl hu.2) (by
        rintro _ ⟨r, hr, rfl⟩
        have : d.run r ∈ d.trace := ⟨r, ⟨hr.1, hr.2.trans hu.2⟩, rfl⟩
        rwa [← ht] at this) (s := 0) (t := 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      ⟨0, ⟨le_rfl, hu.1⟩, h0.symm⟩ ⟨u, ⟨hu.1, le_rfl⟩, he⟩
    obtain ⟨v, hv, hve⟩ : d.finish ∈ c.run '' I := (show d.finish ∈ c.trace from ht.symm ▸ finish_mem d)
    obtain ⟨r, hr, hre⟩ := h2 ⟨v, hv, rfl⟩
    have h3 : r = 1 := hd ⟨hr.1, hr.2.trans hu.2⟩ ⟨zero_le_one, le_rfl⟩ (hre.trans hve)
    have h4 : u = 1 := le_antisymm hu.2 (h3 ▸ hr.2)
    rw [← he, h4]
    rfl
  have e := N7_1C.ofRaw_eq_of_range (N7_1C.injective_rep hc) (N7_1C.injective_rep hd)
    (by rw [← N7_1C.trace_eq_range, ← N7_1C.trace_eq_range, ht])
    (by rw [N7_1C.rep_zero, N7_1C.rep_zero]; exact h0)
    (by rw [N7_1C.rep_one, N7_1C.rep_one]; exact h1)
  rwa [N1_2.ofRaw_rep (N4_3Rep.hasRep c), N1_2.ofRaw_rep (N4_3Rep.hasRep d)] at e

/-- The paths are disjoint before they meet and equal afterwards. -/
structure Joined (x y : Curve) (σ τ : ℝ) : Prop where
  s : σ ∈ Ioo (0 : ℝ) 1
  t : τ ∈ Ioo (0 : ℝ) 1
  tail : x.part σ 1 = y.part τ 1
  apart : Disjoint (x.run '' Ico 0 σ) (y.run '' Ico 0 τ)

namespace Joined

variable {x y : Curve} {σ τ : ℝ} (h : Joined x y σ τ)
include h

theorem symm : Joined y x τ σ := ⟨h.t, h.s, h.tail.symm, h.apart.symm⟩

theorem meet : x.run σ = y.run τ := by
  have := congrArg Curve.start h.tail
  rwa [N31_6.start_part, N31_6.start_part] at this

theorem tail_run : x.run '' Icc σ 1 = y.run '' Icc τ 1 := by
  have := congrArg Curve.trace h.tail
  rwa [N15_1.trace_part x h.s.1.le h.s.2.le le_rfl,
    N15_1.trace_part y h.t.1.le h.t.2.le le_rfl] at this

/-- The first part of `x` meets `y` only at the join. -/
theorem cross (hx : x.Simple) {u : ℝ} (hu : u ∈ Icc 0 σ) (hy : x.run u ∈ y.trace) : u = σ := by
  rcases hu.2.lt_or_eq with hlt | he
  · obtain ⟨v, hv, hve⟩ := hy
    rcases lt_or_ge v τ with h1 | h1
    · exact absurd ⟨v, ⟨hv.1, h1⟩, hve⟩ (Set.disjoint_left.1 h.apart ⟨u, ⟨hu.1, hlt⟩, rfl⟩)
    · have : y.run v ∈ x.run '' Icc σ 1 := h.tail_run ▸ ⟨v, ⟨h1, hv.2⟩, rfl⟩
      obtain ⟨r, hr, hre⟩ := this
      exact absurd (hx ⟨h.s.1.le.trans hr.1, hr.2⟩ ⟨hu.1, hu.2.trans h.s.2.le⟩ (hre.trans hve))
        (ne_of_gt (hlt.trans_le hr.1))
  · exact he

theorem trace : x.trace = x.run '' Icc 0 σ ∪ y.run '' Icc τ 1 := by
  rw [← h.tail_run, ← image_union, Icc_union_Icc_eq_Icc h.s.1.le h.s.2.le]
  rfl

theorem finish : x.finish = y.finish := by
  have := congrArg Curve.finish h.tail
  rwa [N31_6.finish_part, N31_6.finish_part] at this

end Joined

/-- **The first visit of `x` by `y` is their join.** -/
theorem joined_of_first {x y : Curve} (hy : y.Simple) (h : NoMeeting x y ∨ FirstJoin x y) {s : ℝ}
    (hs : s ∈ I) (hx : y.run s ∈ x.trace) (hp : y.run s ≠ pole)
    (hoff : ∀ u ∈ Ico 0 s, y.run u ∉ x.trace) : ∃ σ, Joined x y σ s := by
  rcases h with h | ⟨σ, t, hσ, ht, -, hd, ht'⟩
  · exfalso
    obtain ⟨z, hz⟩ : ∃ z : ℂ, y.run s = pt z := (OnePoint.ne_infty_iff_exists.1 hp).imp fun _ => Eq.symm
    exact Set.disjoint_left.1 h (show pt z ∈ x.trace from hz ▸ hx)
      (show pt z ∈ y.trace from hz ▸ ⟨s, hs, rfl⟩)
  · refine ⟨σ, ?_⟩
    have he : x.run σ = y.run t := by
      have := congrArg Curve.start ht'
      rwa [N31_6.start_part, N31_6.start_part] at this
    have hσI : σ ∈ I := ⟨hσ.1.le, hσ.2.le⟩
    have h1 : s ≤ t := by
      by_contra hlt
      exact hoff t ⟨ht.1.le, not_le.1 hlt⟩ (he ▸ ⟨σ, hσI, rfl⟩)
    have h2 : t = s := by
      refine le_antisymm ?_ h1
      by_contra hlt
      push Not at hlt
      obtain ⟨u, hu, hue⟩ := hx
      rcases lt_or_ge u σ with h3 | h3
      · exact Set.disjoint_left.1 hd ⟨u, ⟨hu.1, h3⟩, rfl⟩ (hue ▸ ⟨s, ⟨hs.1, hlt⟩, rfl⟩)
      · have h4 : x.run u ∈ y.run '' Icc t 1 := by
          have h5 := congrArg Curve.trace ht'
          rw [N15_1.trace_part x hσ.1.le hσ.2.le le_rfl,
            N15_1.trace_part y ht.1.le ht.2.le le_rfl] at h5
          exact h5 ▸ ⟨u, ⟨h3, hu.2⟩, rfl⟩
        obtain ⟨v, hv, hve⟩ := h4
        exact absurd (hy ⟨ht.1.le.trans hv.1, hv.2⟩ hs (hve.trans hue)) (ne_of_gt (hlt.trans_le hv.1))
    rw [h2] at ht' hd ht
    exact ⟨hσ, ht, ht', hd⟩

/-- **A path whose image is followed is a part of the follower.** -/
theorem map_eq_part {e y : Curve} {F : SphereMap} (he : e.Simple) (hec : e.trace ⊆ closure half)
    (hF : ContinuousOn F (closure half)) (hi : InjOn F (closure half)) (hy : y.Simple) {s : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) (h0 : y.run 0 = F e.start) (h1 : y.run s = F e.finish)
    (h : ∀ u ∈ Ico 0 s, y.run u ∈ F '' e.trace) : e.map F = y.part 0 s := by
  have hE : (e.map F).Simple := N6_4Fin.simple_map_on he hec hF hi
  have hEt : (e.map F).trace = F '' e.trace :=
    N6_4Fin.trace_map_on isClosed_closure.isCompact hec hF
  have hE0 : (e.map F).start = F e.start := N6_4Fin.start_map_on hec hF
  have hE1 : (e.map F).finish = F e.finish := N6_4Fin.finish_map_on hec hF
  have hsub : y.run '' Icc 0 s ⊆ (e.map F).trace := by
    rintro _ ⟨u, hu, rfl⟩
    rcases hu.2.lt_or_eq with h2 | h2
    · exact hEt ▸ h u ⟨hu.1, h2⟩
    · rw [h2, h1, ← hE1]; exact finish_mem _
  refine ext_trace hE (N4_5B.simple_part hy le_rfl hs hs1) ?_ ?_
  · rw [N31_6.start_part, hE0, h0]
  · rw [N15_1.trace_part y le_rfl hs.le hs1]
    refine Subset.antisymm ?_ hsub
    exact N6_4Fin.arc_sub hE (conn_part y le_rfl hs1) hsub ⟨le_rfl, zero_le_one⟩
      ⟨zero_le_one, le_rfl⟩ ⟨0, ⟨le_rfl, hs.le⟩, h0.trans hE0.symm⟩
      ⟨s, ⟨hs.le, le_rfl⟩, h1.trans hE1.symm⟩

end IGBlueprint.Lib.N15_8Fin
