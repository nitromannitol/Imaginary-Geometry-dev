import IGBlueprint.Lib.N78_MxhHed
import IGBlueprint.Lib.N63_6FinTip
import IGBlueprint.Lib.N8_2FinRst
import IGBlueprint.Lib.N14_1FinTrcFwdImg
import IGBlueprint.Lib.N78_MwcHit

/-!
# Node 78.1, `FitStep`: the chart of the rest of a chord

`tip_facts`: for a good stage with a simple path, the chart of the segment up to the time `t` sends only `0` to the tip and only `pole` to `pole`, and the later
points of the path in the open half-plane are in its image.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N78_Mym
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.StrongMarkov (GoodSt segChart cl)

attribute [-instance] IGBlueprint.curveTopology

variable {a : Stage} {t : ℝ≥0}

/-- Two times of a good stage with a simple path have different points. -/
theorem eta_inj (ha : a ∈ GoodSt) (hs : a.path.Simple) : Function.Injective a.η := by
  have key : ∀ s t : ℝ≥0, 0 < s → 0 < t → cl a s = cl a t → s = t := fun s t hs0 ht0 e => by
    have h1 : a.segment s = a.segment t := by rw [StrongMarkov.segment_eq_part ha.1 ha.2.1, StrongMarkov.segment_eq_part ha.1 ha.2.1, e]
    exact (StrongMarkov.driver_eq_of_segment ha ha hs0 ht0 h1).1
  have hcl : ∀ s t : ℝ≥0, a.η s = a.η t → cl a s = cl a t := fun s t e =>
    hs (StrongMarkov.cl_mem a s) (StrongMarkov.cl_mem a t) (by rw [N78_Mxh.run_cl ha, N78_Mxh.run_cl ha, e])
  have main : ∀ s t : ℝ≥0, s < t → a.η s ≠ a.η t := fun s t hst e => by
    obtain ⟨u, h1, h2⟩ := exists_between hst
    have h3 := hcl s t e
    have h4 : cl a u = cl a t := le_antisymm (StrongMarkov.cl_mono a h2.le) (h3 ▸ StrongMarkov.cl_mono a h1.le)
    exact h2.ne (key u t (bot_le.trans_lt h1) (bot_le.trans_lt hst) h4)
  intro s t e
  rcases lt_trichotomy s t with h | h | h
  · exact (main s t h e).elim
  · exact h
  · exact (main t s h e.symm).elim

/-- **The tip has one preimage** under the chart of the segment. -/
theorem seg_tip (ha : a ∈ GoodSt) (hs : a.path.Simple) (ht : 0 < t) {q : Sph} (hq : q ∈ closure half)
    (h : segChart (a.segment t) q = pt (a.η t)) : q = pt 0 := by
  rw [StrongMarkov.segChart_spec ha ht hq] at h
  let b : Stage := ⟨⟨a.W, fun _ _ _ => 0, a.life⟩, a.η⟩
  have hb : N42_1Fin.Reg ⟨[], []⟩ b := by
    refine ⟨⟨ha.2.2.1.1, fun _ _ => continuous_const, fun _ _ _ => rfl, fun u hu => ?_⟩, ha.1, ha.2.2.2, fun u _ => ⟨fun i => i.elim0, fun i => i.elim0⟩,
      (eta_inj ha hs).injOn⟩
    have h1 : a.life ≤ (u : ℝ≥0∞) := hu
    rw [ha.2.1] at h1
    exact absurd h1 (not_le.2 ENNReal.coe_lt_top)
  have hz : b.zipChart t = a.zipChart t := rfl
  have hlt : (t : ℝ≥0∞) < a.life := by rw [ha.2.1]; exact ENNReal.coe_lt_top
  by_cases hp : q = pole
  · obtain ⟨U, -, hc⟩ := StrongMarkov.segChart_chord ha ht
    have h1 := hc.2.2
    rw [StrongMarkov.segChart_spec ha ht N4_5.pole_mem_closure_half, ← hp, h] at h1
    exact absurd (h1.trans hp) (OnePoint.coe_ne_infty _)
  obtain ⟨μ, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hp
  have hμ : μ ∈ QuantumZipper.Hbar := N10_8Fin.mem_closed.1 hq
  have h2 : μ = 0 := N63_6Fin.tip_only hb ha.2.1 ht hμ (by
    show value (a.zipChart t (pt μ)) = a.η t
    rw [show a.zipChart t (pt μ) = _ from h]; rfl)
  rw [h2]; rfl

/-- **Only `pole` goes to `pole`.** -/
theorem seg_pole (ha : a ∈ GoodSt) (ht : 0 < t) {q : Sph} (hq : q ∈ closure half) (h : segChart (a.segment t) q = pole) : q = pole := by
  have hlt : (t : ℝ≥0∞) < a.life := by rw [ha.2.1]; exact ENNReal.coe_lt_top
  rw [StrongMarkov.segChart_spec ha ht hq] at h
  have hz := N4_6PostPhys.zipChart_geom ha.1 ha.2.2.1.1 ha.2.2.2 ht hlt
  rcases N7_4.mem_closure_half_cases .right hq with ⟨y, hy, rfl⟩ | rfl | rfl | ⟨y, -, rfl⟩ | ⟨y, -, rfl⟩
  · have h1 : a.zipChart t (pt y) = pole := h
    rw [hz.2.2.1 y hy] at h1
    exact absurd h1 (OnePoint.coe_ne_infty _)
  · rw [hz.2.2.2] at h
    exact absurd h (OnePoint.coe_ne_infty _)
  · rfl
  · rw [N14_1FinTrcFwd.zip_ext ha ht] at h
    exact absurd h (OnePoint.coe_ne_infty _)
  · rw [N14_1FinTrcFwd.zip_ext ha ht] at h
    exact absurd h (OnePoint.coe_ne_infty _)

/-- **The chart of the rest of a chord.** -/
theorem tip_facts (ha : a ∈ GoodSt) (hs : a.path.Simple) (ht : 0 < t) :
    ∃ U, IsComp (half \ (a.segment t).trace) U ∧ ChordChart (segChart (a.segment t)) U (pt (a.η t)) pole ∧
      ∀ r ∈ Ioc (cl a t) 1, a.path.run r ∈ half → a.path.run r ∈ U := by
  obtain ⟨U, hU, hc⟩ := StrongMarkov.segChart_chord ha ht
  have hfin : (a.segment t).finish = pt (a.η t) := by
    rw [StrongMarkov.segment_eq_part ha.1 ha.2.1, N60_4Fin.part_finish, N78_Mxh.run_cl ha]
  rw [hfin] at hc
  refine ⟨U, hU, hc, fun r hr hh => ?_⟩
  have hrI : r ∈ unitInterval := ⟨(StrongMarkov.cl_mem a t).1.trans hr.1.le, hr.2⟩
  have hne : a.path.run r ≠ pole := by
    obtain ⟨z, -, e⟩ := hh
    rw [← e]; exact OnePoint.coe_ne_infty _
  obtain ⟨u, rfl⟩ := N78_Mxh.time_cl ha hs hrI hne
  have htu : t < u := lt_of_not_ge fun h => not_le.2 hr.1 (StrongMarkov.cl_mono a h)
  obtain ⟨e, he, -, hv⟩ := N8_2Fin.exists_rest ha ht
  rw [N78_Mxh.run_cl ha] at hh ⊢
  have h1 := hv (u - t)
  rw [add_tsub_cancel_of_le htu.le] at h1
  have h2 : pt (e.η (u - t)) ∈ closure half := N10_8Fin.mem_closed.2 (he.1.2.1 _ (by rw [he.2.1]; exact le_top))
  refine N78_Mwc.comp_closed hU ?_ ⟨hh, ?_⟩
  · rw [h1, ← StrongMarkov.segChart_spec ha ht h2]
    have h3 := hc.1.2.image_closure (mem_image_of_mem _ h2)
    rwa [hc.1.1.2.2.1.image_eq] at h3
  · rw [StrongMarkov.trace_segment ha ht]
    rintro ⟨_, ⟨s, hs1, rfl⟩, es⟩
    have := eta_inj ha hs (OnePoint.coe_injective es)
    exact absurd hs1.2 (not_le.2 (this ▸ htu))

end IGBlueprint.Lib.N78_Mym
