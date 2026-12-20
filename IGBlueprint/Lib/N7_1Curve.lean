import IGBlueprint.Lib.N5_2G
import IGBlueprint.Lib.N17_2Rev
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N6_3Iso
import IGBlueprint.Lib.N15_3G1Cut
import IGBlueprint.Lib.N3_2
import IGBlueprint.Lib.N1_1Mirror

/-!
# Node 7.1: a simple curve is fixed by its trace and its ends

* `ofRaw_eq_of_range`: two injective raw curves with the same range, the same start and the same
  finish give the same curve (one is the other after a continuous increasing change of clock).
* `changeEnds_eq`: if `X` and `Y` are simple curves from `0` to `∞` and the trace of `X` is the
  trace of `Y` read through `exchange`, then `changeEnds X = Y`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N7_1C

open IGBlueprint IGBlueprint.Lib

local notation "I" => unitInterval

/-- The constant-clock representative of a simple curve is injective. -/
theorem injective_rep {c : Curve} (hc : c.Simple) : Function.Injective c.rep := by
  intro a b h
  refine Subtype.ext (hc a.2 b.2 ?_)
  rw [N17_2Chart.run_coe, N17_2Chart.run_coe]
  exact h

/-- **An injective raw curve is fixed by its range and its ends.** -/
theorem ofRaw_eq_of_range {p q : RawCurve} (hp : Function.Injective p) (hq : Function.Injective q)
    (hr : range p = range q) (h0 : p 0 = q 0) (h1 : p 1 = q 1) : Curve.ofRaw p = Curve.ofRaw q := by
  have hex : ∀ u, ∃ v, q v = p u := fun u => by
    have : p u ∈ range q := hr ▸ mem_range_self u
    exact this
  choose φ hφ using hex
  have hqe : Topology.IsClosedEmbedding q := q.continuous.isClosedEmbedding hq
  have hφc : Continuous φ := by
    rw [hqe.isEmbedding.continuous_iff]
    have e : q ∘ φ = p := funext hφ
    rw [e]
    exact p.continuous
  have hφi : Function.Injective φ := fun a b hab => hp (by rw [← hφ a, ← hφ b, hab])
  have hφ0 : φ 0 = 0 := hq (by rw [hφ, h0])
  have hφ1 : φ 1 = 1 := hq (by rw [hφ, h1])
  have hm : StrictMono φ := by
    refine Continuous.strictMono_of_inj_boundedOrder hφc ?_ hφi
    show φ 0 ≤ φ 1
    rw [hφ0, hφ1]
    exact zero_le_one
  have hc := N5_2.matchCost_comp_zero q hφc hm.monotone hφ0 hφ1
  have e : q.comp ⟨φ, hφc⟩ = p := ContinuousMap.ext fun u => hφ u
  rw [e] at hc
  exact Quot.sound hc

theorem trace_eq_range (c : Curve) : c.trace = range c.rep := by
  conv_lhs => rw [← N1_2.ofRaw_rep (N4_3Rep.hasRep c)]
  exact N15_3G1Cut.trace_ofRaw _

theorem trace_map (c : Curve) {f : Sph → Sph} (hf : Continuous f) :
    (c.map f).trace = f '' c.trace := by
  show (Curve.ofFun (f ∘ c.run)).trace = _
  rw [N5_2.trace_ofFun (hf.comp_continuousOn (N1_2.continuousOn_run c)), image_comp]
  rfl

theorem exchange_pole : exchange pole = pt 0 := by
  simp [exchange, invert, dilation, atInfinity, pole, pt]

theorem exchange_zero : exchange (pt 0) = pole := by
  simp [exchange, invert, dilation, atInfinity, pole, pt]

theorem exchange_injective : Function.Injective exchange := fun a b h => by
  rw [← N3_2.exchange_exchange a, h, N3_2.exchange_exchange]

theorem rep_zero (c : Curve) : c.rep 0 = c.run 0 := (N1_2.run_eq_rep c 0).symm

theorem rep_one (c : Curve) : c.rep 1 = c.run 1 := (N1_2.run_eq_rep c 1).symm

/-- **A simple curve from `0` to `∞` with the exchanged trace of another is its exchanged
reversal.** -/
theorem changeEnds_eq {X Y : Curve} (hX : X.Simple) (hY : Y.Simple)
    (htr : X.trace = (Y.map exchange).trace) (hX0 : X.run 0 = pt 0) (hX1 : X.run 1 = pole)
    (hY0 : Y.run 0 = pt 0) (hY1 : Y.run 1 = pole) : changeEnds X = Y := by
  have hiso := N6_3.iso_exchange
  have e1 : changeEnds X = Curve.ofRaw (N1_1.rawMap hiso (N17_2Rev.revRaw X.rep)) := by
    unfold changeEnds
    rw [N1_1.map_eq_cmap hiso, N17_2Rev.rev_eq, N1_1.cmap_ofRaw]
  rw [e1]
  conv_rhs => rw [← N1_2.ofRaw_rep (N4_3Rep.hasRep Y)]
  have hXi := injective_rep hX
  have hYi := injective_rep hY
  refine ofRaw_eq_of_range ?_ hYi ?_ ?_ ?_
  · intro a b hab
    simp only [N1_1.rawMap_apply, N17_2Rev.revRaw_apply] at hab
    have := hXi (exchange_injective hab)
    rw [← unitInterval.symm_symm a, this, unitInterval.symm_symm]
  · have hr : range (N1_1.rawMap hiso (N17_2Rev.revRaw X.rep)) = exchange '' range X.rep := by
      ext y
      constructor
      · rintro ⟨u, rfl⟩
        exact ⟨X.rep (unitInterval.symm u), mem_range_self _, rfl⟩
      · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
        refine ⟨unitInterval.symm u, ?_⟩
        simp only [N1_1.rawMap_apply, N17_2Rev.revRaw_apply, unitInterval.symm_symm]
    rw [hr, ← trace_eq_range, ← trace_eq_range, htr, trace_map Y hiso.continuous, ← image_comp]
    have e : exchange ∘ exchange = id := funext N3_2.exchange_exchange
    rw [e, image_id]
  · simp only [N1_1.rawMap_apply, N17_2Rev.revRaw_apply, unitInterval.symm_zero]
    rw [rep_one, rep_zero, hX1, hY0, exchange_pole]
  · simp only [N1_1.rawMap_apply, N17_2Rev.revRaw_apply, unitInterval.symm_one]
    rw [rep_one, rep_zero, hX0, hY1, exchange_zero]

end IGBlueprint.Lib.N7_1C
