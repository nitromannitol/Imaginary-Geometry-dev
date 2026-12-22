import IGBlueprint.Lib.N6_5FinTilt
import IGBlueprint.Lib.N6_6Exchange
import IGBlueprint.Lib.N6_6Compose
import IGBlueprint.Lib.N7_1Curve

/-!
# Node 6.5: the branches of a reversed curve

`Mate c x p q`: `p` is the incident pocket of `c` at `x`, and `q` the incident pocket of the
reversed curve at the image `-1/x`.

* `Mate.chart`, `Mate.dom`: charts and domains correspond under the exchange;
* `Mate.branch`: the branch of the reversed curve in `q` is the reversed branch in `p`;
* `branch_chain`: the chain rule for the side derivative at the mark of a pocket.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N6_5Fin

open IGBlueprint IGBlueprint.Lib.N5_3Fin
open N9_8 (ispec)
open N6_6Region

variable {c y : Curve} {x : ℝ} {p q : Pocket} {σ : Side}

structure Mate (c : Curve) (x : ℝ) (p q : Pocket) : Prop where
  fst : ispec c x p
  snd : ispec (changeEnds c) (-x⁻¹) q

theorem Mate.ne (h : Mate c x p q) : x ≠ 0 := ispec_ne h.fst

theorem Mate.at_mark (h : Mate c x p q) : exchange (realPt x) = realPt (-x⁻¹) :=
  sym_exchange.real x h.ne

theorem Mate.side (h : Mate c x p q) : q.side = p.side.opp := opp_side sym_exchange h.fst h.snd

theorem Mate.chart (h : Mate c x p q) :
    EqOn q.chart (exchange ∘ p.chart ∘ exchange) (closure half) :=
  conj_chart sym_exchange (N6_6Pocket.trace_changeEnds c) h.fst h.snd

theorem Mate.dom (h : Mate c x p q) : exchange '' onSphere p.dom = onSphere q.dom :=
  N6_6Exchange.flip_dom h.fst h.snd h.at_mark

theorem exists_mate (hc : Good c) (hx0 : x ≠ 0) (hx : realPt x ∉ c.trace) : ∃ p q, Mate c x p q := by
  obtain ⟨p, hp⟩ := exists_pocket hc hx
  have hx' : realPt (-x⁻¹) ∉ (changeEnds c).trace := by
    rw [N6_6Pocket.trace_changeEnds, ← sym_exchange.real x hx0, N6_6Exchange.flip_mem]
    exact hx
  obtain ⟨q, hq⟩ := exists_pocket (good_changeEnds hc) hx'
  exact ⟨p, q, hp, hq⟩

theorem exchange_map_trace (z : Curve) : (z.map exchange).trace = exchange '' z.trace :=
  N7_1C.trace_map z N17_2Rev.continuous_exchange

theorem exchange_image_image (S : Set Sph) : exchange '' (exchange '' S) = S := by
  rw [← image_comp]
  have : exchange ∘ exchange = id := funext N3_2.exchange_exchange
  rw [this, image_id]

/-- **The branch of the reversed curve.** -/
theorem Mate.branch (h : Mate c x p q) (hc : Good c) (hy : Pasted c y σ) (hs : p.side = σ) :
    q.branch (changeEnds y) = changeEnds (p.branch y) := by
  have hys := N6_6Pocket.simple_changeEnds hy.2.1
  have hf := hy.2.2.2.1 p h.fst.1 hs
  obtain ⟨hq, -⟩ := N6_6Exchange.follows_flip hc.1 hy h.fst h.snd h.at_mark hs
  obtain ⟨heq, hxq⟩ := N6_6Exchange.flip_ends hc.1 h.fst.1 h.snd.1 h.dom
  obtain ⟨-, htr⟩ := N6_6Exchange.reverse_segment hy.2.1 hf.1
  obtain ⟨a1, a2, a3, a4, a5⟩ := N6_6Branch.branch_geometry h.fst.1 hy.2.1 hf
  obtain ⟨b1, b2, b3, b4, b5⟩ := N6_6Branch.branch_geometry h.snd.1 hys hq
  have hinj : InjOn q.chart (closure half) := h.snd.1.2.2.2.2.1.2
  have hcl : MapsTo exchange (closure half) (closure half) := sym_exchange.closed
  have key : (q.branch (changeEnds y)).trace = exchange '' (p.branch y).trace := by
    refine (hinj.image_eq_image_iff b4 ?_).1 ?_
    · rintro _ ⟨z, hz, rfl⟩; exact hcl (a4 hz)
    · rw [b5, heq, hxq, htr, ← a5, image_image, image_image]
      refine image_congr fun z hz => ?_
      rw [h.chart (hcl (a4 hz))]
      show _ = exchange (p.chart (exchange (exchange z)))
      rw [N3_2.exchange_exchange]
  refine (N7_1C.changeEnds_eq a1 b1 ?_ a2 a3 b2 b3).symm
  rw [exchange_map_trace, key, exchange_image_image]

/-- **The chain rule at the mark.** -/
theorem branch_chain (hc : Good c) (hp : ispec c x p) (hy : Pasted c y σ) (hs : p.side = σ)
    (hx : realPt x ∉ y.trace) :
    0 < sideD c x ∧ sideD y x = sideD c x * sideD (p.branch y) p.side.sign := by
  have hf := hy.2.2.2.1 p hp.1 hs
  have hl := N6_6Region.pasted_local hp.1 hc.1 hy
  obtain ⟨q, hq⟩ := exists_pocket (good_pasted hy) hx
  obtain ⟨b, hb⟩ := N6_6Branch.branch_incident hp hy.2.1 hf hx
  have h := N6_6.sideD_chain hp hb hq (N6_6Compose.composite_chart hp hy.2.1 hf hl hb hq)
  rwa [N6_6.withinHolderD_eq hp, N6_6.realInv_at hp] at h

end IGBlueprint.Lib.N6_5Fin
