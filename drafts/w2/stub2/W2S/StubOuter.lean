import W2S.StubRoot
import IGBlueprint.Lib.N3_2FullBranch
import IGBlueprint.Lib.N4_5B
import IGBlueprint.Lib.N7_1Curve
import IGBlueprint.Lib.N7_4CurveTools
import IGBlueprint.Lib.N31_6
import IGBlueprint.Lib.N29_5FinCurve
import IGBlueprint.Lib.N77_5Second

/-! The piece `OuterFromChords` of `stub_lenses`, reduced to one geometric statement, `OuterSuffix`: the second path from
the access on is the image of a tail of the packed lift, and that tail is the closure of the chords of the outer lenses. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

open IGBlueprint IGBlueprint.Lib

/-- **Open.** The second path from the access on is the projection of the tail, after some time `σ`, of its packed lift;
the tail ends at the end `pt 1` of the packed line and is the closure of the pieces of the lift across the lenses not enclosed by the stub. -/
def OuterSuffix : Prop :=
  ∀ s : ℝ, ∀ A : Curve, GoodFirst s A → ∀ B : Curve, GoodSecond A B →
    ∃ σ : ℝ, 0 ≤ σ ∧ σ < 1 ∧
      B.part (accessTime s (A, B)) 1 = ((relativeLift (heldLift A) B).packedLine.part σ 1).map expPacked ∧
      ((relativeLift (heldLift A) B).packedLine.part σ 1).finish = pt 1 ∧
      ((relativeLift (heldLift A) B).packedLine.part σ 1).trace =
        closure (⋃ m ∈ lensIdx A \ faceIdx (orderedPrefix A s),
          ((relativeLift (heldLift A) B).packedLine.between (lensAt A m).entry (lensAt A m).exit).trace)

/-- Two simple curves with the same trace and the same finish have the same start. -/
theorem start_of_trace_finish {a b : Curve} (ha : a.Simple) (hb : b.Simple) (hfn : a.finish = b.finish)
    (htr : a.trace = b.trace) : a.start = b.start := by
  let ea := N7_4.homeo_of_simple ha
  let eb := N7_4.homeo_of_simple hb
  let e : unitInterval ≃ₜ unitInterval := ea.trans ((Homeomorph.setCongr htr).trans eb.symm)
  have he : ∀ u, b.rep (e u) = a.rep u := fun u =>
    congrArg Subtype.val (eb.apply_symm_apply (Homeomorph.setCongr htr (ea u)))
  have h1 : e 1 = 1 := by
    refine N7_1C.injective_rep hb ?_
    rw [he, ← N17_2Chart.run_coe, ← N17_2Chart.run_coe]
    exact hfn
  have h0 : e 0 = 0 := by
    rcases e.continuous.strictMono_of_inj e.injective with h | h
    · obtain ⟨v, hv⟩ := e.surjective 0
      refine le_antisymm ?_ unitInterval.nonneg'
      calc e 0 ≤ e v := h.monotone unitInterval.nonneg'
        _ = 0 := hv
    · have h01 : (0 : unitInterval) < 1 := zero_lt_one
      have := h h01
      rw [h1] at this
      exact absurd this (not_lt.2 unitInterval.le_one')
  have := he 0
  rw [h0, ← N17_2Chart.run_coe, ← N17_2Chart.run_coe] at this
  exact this.symm

/-- **`OuterFromChords` from `OuterSuffix`.** -/
theorem outerFromChords_of (hS : OuterSuffix) : OuterFromChords := by
  intro s A hA B B' hB hB' hchord
  obtain ⟨σ, h0, h1, hP, hfin, htr⟩ := hS s A hA B hB
  obtain ⟨σ', h0', h1', hP', hfin', htr'⟩ := hS s A hA B' hB'
  show B.part (accessTime s (A, B)) 1 = B'.part (accessTime s (A, B')) 1
  rw [hP, hP']
  set b := (relativeLift (heldLift A) B).packedLine with hb
  set b' := (relativeLift (heldLift A) B').packedLine with hb'
  have hbs : b.Simple := N29_5Fin.packed_simple (N77_5Second.pl hB.2.1.2.1.1)
  have hbs' : b'.Simple := N29_5Fin.packed_simple (N77_5Second.pl hB'.2.1.2.1.1)
  have hbtw : ∀ m ∈ lensIdx A \ faceIdx (orderedPrefix A s),
      b.between (lensAt A m).entry (lensAt A m).exit = b'.between (lensAt A m).entry (lensAt A m).exit := by
    intro m hm
    have hsp := lensAt_spec hm.1
    have hl := hsp.1
    have hv := hl.1.1
    set l := lensAt A m with hlm
    have hbij : BijOn l.chart (closure half) (closure l.room) := hv.2.2.2.1
    have hK : IsCompact (closure half) := isClosed_closure.isCompact
    have hco : ContinuousOn (InverseOn l.chart (closure half)) (closure l.room) := by
      rw [← hbij.image_eq]
      exact N14_1.continuousOn_inverseOn hK hv.2.2.1 hbij.injOn
    have hinj : InjOn (InverseOn l.chart (closure half)) (closure l.room) := by
      intro x hx y hy hxy
      rw [← hbij.image_eq] at hx hy
      rw [← (N14_1.inverseOn_spec hx).2, ← (N14_1.inverseOn_spec hy).2, hxy]
    have hsub : (b.between l.entry l.exit).trace ⊆ closure l.room := by
      rw [(hB.2.2.1 l hl).2.1]; exact inter_subset_right
    have hsub' : (b'.between l.entry l.exit).trace ⊆ closure l.room := by
      rw [(hB'.2.2.1 l hl).2.1]; exact inter_subset_right
    exact N7_4.map_injective_on isClosed_closure.isCompact hsub hsub' hco hinj (hchord m hm)
  have htrace : (b.part σ 1).trace = (b'.part σ' 1).trace := by
    rw [htr, htr']
    exact congrArg closure (iUnion₂_congr fun m hm => by rw [hbtw m hm])
  have hs1 : (b.part σ 1).Simple := N4_5B.simple_part hbs h0 h1 le_rfl
  have hs2 : (b'.part σ' 1).Simple := N4_5B.simple_part hbs' h0' h1' le_rfl
  have hfn : (b.part σ 1).finish = (b'.part σ' 1).finish := by rw [hfin, hfin']
  rw [N7_4.eq_of_simple_trace_ends hs1 hs2 (start_of_trace_finish hs1 hs2 hfn htrace) hfn htrace]

end IGBlueprint.E3

#print axioms IGBlueprint.E3.outerFromChords_of
