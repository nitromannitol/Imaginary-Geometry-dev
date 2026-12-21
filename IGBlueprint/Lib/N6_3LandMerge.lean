import IGBlueprint.Lib.N6_3MissAfter
import IGBlueprint.Lib.N6_3MeetEvent

/-!
# Node 6.3: a landing on the chosen subarc lies in the merger event

IG.tex 2398-2407. The second line `B = C.map (translate y)` meets the first line `c` at the point
`c.run rA` of the chosen subarc, its earlier points stay off `I = [-M, y-e]`, and `c` misses `I`
from `rA` on. With the merger after a contact, `B` misses `I`, so the recentred `C` misses a
strip around `[-M-y, -e]`; `B` reaches `c` before its end, and `c` ends at the target. So
`(c, C)` is in `N6_3MeetEvent.mergeEvent`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N6_3LandMerge
open IGBlueprint IGBlueprint.Lib

/-- Translating a real point. -/
theorem translate_realPt (a b : ℝ) : translate (a : ℂ) (realPt b) = realPt (b + a) := by
  show OnePoint.map (fun z => z + (a : ℂ)) (((b : ℂ)) : Sph) = (((b + a : ℝ) : ℂ) : Sph)
  rw [OnePoint.map_some]
  congr 1
  simp [Complex.ofReal_add]

/-- **A landing on the chosen subarc lies in the merger event.** -/
theorem mem_mergeEvent {c C : Curve} {M y e : ℝ}
    (hcs : c.Simple) (hCs : C.Simple) (hcf : c.finish = pole)
    (hBf : (C.map (translate (y : ℂ))).finish = pole)
    (merge : (C.map (translate (y : ℂ))).Simple → ∀ sB rA : ℝ, sB ∈ unitInterval → rA ∈ unitInterval →
      (C.map (translate (y : ℂ))).run sB = c.run rA →
      (C.map (translate (y : ℂ))).run sB ≠ pole →
      (C.map (translate (y : ℂ))).run sB ≠ (C.map (translate (y : ℂ))).run 0 →
      (C.map (translate (y : ℂ))).trace ⊆
        (C.map (translate (y : ℂ))).run '' Icc 0 sB ∪ c.run '' Icc rA 1 ∪ {pole})
    {sB' rA : ℝ} (hsB' : sB' ∈ unitInterval) (hrA : rA ∈ unitInterval)
    (hz : translate (y : ℂ) (C.run sB') = c.run rA) (hzf : c.run rA ≠ pole)
    (hz0 : C.run sB' ≠ C.start)
    (hpre : ∀ r ∈ Ico 0 sB', translate (y : ℂ) (C.run r) ∉ realPt '' Icc (-M) (y - e))
    (hafter : Disjoint (c.run '' Icc rA 1) (realPt '' Icc (-M) (y - e))) :
    (c, C) ∈ N6_3MeetEvent.mergeEvent M y e := by
  set f := translate (y : ℂ) with hf
  have hfc : Continuous f := N5_2.continuous_translate _
  have hpole : pole ∉ realPt '' Icc (-M) (y - e) := by
    rintro ⟨x, -, hx⟩
    exact OnePoint.coe_ne_infty _ hx
  have hdis := N6_3MissAfter.disjoint_of_merge hcs hCs merge hsB' hrA hz hzf hz0 hpre hafter hpole
  have hBtr : (C.map f).trace = f '' C.trace := N7_1C.trace_map C hfc
  -- The recentred line misses the recentred interval, hence a strip around it.
  have hC : Disjoint C.trace (realPt '' Icc (-M - y) (-e)) := by
    rw [Set.disjoint_left]
    rintro q hq ⟨x, hx, rfl⟩
    have h1 : f (realPt x) ∈ (C.map f).trace := hBtr ▸ ⟨realPt x, hq, rfl⟩
    have h2 : f (realPt x) ∈ realPt '' Icc (-M) (y - e) := by
      rw [hf, translate_realPt]
      exact ⟨x + y, ⟨by linarith [hx.1], by linarith [hx.2]⟩, rfl⟩
    exact Set.disjoint_left.1 hdis h1 h2
  obtain ⟨n, hn⟩ := N6_3StripMiss.exists_missS_strip hC
  refine ⟨⟨n, hn⟩, hcf, ?_⟩
  -- `B` reaches the trace of `c` before its end.
  have hzB : f (C.run sB') ∈ (C.map f).trace := hBtr ▸ ⟨C.run sB', ⟨sB', hsB', rfl⟩, rfl⟩
  obtain ⟨sB, hsB, hsBe⟩ := hzB
  have hle := N6_3MeetEvent.firstTime_le (c := C.map f) (K := c.trace) hsB
    (by rw [hsBe, hz]; exact ⟨rA, hrA, rfl⟩)
  have hlt : sB < 1 := by
    rcases hsB.2.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [h] at hsBe
      exact hzf (hz.symm.trans (hsBe.symm.trans hBf))
  exact hle.trans_lt hlt

end IGBlueprint.Lib.N6_3LandMerge
