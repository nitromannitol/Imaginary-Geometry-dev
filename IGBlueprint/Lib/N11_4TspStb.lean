import IGBlueprint.Lib.N11_4TspRed
import IGBlueprint.Lib.N11_4Rdm2Bak

/-!
# Node 11.4: a path with a stub as its path back is a stub

`stub_of_back`: a path which has a stub as its path back in a good chart, one to one on the closed half plane and with `0 ↦ 0`, is a stub. This file lies below
`N11_4Rdm2Okp`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4Tsp

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4ProtectedStroke IGBlueprint.Lib.N13_1Fin
open IGBlueprint.R11w IGBlueprint.R11w.Redrawn IGBlueprint.R11w.Rdm IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Rgd

/-- The image of a stub under a chart which is one to one on the closed half plane, keeps the half plane and sends `0` to `0`. -/
theorem stub_map {f : SphereMap} (hf : ContinuousOn f (closure half)) (hi : InjOn f (closure half)) (hm : MapsTo f half half)
    (h0 : f (pt 0) = pt 0) {y : Curve} (hy : Stub y) : Stub (y.map f) := by
  have hyc := N11_4Pok.stub_closure hy
  have hs : (y.map f).Simple := N7_3Base.curve_simple_map hy.simple N11_1FinFin.half_compact hf hyc hi
  have hst : (y.map f).start = pt 0 := by rw [N62_6Fin.start_map' (hf.mono hyc), hy.start, h0]
  refine ⟨hs, hst, ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  have mr : (y.map f).run r ∈ (y.map f).trace := ⟨r, ⟨hr.1.le, hr.2⟩, rfl⟩
  rw [N62_6Fin.trace_map' (hf.mono hyc)] at mr
  obtain ⟨_, ⟨t, ht, rfl⟩, e⟩ := mr
  rw [← e]
  refine hm (hy.sub ⟨t, ⟨lt_of_le_of_ne ht.1 fun h => hr.1.ne' ?_, ht.2⟩, rfl⟩)
  refine hs ⟨hr.1.le, hr.2⟩ ⟨le_rfl, zero_le_one⟩ (e.symm.trans ?_)
  rw [← h, show y.run 0 = pt 0 from hy.start, h0]
  exact hst.symm

/-- **A path with a stub as its path back is a stub.** -/
theorem stub_of_back {d₀ : ChordData} {s : ℝ} {P y : Curve} (hs : 0 < s) (hg : d₀.good) (hinj : InjOn d₀.f (closure half))
    (hl : d₀.launch = pt 0) (hy : Stub y) (h : Back (rsc s d₀) P y) : Stub P := by
  have hf : ContinuousOn d₀.f (closure half) := hg.2.1.2
  have hsy := stub_dil hs hy
  have eP : P = (y.map (dilation s)).map d₀.f := by
    have := h.img
    rw [N14_4.mapOnTrace_apply h.sub] at this
    rw [← this, ← map_scale hs hf (N11_4Pok.stub_closure hsy), N61_1.map_map_dil hs]
    rfl
  rw [eP]
  exact stub_map hf hinj (fun q hq => hg.2.2 (mem_image_of_mem _ hq)) hl hsy

end IGBlueprint.Lib.N11_4Tsp

end
