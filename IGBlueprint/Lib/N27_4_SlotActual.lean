import IGBlueprint.Lib.N27_4_WallActual

/-! The launch after a cut passes the slot test (Node 27.4, card 197). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem slot_actual {G E : Set HField} {N : Nest} (hN : N.valid)
    {δ x : ℝ} (hδ : 0 < δ) (hn : N.outer.flat ⊆ Ioo (-δ) δ)
    {A : HField → Stage} {s : ℝ≥0} (hs : 0 < s) {f : HField → ℂ → ℂ} {V C : HField → Curve}
    (ht : SlotTest G E N δ (fun h => cutTransition (A h) s (f h) x) V C)
    {h : HField} (hh : h ∈ E) (ha : InnerStage (A h)) (hK : IsHPHull (fillH ((A h).track s)))
    {F : ℂ → ℂ} {α : ℂ → ℝ} (hd : DifferentiableOn ℂ (f h) H) (hi : InjOn (f h) H)
    (hl : Lift H (f h) α) (hf : MapsTo (f h) H (H \ fillH ((A h).track s)))
    (hc : ContinuousOn F QuantumZipper.Hbar) (he : EqOn F (f h) H)
    (hx : F (x : ℂ) = (A h).η s) {w : Word} (hw : ((A h).reword w s).ready)
    (hv : C h = (A h).liftedFuture s) :
    let L := postCutLaunch w (A h) s (f h) F α x
    L.valid N ∧ V h = L.segment N ((A h).liftedFuture s) := by
  obtain ⟨-, hEG, hE1, hE2⟩ := ht
  obtain ⟨hw1, hst, htr⟩ := hE1 h hh
  have hxm : (x : ℂ) ∈ QuantumZipper.Hbar := by
    change 0 ≤ (x : ℂ).im
    rw [Complex.ofReal_im]
  have hlim : Tendsto (f h) (𝓝[H] (x : ℂ)) (𝓝 ((A h).η s)) := by
    have h1 := (hc (x : ℂ) hxm).tendsto.mono_left (nhdsWithin_mono _ QuantumZipper.H_subset_Hbar)
    rw [hx] at h1
    exact h1.congr' (eventually_mem_nhdsWithin.mono fun z hz => he hz)
  obtain ⟨hL, -, hL2⟩ := wall_actual hN hδ hn ha hs hK hd hi hl hf hc he hlim hw1 hw
  have h1 := (hE2 h (hEG hh) hw1 hst htr _ hL hL2).1 hh
  exact ⟨hL, h1.trans (congrArg _ hv)⟩

end IGBlueprint.Lib.N27_4
