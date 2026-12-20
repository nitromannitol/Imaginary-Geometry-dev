import IGBlueprint.Lib.N4_1AmbientActiveMeanRead

/-! The limiting corrected point difference is a jointly Borel field,
with zero value on the swallowed set. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Complex QuantumZipper InteractingSLE Classical
open scoped NNReal
namespace IGBlueprint.Lib.N4_1
variable {Ω : Type} [MeasurableSpace Ω] {q : ℝ} {w v : Word}
    {W V : ℝ≥0 → Ω → ℝ} {σ η : Ω → ℝ≥0}
    {WL : Fin w.left.length → ℝ≥0 → Ω → ℝ} {WR : Fin w.right.length → ℝ≥0 → Ω → ℝ}
    {VL : Fin v.left.length → ℝ≥0 → Ω → ℝ} {VR : Fin v.right.length → ℝ≥0 → Ω → ℝ}

def ambientPointTarget (q : ℝ) (w v : Word) (W V : ℝ≥0 → Ω → ℝ)
    (WL : Fin w.left.length → ℝ≥0 → Ω → ℝ) (WR : Fin w.right.length → ℝ≥0 → Ω → ℝ)
    (VL : Fin v.left.length → ℝ≥0 → Ω → ℝ) (VR : Fin v.right.length → ℝ≥0 → Ω → ℝ)
    (σ η : Ω → ℝ≥0) (J : Set ℂ) (ψ : ℂ → ℂ) (a₀ : ℂ → ℝ) (p : Ω × ℂ) : ℝ :=
  if p.2∈J ∧ 0<(ambientLiveForward W p.1 p.2 (σ p.1)).im then
    ambientActiveMean q v V VL VR η p.1 (ψ p.2)-
      ambientActiveMean q w W WL WR σ p.1 p.2-chi q*a₀ p.2
  else 0

set_option maxHeartbeats 1000000 in
theorem ambient_point_target_measurable
    (hWm : ∀ t, Measurable (W t)) (hWc : ∀ ω, Continuous (W · ω))
    (hVm : ∀ t, Measurable (V t)) (hVc : ∀ ω, Continuous (V · ω))
    (hWLm : ∀ i t, Measurable (WL i t)) (hWLc : ∀ i ω, Continuous (WL i · ω))
    (hWRm : ∀ i t, Measurable (WR i t)) (hWRc : ∀ i ω, Continuous (WR i · ω))
    (hVLm : ∀ i t, Measurable (VL i t)) (hVLc : ∀ i ω, Continuous (VL i · ω))
    (hVRm : ∀ i t, Measurable (VR i t)) (hVRc : ∀ i ω, Continuous (VR i · ω))
    (hσ : Measurable σ) (hη : Measurable η) {J : Set ℂ} (hJ : MeasurableSet J)
    {ψ : ℂ → ℂ} (hψ : Measurable ψ) {a₀ : ℂ → ℝ} (ha₀ : Measurable a₀) :
    Measurable (ambientPointTarget q w v W V WL WR VL VR σ η J ψ a₀) := by
  have hread : Measurable (fun p : Ω × ℂ => ((σ p.1:ℝ),(p.2,p.1))) :=
    (NNReal.continuous_coe.measurable.comp (hσ.comp measurable_fst)).prodMk measurable_swap
  have hf₀ : Measurable (fun p : ℝ × (ℂ × Ω) => ambientLiveForward W p.2.2 p.2.1 p.1) :=
    ambient_live_forward_joint (W:=W) hWm hWc
  have hfc := hf₀.comp hread
  have hflow : Measurable (fun p : Ω × ℂ => ambientLiveForward W p.1 p.2 (σ p.1)) := by
    simpa only [Function.comp_def] using hfc
  have hOld := ambient_active_mean_measurable (q:=q) (w:=w) hWm hWc hWLm hWLc hWRm hWRc hσ
  have hNew := (ambient_active_mean_measurable (q:=q) (w:=v) hVm hVc hVLm hVLc hVRm hVRc hη).comp
    (measurable_fst.prodMk (hψ.comp measurable_snd))
  exact Measurable.ite ((hJ.preimage measurable_snd).inter
    (measurableSet_lt measurable_const (Complex.measurable_im.comp hflow)))
    ((hNew.sub hOld).sub (measurable_const.mul (ha₀.comp measurable_snd))) measurable_const

theorem ambient_point_target_read (ω : Ω) (hW : Continuous (W · ω))
    {J : Set ℂ} {ψ : ℂ → ℂ} {a₀ : ℂ → ℝ} {z : ℂ} (hz : z∈J) (hzH : z∈H) :
    ambientPointTarget q w v W V WL WR VL VR σ η J ψ a₀ (ω,z)=
      {ω' | z∉fwdHull (Ito.rpath (W · ω')) (σ ω')}.indicator
        (fun ω' => ambientActiveMean q v V VL VR η ω' (ψ z)-
          ambientActiveMean q w W WL WR σ ω' z-chi q*a₀ z) ω := by
  by_cases hs : z∈fwdHull (Ito.rpath (W · ω)) (σ ω)
  · have hnot : z∉H\fwdHull (Ito.rpath (W · ω)) (σ ω) := fun h => h.2 hs
    simp [ambientPointTarget,ambientLiveForward,max_eq_left (σ ω).coe_nonneg,hnot,hs]
  · have hlive : z∈H\fwdHull (Ito.rpath (W · ω)) (σ ω) := ⟨hzH,hs⟩
    have hpos := Ito.im_fwdMap_pos (hW.comp continuous_real_toNNReal) (σ ω).coe_nonneg hlive
      (show (σ ω:ℝ)∈Icc 0 (σ ω:ℝ) from ⟨(σ ω).coe_nonneg,le_rfl⟩)
    change 0<(fwdMap (Ito.rpath (W · ω)) (σ ω) z).im at hpos
    simp [ambientPointTarget,ambientLiveForward,max_eq_left (σ ω).coe_nonneg,hlive,hs,hz,hpos]

end IGBlueprint.Lib.N4_1
