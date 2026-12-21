import IGBlueprint.InteriorTests
import IGBlueprint.Lib.N4_1CapImageFill
import QuantumZipper.Proofs.Thm11.ExtMeasCont
import QuantumZipper.Proofs.Zipper.TipXE0Hcap
import InteractingSLE.Foundations.Loewner.CapacityEstimates

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open QuantumZipper InteractingSLE
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib

/-- A valid cap is already filled in the half-plane. Therefore even a
self-touching prefix contained in the closed cap cannot swallow any
point outside the cap. -/
theorem fill_closed_cap {C : Cap} (hC : C.valid) :
    fillH (closure (points C.inside))=closure (points C.inside)∩H := by
  have h := N4_1.cap_image_fill hC (f:=id) continuousOn_id (injOn_id _) differentiableOn_id
    (fun _ hz=>N4_1.inside_le_hWin hC hz)
    (fun z hz=>N1_1.pt_mem_half_iff.1 (hC.2.2.1.1.2.1 hz))
    (fun x _=>by simp) (fun x _ y _ hxy=>by simpa using hxy)
  simpa only [image_id] using h

/-- Through a compact tube's first exit, the capacity has a deterministic
finite bound and the target remains at strictly positive imaginary
height. The positive lower bound is taken on the actual full compact
time interval, so no round-cap radius restriction is needed. -/
theorem tube_target_survives {C : Cap} (hC : C.valid) {W : ℝ→ℝ} (hW : Continuous W)
    (hW0 : W 0=0) {T : ℝ} (hT : 0≤T) {η : ℝ→ℂ}
    (hFill : fwdHull W T=fillH (η '' Icc 0 T))
    (hTrace : η '' Icc 0 T⊆closure (points C.inside))
    {a : ℂ} (haH : a∈H) (ha : a∉closure (points C.inside)) :
    (∃ R>0,2*T≤R^2) ∧
      (∃ δ>0,∀ t∈Icc 0 T,δ≤(fwdMap W t a).im) := by
  have hHull : fwdHull W T⊆closure (points C.inside)∩H := by
    rw [hFill,←fill_closed_cap hC]
    exact fillH_mono hTrace
  have hOut : a∉fwdHull W T := fun h=>ha (hHull h).1
  have hCont : ContinuousOn (fun t=>(fwdMap W t a).im) (Icc 0 T) :=
    Complex.continuous_im.comp_continuousOn
      (QuantumZipper.Thm11Asm.MeasCont.continuousOn_fwdMap_Icc hW haH le_rfl hT hOut)
  obtain ⟨s,hs,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0,⟨le_rfl,hT⟩⟩ hCont
  have hpos : 0<(fwdMap W s a).im :=
    QuantumZipper.Thm11Asm.MeasCont.fwdMap_im_pos_of_not_mem_fwdHull hW haH hT hOut hs
  refine ⟨?_,(fwdMap W s a).im,hpos,fun t ht=>hmin ht⟩
  obtain ⟨M,hM⟩ := (N4_1.isCompact_closure_cap hC).isBounded.exists_norm_le
  let R := |M|+1
  have hR : 0<R := by dsimp [R];positivity
  have hKR : fwdHull W T⊆closedBall (0:ℂ) R := by
    intro z hz
    rw [mem_closedBall,dist_zero_right]
    have h := hM z (hHull hz).1
    dsimp [R]
    linarith [le_abs_self M]
  exact ⟨R,hR,QuantumZipper.TipXE.two_mul_le_sq_of_fwdHull_subset hW hW0 hT hR hKR⟩

end IGBlueprint.Lib.N25_6
