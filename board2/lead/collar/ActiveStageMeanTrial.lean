import IGBlueprint.Lib.N4_1AmbientPointTargetRead
import IGBlueprint.Lib.N4_1PairedMeanHarmonic
import IGBlueprint.Lib.N4_1RestartMeans

set_option autoImplicit false
noncomputable section
open Set Complex QuantumZipper InteractingSLE IGBlueprint
open scoped NNReal Real
namespace IGBlueprint.Lib.N4_1
open N15_1M

/-- The measurable pointwise mean used in the limiting observation is the
actual restarted force-word mean, with its actual Loewner winding. -/
theorem active_stage_mean_read {Ω : Type} [MeasurableSpace Ω] {q : ℝ} {w : Word}
    {W : ℝ≥0 → Ω → ℝ} {VL : Fin w.left.length → ℝ≥0 → Ω → ℝ}
    {VR : Fin w.right.length → ℝ≥0 → Ω → ℝ} {σ : Ω → ℝ≥0}
    (ω : Ω) (a : Stage) (hWc : Continuous a.W) (hW : (W · ω)=a.W)
    (hL : ∀ i, VL i (σ ω) ω=a.toDrive.left w i (σ ω))
    (hR : ∀ i, VR i (σ ω) ω=a.toDrive.right w i (σ ω))
    (ho : (a.reword w (σ ω)).ordered)
    (hLo : ∀ i, a.toDrive.left w i (σ ω)≤a.W (σ ω))
    (hRo : ∀ i, a.W (σ ω)≤a.toDrive.right w i (σ ω))
    {z : ℂ} (hz : z∈H\fwdHull (fun r : ℝ => a.W r.toNNReal) (σ ω)) :
    ambientActiveMean q w W VL VR σ ω z =
      (a.reword w (σ ω)).mean q (fwdMap (fun r : ℝ => a.W r.toNNReal) (σ ω) z)-
        chi q*(logDerivFwd (fun r : ℝ => a.W r.toNNReal) (σ ω) z).im := by
  let Wa := fun r : ℝ => a.W r.toNNReal
  let f := fwdMap Wa (σ ω) z
  have he : Ito.rpath (W · ω)=Wa := congrArg Ito.rpath hW
  have hz' : z∈H\fwdHull (Ito.rpath (W · ω)) (σ ω) := he.symm ▸ hz
  have hf : f∈H := FwdHolo.mapsTo_fwdMap (hWc.comp continuous_real_toNNReal) (σ ω).coe_nonneg hz
  have hpos : 0<f.im := hf
  have hWa : W (σ ω) ω=a.W (σ ω) := congrFun hW (σ ω)
  unfold ambientActiveMean
  dsimp only []
  rw [ambientLiveForward,max_eq_left (σ ω).coe_nonneg,if_pos hz',ambient_live_log_eq ω hz',he]
  change (if 0<f.im then _ else _) = _
  rw [if_pos hpos,mean_expansion _ q ho hf]
  simp_rw [hL,hR,hWa,fun i => min_eq_right (sub_nonpos.mpr (hLo i)),
    fun i => max_eq_right (sub_nonneg.mpr (hRo i)),xL_rw,xR_rw,ρL_rw,ρR_rw]
  have hl : (∑ i : Fin (a.reword w (σ ω)).left.length,
      w.ρL (Fin.cast length_left_rw i) * (arg (f-((a.toDrive.left w (Fin.cast length_left_rw i) (σ ω)-a.W (σ ω):ℝ):ℂ))/π)) =
      ∑ i, w.ρL i*(arg (f-((a.toDrive.left w i (σ ω)-a.W (σ ω):ℝ):ℂ))/π) :=
    Fin.sum_congr' (fun i => w.ρL i*(arg (f-((a.toDrive.left w i (σ ω)-a.W (σ ω):ℝ):ℂ))/π)) length_left_rw
  have hr : (∑ i : Fin (a.reword w (σ ω)).right.length,
      w.ρR (Fin.cast length_right_rw i) * (1-arg (f-((a.toDrive.right w (Fin.cast length_right_rw i) (σ ω)-a.W (σ ω):ℝ):ℂ))/π)) =
      ∑ i, w.ρR i*(1-arg (f-((a.toDrive.right w i (σ ω)-a.W (σ ω):ℝ):ℂ))/π) :=
    Fin.sum_congr' (fun i => w.ρR i*(1-arg (f-((a.toDrive.right w i (σ ω)-a.W (σ ω):ℝ):ℂ))/π)) length_right_rw
  change lam q*(1-2*(arg f/π)-_+_)-chi q*(logDerivFwd Wa (σ ω) z).im = _
  rw [hl,hr]

end IGBlueprint.Lib.N4_1
#print axioms IGBlueprint.Lib.N4_1.active_stage_mean_read
