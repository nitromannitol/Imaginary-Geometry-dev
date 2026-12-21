import IGBlueprint.Lib.N4_1AmbientRecordBankCertificate

/-! The Borel centered point correction is continuous on each actual
active chart patch. This turns its countable bank certificate into
pointwise boundary limits on the canonical record. -/
set_option autoImplicit false
noncomputable section
open Set Topology Complex MeasureTheory QuantumZipper InteractingSLE Classical
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1

theorem ambient_reference_active_mean_continuousOn {Y : Type} (q : ℝ) (w : Word)
    (R : Y → ℝ≥0∞ × (ℝ≥0 → ℝ)) (d : Y) (hW : Continuous (R d).2) :
    ContinuousOn (ambientReferenceActiveMean q w R d) (H\fwdHull (Ito.rpath (R d).2) (R d).1.toNNReal) := by
  let W (t : ℝ≥0) (_ : Unit) := (R d).2 t
  let T (_ : Unit) := (R d).1.toNNReal
  let L (i : Fin w.left.length) (t : ℝ≥0) (_ : Unit) := recordLeft (w.xL i) (R d).2 t
  let R' (i : Fin w.right.length) (t : ℝ≥0) (_ : Unit) := recordRight (w.xR i) (R d).2 t
  let U := ambientEvolutionMean q w W L R' () (T ())
  have hUc : ContinuousOn U H := fun z hz =>
    ((ambientEvolutionMean_spec q w W L R' () (T ())).1 z hz).1.continuousAt.continuousWithinAt
  have hWc : Continuous (Ito.rpath (R d).2) := hW.comp continuous_real_toNNReal
  have hF := (FwdHolo.differentiableOn_fwdMap hWc (T ()).coe_nonneg).continuousOn
  have hFH := FwdHolo.mapsTo_fwdMap hWc (T ()).coe_nonneg
  have hlog : ContinuousOn (fun z => (logDerivFwd (Ito.rpath (R d).2) (T ()) z).im)
      (H\fwdHull (Ito.rpath (R d).2) (T ())) := fun z hz =>
    (continuous_im.continuousAt.comp (Ito.continuousAt_logDerivFwd hWc (T ()).coe_nonneg hz)).continuousWithinAt
  refine ((hUc.comp hF hFH).sub (continuousOn_const.mul hlog)).congr ?_
  intro z hz
  exact ambient_active_mean_read (q:=q) (w:=w) (W:=W) (VL:=L) (VR:=R') (σ:=T) () hW hz

theorem ambient_record_centered_correction_continuousOn {Y : Type}
    {q : ℝ} {w v : Word} {R₁ R₂ : Y → ℝ≥0∞ × (ℝ≥0 → ℝ)} (d : Y)
    (hW₁ : Continuous (R₁ d).2) (hW₂ : Continuous (R₂ d).2)
    (h0 : (R₁ d).2 0=0) {J : Set ℂ} {ψ : ℂ → ℂ} {a₀ : ℂ → ℝ}
    (hψ : ContinuousOn ψ J) (ha₀ : ContinuousOn a₀ J) :
    let F := fwdMapInv (Ito.rpath (R₁ d).2) (R₁ d).1.toNNReal
    let P := {z∈H | F z∈J ∧ ψ (F z)∈H\fwdHull (Ito.rpath (R₂ d).2) (R₂ d).1.toNNReal}
    ContinuousOn (ambientRecordCenteredCorrection q w v R₁ R₂ J
      (J.piecewise ψ (fun _ => 0)) (J.piecewise a₀ (fun _ => 0)) d) P := by
  intro F P
  have hWc : Continuous (Ito.rpath (R₁ d).2) := hW₁.comp continuous_real_toNNReal
  have hW0 : Ito.rpath (R₁ d).2 0=0 := by simpa [Ito.rpath] using h0
  have hF : ContinuousOn F P := (RS.differentiableOn_fwdMapInv hWc hW0 (R₁ d).1.toNNReal.coe_nonneg).continuousOn.mono
    (fun _ hz => hz.1)
  have hOld : MapsTo F P (H\fwdHull (Ito.rpath (R₁ d).2) (R₁ d).1.toNNReal) :=
    fun z hz => RS.fwdMapInv_mem_compl_fwdHull hWc hW0 (R₁ d).1.toNNReal.coe_nonneg hz.1
  have hNew : MapsTo (ψ ∘ F) P (H\fwdHull (Ito.rpath (R₂ d).2) (R₂ d).1.toNNReal) :=
    fun z hz => hz.2.2
  have hJ : MapsTo F P J := fun z hz => hz.2.1
  have hOldc := (ambient_reference_active_mean_continuousOn q w R₁ d hW₁).comp hF hOld
  have hNewc := (ambient_reference_active_mean_continuousOn q v R₂ d hW₂).comp (hψ.comp hF hJ) hNew
  have hc := ((hOldc.sub hNewc).add (continuousOn_const.mul (ha₀.comp hF hJ)))
  refine hc.congr ?_
  intro z hz
  have hzA := hOld hz
  unfold ambientRecordCenteredCorrection
  rw [if_pos hz.1,ambient_record_inverse_read h0]
  unfold ambientRecordPointTarget
  rw [ambient_point_target_read d hW₁ hz.2.1 hzA.1]
  have hmem : d∈{d' | F z∉fwdHull (Ito.rpath (R₁ d').2) (R₁ d').1.toNNReal} := hzA.2
  rw [indicator_of_mem hmem,piecewise_eq_of_mem J _ _ hz.2.1,piecewise_eq_of_mem J _ _ hz.2.1]
  change -(ambientReferenceActiveMean q v R₂ d (ψ (F z))-
    ambientReferenceActiveMean q w R₁ d (F z)-chi q*a₀ (F z))=_
  ring

end IGBlueprint.Lib.N4_1
