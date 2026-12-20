import IGBlueprint.Lib.N4_1AmbientRecordPhysicalBankGrid
import IGBlueprint.Lib.N4_1AmbientReferenceWitnessMean
import IGBlueprint.Lib.N4_1AmbientCumulativeRead
import IGBlueprint.Lib.N4_1ClosedStageForce
import IGBlueprint.Lib.N4_1ProtectedCenteredMean
import IGBlueprint.Lib.N4_1AmbientNormalizedActive

set_option autoImplicit false
noncomputable section
open Classical Set Filter Topology MeasureTheory Complex QuantumZipper InteractingSLE ConformalImage Zhan.Retarget
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N61_1 N2_2Integrand

set_option maxHeartbeats 1800000 in
theorem ambient_record_physical_bank_read {Y : Type} [MeasurableSpace Y] {q : ℝ}
    {w v : Word} {A B : Stage} {T S : ℝ≥0} {a l r : ℝ} {K : Set ℂ} {φ : ℂ → ℂ}
    (hfA : A.toDrive.frozen w) (hfB : B.toDrive.frozen v) {β β' : ℝ≥0 → ℝ}
    (hpA : IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR A.W
      (fun i => A.toDrive.left w i) (fun i => A.toDrive.right w i) β A.life)
    (hpB : IsIntegratedSLEPath q v.xL v.xR v.ρL v.ρR B.W
      (fun i => B.toDrive.left v i) (fun i => B.toDrive.right v i) β' B.life)
    (hT : 0<T) (hTl : (T:ℝ≥0∞)≤A.life) (hS : 0<S) (hSl : (S:ℝ≥0∞)≤B.life)
    (p : ProtectedChartGeometry (Ito.rpath A.W) T a l r K φ)
    (hφ : IsMapOut K φ)
    (hclock : (S:ℝ)=p.s (p.C T)) (δ₀ : ℝ)
    (hBW : ∀ u≤S,B.W u=p.U u-δ₀)
    (a₀ : ℂ → ℝ)
    {R₁ R₂ : Y → ℝ≥0∞ × (ℝ≥0 → ℝ)} (d : Y)
    (hread₁ : R₁ d=((T:ℝ≥0∞),fun t => A.W (min t T)))
    {c : ℝ≥0} (hc : c≠0)
    (hread₂ : R₂ d=(((S/c:ℝ≥0):ℝ≥0∞),fun t => (sdil c B).W (min t (S/c))))
    {v₀ : Word} (hv₀ : v₀.ordered) (hv : (wdil (√(c:ℝ))⁻¹ v).ordered)
    (hCum : ∀ s r,v₀.cum s r=(wdil (√(c:ℝ))⁻¹ v).cum s r)
    :
    let J := H∩(Sec7.targetChange a)⁻¹' Kᶜ
    let ψ := fun z => (φ (Sec7.targetChange a z)-(δ₀:ℂ))/(√(c:ℝ):ℂ)
    ∀ z∈J, ambientRecordLiveForward R₁ d z∈H →
      ambientRecordPointTarget q w v₀ R₁ R₂ J (J.piecewise ψ (fun _ => 0)) (J.piecewise a₀ (fun _ => 0)) (d,z)=
        -centeredMeanDiscrepancy q A B w v T S (fun z => φ (Sec7.targetChange a z)-(δ₀:ℂ)) a₀
          (ambientRecordLiveForward R₁ d z) := by
  intro J ψ z hz hG
  let W := Ito.rpath A.W
  have hWc : Continuous W := hfA.1.comp continuous_real_toNNReal
  have hW0 : W 0=0 := by simpa [W,Ito.rpath] using hpA.1
  have hV : Continuous (Ito.rpath B.W) := hfB.1.comp continuous_real_toNNReal
  have hRT : (R₁ d).1.toNNReal=T := by rw [hread₁]; rfl
  have hpre : EqOn (Ito.rpath (R₁ d).2) W (Icc 0 (T:ℝ)) := by
    intro t ht
    change (R₁ d).2 t.toNNReal=A.W t.toNNReal
    rw [hread₁]
    exact congrArg A.W (min_eq_left (Real.toNNReal_le_iff_le_coe.2 ht.2))
  have hRc : Continuous (R₁ d).2 := by rw [hread₁]; exact hfA.1.comp (continuous_id.min continuous_const)
  have hHull : fwdHull (Ito.rpath (R₁ d).2) T=fwdHull W T :=
    Thm14FromThm13.fwdHull_eq_of_eqOn (hRc.comp continuous_real_toNNReal) hWc T.coe_nonneg hpre
  have hzA : z∈H\fwdHull W T := by
    by_contra h
    have hnot : z∉H\fwdHull (Ito.rpath (R₁ d).2) T := by rw [hHull]; exact h
    change 0<(ambientLiveForward (fun t d => (R₁ d).2 t) d z (R₁ d).1.toNNReal).im at hG
    unfold ambientLiveForward at hG
    rw [hRT,max_eq_left T.coe_nonneg,if_neg hnot,Complex.zero_im] at hG
    exact (lt_irrefl (0:ℝ)) hG
  have hF : ambientRecordLiveForward R₁ d z=fwdMap W T z := by
    have hmem : z∈H\fwdHull (Ito.rpath (R₁ d).2) T := hHull.symm ▸ hzA
    unfold ambientRecordLiveForward ambientLiveForward
    rw [hRT,max_eq_left T.coe_nonneg,if_pos hmem]
    exact Ito.fwdMap_congr_of_eqOn hpre
  have hpreB : EqOn (Ito.rpath B.W) (fun t => p.U t-δ₀) (Icc 0 (p.s (p.C T))) := by
    intro t ht
    change B.W t.toNNReal=p.U t-δ₀
    have ht' : t.toNNReal≤S := Real.toNNReal_le_iff_le_coe.2 (by rw [hclock]; exact ht.2)
    rw [hBW _ ht',Real.coe_toNNReal _ ht.1]
  have hBact := (ambient_normalized_active_iff hV p hφ δ₀ le_rfl hpreB hzA.1 hz.2).1 hzA
  rw [←hclock] at hBact
  obtain ⟨hoA,hLA,hRA⟩ := terminal_force_order hfA hpA hT hTl
  obtain ⟨hoB,hLB,hRB⟩ := terminal_force_order hfB hpB hS hSl
  letI : MeasurableSpace Unit := ⊤
  have hOld := ambient_record_point_target_read (X:=fun _ : Unit => A) (T:=fun _ => T)
    (B:=fun t (_ : Unit) => β t) (v:=v₀) (R₂:=R₂) () d hread₁ hpA hfA.1
    (fun i => hfA.2.1 .left i) (fun i => hfA.2.1 .right i) hT hTl
    (ψ:=J.piecewise ψ (fun _ => 0)) (a₀:=J.piecewise a₀ (fun _ => 0)) hz hzA.1
  have hAct := active_stage_mean_read (q:=q) (w:=w) (W:=drvW (fun _ : Unit => A))
    (VL:=drvL w (fun _ : Unit => A)) (VR:=drvR w (fun _ : Unit => A)) (σ:=fun _ => T)
    () A hfA.1 rfl (fun _ => rfl) (fun _ => rfl) hoA hLA hRA hzA
  have hRef := ambient_reference_witness_mean hc hfB hpB hS hSl hoB hLB hRB d hread₂ hBact
  rw [hOld,if_pos hzA.2,piecewise_eq_of_mem J _ _ hz,piecewise_eq_of_mem J _ _ hz,hAct]
  rw [ambient_cumulative_reference_active_mean hv₀ hv hCum]
  change ambientReferenceActiveMean q (wdil (√(c:ℝ))⁻¹ v) R₂ d
    ((φ (Sec7.targetChange a z)-(δ₀:ℂ))/(√(c:ℝ):ℂ))-_ -_ = _
  rw [hRef,hF]
  unfold centeredMeanDiscrepancy
  dsimp only []
  have hInv := RS.fwdMapInv_fwdMap hWc hW0 T.coe_nonneg hzA
  change _ = -((A.reword w T).mean q (fwdMap W T z)-chi q*(logDerivFwd W T (fwdMapInv W T (fwdMap W T z))).im-
    ((B.reword v S).mean q (fwdMap (Ito.rpath B.W) S (φ (Sec7.targetChange a (fwdMapInv W T (fwdMap W T z)))-(δ₀:ℂ)))-
      chi q*((logDerivFwd (Ito.rpath B.W) S (φ (Sec7.targetChange a (fwdMapInv W T (fwdMap W T z)))-(δ₀:ℂ))).im+
        a₀ (fwdMapInv W T (fwdMap W T z)))))
  rw [hInv]
  have hWe : W=(fun r : ℝ => A.W r.toNNReal) := rfl
  rw [hWe]
  ring

end IGBlueprint.Lib.N4_1
