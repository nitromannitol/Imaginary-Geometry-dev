import IGBlueprint.Lib.N4_1AmbientRecordBankCertificate
import IGBlueprint.Lib.N4_1AmbientReferenceWitnessMean
import IGBlueprint.Lib.N4_1AmbientCumulativeRead
import IGBlueprint.Lib.N4_1ClosedStageForce
import InteractingSLE.Spec.Supplement.LPTrace
import IGBlueprint.Lib.N4_1ProtectedCenteredMean
import IGBlueprint.Lib.N4_1AmbientNormalizedActive

/-! At each surviving real bank, the centered Borel correction agrees
eventually with the actual protected reference-stage discrepancy. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Complex QuantumZipper InteractingSLE ConformalImage Zhan.Retarget
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N61_1 N2_2Integrand

set_option maxHeartbeats 1800000 in
theorem ambient_record_bank_read {Y : Type} [MeasurableSpace Y] {q : ℝ}
    {w v : Word} {A B : Stage} {T S : ℝ≥0} {a l r : ℝ} {K : Set ℂ} {φ : ℂ → ℂ}
    (hfA : A.toDrive.frozen w) (hfB : B.toDrive.frozen v) {β β' : ℝ≥0 → ℝ}
    (hpA : IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR A.W
      (fun i => A.toDrive.left w i) (fun i => A.toDrive.right w i) β A.life)
    (hpB : IsIntegratedSLEPath q v.xL v.xR v.ρL v.ρR B.W
      (fun i => B.toDrive.left v i) (fun i => B.toDrive.right v i) β' B.life)
    (hT : 0<T) (hTl : (T:ℝ≥0∞)≤A.life) (hS : 0<S) (hSl : (S:ℝ≥0∞)≤B.life)
    (p : ProtectedChartGeometry (Ito.rpath A.W) T a l r K φ)
    (hl : l<0) (hr : 0<r) (hra : r<a) (hK : IsHPHull K) (hφ : IsMapOut K φ)
    (hclock : (S:ℝ)=p.s (p.C T)) (δ₀ : ℝ)
    (hBW : ∀ u≤S,B.W u=p.U u-δ₀)
    {a₀ : ℂ → ℝ} (ha₀c : ContinuousOn a₀ (H∩(Sec7.targetChange a)⁻¹' Kᶜ))
    (ha₀ : ∀ z∈H∩(Sec7.targetChange a)⁻¹' Kᶜ, ArgOf (a₀ z) (deriv (φ ∘ Sec7.targetChange a) z))
    (ha₀lim : Tendsto a₀ (𝓝[H] (l:ℂ)) (𝓝 0))
    {R₁ R₂ : Y → ℝ≥0∞ × (ℝ≥0 → ℝ)} (d : Y)
    (hread₁ : R₁ d=((T:ℝ≥0∞),fun t => A.W (min t T)))
    {c : ℝ≥0} (hc : c≠0)
    (hread₂ : R₂ d=(((S/c:ℝ≥0):ℝ≥0∞),fun t => (sdil c B).W (min t (S/c))))
    {v₀ : Word} (hv₀ : v₀.ordered) (hv : (wdil (√(c:ℝ))⁻¹ v).ordered)
    (hCum : ∀ s r,v₀.cum s r=(wdil (√(c:ℝ))⁻¹ v).cum s r)
    (hbank : ∀ y : ℝ, y+A.W T∈Icc (gmap (Ito.rpath A.W) T l).re (gmap (Ito.rpath A.W) T r).re →
      Tendsto (centeredMeanDiscrepancy q A B w v T S (fun z => φ (Sec7.targetChange a z)-(δ₀:ℂ)) a₀)
        (𝓝[H] (y:ℂ)) (𝓝 0)) :
    let J := H∩(Sec7.targetChange a)⁻¹' Kᶜ
    let ψ := fun z => (φ (Sec7.targetChange a z)-(δ₀:ℂ))/(√(c:ℝ):ℂ)
    ∀ y : ℝ, y+A.W T∈Icc (gmap (Ito.rpath A.W) T l).re (gmap (Ito.rpath A.W) T r).re →
      Tendsto (ambientRecordCenteredCorrection q w v₀ R₁ R₂ J
        (J.piecewise ψ (fun _ => 0)) (J.piecewise a₀ (fun _ => 0)) d)
        (𝓝[H] (y:ℂ)) (𝓝 0) := by
  intro J ψ y hy
  let W := Ito.rpath A.W
  have hWc : Continuous W := hfA.1.comp continuous_real_toNNReal
  have hW0 : W 0=0 := by simpa [W,Ito.rpath] using hpA.1
  have hV : Continuous (Ito.rpath B.W) := hfB.1.comp continuous_real_toNNReal
  have hshift : Tendsto (fun z : ℂ => z+(A.W T:ℂ)) (𝓝[H] (y:ℂ)) (𝓝[H] ((y+A.W T:ℝ):ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_,?_⟩
    · have hc : Continuous (fun z : ℂ => z+(A.W T:ℂ)) := continuous_id.add continuous_const
      simpa only [ofReal_add] using (hc.continuousAt.tendsto (x:=(y:ℂ))).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin (s:=H) (a:=(y:ℂ))] with z hz
      change 0<(z+(A.W T:ℂ)).im
      simpa only [add_im,ofReal_im,add_zero] using (show 0<z.im from hz)
  have hnear := hshift.eventually ((p.terminal_collar_data hWc hW0 hT hl hr hra hK hφ ha₀c ha₀ ha₀lim).2.1 _ hy)
  have hR0 : (R₁ d).2 0=0 := by rw [hread₁,min_eq_left bot_le,hpA.1]
  have hRT : (R₁ d).1.toNNReal=T := by rw [hread₁]; rfl
  have hpre : EqOn (Ito.rpath (R₁ d).2) W (Icc 0 (T:ℝ)) := by
    intro t ht
    change (R₁ d).2 t.toNNReal=A.W t.toNNReal
    rw [hread₁]
    exact congrArg A.W (min_eq_left (Real.toNNReal_le_iff_le_coe.2 ht.2))
  have hRecWc : Continuous (R₁ d).2 := by rw [hread₁]; exact hfA.1.comp (continuous_id.min continuous_const)
  have hInv (z : ℂ) (hz : z∈H) : ambientRecordInverse R₁ d z=fwdMapInv W T z := by
    rw [ambient_record_inverse_read hR0,hRT]
    exact LP.fwdMapInv_eq_of_eqOn_Icc (hRecWc.comp continuous_real_toNNReal) hWc
      (by simpa [Ito.rpath] using hR0) hW0 T.coe_nonneg hpre hz
  have hpreB : EqOn (Ito.rpath B.W) (fun t => p.U t-δ₀) (Icc 0 (p.s (p.C T))) := by
    intro t ht
    change B.W t.toNNReal=p.U t-δ₀
    have ht' : t.toNNReal≤S := Real.toNNReal_le_iff_le_coe.2 (hclock.symm ▸ ht.2)
    rw [hBW _ ht',Real.coe_toNNReal _ ht.1]
  obtain ⟨hoA,hLA,hRA⟩ := terminal_force_order hfA hpA hT hTl
  obtain ⟨hoB,hLB,hRB⟩ := terminal_force_order hfB hpB hS hSl
  letI : MeasurableSpace Unit := ⊤
  have he : ambientRecordCenteredCorrection q w v₀ R₁ R₂ J
        (J.piecewise ψ (fun _ => 0)) (J.piecewise a₀ (fun _ => 0)) d =ᶠ[𝓝[H] (y:ℂ)]
      centeredMeanDiscrepancy q A B w v T S (fun z => φ (Sec7.targetChange a z)-(δ₀:ℂ)) a₀ := by
    filter_upwards [hnear,self_mem_nhdsWithin (s:=H) (a:=(y:ℂ))] with z hz hzH
    let x := fwdMapInv W T z
    have hcancel : z+(A.W T:ℂ)-(W T:ℂ)=z := by change z+(A.W T:ℂ)-(A.W T:ℂ)=z; ring
    dsimp only [] at hz
    rw [hcancel] at hz
    have hx : x∈H\fwdHull W T := hz.1
    have hxJ : x∈J := ⟨hx.1,hz.2.2.1⟩
    have hBact := (ambient_normalized_active_iff hV p hφ δ₀ le_rfl hpreB hx.1 hxJ.2).1 hx
    rw [←hclock] at hBact
    have hOld := ambient_record_point_target_read (X:=fun _ : Unit => A) (T:=fun _ => T)
      (B:=fun t (_ : Unit) => β t) (v:=v₀) (R₂:=R₂) () d hread₁ hpA hfA.1
      (fun i => hfA.2.1 .left i) (fun i => hfA.2.1 .right i) hT hTl
      (ψ:=J.piecewise ψ (fun _ => 0)) (a₀:=J.piecewise a₀ (fun _ => 0)) hxJ hx.1
    have hAct := active_stage_mean_read (q:=q) (w:=w) (W:=drvW (fun _ : Unit => A))
      (VL:=drvL w (fun _ : Unit => A)) (VR:=drvR w (fun _ : Unit => A)) (σ:=fun _ => T)
      () A hfA.1 rfl (fun _ => rfl) (fun _ => rfl) hoA hLA hRA hx
    have hRef := ambient_reference_witness_mean hc hfB hpB hS hSl hoB hLB hRB d hread₂ hBact
    unfold ambientRecordCenteredCorrection
    rw [if_pos hzH,hInv z hzH]
    change -ambientRecordPointTarget q w v₀ R₁ R₂ J _ _ (d,x)=_
    rw [hOld,if_pos hx.2,piecewise_eq_of_mem J _ _ hxJ,piecewise_eq_of_mem J _ _ hxJ,hAct]
    rw [ambient_cumulative_reference_active_mean hv₀ hv hCum]
    change -(ambientReferenceActiveMean q (wdil (√(c:ℝ))⁻¹ v) R₂ d
      ((φ (Sec7.targetChange a x)-(δ₀:ℂ))/(√(c:ℝ):ℂ))-_ -_)=_
    rw [hRef]
    unfold centeredMeanDiscrepancy
    dsimp only []
    have hF : fwdMap W T x=z := RS.fwdMap_fwdMapInv hWc hW0 T.coe_nonneg hzH
    change _=(A.reword w T).mean q z-chi q*(logDerivFwd W T x).im-
      ((B.reword v S).mean q (fwdMap (Ito.rpath B.W) S (φ (Sec7.targetChange a x)-(δ₀:ℂ)))-
      chi q*((logDerivFwd (Ito.rpath B.W) S (φ (Sec7.targetChange a x)-(δ₀:ℂ))).im+a₀ x))
    rw [hF]
    ring
  exact (hbank y hy).congr' he.symm

end IGBlueprint.Lib.N4_1
