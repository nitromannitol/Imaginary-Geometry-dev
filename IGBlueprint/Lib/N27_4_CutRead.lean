import IGBlueprint.Lib.N27_4_CutLaw
import IGBlueprint.Lib.N27_4_CutData
import IGBlueprint.Lib.N5_3CellChart
import IGBlueprint.Lib.N5_3PocketFieldDilation
import IGBlueprint.Lib.N14_1LocalField
import IGBlueprint.Lib.N4_6Unzip

/-!
# Node 27.4: the field after a cut is the incoming field read through the cut map

`cutMap p Q r ℓ` is the pocket chart after the inverse Loewner map at `r` and the scaling by `ℓ`. The
rescaled active field at `r` of the field in the pocket is the coordinate field of the incoming field
with the chart `cutMap` and the angle `cutArg`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open InteractingSLE.Sec7.Dilation InteractingSLE.Sec7.Lemma725RefFull

theorem scale_mem_H {ℓ : ℝ} (hℓ : 0 < ℓ) {z : ℂ} (hz : z ∈ H) : (ℓ : ℂ) * z ∈ H := by
  have h1 : 0 < z.im := hz
  change 0 < ((ℓ : ℂ) * z).im
  rw [Complex.im_ofReal_mul]
  exact mul_pos hℓ h1

/-- The scaled field is a coordinate field with angle zero. -/
theorem cutField_eq {ℓ : ℝ} (hℓ : 0 < ℓ) (σ : ℝ) (h : HField) :
    cutField ℓ h = coordField hWin (fun z : ℂ => (ℓ : ℂ) * z) (fun _ => 0) σ h := by
  have h1 : cutField ℓ h = dilField (inv_pos.2 hℓ) h := dif_pos hℓ
  rw [h1, N5_3.dilField_eq_pullAdd]
  unfold coordField
  congr 1
  · funext z
    rw [inv_inv]
  · funext z
    rw [mul_zero]

/-- The active field is a coordinate field. -/
theorem active_eq_coordField (k : ℝ) (Q : Stage) (h : HField) (r : ℝ≥0) :
    Q.active k h r = coordField hWin (Q.unzip r)
      (fun z => -(QuantumZipper.logDerivFwd Q.toDrive.realDriver r (Q.unzip r z)).im) (chi k) h := by
  unfold Stage.active coordField
  congr 1
  funext z
  ring

/-- The inverse Loewner map at `r` on the open half plane. -/
theorem unzip_facts {Q : Stage} (hW : Continuous Q.W) (h0 : Q.W 0 = 0) (r : ℝ≥0) :
    DifferentiableOn ℂ (Q.unzip r) H ∧ MapsTo (Q.unzip r) H H ∧ InjOn (Q.unzip r) H ∧
      ContinuousOn (fun z => -(QuantumZipper.logDerivFwd Q.toDrive.realDriver r
        (Q.unzip r z)).im) H := by
  have hW' : Continuous Q.toDrive.realDriver := hW.comp continuous_real_toNNReal
  have h0' : Q.toDrive.realDriver 0 = 0 := by
    change Q.W (0 : ℝ).toNNReal = 0
    rw [Real.toNNReal_zero, h0]
  exact ⟨QuantumZipper.RS.differentiableOn_fwdMapInv hW' h0' r.2,
    fun z hz => QuantumZipper.RS.fwdMapInv_mem_H hW' h0' r.2 hz,
    QuantumZipper.RS.injOn_fwdMapInv hW' h0' r.2, (N37_3.continuousOn_logTerm hW' h0' r.2).neg⟩

/-- The cut map on the open half plane. -/
theorem cutMap_eq {p : Pocket} {Q : Stage} (hg : Q.generated) (hW : Continuous Q.W)
    (h0 : Q.W 0 = 0) (hl : Q.life = ⊤) {r : ℝ≥0} (hr : 0 < r) {ℓ : ℝ} (hℓ : 0 < ℓ) {z : ℂ}
    (hz : z ∈ H) : cutMap p Q r ℓ z = localCoord p.chart (Q.unzip r ((ℓ : ℂ) * z)) := by
  have h1 : dilation ℓ (pt z) = pt ((ℓ : ℂ) * z) := rfl
  have h2 : Q.zipChart r (pt ((ℓ : ℂ) * z)) = pt (Q.unzip r ((ℓ : ℂ) * z)) :=
    (N4_6PostPhys.zipChart_geom hg hW h0 hr (by rw [hl]; exact ENNReal.coe_lt_top)).2.2.1 _
      (scale_mem_H hℓ hz)
  unfold cutMap
  rw [h1, h2]
  rfl

theorem cutMap_analytic {c : Curve} {p : Pocket} (hp : p.ofChord c) {Q : Stage} (hg : Q.generated)
    (hW : Continuous Q.W) (h0 : Q.W 0 = 0) (hl : Q.life = ⊤) {r : ℝ≥0} (hr : 0 < r) {ℓ : ℝ}
    (hℓ : 0 < ℓ) :
    DifferentiableOn ℂ (cutMap p Q r ℓ) H ∧ MapsTo (cutMap p Q r ℓ) H H ∧
      InjOn (cutMap p Q r ℓ) H ∧ ContinuousOn (cutArg p Q r ℓ) H := by
  obtain ⟨hpd, hpm, hpi, -, hpa⟩ := N4_5J.pocket_facts hp
  obtain ⟨hud, hum, hui, hua⟩ := unzip_facts hW h0 r
  have hsd : DifferentiableOn ℂ (fun z : ℂ => (ℓ : ℂ) * z) H :=
    (differentiable_id.const_mul (ℓ : ℂ)).differentiableOn
  have hsm : MapsTo (fun z : ℂ => (ℓ : ℂ) * z) H H := fun z hz => scale_mem_H hℓ hz
  have hsi : InjOn (fun z : ℂ => (ℓ : ℂ) * z) H := fun x _ y _ he =>
    mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hℓ.ne') he
  have he : EqOn (localCoord p.chart ∘ Q.unzip r ∘ fun z : ℂ => (ℓ : ℂ) * z) (cutMap p Q r ℓ) H :=
    fun z hz => (cutMap_eq hg hW h0 hl hr hℓ hz).symm
  refine ⟨((hpd.comp (hud.comp hsd hsm) (hum.comp hsm)).congr fun z hz => (he hz).symm),
    fun z hz => ?_, fun x hx y hy hxy => ?_, ?_⟩
  · rw [← he hz]
    exact hpm (hum (hsm hz))
  · rw [← he hx, ← he hy] at hxy
    exact hsi hx hy (hui (hsm hx) (hsm hy) (hpi (hum (hsm hx)) (hum (hsm hy)) hxy))
  · have h1 : ContinuousOn (fun z => p.arg (Q.unzip r ((ℓ : ℂ) * z))) H :=
      hpa.comp (hud.comp hsd hsm).continuousOn (hum.comp hsm)
    have h2 := hua.comp hsd.continuousOn hsm
    refine (h1.add h2).congr fun z hz => ?_
    change cutArg p Q r ℓ z = _
    unfold cutArg
    rw [sub_eq_add_neg]
    rfl

/-- The rescaled active field after the cut. -/
theorem cutField_active_eq {k : ℝ} {c : Curve} {p : Pocket} (hp : p.ofChord c) {Q : Stage}
    (hg : Q.generated) (hW : Continuous Q.W) (h0 : Q.W 0 = 0) (hl : Q.life = ⊤) {r : ℝ≥0}
    (hr : 0 < r) {ℓ : ℝ} (hℓ : 0 < ℓ) (h : HField) :
    cutField ℓ (Q.active k (p.inPocket k h) r) =
      coordField hWin (cutMap p Q r ℓ) (cutArg p Q r ℓ) (chi k) h := by
  obtain ⟨hpd, hpm, hpi, -, hpa⟩ := N4_5J.pocket_facts hp
  obtain ⟨hud, hum, hui, hua⟩ := unzip_facts hW h0 r
  have hsd : DifferentiableOn ℂ (fun z : ℂ => (ℓ : ℂ) * z) H :=
    (differentiable_id.const_mul (ℓ : ℂ)).differentiableOn
  have hsm : MapsTo (fun z : ℂ => (ℓ : ℂ) * z) H H := fun z hz => scale_mem_H hℓ hz
  have hsi : InjOn (fun z : ℂ => (ℓ : ℂ) * z) H := fun x _ y _ he =>
    mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hℓ.ne') he
  rw [cutField_eq hℓ (chi k), active_eq_coordField]
  unfold Pocket.inPocket
  have e1 := N5_3.coordField_comp_H (f := localCoord p.chart) (g := Q.unzip r)
    (j := localCoord p.chart ∘ Q.unzip r) (a := p.arg)
    (b := fun z => -(QuantumZipper.logDerivFwd Q.toDrive.realDriver r (Q.unzip r z)).im)
    (c := fun z => p.arg (Q.unzip r z) +
      -(QuantumZipper.logDerivFwd Q.toDrive.realDriver r (Q.unzip r z)).im)
    (chi k) hpd hpi hpm hpa hud hui hum hua (fun _ _ => rfl) (fun _ _ => rfl) h
  have e2 := N5_3.coordField_comp_H (f := localCoord p.chart ∘ Q.unzip r)
    (g := fun z : ℂ => (ℓ : ℂ) * z) (j := cutMap p Q r ℓ)
    (a := fun z => p.arg (Q.unzip r z) +
      -(QuantumZipper.logDerivFwd Q.toDrive.realDriver r (Q.unzip r z)).im)
    (b := fun _ => (0 : ℝ)) (c := cutArg p Q r ℓ)
    (chi k) (hpd.comp hud hum) (hpi.comp hui hum) (hpm.comp hum)
    ((hpa.comp hud.continuousOn hum).add hua) hsd hsi hsm continuousOn_const
    (fun z hz => (cutMap_eq hg hW h0 hl hr hℓ hz).symm)
    (fun z _ => by
      change p.arg (Q.unzip r ((ℓ : ℂ) * z)) +
        -(QuantumZipper.logDerivFwd Q.toDrive.realDriver r (Q.unzip r ((ℓ : ℂ) * z))).im + 0 =
          cutArg p Q r ℓ z
      unfold cutArg
      ring) h
  exact (congrArg (coordField hWin (fun z : ℂ => (ℓ : ℂ) * z) (fun _ => 0) (chi k)) e1).trans e2

/-- The field premise of card 46. -/
theorem coordField_cut {k : ℝ} {c : Curve} {p : Pocket} (hp : p.ofChord c) {Q : Stage}
    (hg : Q.generated) (hW : Continuous Q.W) (h0 : Q.W 0 = 0) (hl : Q.life = ⊤) {r : ℝ≥0}
    (hr : 0 < r) {ℓ : ℝ} (hℓ : 0 < ℓ) (h : HField) (V : Window) (ψ : ℂ → ℂ) (α : ℂ → ℝ)
    (hm : MapsTo ψ (points V) H) (hd : DifferentiableOn ℂ ψ (points V))
    (hi : InjOn ψ (points V)) (hα : ContinuousOn α (points V)) :
    coordField V ψ α (chi k) (cutField ℓ (Q.active k (p.inPocket k h) r)) =
      coordField V (cutMap p Q r ℓ ∘ ψ) (fun z => cutArg p Q r ℓ (ψ z) + α z) (chi k) h := by
  obtain ⟨h1, h2, h3, h4⟩ := cutMap_analytic hp hg hW h0 hl hr hℓ
  rw [cutField_active_eq hp hg hW h0 hl hr hℓ]
  exact N14_1.coordField_comp_on (U := hWin) (V := hWin) (chi k) h1 h3 h2 h4 hd hi hm hα
    (fun _ _ => rfl) (fun _ _ => rfl) h

end IGBlueprint.Lib.N27_4
