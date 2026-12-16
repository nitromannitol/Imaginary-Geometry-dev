import IGBlueprint.Lib.N1_1SStop
import InteractingSLE.Spec.Sec7.Lemma725RefFull
import InteractingSLE.Spec.ZhanGT4.A1RefBridge

/-!
# Node 1.1, step 4: dilation of a driven curve (IG.tex 298-301, "by restart and dilation")

For a driven curve `γ` and `a > 0` the curve `dilC a γ = a⁻¹ γ` is driven
(`isDrivenCurve_dilC`), with capacity clock `capClock γ / a²` (`capClock_dilC`), infinite
capacity lifetime when `γ` has it (`capLife_dilC_top`) and canonical driver
`s ↦ W(a² s) / a` (`segDrv_dilC`). The proof transports a local driver by Leo's `fwdHull_dilDrv`
(`K'_t = a⁻¹ K_{a² t}`) and `hcapSet_fwdHull`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N1_1

open IGBlueprint InteractingSLE InteractingSLE.Sec7.Lemma71C InteractingSLE.Sec7.PocketTraversal
open InteractingSLE.Sec7.Lemma725RefFull (dilDrv dil fwdHull_dilDrv continuous_dilDrv dilDrv_zero)

variable {γ : ℝ → ℂ}

/-- The curve scaled by `a⁻¹`. -/
def dilC (a : ℝ) (γ : ℝ → ℂ) (u : ℝ) : ℂ := ((a⁻¹ : ℝ) : ℂ) * γ u

theorem fillH_dil {a : ℝ} (ha : 0 < a) (A : Set ℂ) :
    fillH (dil a⁻¹ '' A) = dil a⁻¹ '' fillH A := by
  have e : dil a⁻¹ = ⇑(affHomeo a⁻¹ (inv_pos.2 ha) 0) := by
    funext z
    rw [coe_affHomeo]
    simp [dil]
  rw [e, fillH_image_affHomeo]

theorem image_dilC (a : ℝ) (γ : ℝ → ℂ) (u : ℝ) :
    dilC a γ '' Icc 0 u = dil a⁻¹ '' (γ '' Icc 0 u) := by
  rw [image_image]
  rfl

/-- The scaled hull. -/
theorem fwdHull_dilC (hγ : IsDrivenCurve γ) {a : ℝ} (ha : 0 < a) {W : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hK : QuantumZipper.fwdHull W (capClock γ t) = fillH (γ '' Icc 0 t)) :
    QuantumZipper.fwdHull (dilDrv a W) (capClock γ t / a ^ 2) = fillH (dilC a γ '' Icc 0 t) := by
  have ha2 : 0 < a ^ 2 := by positivity
  have e : a ^ 2 * (capClock γ t / a ^ 2) = capClock γ t := by field_simp
  rw [fwdHull_dilDrv ha W (div_nonneg (hγ.capClock_nonneg ht) ha2.le), e, hK, image_dilC,
    fillH_dil ha]

/-- **The capacity clock of the scaled curve.** -/
theorem capClock_dilC (hγ : IsDrivenCurve γ) {a : ℝ} (ha : 0 < a) {t : ℝ} (ht : 0 ≤ t) :
    capClock (dilC a γ) t = capClock γ t / a ^ 2 := by
  obtain ⟨W, hW, -, -, -, -, hK⟩ := hγ.localDriver (t + 1) (by linarith)
  have hc0 : 0 ≤ capClock γ t / a ^ 2 := div_nonneg (hγ.capClock_nonneg ht) (by positivity)
  have h1 := fwdHull_dilC hγ ha ht (hK t ⟨ht, by linarith⟩).2
  show ConformalImage.hcapSet (fillH (dilC a γ '' Icc 0 t)) / 2 = capClock γ t / a ^ 2
  rw [← h1, InteractingSLE.ZhanGT4.A1Ref.hcapSet_fwdHull (continuous_dilDrv hW) hc0]
  ring

/-- **The scaled curve is driven.** -/
theorem isDrivenCurve_dilC (hγ : IsDrivenCurve γ) {a : ℝ} (ha : 0 < a) :
    IsDrivenCurve (dilC a γ) := by
  refine ⟨continuousOn_const.mul hγ.continuousOn, ?_, fun S hS => ?_⟩
  · show ((a⁻¹ : ℝ) : ℂ) * γ 0 = 0
    rw [hγ.zero, mul_zero]
  · obtain ⟨W, hW, hW0, h0, hmono, hcont, hK⟩ := hγ.localDriver S hS
    have hcap : ∀ t ∈ Icc 0 S, capClock (dilC a γ) t = capClock γ t / a ^ 2 :=
      fun t ht => capClock_dilC hγ ha ht.1
    have ha2 : 0 < a ^ 2 := by positivity
    refine ⟨dilDrv a W, continuous_dilDrv hW, dilDrv_zero hW0, ?_, ?_, ?_, fun t ht => ?_⟩
    · rw [hcap 0 ⟨le_rfl, hS.le⟩, h0, zero_div]
    · intro u hu v hv huv
      rw [hcap u hu, hcap v hv]
      exact (div_lt_div_iff_of_pos_right ha2).2 (hmono hu hv huv)
    · exact (hcont.div_const (a ^ 2)).congr hcap
    · rw [hcap t ht]
      exact ⟨div_nonneg (hK t ht).1 ha2.le, fwdHull_dilC hγ ha ht.1 (hK t ht).2⟩

/-- **Infinite capacity lifetime is kept by scaling.** -/
theorem capLife_dilC_top (hγ : IsDrivenCurve γ) {a : ℝ} (ha : 0 < a) (hL : capLife γ = ⊤) :
    capLife (dilC a γ) = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
  have hlt : ENNReal.ofReal (a ^ 2 * r) < capLife γ := by
    rw [hL]
    exact ENNReal.ofReal_lt_top
  unfold InteractingSLE.Sec7.Lemma71C.capLife at hlt ⊢
  obtain ⟨n, hn⟩ := lt_iSup_iff.1 hlt
  refine le_iSup_of_le n ?_
  have hn' := (ENNReal.ofReal_lt_ofReal_iff'.1 hn).1
  rw [capClock_dilC hγ ha (Nat.cast_nonneg n), ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ (by positivity)).2 (by nlinarith))

/-- **The canonical driver of the scaled curve** is `s ↦ W(a² s) / a`. -/
theorem segDrv_dilC (hγ : IsDrivenCurve γ) {a : ℝ} (ha : 0 < a) {s : ℝ} (hs0 : 0 ≤ s)
    (hs : ENNReal.ofReal (a ^ 2 * s) < capLife γ) :
    segDrv (dilC a γ) s = segDrv γ (a ^ 2 * s) / a := by
  have ha2 : 0 < a ^ 2 := by positivity
  obtain ⟨n, hn0, hn⟩ := hγ.exists_pos_lt_capClock (mul_nonneg ha2.le hs0) hs
  obtain ⟨W, hW, hW0, -, -, -, hK⟩ := hγ.localDriver n hn0
  have hK' : ∀ t ∈ Icc 0 (n : ℝ),
      QuantumZipper.fwdHull W (capClock γ t) = fillH (γ '' Icc 0 t) := fun t ht => (hK t ht).2
  have h1 : segDrv γ (a ^ 2 * s) = W (a ^ 2 * s) :=
    hγ.segDrv_eq hn0 hW hW0 hK' (mul_nonneg ha2.le hs0) hn.le
  have hK'' : ∀ t ∈ Icc 0 (n : ℝ), QuantumZipper.fwdHull (dilDrv a W) (capClock (dilC a γ) t) =
      fillH (dilC a γ '' Icc 0 t) := fun t ht => by
    rw [capClock_dilC hγ ha ht.1]
    exact fwdHull_dilC hγ ha ht.1 (hK' t ht)
  have hle : s ≤ capClock (dilC a γ) n := by
    rw [capClock_dilC hγ ha (Nat.cast_nonneg n), le_div_iff₀ ha2]
    nlinarith
  have h2 : segDrv (dilC a γ) s = dilDrv a W s :=
    (isDrivenCurve_dilC hγ ha).segDrv_eq hn0 (continuous_dilDrv hW) (dilDrv_zero hW0) hK'' hs0 hle
  rw [h2, h1]
  rfl

end IGBlueprint.Lib.N1_1
