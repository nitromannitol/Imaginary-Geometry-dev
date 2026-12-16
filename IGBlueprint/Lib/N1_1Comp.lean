import IGBlueprint.Lib.N1_1Dil
import InteractingSLE.Spec.Sec5.Aux61TwoSSeedR1
import InteractingSLE.Foundations.Loewner.YuanShift

/-!
# Node 1.1, step 4(b): the driver after the stop (IG.tex 298-305)

A continuous Loewner trace `η` of `W`, read after the capacity time `T` through the boundary
extension `F̄_T` of the centred inverse map `f_T⁻¹`, is the curve `α δ` for a driven curve `δ`
(`F̄_T(α δ([0, A]))` runs through the pieces `η([T, T + u])`). Then the driver of `δ` is the
scaled increment `(W(T + α² s) − W(T)) / α` (**`segDrv_of_tail`**).

Route: by `IsLoewnerTrace.fwdHull_shift_eq` the hulls of `W(T + ·) − W(T)` are the fillings of
the shifted tips `τ`, and `F̄_T(τ(v)) = η(T + v)`. `F̄_T` is injective on `ℍ` and sends real
points off `ℍ \ K_T`, so `α δ([0, A])` and `τ([0, u])` have the same points in `ℍ`; a filling
depends only on those (`fillH_congr`). The scaled curve then has the hulls of the shifted driver,
and `segDrv_eq` and `segDrv_dilC` read the driver off.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal
open QuantumZipper (H Hbar fwdHull fwdMap fwdMapInv)
open QuantumZipper.RS (shiftDrive)

namespace IGBlueprint.Lib.N1_1

open IGBlueprint InteractingSLE InteractingSLE.Sec7.Lemma71C InteractingSLE.Sec7.PocketTraversal

variable {W : ℝ → ℝ} {η : ℝ → ℂ}

theorem isOpen_H₀ : IsOpen H := isOpen_lt continuous_const Complex.continuous_im

/-- A point of `ℍ̄` whose image under `F̄_T` lies in `ℍ \ K_T` lies in `ℍ`. -/
theorem mem_H_of_extendFrom (hη : IsLoewnerTrace W η) (hW : Continuous W) (hW0 : W 0 = 0)
    {T : ℝ} (hT : 0 ≤ T) {z : ℂ} (hz : z ∈ Hbar)
    (hF : extendFrom H (fwdMapInv W T) z ∈ H \ fwdHull W T) : z ∈ H := by
  by_contra hn
  have him : z.im = 0 := le_antisymm (not_lt.1 hn) hz
  have he : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him])
  rw [he] at hF
  exact Sec5.Aux61TwoS.extendFrom_notMem_compl_fwdHull hW hW0 hη hT z.re hF

/-- Two subsets of `ℍ̄` with the same image under `F̄_T` have the same points in `ℍ`. -/
theorem inter_H_subset_of_image (hη : IsLoewnerTrace W η) (hW : Continuous W) (hW0 : W 0 = 0)
    {T : ℝ} (hT : 0 ≤ T) {P Q : Set ℂ} (hQ : Q ⊆ Hbar)
    (hPQ : extendFrom H (fwdMapInv W T) '' P ⊆ extendFrom H (fwdMapInv W T) '' Q) :
    P ∩ H ⊆ Q ∩ H := by
  rintro z ⟨hzP, hzH⟩
  obtain ⟨w, hwQ, hwz⟩ := hPQ ⟨z, hzP, rfl⟩
  have hc := continuousOn_fwdMapInv hW hW0 hT
  have hFz : extendFrom H (fwdMapInv W T) z = fwdMapInv W T z := extendFrom_H_eq hc hzH
  have hmem : extendFrom H (fwdMapInv W T) z ∈ H \ fwdHull W T := by
    rw [hFz]
    exact QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hW hW0 hT hzH
  have hwH : w ∈ H := mem_H_of_extendFrom hη hW hW0 hT (hQ hwQ) (hwz ▸ hmem)
  have hFw : extendFrom H (fwdMapInv W T) w = fwdMapInv W T w := extendFrom_H_eq hc hwH
  have : w = z := QuantumZipper.RS.injOn_fwdMapInv_H hW hW0 hT hwH hzH (by rw [← hFw, ← hFz, hwz])
  exact ⟨this ▸ hwQ, hzH⟩

/-- A filling only sees the closure. -/
theorem fillH_closure₀ (A : Set ℂ) : fillH (closure A) = fillH A := by
  simp only [fillH, closure_closure]

/-- If the points of `S` in `ℍ` are those of a closed set `B`, then `S` and `B` fill alike. -/
theorem fillH_eq_of_inter_H {S B : Set ℂ} (hB : IsClosed B) (h : S ∩ H = B ∩ H) :
    fillH S = fillH B := by
  rw [← fillH_closure₀ S]
  refine Sec4.fillH_congr isClosed_closure hB (Subset.antisymm ?_ ?_)
  · rintro z ⟨hzc, hzH⟩
    have h1 : z ∈ closure (H ∩ S) := isOpen_H₀.inter_closure ⟨hzH, hzc⟩
    rw [inter_comm, h] at h1
    exact ⟨hB.closure_subset_iff.2 inter_subset_left h1, hzH⟩
  · rintro z ⟨hzB, hzH⟩
    have : z ∈ S ∩ H := h ▸ ⟨hzB, hzH⟩
    exact ⟨subset_closure this.1, hzH⟩

/-- The shifted chain read on real times `T + v`. -/
theorem image_shift_tip (hη : IsLoewnerTrace W η) (hW : Continuous W) (hW0 : W 0 = 0) {T : ℝ}
    (hT : 0 ≤ T) {u : ℝ} (hu : 0 ≤ u) :
    η '' Icc T (T + u) = extendFrom H (fwdMapInv W T) '' (loewnerTip (shiftDrive W T) '' Icc 0 u) := by
  have e : Icc T (T + u) = (fun v => T + v) '' Icc 0 u := by
    rw [image_const_add_Icc, add_zero]
  rw [image_image, e, image_image]
  refine image_congr fun v hv => ?_
  exact ((hη.extendFrom_shift_tip hW hW0 hT hv.1).2.1).symm

theorem dilC_inv_image {α : ℝ} (hα : 0 < α) (δ : ℝ → ℂ) (A : ℝ) :
    dilC α⁻¹ δ '' Icc 0 A = (fun z => (α : ℂ) * z) '' (δ '' Icc 0 A) := by
  rw [image_image]
  refine image_congr fun v _ => ?_
  simp only [dilC, inv_inv]

theorem dilC_dilC_inv {α : ℝ} (hα : 0 < α) (δ : ℝ → ℂ) : dilC α (dilC α⁻¹ δ) = δ := by
  funext u
  simp only [dilC, inv_inv, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hα.ne',
    Complex.ofReal_one, one_mul]

/-- **The driver after the stop.** Let `η` be a continuous Loewner trace of `W` and `T ≥ 0`. Let
`δ` be a driven curve in `ℍ̄` of infinite capacity lifetime and `α > 0` such that, for every
`A ≥ 0`, `F̄_T(α δ([0, A]))` is a piece `η([T, T + u])` of the trace after `T`. Then the canonical
driver of `δ` is `(W(T + α² s) − W(T)) / α`. -/
theorem segDrv_of_tail (hη : IsLoewnerTrace W η) (hW : Continuous W) (hW0 : W 0 = 0) {T : ℝ}
    (hT : 0 ≤ T) {δ : ℝ → ℂ} (hδ : IsDrivenCurve δ) (hδL : capLife δ = ⊤)
    (hδH : ∀ u, 0 ≤ u → δ u ∈ Hbar) {α : ℝ} (hα : 0 < α)
    (himg : ∀ A, 0 ≤ A → ∃ u, 0 ≤ u ∧ extendFrom H (fwdMapInv W T) ''
      ((fun z => (α : ℂ) * z) '' (δ '' Icc 0 A)) = η '' Icc T (T + u))
    {s : ℝ} (hs : 0 ≤ s) :
    segDrv δ s = (W (T + α ^ 2 * s) - W T) / α := by
  set V := shiftDrive W T with hVdef
  have hV : Continuous V := QuantumZipper.RS.continuous_shiftDrive hW T
  have hV0 : V 0 = 0 := shiftDrive_zero W T
  set ζ := dilC α⁻¹ δ with hζdef
  have hα' : 0 < α⁻¹ := inv_pos.2 hα
  have hζ : IsDrivenCurve ζ := isDrivenCurve_dilC hδ hα'
  have hζL : capLife ζ = ⊤ := capLife_dilC_top hδ hα' hδL
  -- the hulls of the shifted driver are the fillings of the scaled curve
  have hK : ∀ A, 0 ≤ A → fwdHull V (capClock ζ A) = fillH (ζ '' Icc 0 A) := fun A hA => by
    obtain ⟨u, hu, hAu⟩ := himg A hA
    rw [image_shift_tip hη hW hW0 hT hu, ← dilC_inv_image hα] at hAu
    have hBc : IsClosed (ζ '' Icc 0 A) :=
      (isCompact_Icc.image_of_continuousOn (hζ.continuousOn.mono Icc_subset_Ici_self)).isClosed
    have hBH : ζ '' Icc 0 A ⊆ Hbar := by
      rintro _ ⟨v, hv, rfl⟩
      show 0 ≤ (dilC α⁻¹ δ v).im
      simp only [dilC, inv_inv, Complex.im_ofReal_mul]
      exact mul_nonneg hα.le (hδH v hv.1)
    have hτH : loewnerTip V '' Icc 0 u ⊆ Hbar := by
      rintro _ ⟨v, hv, rfl⟩
      exact (hη.extendFrom_shift_tip hW hW0 hT hv.1).1
    have hinter : loewnerTip V '' Icc 0 u ∩ H = ζ '' Icc 0 A ∩ H :=
      Subset.antisymm (inter_H_subset_of_image hη hW hW0 hT hBH hAu.symm.subset)
        (inter_H_subset_of_image hη hW hW0 hT hτH hAu.subset)
    have hfill : fwdHull V u = fillH (ζ '' Icc 0 A) := by
      rw [hη.fwdHull_shift_eq hW hW0 hT hu]
      exact fillH_eq_of_inter_H hBc hinter
    have hcap : capClock ζ A = u := by
      show ConformalImage.hcapSet (fillH (ζ '' Icc 0 A)) / 2 = u
      rw [← hfill, InteractingSLE.ZhanGT4.A1Ref.hcapSet_fwdHull hV hu]
      ring
    rw [hcap]
    exact hfill
  -- the canonical driver of the scaled curve is the shifted driver
  have hζdrv : ∀ v, 0 ≤ v → segDrv ζ v = V v := fun v hv => by
    have hlt : ENNReal.ofReal v < capLife ζ := by rw [hζL]; exact ENNReal.ofReal_lt_top
    obtain ⟨n, hn0, hn⟩ := hζ.exists_pos_lt_capClock hv hlt
    exact hζ.segDrv_eq hn0 hV hV0 (fun t ht => hK t ht.1) hv hn.le
  have hα2 : ENNReal.ofReal (α ^ 2 * s) < capLife ζ := by rw [hζL]; exact ENNReal.ofReal_lt_top
  have h := segDrv_dilC hζ hα hs hα2
  rw [dilC_dilC_inv hα] at h
  rw [h, hζdrv _ (by positivity)]
  rfl

end IGBlueprint.Lib.N1_1
