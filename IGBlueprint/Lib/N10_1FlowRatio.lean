import IGBlueprint.Lib.N10_1Tail
import IGBlueprint.Lib.N61_1ForceSet
import IGBlueprint.Lib.N4_5ZH

/-! Pass to the right force image at zero in the quantified Koebe estimate.
Only a weak inequality is obtained at the infimum. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N10_1


open QuantumZipper (IsForwardSol fwdMap)
open IGBlueprint.Lib.N61_1 (alive bmap force_read_set isOpen_alive)
open IGBlueprint.Lib.N9_2Unhit (fwdSol_of_isForwardSol)

variable {a : Stage} {w : Word} {x M : ℝ} {t : ℝ≥0}

theorem driver_at_mark (hW : Continuous a.W) (htr : a.toDrive.transports w)
    (ht : (t : ℝ≥0∞) < a.life) {i : Fin w.right.length} (hi : w.xR i = x)
    {v : ℝ → ℂ} (hv : IsForwardSol a.realDriver (x : ℂ) t v)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) t) :
    a.right w i u.toNNReal - a.W u.toNNReal = (v u).re := by
  have hs : u.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hu.2
  have hs' : (u.toNNReal : ℝ≥0∞) < a.life :=
    (ENNReal.coe_le_coe.mpr hs).trans_lt ht
  have hv' : ∃ v, IsForwardSol a.realDriver (w.xR i : ℂ) u.toNNReal v := by
    rw [hi,Real.coe_toNNReal _ hu.1]
    exact ⟨v,hv.1.mono (Icc_subset_Icc_right hu.2),fun r hr =>
      hv.2 r (Icc_subset_Icc_right hu.2 hr)⟩
  have he := N4_5ZH.right_eq a w htr hs' i hv'
  change _ = (fwdMap a.realDriver u.toNNReal (w.xR i)).re at he
  rw [hi,Real.coe_toNNReal _ hu.1,InteractingSLE.fwdMap_eq_of_isForwardSol
    (show Continuous a.realDriver from hW.comp continuous_real_toNNReal) hv hu] at he
  exact he

theorem driver_at_zero (htr : a.toDrive.transports w)
    (ht : (t : ℝ≥0∞) < a.life) {i : Fin w.right.length} (hi : w.xR i = 0) :
    a.right w i t - a.W t = sInf (bmap a.realDriver t '' (Ioi 0 ∩ alive a.realDriver t)) := by
  obtain ⟨v,hv,he⟩ := (htr t ht).2 i
  have hread := force_read_set a t (Ioi 0)
  simp only [mem_Ioi] at hread
  rw [he (right_mem_Icc.mpr (show 0 ≤ t from bot_le)),hv.2.2.2 t,hi,hread]
  simp [Drive.stopW]

theorem opening_strict {W : ℝ → ℝ} (hW : Continuous W) (h0 : W 0 = 0)
    (hx : 0 < x) {v : ℝ → ℂ} (hv : IsForwardSol W (x : ℂ) t v) :
    (bmap W t '' (Ioi 0 ∩ alive W t)).Nonempty ∧
      sInf (bmap W t '' (Ioi 0 ∩ alive W t)) < (v t).re := by
  have hl : ∀ᶠ y in 𝓝[<] x, y ∈ Ioi 0 ∩ alive W t :=
    mem_nhdsWithin_of_mem_nhds ((isOpen_Ioi.inter (isOpen_alive hW t.coe_nonneg)).mem_nhds
      (show x ∈ Ioi 0 ∩ alive W t from ⟨hx,v,hv⟩))
  obtain ⟨y,hyx,hy,hal⟩ := (eventually_mem_nhdsWithin.and hl).exists
  have hmem := mem_image_of_mem (bmap W t) (show y ∈ Ioi 0 ∩ alive W t from ⟨hy,hal⟩)
  have hb : BddBelow (bmap W t '' (Ioi 0 ∩ alive W t)) := by
    refine ⟨0,?_⟩
    rintro _ ⟨z,⟨hz,u,hu⟩,rfl⟩
    rw [bmap,InteractingSLE.fwdMap_eq_of_isForwardSol hW hu ⟨t.coe_nonneg,le_rfl⟩]
    exact ((fwdSol_of_isForwardSol hW t.coe_nonneg hu).pos h0 t.coe_nonneg hz).le
  refine ⟨⟨_,hmem⟩,(csInf_le hb hmem).trans_lt ?_⟩
  obtain ⟨u,hu⟩ := hal
  rw [bmap,InteractingSLE.fwdMap_eq_of_isForwardSol hW hu ⟨t.coe_nonneg,le_rfl⟩]
  exact N9_2Unhit.FwdSol.lt hW h0 t.coe_nonneg (fwdSol_of_isForwardSol hW t.coe_nonneg hu)
    (fwdSol_of_isForwardSol hW t.coe_nonneg hv) hyx

theorem opening_bound {W : ℝ → ℝ} (hW : Continuous W) (h0 : W 0 = 0)
    (hx : 0 < x) (hM : 0 < M) {v : ℝ → ℂ} (hv : IsForwardSol W (x : ℂ) t v)
    {D : ℝ} (hD : 0 < D)
    (hQ : ∀ (y : ℝ) (u : ℝ → ℂ), 0 < y → y < x → IsForwardSol W (y : ℂ) t u →
      M < D / ((v t).re - (u t).re)) :
    0 < (v t).re - sInf (bmap W t '' (Ioi 0 ∩ alive W t)) ∧
      M ≤ D / ((v t).re - sInf (bmap W t '' (Ioi 0 ∩ alive W t))) := by
  obtain ⟨hne,hl⟩ := opening_strict hW h0 hx hv
  have hp := sub_pos.mpr hl
  refine ⟨hp,(le_div_iff₀ hp).mpr ?_⟩
  rw [mul_comm,← le_div_iff₀ hM,sub_le_comm]
  apply le_csInf hne
  rintro _ ⟨y,⟨hy,u,hu⟩,rfl⟩
  rw [bmap,InteractingSLE.fwdMap_eq_of_isForwardSol hW hu ⟨t.coe_nonneg,le_rfl⟩]
  have fx := fwdSol_of_isForwardSol hW t.coe_nonneg hv
  have fy := fwdSol_of_isForwardSol hW t.coe_nonneg hu
  rcases lt_trichotomy y x with h | h | h
  · have hd := sub_pos.mpr (N9_2Unhit.FwdSol.lt hW h0 t.coe_nonneg fy fx h)
    rw [sub_le_comm,le_div_iff₀ hM,mul_comm]
    exact ((lt_div_iff₀ hd).mp (hQ y u hy h hu)).le
  · subst y
    have he := (InteractingSLE.fwdMap_eq_of_isForwardSol hW hv ⟨t.coe_nonneg,le_rfl⟩).symm.trans
      (InteractingSLE.fwdMap_eq_of_isForwardSol hW hu ⟨t.coe_nonneg,le_rfl⟩)
    rw [he]
    exact sub_le_self _ (div_pos hD hM).le
  · exact (sub_le_self _ (div_pos hD hM).le).trans
      (N9_2Unhit.FwdSol.lt hW h0 t.coe_nonneg fx fy h).le

end IGBlueprint.Lib.N10_1
