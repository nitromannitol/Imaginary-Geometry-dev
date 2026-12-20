import IGBlueprint.Lib.N4_1AmbientStageMeanLoss
import IGBlueprint.Lib.N15_1Markov

/-! The deterministic swallowed-point limit applies before an actual
closed stage cap, using the ordered restarted words of both integrated
paths. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Complex QuantumZipper InteractingSLE ConformalImage Zhan.Retarget
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N15_1M

set_option maxHeartbeats 1000000 in
theorem ambient_stage_loss_read {T : ℝ≥0} {a l r : ℝ} {K : Set ℂ} {φ : ℂ → ℂ}
    {q : ℝ} (A B : Stage) (w v : Word) {β B₀ : ℝ≥0 → ℝ}
    (hA : IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR A.W (fun i => A.toDrive.left w i)
      (fun j => A.toDrive.right w j) β A.life)
    (hB : IsIntegratedSLEPath q v.xL v.xR v.ρL v.ρR B.W (fun i => B.toDrive.left v i)
      (fun j => B.toDrive.right v j) B₀ B.life)
    (hW : Continuous A.W) (hW0 : A.W 0=0)
    (p : ProtectedChartGeometry (Ito.rpath A.W) T a l r K φ)
    (hT : 0<T) (hl : l<0) (hr : 0<r) (hra : r<a) (hK : IsHPHull K) (hφ : IsMapOut K φ)
    (eL : Fin v.left.length ↪ Fin w.left.length) (eR : Fin v.right.length ↪ Fin w.right.length)
    (hweightL : ∀ j, v.ρL j=w.ρL (eL j)) (hweightR : ∀ j, v.ρR j=w.ρR (eR j))
    (hLc : ∀ i, Continuous fun t : ℝ => A.toDrive.left w i t.toNNReal)
    (hRc : ∀ i, Continuous fun t : ℝ => A.toDrive.right w i t.toNNReal)
    (hretL : ∀ j t, t∈Icc 0 (T:ℝ) → A.toDrive.left w (eL j) t.toNNReal∈Icc
      (gmap (Ito.rpath A.W) t l).re (gmap (Ito.rpath A.W) t r).re)
    (hretR : ∀ j t, t∈Icc 0 (T:ℝ) → A.toDrive.right w (eR j) t.toNNReal∈Icc
      (gmap (Ito.rpath A.W) t l).re (gmap (Ito.rpath A.W) t r).re)
    {δ : ℝ} (hδ : 0<δ)
    (hgapL : ∀ i, i∉range eL → ∀ t∈Icc 0 (T:ℝ), A.toDrive.left w i t.toNNReal+δ≤A.W t.toNNReal)
    (hgapR : ∀ i, i∉range eR → ∀ t∈Icc 0 (T:ℝ), A.W t.toNNReal+δ≤A.toDrive.right w i t.toNNReal)
    (d : ℝ) {a₀ : ℂ → ℝ}
    (ha₀c : ContinuousOn a₀ (H∩(Sec7.targetChange a) ⁻¹' Kᶜ))
    (ha₀ : ∀ z∈H∩(Sec7.targetChange a) ⁻¹' Kᶜ, ArgOf (a₀ z) (deriv (φ ∘ Sec7.targetChange a) z))
    (ha₀lim : Tendsto a₀ (𝓝[H] (l:ℂ)) (𝓝 0))
    {s : ℝ≥0 → ℝ≥0} (hs : StrictMono s) (hclock : ∀ t≤T, (s t:ℝ)=p.s (p.C t))
    (hTl : (T:ℝ≥0∞)≤A.life) (hSl : (s T:ℝ≥0∞)≤B.life)
    (hBW : ∀ u ≤ s T, B.W u=p.U u-d)
    (hBL : ∀ j t, t∈Icc 0 (T:ℝ) → canonicalChart a K A.W t.toNNReal
      (A.toDrive.left w (eL j) t.toNNReal:ℂ)=((B.toDrive.left v j (s t.toNNReal)+d:ℝ):ℂ))
    (hBR : ∀ j t, t∈Icc 0 (T:ℝ) → canonicalChart a K A.W t.toNNReal
      (A.toDrive.right w (eR j) t.toNNReal:ℂ)=((B.toDrive.right v j (s t.toNNReal)+d:ℝ):ℂ))
    {z : ℂ} (hz : z∈H) (hzK : Sec7.targetChange a z∉K)
    (hSw : z∈fwdHull (Ito.rpath A.W) T) :
    let y := φ (Sec7.targetChange a z)-(d:ℂ)
    Tendsto (fun t => ((A.reword w t.toNNReal).mean q (fwdMap (Ito.rpath A.W) t z)-
      chi q*(logDerivFwd (Ito.rpath A.W) t z).im)-
      ((B.reword v (s t.toNNReal)).mean q (fwdMap (Ito.rpath B.W) (s t.toNNReal) y)-
        chi q*((logDerivFwd (Ito.rpath B.W) (s t.toNNReal) y).im+a₀ z)))
      (𝓝[<] (swallowTime (Ito.rpath A.W) z).toReal) (𝓝 0) := by
  intro y
  let S := swallowTime (Ito.rpath A.W) z
  have hST : S≤(T:ℝ≥0∞) := by simpa only [ENNReal.ofReal_coe_nnreal] using hSw.2
  have hne : S≠⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hST
  have hSpos : 0<S.toReal := ENNReal.toReal_pos (swallowTime_pos (hW.comp continuous_real_toNNReal) hz).ne' hne
  have hST' : S.toReal≤(T:ℝ) := by exact ENNReal.toReal_mono ENNReal.coe_ne_top hST
  have hsc (t : ℝ) (ht : t∈Icc 0 (T:ℝ)) : (p.s (p.C t)).toNNReal=s t.toNNReal := by
    have ht' := Real.toNNReal_le_iff_le_coe.2 ht.2
    have h := hclock _ ht'
    rw [Real.coe_toNNReal _ ht.1] at h
    rw [←h,Real.toNNReal_coe]
  have hnear : ∀ᶠ t in 𝓝[<] S.toReal, t∈Icc 0 (T:ℝ) ∧ t.toNNReal<T := by
    filter_upwards [nhdsWithin_le_nhds (eventually_gt_nhds hSpos),self_mem_nhdsWithin] with t ht0 htS
    exact ⟨⟨ht0.le,htS.le.trans hST'⟩,(Real.toNNReal_lt_iff_lt_coe ht0.le).2 (htS.trans_le hST')⟩
  have hord : ∀ᶠ t in 𝓝[<] S.toReal, (A.reword w t.toNNReal).ordered ∧ (B.reword v ((p.s (p.C t)).toNNReal)).ordered := by
    filter_upwards [hnear] with t ht
    rw [hsc t ht.1]
    exact ⟨(ready_reword_of_path hA ((ENNReal.coe_lt_coe.2 ht.2).trans_le hTl)).1,
      (ready_reword_of_path hB ((ENNReal.coe_lt_coe.2 (hs ht.2)).trans_le hSl)).1⟩
  have h := ambient_stage_mean_loss q A B w v hW hW0 p hT hl hr hra hK hφ eL eR hweightL hweightR
    hLc hRc hretL hretR hδ hgapL hgapR d ha₀c ha₀ ha₀lim hz hzK (ENNReal.ofReal_toReal hne).symm hST'
  have h' := h (by dsimp only []; rw [hsc T ⟨T.coe_nonneg,le_rfl⟩,Real.toNNReal_coe]; exact hBW)
    (fun j t ht => by dsimp only []; rw [hsc t ht]; exact hBL j t ht)
    (fun j t ht => by dsimp only []; rw [hsc t ht]; exact hBR j t ht) hord
  refine h'.congr' ?_
  filter_upwards [hnear] with t ht
  rw [hsc t ht.1]

end IGBlueprint.Lib.N4_1
