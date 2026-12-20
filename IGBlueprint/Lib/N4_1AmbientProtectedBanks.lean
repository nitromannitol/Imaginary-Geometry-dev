import IGBlueprint.Lib.N4_1AmbientBankLimit

/-! The actual protected chart compares an entire bank of the original
word with its retained image labels. Remote omitted marks have a
uniform gap, and retained marks use the shared divided difference. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
open scoped NNReal ENNReal Real Classical
open InteractingSLE QuantumZipper ConformalImage Zhan.Retarget
namespace IGBlueprint.Lib.N4_1
open N2_2Green
variable {W : ℝ → ℝ} {T : ℝ≥0} {a l r : ℝ} {K : Set ℂ} {φ : ℂ → ℂ}

set_option maxHeartbeats 500000 in
theorem ProtectedChartGeometry.ambient_bank_left_loss {ι κ : Type*} [Fintype ι] [Fintype κ]
    (hW : Continuous W) (hW0 : W 0=0) (p : ProtectedChartGeometry W T a l r K φ)
    (hl : l<0) (hr : 0<r) (hra : r<a) (hK : IsHPHull K) (hφ : IsMapOut K φ)
    (e : κ ↪ ι) (b : ι → ℝ) {X : ℝ → ι → ℝ} (hXc : ∀ i, Continuous (X · i))
    (hret : ∀ j t, t∈Icc 0 (T:ℝ) → X t (e j)∈Icc (gmap W t l).re (gmap W t r).re)
    {δ : ℝ} (hδ : 0<δ) (hgap : ∀ i, i∉range e → ∀ t∈Icc 0 (T:ℝ), X t i+δ≤W t)
    {z : ℂ} (hz : z∈H) (hzK : Sec7.targetChange a z∉K) {σ : ℝ}
    (hσ : swallowTime W z=ENNReal.ofReal σ) (hσT : σ≤T) :
    let F := fun t : ℝ => canonicalChart a K (fun u => W u) t.toNNReal
    Tendsto (fun t => (∑ i,b i*arg (gmap W t z-(X t i:ℂ)))-
      (∑ j,b (e j)*arg (F t (gmap W t z)-F t (X t (e j):ℂ)))) (𝓝[<] σ) (𝓝 0) := by
  intro F
  have hσpos : 0<σ := by
    have h := swallowTime_pos hW hz
    rw [hσ] at h
    exact ENNReal.ofReal_pos.1 h
  let L := 𝓝[<] σ
  have hI : ∀ᶠ t in L, t∈Icc 0 (T:ℝ) := by
    filter_upwards [nhdsWithin_le_nhds (eventually_gt_nhds hσpos),self_mem_nhdsWithin] with t ht0 htσ
    exact ⟨ht0.le,htσ.le.trans hσT⟩
  have hcen := ambient_centered_tendsto_swallow hW hz hσ
  have hRe := Complex.continuous_re.continuousAt.tendsto.comp hcen
  simp only [zero_re] at hRe
  have hIm := Complex.continuous_im.continuousAt.tendsto.comp hcen
  simp only [zero_im,Function.comp_def] at hIm
  apply ambient_bank_limit e b
  · intro j
    have h := p.ambient_shared_jump hW hW0 hl hr hra hK hφ (hXc (e j)) (hret j) hz hzK hσ hσT
    have hn := h.neg
    rw [neg_zero] at hn
    refine hn.congr fun t => ?_
    dsimp only [F]
    ring
  · intro i hi
    apply ambient_remote_left_limit (δ:=δ/2) (half_pos hδ) (v:=fun t => X t i)
    · filter_upwards [hI,hRe.eventually (eventually_gt_nhds (show -δ/2<0 by linarith))] with t ht hRe'
      have h := hgap i hi t ht
      change X t i+δ/2≤(fwdMap W t z+(W t:ℂ)).re
      rw [add_re,ofReal_re]
      change -δ/2<(fwdMap W t z).re at hRe'
      linarith
    · simpa only [gmap,add_im,ofReal_im,add_zero,Function.comp_apply] using hIm

set_option maxHeartbeats 500000 in
theorem ProtectedChartGeometry.ambient_bank_right_loss {ι κ : Type*} [Fintype ι] [Fintype κ]
    (hW : Continuous W) (hW0 : W 0=0) (p : ProtectedChartGeometry W T a l r K φ)
    (hl : l<0) (hr : 0<r) (hra : r<a) (hK : IsHPHull K) (hφ : IsMapOut K φ)
    (e : κ ↪ ι) (b : ι → ℝ) {X : ℝ → ι → ℝ} (hXc : ∀ i, Continuous (X · i))
    (hret : ∀ j t, t∈Icc 0 (T:ℝ) → X t (e j)∈Icc (gmap W t l).re (gmap W t r).re)
    {δ : ℝ} (hδ : 0<δ) (hgap : ∀ i, i∉range e → ∀ t∈Icc 0 (T:ℝ), W t+δ≤X t i)
    {z : ℂ} (hz : z∈H) (hzK : Sec7.targetChange a z∉K) {σ : ℝ}
    (hσ : swallowTime W z=ENNReal.ofReal σ) (hσT : σ≤T) :
    let F := fun t : ℝ => canonicalChart a K (fun u => W u) t.toNNReal
    Tendsto (fun t => (∑ i,b i*(π-arg (gmap W t z-(X t i:ℂ))))-
      (∑ j,b (e j)*(π-arg (F t (gmap W t z)-F t (X t (e j):ℂ))))) (𝓝[<] σ) (𝓝 0) := by
  intro F
  have hσpos : 0<σ := by
    have h := swallowTime_pos hW hz
    rw [hσ] at h
    exact ENNReal.ofReal_pos.1 h
  let L := 𝓝[<] σ
  have hI : ∀ᶠ t in L, t∈Icc 0 (T:ℝ) := by
    filter_upwards [nhdsWithin_le_nhds (eventually_gt_nhds hσpos),self_mem_nhdsWithin] with t ht0 htσ
    exact ⟨ht0.le,htσ.le.trans hσT⟩
  have hcen := ambient_centered_tendsto_swallow hW hz hσ
  have hRe := Complex.continuous_re.continuousAt.tendsto.comp hcen
  simp only [zero_re] at hRe
  have hIm := Complex.continuous_im.continuousAt.tendsto.comp hcen
  simp only [zero_im,Function.comp_def] at hIm
  apply ambient_bank_limit e b
  · intro j
    have h := p.ambient_shared_jump hW hW0 hl hr hra hK hφ (hXc (e j)) (hret j) hz hzK hσ hσT
    refine h.congr fun t => ?_
    dsimp only [F]
    ring
  · intro i hi
    apply ambient_remote_right_limit (δ:=δ/2) (half_pos hδ) (v:=fun t => X t i)
    · filter_upwards [hI,hRe.eventually (eventually_lt_nhds (half_pos hδ)),self_mem_nhdsWithin] with t ht hRe' htσ
      have h := hgap i hi t ht
      have hzlive : z∈H\fwdHull W t := mem_compl_hull hz (by rw [hσ,ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.1]; exact htσ)
      have hpos : 0<(fwdMap W t z).im := FwdHolo.mapsTo_fwdMap hW ht.1 hzlive
      change (fwdMap W t z+(W t:ℂ)).re+δ/2≤X t i ∧ 0<(fwdMap W t z+(W t:ℂ)).im
      rw [add_re,ofReal_re,add_im,ofReal_im,add_zero]
      change (fwdMap W t z).re<δ/2 at hRe'
      exact ⟨by linarith,hpos⟩
    · simpa only [gmap,add_im,ofReal_im,add_zero,Function.comp_apply] using hIm

end IGBlueprint.Lib.N4_1
