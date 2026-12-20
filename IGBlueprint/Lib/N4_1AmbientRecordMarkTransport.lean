import IGBlueprint.Lib.N4_1ProtectedChartContact
import IGBlueprint.Lib.N4_1SlabConstruct

/-! The real sampled reference mark reads the full complex image
of the actual retained mark at every closed capacity. -/
set_option autoImplicit false
noncomputable section
open Set Topology Complex QuantumZipper InteractingSLE ConformalImage Zhan.Retarget
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1

theorem ambient_record_mark_transport {ι : Type} {W : ℝ≥0 → ℝ} {T : ℝ≥0}
    {a l r : ℝ} {K : Set ℂ} {φ : ℂ → ℂ}
    (hW : Continuous W) (hW0 : W 0=0)
    (p : ProtectedChartGeometry (Ito.rpath W) T a l r K φ)
    (hl : l<0) (hr : 0<r) (hra : r<a) (hK : IsHPHull K) (hφ : IsMapOut K φ)
    {s : ℝ≥0 → ℝ≥0} (hs : StrictMono s) (hclock : ∀ t≤T, (s t:ℝ)=p.s (p.C t))
    (X : ℝ → ι → ℝ) (i : ι) (hXc : Continuous (X · i))
    (hX : ∀ t∈Icc 0 (T:ℝ), X t i∈Icc (gmap (Ito.rpath W) t l).re (gmap (Ito.rpath W) t r).re)
    (d : ℝ) {V : ℝ≥0 → ℝ}
    (hV : ∀ u ≤ s T, V u=chartImageForces T (p.s ∘ p.C) (fun t => canonicalChart a K W t.toNNReal)
      X u i-d) (t : ℝ) (ht : t∈Icc 0 (T:ℝ)) :
    canonicalChart a K W t.toNNReal (X t i:ℂ)=((V (s t.toNNReal)+d:ℝ):ℂ) := by
  have hW' := hW.comp continuous_real_toNNReal
  have hr0 : Ito.rpath W 0=0 := by simp [Ito.rpath,hW0]
  have hreal := (p.contact hW' hr0 hl hr hra hK hφ hXc hX).2.2.1 t ht
  have hclock' (u : ℝ) (hu : u∈Icc 0 (T:ℝ)) : (s u.toNNReal:ℝ)=p.s (p.C u) := by
    have h := hclock u.toNNReal (Real.toNNReal_le_iff_le_coe.2 hu.2)
    rwa [Real.coe_toNNReal _ hu.1] at h
  have hsm : StrictMonoOn (p.s ∘ p.C) (Icc 0 (T:ℝ)) := by
    intro u hu v hv huv
    change p.s (p.C u)<p.s (p.C v)
    rw [←hclock' u hu,←hclock' v hv]
    exact NNReal.coe_lt_coe.2 (hs ((Real.toNNReal_lt_toNNReal_iff_of_nonneg hu.1).2 huv))
  have he := hV (s t.toNNReal) (hs.monotone (Real.toNNReal_le_iff_le_coe.2 ht.2))
  rw [hclock' t ht] at he
  change V (s t.toNNReal)=chartImageForces T (p.s ∘ p.C) (fun t => canonicalChart a K W t.toNNReal)
    X ((p.s ∘ p.C) t) i-d at he
  rw [chartImageForces_read hsm _ _ ht i] at he
  apply Complex.ext
  · simp only [ofReal_re]
    linarith
  · simpa only [ofReal_im,Ito.rpath,Function.comp_def,Real.toNNReal_coe] using hreal

end IGBlueprint.Lib.N4_1
