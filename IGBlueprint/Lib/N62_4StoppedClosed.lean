import IGBlueprint.Lib.N62_4ZipComplex

set_option autoImplicit false
noncomputable section
open Set Topology Complex
open scoped NNReal ENNReal ComplexConjugate
namespace IGBlueprint.Lib.N62_4
open InteractingSLE
open QuantumZipper (H Hbar)

/-- The actual reflected window comparison holds also on its closed
upper part, by continuity of the two finite stopped inverse maps. -/
theorem stopped_closed_transition {a b : Stage}
    (ha : a.generated) (hb : b.generated)
    (haW : Continuous a.W) (ha0 : a.W 0=0)
    (hbW : Continuous b.W) (hb0 : b.W 0=0)
    {t u : ℝ≥0} (ht0 : 0<t) (hu0 : 0<u)
    (ht : (t:ℝ≥0∞)<a.life) (hu : (u:ℝ≥0∞)<b.life)
    {U O : Set ℂ} (hU : IsOpen U) {T G : ℂ→ℂ}
    (hTd : DifferentiableOn ℂ T O) (hGd : DifferentiableOn ℂ G U)
    (hGm : MapsTo G (U∩H) H) (hGs : ∀ z∈U,G (conj z)=conj (G z))
    (hTm : MapsTo (zipComplex a t) (U∩Hbar) O)
    (he : EqOn (b.unzip u ∘ G) (T ∘ a.unzip t) (U∩H)) :
    MapsTo G (U∩Hbar) Hbar ∧
      EqOn (zipComplex b u ∘ G) (T ∘ zipComplex a t) (U∩Hbar) := by
  have hGbar : MapsTo G (U∩Hbar) Hbar := by
    intro z hz
    rcases eq_or_lt_of_le (show 0≤z.im from hz.2) with h|h
    · have hs := hGs z hz.1
      rw [conj_eq_iff_im.mpr h.symm] at hs
      exact (conj_eq_iff_im.mp hs.symm).ge
    · exact QuantumZipper.H_subset_Hbar (hGm ⟨hz.1,h⟩)
  obtain ⟨hAc,hApt,hAe,-,-,-,-⟩ := zipComplex_geom ha haW ha0 ht0 ht
  obtain ⟨hBc,hBpt,hBe,-,-,-,-⟩ := zipComplex_geom hb hbW hb0 hu0 hu
  have hf : ContinuousOn (zipComplex b u ∘ G) (U∩Hbar) :=
    hBc.comp (hGd.continuousOn.mono inter_subset_left) hGbar
  have hg : ContinuousOn (T ∘ zipComplex a t) (U∩Hbar) :=
    hTd.continuousOn.comp (hAc.mono inter_subset_right) hTm
  refine ⟨hGbar,Set.EqOn.of_subset_closure (s:=U∩H) ?_ hf hg ?_ ?_⟩
  · intro z hz
    change zipComplex b u (G z)=T (zipComplex a t z)
    rw [hBe (hGm hz),hAe hz.2]
    exact he hz
  · exact fun z hz=>⟨hz.1,QuantumZipper.H_subset_Hbar hz.2⟩
  · intro z hz
    exact hU.inter_closure ⟨hz.1,by
      change z∈closure QuantumZipper.H
      rw [InteractingSLE.closure_H]
      exact hz.2⟩

end IGBlueprint.Lib.N62_4
