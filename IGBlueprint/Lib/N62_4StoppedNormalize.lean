import IGBlueprint.Lib.N4_6PositiveReal

set_option autoImplicit false
noncomputable section
open Set Topology Filter Metric Complex
open scoped NNReal ENNReal ComplexConjugate ComplexOrder
namespace IGBlueprint.Lib.N62_4
open QuantumZipper (H Hbar fwdMap)

/-- A reflected transition carrying the forward centered openings to the
same limiting value is normalized at zero and has positive derivative. -/
theorem normalize_stopped_window {U : Set ℂ} (ho : IsOpen U) (h0 : (0:ℂ)∈U)
    {G : ℂ→ℂ} (hGd : DifferentiableOn ℂ G U) (hGi : InjOn G U)
    (hGm : MapsTo G (U∩H) H) (hGs : ∀ z∈U,G (conj z)=conj (G z))
    {X : Type} {L : Filter X} [L.NeBot] {p q : X→ℂ}
    (hp : Tendsto p L (𝓝 0)) (hq : Tendsto q L (𝓝 0))
    (hEq : ∀ᶠ z in L,G (p z)=q z) :
    G 0=0 ∧ 0<deriv G 0 := by
  have hGc := (hGd.continuousOn.continuousAt (ho.mem_nhds h0)).tendsto
  have hlim := (hGc.comp hp).congr' hEq
  have hG0 := tendsto_nhds_unique hlim hq
  obtain ⟨r,hr,hrU⟩ := Metric.isOpen_iff.mp ho 0 h0
  have hreal (z : ℂ) (hz : z∈ball (0:ℂ) r) (he : z.im=0) : (G z).im=0 := by
    have h := hGs z (hrU hz)
    rw [conj_eq_iff_im.mpr he] at h
    exact conj_eq_iff_im.mp h.symm
  have hGm' : MapsTo G (U∩QuantumZipper.H) QuantumZipper.H := hGm
  obtain ⟨d,hd,hder⟩ := N4_6PositiveReal.reflected_deriv_positive (x:=0)
    hr (by simpa using hGd.mono hrU) (by simpa using hreal)
    (by simpa only [Complex.ofReal_zero] using hGm'.mono_left (inter_subset_inter_left QuantumZipper.H hrU))
    (by simpa only [Complex.ofReal_zero] using hGi.mono (inter_subset_left.trans hrU : ball (0:ℂ) r∩QuantumZipper.H⊆U))
  refine ⟨hG0,?_⟩
  have hder0 : deriv G (0:ℂ)=(d:ℂ) := by simpa only [Complex.ofReal_zero] using hder
  rw [hder0,Complex.pos_iff]
  exact ⟨by simpa only [Complex.ofReal_re] using hd,by simp⟩

end IGBlueprint.Lib.N62_4
