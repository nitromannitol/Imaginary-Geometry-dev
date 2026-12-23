import IGBlueprint.Lib.N11_4RnfLim
import IGBlueprint.Lib.N11_4RnfSid
import IGBlueprint.Lib.N4_1Flat
import InteractingSLE.Spec.ZhanGT4.A2Part3PC
import InteractingSLE.Spec.RealContact.TermChart

/-! # Node 11.4, `FlowStep`: the inverse of the flow is a symmetric chart off the image of the path -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal ComplexConjugate
open QuantumZipper (Hbar fwdHull fwdMap fwdMapInv IsForwardSol)
open InteractingSLE InteractingSLE.MartChar.RealFlow

namespace IGBlueprint.Lib.N11_4Rnf

open IGBlueprint IGBlueprint.Lib.N11_1Rep

variable {V : ℝ → ℝ} {t y : ℝ}

/-- Each point off the image of the path is the image of a surviving point. -/
theorem exists_liv (hV : Continuous V) (h0 : V 0 = 0) (ht : 0 ≤ t) (hy : y < bm V t ∨ bp V t < y) :
    ∃ r, Liv V t r ∧ fwdMap V t (r : ℂ) = y := by
  suffices h : ∃ r, Liv V t r ∧ (fwdMap V t (r : ℂ)).re = y by
    obtain ⟨r, h1, h2⟩ := h
    exact ⟨r, h1, Complex.ext (by simpa using h2) (by simpa using (N4_1Gap.real_flow hV h0 h1 ⟨ht, le_rfl⟩).1)⟩
  have key : ∀ {V : ℝ → ℝ} {y : ℝ}, Continuous V → V 0 = 0 → bp V t < y → ∃ r, Liv V t r ∧ (fwdMap V t (r : ℂ)).re = y :=
    fun {V y} hV h0 hy => by
      obtain ⟨r, h1, h2, h3⟩ := ZhanGT4.A2X.P3.exists_alive_gImg_eq_of_rightImg_lt hV (x := 0) (u := y + V t) ht (by
        unfold bp at hy; linarith)
      have h4 := (N4_1Gap.alive_right_iff hV h0 h1).1 h2
      exact ⟨r, h4, by have := (N4_1Gap.right_flow hV h0 ht h1 h4).2; linarith⟩
  rcases hy with hy | hy
  · have h0' : (fun s => -V s) 0 = 0 := by simp [h0]
    obtain ⟨r, h1, h2⟩ := key (V := fun s => -V s) (y := -y) hV.neg h0' (by rw [bm_eq] at hy; linarith)
    have h3 := flow_neg (V := fun s => -V s) hV.neg h0' ht h1
    have h4 := liv_neg.1 h1
    simp only [neg_neg] at h3 h4
    exact ⟨-r, h4, by rw [h3, h2, neg_neg]⟩
  · exact key hV h0 hy

/-- The boundary value of the inverse there. -/
theorem ext_real {γ : ℝ → ℂ} (hγ : IsLoewnerTrace V γ) (hV : Continuous V) (h0 : V 0 = 0) (ht : 0 ≤ t) {r : ℝ}
    (hr : Liv V t r) (hy : fwdMap V t (r : ℂ) = y) : extendFrom QuantumZipper.H (fwdMapInv V t) (y : ℂ) = r := by
  obtain ⟨u, hu⟩ := hr
  have hne : (𝓝[QuantumZipper.H] (r : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot r
  have hcl := RealContact.Term.notMem_closure_fwdHull_of_alive hV ht ⟨u, hu⟩
  have hoff : ∀ᶠ z in 𝓝[QuantumZipper.H] (r : ℂ), z ∈ QuantumZipper.H \ fwdHull V t := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds hcl)] with z h1 h2
    exact ⟨h1, fun h => h2 (subset_closure h)⟩
  have h1 : Tendsto (fwdMap V t) (𝓝[QuantumZipper.H] (r : ℂ)) (𝓝[QuantumZipper.H] (y : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hoff.mono fun z hz => QuantumZipper.FwdHolo.mapsTo_fwdMap hV ht hz⟩
    have := tendsto_fwdMap_of_isForwardSol hV ht hu
    rwa [← fwdMap_eq_of_isForwardSol hV hu ⟨ht, le_rfl⟩, hy] at this
  have h2 := ((hγ.hasBdryLimits hV h0 ht).tendsto (x := (y : ℂ)) (show (0 : ℝ) ≤ (y : ℂ).im by simp)).comp h1
  refine tendsto_nhds_unique h2 ((tendsto_id.mono_left nhdsWithin_le_nhds).congr' ?_)
  filter_upwards [hoff] with z hz
  exact (QuantumZipper.RS.fwdMapInv_fwdMap hV h0 ht hz).symm

/-- **The inverse is a symmetric chart near each interval off the image of the path.** -/
theorem inv_sym {γ : ℝ → ℂ} (hγ : IsLoewnerTrace V γ) (hV : Continuous V) (h0 : V 0 = 0) (ht : 0 ≤ t) {p δ : ℝ} (hδ : 0 < δ)
    (hoff : ∀ y : ℝ, |y - p| < δ → y < bm V t ∨ bp V t < y) :
    ∃ g : ℂ → ℂ, Sym g p δ ∧ ∀ z ∈ ball (p : ℂ) δ, 0 < z.im → g z = fwdMapInv V t z := by
  set E : ℂ → ℂ := extendFrom QuantumZipper.H (fwdMapInv V t) with hE
  have hEu : ∀ z : ℂ, 0 < z.im → E z = fwdMapInv V t z := fun z hz => RealContact.Term.extendFrom_fwdMapInv_of_mem hV h0 ht hz
  have hreal : ∀ z ∈ ball (p : ℂ) δ, z.im = 0 → ∃ r : ℝ, E z = r ∧ fwdMap V t (r : ℂ) = z := fun z hz hz0 => by
    have e : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [hz0])
    rw [e] at hz ⊢
    rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real] at hz
    obtain ⟨r, h1, h2⟩ := exists_liv hV h0 ht (hoff z.re hz)
    exact ⟨r, ext_real hγ hV h0 ht h1 h2, h2⟩
  have hup : ∀ z ∈ ball (p : ℂ) δ, 0 < z.im → 0 < (E z).im := fun z _ hzi => by
    rw [hEu z hzi]; exact QuantumZipper.RS.fwdMapInv_mem_H hV h0 ht hzi
  have hre : ∀ z ∈ ball (p : ℂ) δ, z.im = 0 → (E z).im = 0 := fun z hz hz0 => by
    obtain ⟨r, h1, -⟩ := hreal z hz hz0
    rw [h1, Complex.ofReal_im]
  have hinj : InjOn E (ball (p : ℂ) δ ∩ {z | 0 ≤ z.im}) := by
    rintro z ⟨hz, hzi⟩ z' ⟨hz', hzi'⟩ e
    rcases (show 0 ≤ z.im from hzi).eq_or_lt with h5 | h5 <;> rcases (show 0 ≤ z'.im from hzi').eq_or_lt with h6 | h6
    · obtain ⟨r, h1, h2⟩ := hreal z hz h5.symm
      obtain ⟨r', h3, h4⟩ := hreal z' hz' h6.symm
      rw [h1, h3] at e
      rw [← h2, ← h4, e]
    · have := hup z' hz' h6
      rw [← e, hre z hz h5.symm] at this
      exact absurd this (lt_irrefl _)
    · have := hup z hz h5
      rw [e, hre z' hz' h6.symm] at this
      exact absurd this (lt_irrefl _)
    · rw [hEu z h5, hEu z' h6] at e
      exact QuantumZipper.RS.injOn_fwdMapInv_H hV h0 ht h5 h6 e
  have hc : ContinuousOn E (ball (p : ℂ) δ ∩ {z | 0 ≤ z.im}) := (hγ.hasBdryLimits hV h0 ht).continuousOn.mono fun z hz => hz.2
  have hd : DifferentiableOn ℂ E (ball (p : ℂ) δ ∩ {z | 0 < z.im}) :=
    ((QuantumZipper.RS.differentiableOn_fwdMapInv hV h0 ht).mono fun z hz => hz.2).congr fun z hz => hEu z hz.2
  obtain ⟨g, hg, hgf, hgc⟩ := N4_1.reflection_conj E p δ hδ hc hd hre
  refine ⟨g, ⟨hδ, hg, N4_1.injOn_reflection hup hre hinj hgf hgc, fun z hz => ?_, fun z hz hzi => ?_⟩, fun z hz hzi => ?_⟩
  · have hz' : conj z ∈ ball (p : ℂ) δ := FiniteEndpoint.conj_mem_ball_ofReal hz
    rcases lt_trichotomy z.im 0 with h1 | h1 | h1
    · rw [hgc z hz h1, Complex.conj_conj, hgf _ hz' (by rw [Complex.conj_im]; linarith)]
    · have h2 : g z = E z := hgf z hz h1.ge
      rw [Complex.conj_eq_iff_im.2 h1, h2, Complex.conj_eq_iff_im.2 (hre z hz h1)]
    · rw [hgc _ hz' (by rw [Complex.conj_im]; linarith), Complex.conj_conj, hgf z hz h1.le]
  · rw [hgf z hz hzi.le]; exact hup z hz hzi
  · rw [hgf z hz hzi.le]; exact hEu z hzi

/-- A chart after a change of the scale. -/
theorem Sym.scale {g : ℂ → ℂ} {x δ v c : ℝ} (hc : 0 < c) (h : Sym g (c * x + v) (c * δ)) :
    Sym (fun z => g ((c : ℝ) * z + (v : ℝ))) x δ := by
  have hm : ∀ z ∈ ball (x : ℂ) δ, (c : ℂ) * z + (v : ℝ) ∈ ball ((c * x + v : ℝ) : ℂ) (c * δ) := fun z hz => by
    rw [mem_ball, dist_eq_norm] at hz ⊢
    have e : (c : ℂ) * z + (v : ℝ) - ((c * x + v : ℝ) : ℂ) = (c : ℂ) * (z - x) := by push_cast; ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]
    exact mul_lt_mul_of_pos_left hz hc
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  refine ⟨pos_of_mul_pos_right h.pos hc.le, h.diff.comp (by fun_prop) hm, fun z hz z' hz' e => ?_, fun z hz => ?_, fun z hz hzi => ?_⟩
  · exact mul_left_cancel₀ hc' (add_right_cancel (h.inj (hm z hz) (hm z' hz') e))
  · show g ((c : ℝ) * conj z + (v : ℝ)) = _
    rw [← h.refl _ (hm z hz), map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
  · refine h.up _ (hm z hz) ?_
    rw [Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero]
    exact mul_pos hc hzi

end IGBlueprint.Lib.N11_4Rnf
