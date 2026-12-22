import IGBlueprint.Lib.N4_1ImageChart

/-!
# Node 4.1, the law of the image: the real chart of an `ImageChart`
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_1Image
open IGBlueprint IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N4_1Parts

variable {N : Nest} {A B : Launch} {l r K : ℝ} {a b : Stage} {S : ℝ≥0} {s : ℝ≥0 → ℝ≥0}
  {f : ℝ≥0 → ℂ → ℂ}

/-- The flow of the real point `x`, stopped at `S`, at a real time. -/
def endAt (a : Stage) (S : ℝ≥0) (x u : ℝ) : ℝ := (flow a (min u.toNNReal S) x).re
/-- The clock at a real time. -/
def clockAt (s : ℝ≥0 → ℝ≥0) (S : ℝ≥0) (u : ℝ) : ℝ := s (min u.toNNReal S)
def gR (f : ℝ≥0 → ℂ → ℂ) (u x : ℝ) : ℝ := (f u.toNNReal x).re
def dR (f : ℝ≥0 → ℂ → ℂ) (u x : ℝ) : ℝ := (deriv (f u.toNNReal) x).re
def hR (f : ℝ≥0 → ℂ → ℂ) (u x : ℝ) : ℝ := (deriv (deriv (f u.toNNReal)) x).re
def jR (f : ℝ≥0 → ℂ → ℂ) (u x : ℝ) : ℝ := (deriv (deriv (deriv (f u.toNNReal))) x).re
def vR (a : Stage) (f : ℝ≥0 → ℂ → ℂ) (u x : ℝ) : ℝ :=
  (chartVelocity (f u.toNNReal) (a.W u.toNNReal) x).re

theorem endAt_eq {x t : ℝ} (ht : t ∈ Icc (0 : ℝ) S) :
    endAt a S x t = (flow a t.toNNReal x).re := by
  rw [endAt, min_eq_left (Real.toNNReal_le_iff_le_coe.2 ht.2)]

theorem clockAt_eq {t : ℝ} (ht : t ∈ Icc (0 : ℝ) S) : clockAt s S t = s t.toNNReal := by
  rw [clockAt, min_eq_left (Real.toNNReal_le_iff_le_coe.2 ht.2)]

theorem wall_signs (hN : N.valid) (hA : A.valid N) (hlr : Outside N l r) :
    A.wall l < 0 ∧ 0 < A.wall r := by
  have hm := hA.2.2.2.2.2.2.2.2.1
  have h0 := wall_origin hA
  have hv := hN.2.2.1
  have hv' := hN.2.1
  have m0 : (0 : ℝ) ∈ N.outer.flat := ⟨hv.1.le, hv.2.1.le⟩
  have hr : N.middle.r < N.outer.r := hN.2.2.2.2.2.1
  have hl : N.outer.l < N.middle.l := hN.2.2.2.2.1
  have l0 : l < 0 := hlr.1.2.trans hv'.1
  have r0 : 0 < r := hv'.2.1.trans hlr.2.1
  constructor
  · rw [← h0]
    exact hm ⟨hlr.1.1.le, l0.le.trans hv.2.1.le⟩ m0 l0
  · rw [← h0]
    exact hm m0 ⟨hv.1.le.trans r0.le, hlr.2.2.le⟩ r0

theorem hasDerivAt_prim {φ F : ℝ → ℝ} {T c : ℝ} (hφ : ContinuousOn φ (Icc 0 T))
    (hF : ∀ t ∈ Icc 0 T, F t = c + ∫ u in (0 : ℝ)..t, φ u) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt F (φ t) t := by
  have hmem : Icc 0 T ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have hint : IntervalIntegrable φ volume 0 t :=
    (hφ.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le
  have hmeas : StronglyMeasurableAtFilter φ (𝓝 t) volume :=
    hφ.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t
      |>.filter_mono (by rw [nhdsWithin_eq_nhds.2 hmem])
  refine ((intervalIntegral.integral_hasDerivAt_right hint hmeas
    (hφ.continuousAt hmem)).const_add c).congr_of_eventuallyEq ?_
  filter_upwards [hmem] with u hu using hF u hu

/-- The constant of a chart is at least one. -/
theorem one_le_K (C : ImageChart N A B l r K a b S s f) (hW : Continuous a.W) (hW0 : a.W 0 = 0)
    (hl : A.wall l < 0) (hr : 0 < A.wall r) : 1 ≤ K := by
  have h0 : (0 : ℝ≥0) ≤ S := bot_le
  have h1 := (end_facts hW hW0 hl.ne (C.ends l (Or.inl rfl)).1).2.1
  have h2 := (end_facts hW hW0 hr.ne' (C.ends r (Or.inr rfl)).1).2.1
  have hx : A.wall l ∈ seen A l r a 0 := by
    rw [seen, h1, h2]; exact ⟨le_rfl, by linarith⟩
  have h3 := C.bound 0 h0 _ hx
  have h4 := C.size.2 0 h0 _ hx
  have hK : 0 < K := lt_of_lt_of_le (abs_pos.2 hl.ne) h4
  have h5 : K⁻¹ ≤ K := h3.1.trans h3.2.1
  have h6 : K⁻¹ * K ≤ K * K := mul_le_mul_of_nonneg_right h5 hK.le
  rw [inv_mul_cancel₀ hK.ne'] at h6
  nlinarith

/-- Continuity on the seen region from continuity near each of its points. -/
theorem contOn_seen {G : ℝ≥0 → ℂ → ℂ} (h : ∀ t₀ ≤ S, ∃ (O : Set ℂ) (δ : ℝ), IsOpen O ∧ 0 < δ ∧
      (∀ x ∈ seen A l r a t₀, (x : ℂ) ∈ O) ∧
      ContinuousOn (fun p : ℝ≥0 × ℂ => G p.1 p.2) (nearT S t₀ δ ×ˢ O)) :
    ContinuousOn (fun p : ℝ × ℝ => (G p.1.toNNReal p.2).re)
      {p | p.1 ∈ Icc (0 : ℝ) S ∧ p.2 ∈ seen A l r a p.1.toNNReal} := by
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  have ht₀ : t.toNNReal ≤ S := Real.toNNReal_le_iff_le_coe.2 ht.2
  have htc : (t.toNNReal : ℝ) = t := Real.coe_toNNReal _ ht.1
  obtain ⟨O, δ, hO, hδ, hs, hc⟩ := h _ ht₀
  let Q : Set (ℝ × ℝ) := {q | q.1 ∈ Icc (0 : ℝ) S ∧ |q.1 - t| < δ ∧ (q.2 : ℂ) ∈ O}
  have hxO : ((x : ℝ) : ℂ) ∈ O := hs x hx
  have hm : MapsTo (fun q : ℝ × ℝ => (q.1.toNNReal, (q.2 : ℂ))) Q (nearT S t.toNNReal δ ×ˢ O) := by
    rintro ⟨u, y⟩ ⟨hu, hu', hy⟩
    refine ⟨⟨Real.toNNReal_le_iff_le_coe.2 hu.2, ?_⟩, hy⟩
    show |((u.toNNReal : ℝ≥0) : ℝ) - _| < δ
    rw [htc, Real.coe_toNNReal _ hu.1]
    exact hu'
  have hcont : Continuous (fun q : ℝ × ℝ => (q.1.toNNReal, (q.2 : ℂ))) := by fun_prop
  have hQ : (t, x) ∈ Q := ⟨ht, by simpa using hδ, hxO⟩
  have h1 : ContinuousWithinAt (fun q : ℝ × ℝ => (G q.1.toNNReal q.2).re) Q (t, x) :=
    Complex.continuous_re.continuousAt.comp_continuousWithinAt
      (((hc.comp hcont.continuousOn hm) (t, x) hQ))
  refine h1.mono_of_mem_nhdsWithin ?_
  have e1 : ∀ᶠ q : ℝ × ℝ in 𝓝 (t, x), |q.1 - t| < δ := by
    have : Continuous fun q : ℝ × ℝ => |q.1 - t| := by fun_prop
    exact this.continuousAt.eventually_lt continuousAt_const (by simpa using hδ)
  have e2 : ∀ᶠ q : ℝ × ℝ in 𝓝 (t, x), (q.2 : ℂ) ∈ O :=
    (hO.preimage (by fun_prop : Continuous fun q : ℝ × ℝ => (q.2 : ℂ))).mem_nhds hxO
  filter_upwards [mem_nhdsWithin_of_mem_nhds e1, mem_nhdsWithin_of_mem_nhds e2,
    self_mem_nhdsWithin] with q h1 h2 h3
  exact ⟨h3.1, h1, h2⟩

end IGBlueprint.Lib.N4_1Image
