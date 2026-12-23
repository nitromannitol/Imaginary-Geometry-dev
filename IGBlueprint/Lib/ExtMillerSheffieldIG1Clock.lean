import InteractingSLE.Spec.Sec5.Lemma57Visit
import InteractingSLE.Spec.Sec6.DrivingCriterion
import InteractingSLE.Spec.Sec7.SideHeightGeom
import InteractingSLE.Spec.Supplement.GW4TraverseTrace
import InteractingSLE.Foundations.Loewner.Capacity
import InteractingSLE.Frozen.Spec.IsComponentChart

/-!
# IG I, Proposition 7.30: the relative driver of a component is determined by the ambient driver

A counterflow trace `γ` and a component `C` with inverse chart `inv`. A *clock* `T` for a relative
trace `γ'` (`Clock`) is a continuous increasing change of time with `R(γ(T s)) = inv(R(γ' s))` at the
times `s` at which `γ'` is off the real line, and which starts no later than the first visit of `C`.

* `clock_unique`: two relative drivers with generating traces and clocks for the same ambient
  trace are equal, and so are their clocks. The two clocks have the same start, the traces are
  time changes of each other (off the line by the chart, everywhere by density), and the change of time is
  the identity since both are parametrized by half-plane capacity.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtMillerSheffieldIG1

open InteractingSLE

/-- A continuous driver from `0` with its generating trace on `[0, ∞)`. -/
def Traced (w : ℝ≥0 → ℝ) (γ : ℝ≥0 → ℂ) : Prop :=
  Continuous w ∧ w 0 = 0 ∧ IsGeneratingTrace w ⊤ γ

theorem Traced.continuous {w : ℝ≥0 → ℝ} {γ : ℝ≥0 → ℂ} (h : Traced w γ) : Continuous γ :=
  Theorem14.GW4Traverse.continuous_of_isGeneratingTrace_top h.2.2

/-- A generating trace is off the real line at times arbitrarily close after any time. -/
theorem Traced.exists_mem_H {w : ℝ≥0 → ℝ} {γ : ℝ≥0 → ℂ} (h : Traced w γ) {r t : ℝ≥0} (hrt : r < t) :
    ∃ v, r < v ∧ v < t ∧ γ v ∈ QuantumZipper.H := by
  obtain ⟨m, hrm, hmt⟩ := exists_between hrt
  obtain ⟨v, hrv, hvm, hv⟩ := Sec5.exists_mem_fwdHull_sdiff h.1 h.2.1 h.2.2 hrm
  exact ⟨v, hrv, hvm.trans_lt hmt, hv.1.1⟩

theorem Traced.dense {w : ℝ≥0 → ℝ} {γ : ℝ≥0 → ℂ} (h : Traced w γ) :
    Dense {s : ℝ≥0 | 0 < s ∧ γ s ∈ QuantumZipper.H} := by
  refine dense_of_exists_between fun a b hab => ?_
  obtain ⟨v, hav, hvb, hv⟩ := h.exists_mem_H hab
  exact ⟨v, ⟨zero_le.trans_lt hav, hv⟩, hav, hvb⟩

/-- A clock of a relative trace `γ'` in the component `C` with inverse chart `inv`. -/
def Clock (inv : ℂ → ℂ) (C : Set ℂ) (γ γ' : ℝ≥0 → ℂ) (T : ℝ≥0 → ℝ≥0) : Prop :=
  StrictMono T ∧ Continuous T ∧ (∀ t, t < T 0 → -(γ t)⁻¹ ∉ C) ∧
    ∀ s, 0 < s → γ' s ∈ QuantumZipper.H → -(γ (T s))⁻¹ = inv (-(γ' s)⁻¹)

/-- The part of a component chart used here. -/
structure ChartOn (fwd inv : ℂ → ℂ) (C : Set ℂ) : Prop where
  isOpen : IsOpen C
  subset : C ⊆ QuantumZipper.H
  cont : ContinuousOn fwd C
  mapsTo : MapsTo fwd C QuantumZipper.H
  mapsInv : MapsTo inv QuantumZipper.H C
  left : ∀ w ∈ QuantumZipper.H, fwd (inv w) = w

theorem negInv_mem_H {z : ℂ} (hz : z ∈ QuantumZipper.H) : -z⁻¹ ∈ QuantumZipper.H := Theorem14.GW4Traverse.negInv_mem_H' hz

theorem zero_notMem_H : (0 : ℂ) ∉ QuantumZipper.H := by simp [QuantumZipper.H]

theorem ne_zero_of_H {z : ℂ} (hz : z ∈ QuantumZipper.H) : z ≠ 0 := fun h => zero_notMem_H (h ▸ hz)

section

variable {fwd inv : ℂ → ℂ} {C : Set ℂ} {γ γ₁ γ₂ : ℝ≥0 → ℂ} {w₁ w₂ : ℝ≥0 → ℝ} {T₁ T₂ : ℝ≥0 → ℝ≥0}

theorem clock_start_le (hc : ChartOn fwd inv C) (h2 : Traced w₂ γ₂) (k1 : Clock inv C γ γ₁ T₁)
    (k2 : Clock inv C γ γ₂ T₂) : T₁ 0 ≤ T₂ 0 := by
  by_contra hlt
  replace hlt := not_le.1 hlt
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ≥0), T₂ s < T₁ 0 := k2.2.1.continuousAt.eventually (Iio_mem_nhds hlt)
  obtain ⟨u, hu, hsub⟩ := exists_Ico_subset_of_mem_nhds hev ⟨1, zero_lt_one⟩
  obtain ⟨v, hv0, hvu, hv⟩ := h2.exists_mem_H hu
  refine k1.2.2.1 (T₂ v) (hsub ⟨hv0.le, hvu⟩) ?_
  rw [k2.2.2.2 v hv0 hv]
  exact hc.mapsInv (negInv_mem_H hv)

/-- Off the real line the two relative traces agree at times with the same clock value. -/
theorem trace_eq_of_clock_eq (hc : ChartOn fwd inv C) (hγ : Continuous γ) (h2 : Traced w₂ γ₂)
    (k1 : Clock inv C γ γ₁ T₁) (k2 : Clock inv C γ γ₂ T₂) {s r : ℝ≥0} (hs : 0 < s)
    (hsH : γ₁ s ∈ QuantumZipper.H) (hr : T₂ r = T₁ s) : γ₁ s = γ₂ r := by
  have hq : -(γ (T₂ r))⁻¹ = inv (-(γ₁ s)⁻¹) := by rw [hr]; exact k1.2.2.2 s hs hsH
  have hqC : -(γ (T₂ r))⁻¹ ∈ C := hq ▸ hc.mapsInv (negInv_mem_H hsH)
  have hne : γ (T₂ r) ≠ 0 := fun h0 => by
    rw [h0, inv_zero, neg_zero] at hqC
    exact zero_notMem_H (hc.subset hqC)
  have hg : ContinuousAt (fun u => -(γ (T₂ u))⁻¹) r :=
    ((hγ.comp k2.2.1).continuousAt.inv₀ hne).neg
  have hf : fwd (-(γ (T₂ r))⁻¹) = -(γ₁ s)⁻¹ := by rw [hq]; exact hc.left _ (negInv_mem_H hsH)
  have hfg : ContinuousAt (fun u => -(fwd (-(γ (T₂ u))⁻¹))⁻¹) r := by
    have h1 : ContinuousAt (fun u => fwd (-(γ (T₂ u))⁻¹)) r :=
      ContinuousAt.comp (f := fun u => -(γ (T₂ u))⁻¹) (g := fwd)
        ((hc.cont _ hqC).continuousAt (hc.isOpen.mem_nhds hqC)) hg
    refine (h1.inv₀ ?_).neg
    rw [hf]
    exact ne_zero_of_H (negInv_mem_H hsH)
  have hfr : ∃ᶠ u in 𝓝 r, γ₂ u = -(fwd (-(γ (T₂ u))⁻¹))⁻¹ := by
    have hd : ∃ᶠ u in 𝓝 r, 0 < u ∧ γ₂ u ∈ QuantumZipper.H := mem_closure_iff_frequently.1 (h2.dense r)
    refine hd.mono fun u hu => ?_
    rw [k2.2.2.2 u hu.1 hu.2, hc.left _ (negInv_mem_H hu.2), inv_neg, inv_inv, neg_neg]
  have e := tendsto_nhds_unique_of_frequently_eq h2.continuous.continuousAt.tendsto
    hfg.tendsto hfr
  rw [e]
  show _ = -(fwd (-(γ (T₂ r))⁻¹))⁻¹
  rw [hf, inv_neg, inv_inv, neg_neg]

/-- Uniqueness when every value of the first clock is a value of the second one. -/
theorem clock_unique_of_subset (hc : ChartOn fwd inv C) (hγ : Continuous γ) (h1 : Traced w₁ γ₁)
    (h2 : Traced w₂ γ₂) (k1 : Clock inv C γ γ₁ T₁) (k2 : Clock inv C γ γ₂ T₂) (h0 : T₁ 0 = T₂ 0)
    (hsub : ∀ s, ∃ r, T₂ r = T₁ s) : w₁ = w₂ ∧ T₁ = T₂ := by
  choose σ hσ using hsub
  have hσm : StrictMono σ := fun a b hab => k2.1.lt_iff_lt.1 (by rw [hσ, hσ]; exact k1.1 hab)
  have hσ0 : σ 0 = 0 := k2.1.injective (by rw [hσ, h0])
  have hemb : IsEmbedding T₂ := k2.1.isEmbedding_of_ordConnected
    (isPreconnected_range k2.2.1).ordConnected
  have hσc : Continuous σ := by
    rw [hemb.continuous_iff]
    exact k1.2.1.congr fun s => (hσ s).symm
  have heq : ∀ s, γ₁ s = γ₂ (σ s) := by
    have hcl : IsClosed {s | γ₁ s = γ₂ (σ s)} :=
      isClosed_eq h1.continuous (h2.continuous.comp hσc)
    have hsub : {s : ℝ≥0 | 0 < s ∧ γ₁ s ∈ QuantumZipper.H} ⊆ {s | γ₁ s = γ₂ (σ s)} := fun s hs =>
      trace_eq_of_clock_eq hc hγ h2 k1 k2 hs.1 hs.2 (hσ s)
    intro s
    exact hcl.closure_subset_iff.2 hsub (h1.dense s)
  have himg : ∀ s, γ₁ '' Icc 0 s = γ₂ '' Icc 0 (σ s) := fun s => by
    have hI : σ '' Icc 0 s = Icc 0 (σ s) := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨u, hu, rfl⟩
        exact ⟨zero_le, hσm.monotone hu.2⟩
      · have := intermediate_value_Icc (zero_le (a := s)) hσc.continuousOn
        rwa [hσ0] at this
    rw [← hI, image_image]
    exact image_congr fun u _ => heq u
  have hW1 : Continuous fun u : ℝ => w₁ u.toNNReal := h1.1.comp continuous_real_toNNReal
  have hW2 : Continuous fun u : ℝ => w₂ u.toNNReal := h2.1.comp continuous_real_toNNReal
  have hW10 : (fun u : ℝ => w₁ u.toNNReal) 0 = 0 := by simp [h1.2.1]
  have hW20 : (fun u : ℝ => w₂ u.toNNReal) 0 = 0 := by simp [h2.2.1]
  have hhull : ∀ s : ℝ≥0, QuantumZipper.fwdHull (fun u : ℝ => w₁ u.toNNReal) s =
      QuantumZipper.fwdHull (fun u : ℝ => w₂ u.toNNReal) (σ s) := fun s => by
    rw [Sec7.SideHeight.fwdHull_eq_fillH_of_isGeneratingTrace h1.2.2 ENNReal.coe_lt_top,
      Sec7.SideHeight.fwdHull_eq_fillH_of_isGeneratingTrace h2.2.2 ENNReal.coe_lt_top, himg]
  have hid : ∀ s, σ s = s := fun s => by
    have e := congrArg HPHull.hcap (show (⟨_, isHPHull_fwdHull hW1 s.2⟩ : HPHull) =
      ⟨_, isHPHull_fwdHull hW2 (σ s).2⟩ from Subtype.ext (hhull s))
    have e1 := hcap_fwdHull hW1 hW10 s.2
    have e2 := hcap_fwdHull hW2 hW20 (σ s).2
    have e3 : 2 * (s : ℝ) = 2 * (σ s : ℝ) := e1.symm.trans (e.trans e2)
    exact Subtype.ext (show ((σ s : ℝ≥0) : ℝ) = s by linarith)
  refine ⟨funext fun s => ?_, funext fun s => by rw [← hσ s, hid]⟩
  have hE := Sec6.eqOn_of_fwdHull_eq hW1 hW2 hW10 hW20 s.2 (fun u hu => by
    have := hhull u.toNNReal
    rw [hid, Real.coe_toNNReal _ hu.1] at this
    exact this) ⟨s.2, le_rfl⟩
  have hE' : w₁ (s : ℝ).toNNReal = w₂ (s : ℝ).toNNReal := hE
  rwa [Real.toNNReal_coe] at hE'

/-- **The relative driver and its clock are determined by the ambient trace.** -/
theorem clock_unique (hc : ChartOn fwd inv C) (hγ : Continuous γ) (h1 : Traced w₁ γ₁)
    (h2 : Traced w₂ γ₂) (k1 : Clock inv C γ γ₁ T₁) (k2 : Clock inv C γ γ₂ T₂) :
    w₁ = w₂ ∧ T₁ = T₂ := by
  have h0 : T₁ 0 = T₂ 0 := le_antisymm (clock_start_le hc h2 k1 k2) (clock_start_le hc h1 k2 k1)
  by_cases hA : ∀ s, ∃ r, T₂ r = T₁ s
  · exact clock_unique_of_subset hc hγ h1 h2 k1 k2 h0 hA
  · push Not at hA
    obtain ⟨s, hs⟩ := hA
    have hlt : ∀ r, T₂ r < T₁ s := by
      intro r
      by_contra hle
      replace hle := not_lt.1 hle
      obtain ⟨u, -, hu⟩ := intermediate_value_Icc (zero_le (a := r)) k2.2.1.continuousOn
        ⟨h0 ▸ k1.1.monotone (zero_le (a := s)), hle⟩
      exact hs u hu
    have hB : ∀ r, ∃ u, T₁ u = T₂ r := fun r => by
      obtain ⟨u, -, hu⟩ := intermediate_value_Icc (zero_le (a := s)) k1.2.1.continuousOn
        ⟨h0.symm ▸ k2.1.monotone (zero_le (a := r)), (hlt r).le⟩
      exact ⟨u, hu⟩
    have := clock_unique_of_subset hc hγ h2 h1 k2 k1 h0.symm hB
    exact ⟨this.1.symm, this.2.symm⟩

end

end IGBlueprint.Lib.ExtMillerSheffieldIG1
