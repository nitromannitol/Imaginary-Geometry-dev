import IGBlueprint.Lib.N11_1FinStpAgn

/-! # Node 11.1, `Step`: the part `Tied`

The history of the first curve up to the landing gives its trace, hence the trace of the second curve. A simple curve
in the capacity parametrization, and its driver, are determined by the trace. -/

set_option autoImplicit false
noncomputable section

open Set Metric Filter Topology Complex
open scoped NNReal ENNReal
open InteractingSLE hiding isMapOut_mapOut
open InteractingSLE.ConformalImage InteractingSLE.Sec7
open QuantumZipper (H Hbar fwdHull)
open IGBlueprint.Lib.N4_1Chain

namespace IGBlueprint.Lib.N11_1FinStpLeg

open IGBlueprint.Lib.N11_1FinDefs IGBlueprint.Lib.N11_1FinOne IGBlueprint.Lib.N11_1FinStpBase
open IGBlueprint.Lib.N11_1FinStpHull IGBlueprint.Lib.N11_1FinStpDefs IGBlueprint.Lib.N11_1FinStpHit

variable {k : ℝ} {w w' : Word} {b b₁ : Stage}

theorem contD (h : Nice k w b) : Continuous b.toDrive.realDriver := h.contW.comp continuous_real_toNNReal

theorem zeroD (h : Nice k w b) : b.toDrive.realDriver 0 = 0 := by
  show b.W (0 : ℝ).toNNReal = 0
  rw [Real.toNNReal_zero]; exact h.gen.1.2.1

theorem hull_at (h : Nice k w b) {t : ℝ≥0} (ht0 : 0 < t) (ht : (t : ℝ≥0∞) ≤ b.life) :
    fwdHull b.toDrive.realDriver t = fillH (b.track t) :=
  trace_hull h.contW h.gen.1.2.1 h.cont h.generated ht le_rfl (Or.inr ht0)

/-- The same trace is reached at the same time. -/
theorem time_eq (h : Nice k w b) (h₁ : Nice k w' b₁) {σ σ₁ : ℝ≥0} (h0 : 0 < σ) (h0' : 0 < σ₁)
    (hl : (σ : ℝ≥0∞) ≤ b.life) (hl' : (σ₁ : ℝ≥0∞) ≤ b₁.life) (he : b.track σ = b₁.track σ₁) : σ = σ₁ := by
  have h1 := hcapSet_fwdHull (contD h) (zeroD h) σ.coe_nonneg
  have h2 := hcapSet_fwdHull (contD h₁) (zeroD h₁) σ₁.coe_nonneg
  rw [hull_at h h0 hl, he, ← hull_at h₁ h0' hl', h2] at h1
  have : (σ₁ : ℝ) = σ := by linarith
  exact_mod_cast this.symm

/-- **A simple curve and its driver are determined by the trace.** -/
theorem same_of_track (h : Nice k w b) (h₁ : Nice k w' b₁) {σ : ℝ≥0} (hl : (σ : ℝ≥0∞) < b.life)
    (hl' : (σ : ℝ≥0∞) < b₁.life) (he : b.track σ = b₁.track σ) : SameTo σ b b₁ := by
  have hlt : ∀ u ∈ Icc 0 σ, (u : ℝ≥0∞) < b.life := fun u hu => lt_of_le_of_lt (by exact_mod_cast hu.2) hl
  have hlt' : ∀ u ∈ Icc 0 σ, (u : ℝ≥0∞) < b₁.life := fun u hu => lt_of_le_of_lt (by exact_mod_cast hu.2) hl'
  have h1 : ∀ u ∈ Icc 0 σ, ∃ v ∈ Icc 0 σ, b₁.η v = b.η u := fun u hu => by
    have : b.η u ∈ b₁.track σ := he ▸ ⟨u, hu, rfl⟩
    exact this
  choose! φ hφ hφe using h1
  have hc : ContinuousOn φ (Icc 0 σ) :=
    cont_lift (isCompact_Icc (a := 0) (b := σ)) h₁.cont.continuousOn (h₁.inj.mono hlt') hφ
      (h.cont.continuousOn.congr hφe)
  have hi : InjOn φ (Icc 0 σ) := fun u hu v hv e =>
    h.inj (hlt u hu) (hlt v hv) (by rw [← hφe u hu, ← hφe v hv, e])
  have hz : (0 : ℝ≥0) ∈ Icc 0 σ := ⟨le_rfl, zero_le⟩
  have h0 : φ 0 = 0 := h₁.inj (hlt' _ (hφ 0 hz)) (hlt' 0 hz) (by rw [hφe 0 hz, h.zero, h₁.zero])
  have hm : StrictMonoOn φ (Icc 0 σ) := by
    rcases hc.strictMonoOn_of_injOn_Icc' zero_le hi with hh | hh
    · exact hh
    · intro u hu v hv huv
      have h3 := hh hz hv (lt_of_le_of_lt zero_le huv)
      rw [h0] at h3
      exact absurd h3 (not_lt.2 zero_le)
  -- the traces at the corresponding times agree
  have htr : ∀ u ∈ Icc 0 σ, b.track u = b₁.track (φ u) := fun u hu => by
    have hsub : Icc 0 u ⊆ Icc 0 σ := Icc_subset_Icc_right hu.2
    have h4 : φ '' Icc 0 u = Icc 0 (φ u) := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        exact ⟨zero_le, hm.monotoneOn (hsub hv) hu hv.2⟩
      · have := intermediate_value_Icc (zero_le : (0 : ℝ≥0) ≤ u) (hc.mono hsub)
        rwa [h0] at this
    unfold Stage.track
    rw [← h4, image_image]
    exact image_congr fun v hv => (hφe v (hsub hv)).symm
  have hφu : ∀ u ∈ Icc 0 σ, φ u = u := fun u hu => by
    rcases eq_or_ne u 0 with rfl | hu0
    · exact h0
    have hu0' : 0 < u := pos_iff_ne_zero.2 hu0
    have h5 : 0 < φ u := by have := hm hz hu hu0'; rwa [h0] at this
    exact (time_eq h h₁ hu0' h5 (hlt u hu).le (hlt' _ (hφ u hu)).le (htr u hu)).symm
  have hh : ∀ u ∈ Icc (0 : ℝ) σ, fwdHull b.toDrive.realDriver u = fwdHull b₁.toDrive.realDriver u := fun u hu => by
    lift u to ℝ≥0 using hu.1
    have hu' : u ∈ Icc 0 σ := ⟨zero_le, by exact_mod_cast hu.2⟩
    rcases eq_or_ne u 0 with rfl | hu0
    · rw [NNReal.coe_zero, QuantumZipper.RS.fwdHull_zero_eq_empty (contD h), QuantumZipper.RS.fwdHull_zero_eq_empty (contD h₁)]
    have hu0' : 0 < u := pos_iff_ne_zero.2 hu0
    rw [hull_at h hu0' (hlt u hu').le, hull_at h₁ hu0' (hlt' u hu').le, htr u hu', hφu u hu']
  have h6 := Sec6.eqOn_of_fwdHull_eq (contD h) (contD h₁) (zeroD h) (zeroD h₁) σ.coe_nonneg hh
  intro u hu
  have := h6 (⟨u.coe_nonneg, by exact_mod_cast hu⟩ : (u : ℝ) ∈ Icc (0 : ℝ) σ)
  simpa [Drive.realDriver] using this

/-- **(C) The history of one curve up to the landing determines the history of the other.** -/
theorem tied : Tied := by
  intro k s _ hs a b a₁ b₁ τ σ σ₁ x x₁ ha hb ha₁ hb₁ hm hm₁ h
  obtain ⟨l, r, hC⟩ := exists_ctx hs ha hb hm
  obtain ⟨l', r', hC'⟩ := exists_ctx hs ha₁ hb₁ hm₁
  have het : a.track τ = a₁.track τ := image_congr fun u hu =>
    eta_eq ha.gen ha₁.gen h hm.one.lt.le hm₁.one.lt.le hu.2
  have hP : tr s a τ = tr s a₁ τ := by unfold tr; rw [het]
  have he : b.track σ = b₁.track σ₁ := (hC.tr true).symm.trans ((congrArg _ hP).trans (hC'.tr true))
  obtain rfl := time_eq hb hb₁ hm.two.pos hm₁.two.pos hm.two.lt.le hm₁.two.lt.le he
  exact ⟨rfl, same_of_track hb hb₁ hm.two.lt hm₁.two.lt he⟩

end IGBlueprint.Lib.N11_1FinStpLeg
