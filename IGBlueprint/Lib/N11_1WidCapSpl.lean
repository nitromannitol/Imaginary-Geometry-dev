import IGBlueprint.Lib.N11_1FinCapSpl
import IGBlueprint.Lib.N11_1WidCapCut

/-! # Node 11.1 for wider gates, `CapDensity`: the remainder of a test on the common side

Two domains `D₀`, `D₁` have the same common side `U` and the same gates `F`. The remainder of a test in `U`
after tests in the observed parts of the gates is the same in both domains (`exists_rem`), and the pairing
with a harmonic function which vanishes at the boundary goes to zero (`rem_func`). -/

set_option autoImplicit false

set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory
open Filter
open Topology
open Set
open TopologicalSpace
open Function
open InnerProductSpace
open LQGMetric
open QuantumZipper
open QuantumZipper.K3
open InteractingSLE (upperHalfPlaneOpens)
open QuantumZipper.Thm11Asm (covVec)
open InteractingSLE.LocalSets
open IGBlueprint.Lib.N11_1FinCov hiding exists_unif exists_uniform slope_int volume_box_ccells
open IGBlueprint.Lib.Wid.N11_1FinCov
open scoped RealInnerProductSpace ENNReal

namespace IGBlueprint.Lib.Wid.N11_1FinCap

open IGBlueprint.Lib.N11_1FinCap

variable [Tall]

variable {n : ℕ} {U D D₀ D₁ : Set ℂ} {F : ℂ → ℂ}

/-- The region of the tests. -/
abbrev Rr (n : ℕ) (U : Set ℂ) (F : ℂ → ℂ) : Set ℂ := Rg n U F (31 / 10)

/-- The observed parts in the plane. -/
abbrev Vs (n : ℕ) (F : ℂ → ℂ) : Set ℂ := F '' box (sl n) 0 Hh

theorem Vs_sub : Vs n F ⊆ Rr n U F := fun _ hz =>
  Or.inr (image_mono (box_mono ((sl_sub n).trans (cells_mono n (by norm_num))) 0 Hh) hz)

theorem exists_rem (H₀ : Shape n U F D₀) (H₁ : Shape n U F D₁) (hD₀ : D₀ ⊆ H) (hD₁ : D₁ ⊆ H)
    (φ : TestOn upperHalfPlaneOpens) (hφ : tsupport φ ⊆ U) :
    ∃ r r₁ ψ k, Spl D₀ D₁ (Vs n F) (Rr n U F) φ r r₁ ψ k := by
  obtain ⟨La, θa, ha, ha1⟩ := exists_hcut' (p := 14 / 10) (q := 16 / 10) (by norm_num) (by norm_num)
    (by norm_num) n
  obtain ⟨Lb, θb, hb, hb1⟩ := exists_hcut' (p := 18 / 10) (q := 2) (by norm_num) (by norm_num)
    (by norm_num) n
  obtain ⟨Lc, θc, hc, hc1⟩ := exists_hcut' (p := 31 / 10) (q := 33 / 10) (by norm_num) (by norm_num)
    (by norm_num) n
  have hwid : ∀ {q : ℝ} {θ : ℝ → ℝ} {L p : ℝ}, HCut (cells n 4) (ccells n q) θ L → 0 < p →
      (∀ x ∈ cells n p, θ x = 1) → 0 < q → q < 4 → ∃ C, Cut D₀ D₀ (ch n U F θ) C := by
    intro q θ L p h hp h1 hq hq4
    have hk := H₀.cut h hp h1 hq hq4 le_rfl
    refine ⟨_, hk.le, hk.diff, fun f hf => zeroSpace_mono (H₀.Rg_sub le_rfl) (hk.mem f hf),
      fun z hz h' => absurd hz h', hk.nonneg, fun f hf => ?_⟩
    have h2 := hk.bound f hf
    refine le_trans (le_of_eq ?_) h2
    have hWm := (H₀.open_Rg (a := 4) le_rfl).measurableSet
    rw [← inter_eq_self_of_subset_left (H₀.Rg_sub (a := 4) le_rfl), ← setLIntegral_indicator hWm]
    refine setLIntegral_congr_fun H₀.openD.measurableSet fun z hz => ?_
    by_cases hzW : z ∈ Rg n U F 4
    · rw [indicator_of_mem hzW]
    · rw [indicator_of_notMem hzW]
      rw [hk.off z hz hzW]
      simp
  obtain ⟨Ca, ka⟩ := hwid ha (by norm_num) ha1 (by norm_num) (by norm_num)
  obtain ⟨Cb, kb⟩ := hwid hb (by norm_num) hb1 (by norm_num) (by norm_num)
  have hW : (7 / 2 : ℝ) ≤ 4 := by norm_num
  refine exists_spl H₀.openD hD₀ H₁.openD hD₁ (H₀.open_Rg (by norm_num)) (H₀.Rg_sub (by norm_num))
    (H₁.Rg_sub (by norm_num)) (H₀.open_img (isOpen_sl n) ((sl_sub n).trans (cells_mono n (by norm_num))))
    Vs_sub ka kb (fun z hz => H₀.ch_smooth ha (by norm_num) ha1 hz)
    (fun z hz => H₀.ch_smooth hb (by norm_num) hb1 hz)
    (fun f hf => H₀.ch_diff ha hb (by norm_num) (by norm_num) ha1 hb1 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hf)
    (fun z hz => H₀.ch_sep ha (by norm_num) (by norm_num) (by norm_num) hb1 hz)
    (H₀.cut ha (by norm_num) ha1 (by norm_num) (by norm_num) (by norm_num)).mem
    (H₀.open_Rg hW) (H₀.Rg_sub hW) (H₁.Rg_sub hW)
    (H₁.cut hc (by norm_num) hc1 (by norm_num) (by norm_num) hW)
    (fun z hz => (H₀.ch_one' (by norm_num) (by norm_num) hc1 hz).eq_of_nhds) φ
    (hφ.trans subset_union_left) fun z hz => ch_U (hφ (subset_tsupport _ hz))

/-- A harmonic function on the common side and the gates which vanishes at the boundary. -/
structure Dies (n : ℕ) (U : Set ℂ) (F : ℂ → ℂ) (d : ℂ → ℝ) : Prop where
  harm : HarmonicOnNhd d (Rg n U F 4)
  lim : ∀ u : Ultrafilter ℂ, Rg n U F (34 / 10) ∈ u → (∃ z ∈ Rg n U F 4, (u : Filter ℂ) ≤ 𝓝 z) ∨
    Tendsto d u (𝓝 0)

theorem Shape.closed_Rg (H₀ : Shape n U F D₀) {q : ℝ} (hq : 0 < q) (hq4 : q < 4) {z : ℂ} (hz : z ∈ D₀)
    (h : z ∉ U ∪ F '' box (ccells n q) 0 Hh) : ∀ᶠ v in 𝓝 z, v ∉ U ∪ F '' box (ccells n q) 0 Hh := by
  have hU : z ∉ U := fun h' => h (Or.inl h')
  have hF : z ∉ F '' box (ccells n q) 0 Hh := fun h' => h (Or.inr h')
  have hzU : z ∉ closure U := fun hcl => by
    obtain ⟨ξ, hξ, rfl, i, hi⟩ := H₀.bd z hz hcl hU
    exact hF ⟨ξ, ⟨mem_ccells.2 ⟨i, by rw [hi]; simpa using hq.le⟩, hξ.2⟩, rfl⟩
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hzU,
    H₀.gated.closed_image H₀.openD (isCompact_ccells n q) (ccells_sub n hq4) hz hF] with v h1 h2
  rintro (h3 | h3)
  · exact h1 (subset_closure h3)
  · exact h2 h3

theorem Dies.compact {d : ℂ → ℝ} (hd : Dies n U F d) (H₀ : Shape n U F D₀) {ε : ℝ} (hε : 0 < ε) :
    IsCompact {z | z ∈ U ∪ F '' box (ccells n (33 / 10)) 0 Hh ∧ ε ≤ |d z|} := by
  rw [isCompact_iff_ultrafilter_le_nhds]
  intro u hu
  have hK := le_principal_iff.1 hu
  have h1 : U ∪ F '' box (ccells n (33 / 10)) 0 Hh ⊆ Rg n U F (34 / 10) :=
    union_subset_union_right _ (image_mono (box_mono (ccells_sub n (by norm_num)) 0 Hh))
  rcases hd.lim u (mem_of_superset hK fun z hz => h1 hz.1) with ⟨z, hz, hl⟩ | h
  · refine ⟨z, ⟨?_, ?_⟩, hl⟩
    · by_contra hcon
      have h2 := H₀.closed_Rg (by norm_num) (by norm_num) (H₀.Rg_sub le_rfl hz) hcon
      obtain ⟨v, h3, h4⟩ := (Filter.Eventually.and (hl h2 : ∀ᶠ v in (u : Filter ℂ), _) hK).exists
      exact h3 h4.1
    · have hc : Tendsto (fun z => |d z|) u (𝓝 |d z|) :=
        ((HarmonicAt.analyticAt (hd.harm z hz)).continuousAt.abs.tendsto).mono_left hl
      exact ge_of_tendsto hc (mem_of_superset hK fun z hz => hz.2)
  · have h2 := h.abs
    rw [abs_zero] at h2
    obtain ⟨v, h3, h4⟩ := ((h2.eventually (gt_mem_nhds hε)).and hK).exists
    exact absurd h4.2 (not_le.2 h3)

/-- **The remainder does not see a harmonic function which vanishes at the boundary.** -/
theorem rem_func (H₀ : Shape n U F D₀) (hD₀ : D₀ ⊆ H) {d : ℂ → ℝ} (hd : Dies n U F d)
    {φ : TestOn upperHalfPlaneOpens} (hφ : tsupport φ ⊆ U) {r : GradSpace D₀} {r₁ : GradSpace D₁}
    {ψ : ℕ → TestOn upperHalfPlaneOpens} {k : ℕ → ℂ → ℝ}
    (h : Spl D₀ D₁ (Vs n F) (Rr n U F) φ r r₁ ψ k) :
    Tendsto (fun m => ∫ z, d z * (φ - ψ m) z) atTop (𝓝 0) := by
  obtain ⟨Lc, θc, hc, hc1⟩ := exists_hcut' (p := 31 / 10) (q := 33 / 10) (by norm_num) (by norm_num)
    (by norm_num) n
  have hRo : IsOpen (Rr n U F) := H₀.open_Rg (by norm_num)
  have hR4 : Rr n U F ⊆ Rg n U F 4 :=
    union_subset_union_right _ (image_mono (box_mono (cells_mono n (by norm_num)) 0 Hh))
  have h4o := H₀.open_Rg (a := 4) le_rfl
  have h4D := H₀.Rg_sub (a := 4) le_rfl
  have hdc : ∀ z ∈ Rg n U F 4, ContinuousAt d z := fun z hz =>
    (HarmonicAt.analyticAt (hd.harm z hz)).continuousAt
  have hKs : ∀ ε : ℝ, {z | z ∈ U ∪ F '' box (ccells n (33 / 10)) 0 Hh ∧ ε ≤ |d z|} ⊆ Rg n U F 4 :=
    fun ε z hz => hz.1.imp_right (image_mono (box_mono (ccells_sub n (by norm_num)) 0 Hh) ·)
  obtain ⟨M, hM⟩ := (hd.compact H₀ one_pos).exists_bound_of_continuousOn fun z hz =>
    (hdc z (hKs 1 hz)).continuousWithinAt
  have hsm := fun z (hz : z ∈ Rg n U F 4) => H₀.ch_smooth hc (by norm_num) hc1 (h4D hz)
  have hb := func_bound H₀.openD hD₀ h4D h4o hsm hd.harm
    ((H₀.ch_int hc (by norm_num) hc1 (by norm_num)).mono_set h4D) (M := max M 1) (fun z hz h0 => by
      by_contra hcon
      push Not at hcon
      have h1 := max_lt_iff.1 hcon
      by_cases h2 : z ∈ U ∪ F '' box (ccells n (33 / 10)) 0 Hh
      · have := hM z ⟨h2, h1.2.le⟩
        rw [Real.norm_eq_abs] at this
        linarith [h1.1]
      · have h3 : ch n U F θc =ᶠ[𝓝 z] fun _ => 0 := H₀.ch_zero hc (by norm_num) (h4D hz)
          (fun h' => h2 (Or.inl h')) fun h' => h2 (Or.inr h')
        exact h0 (by rw [h3.fderiv_eq]; simp))
    (fun ε hε => ⟨_, hd.compact H₀ hε, hKs ε, fun z hz hzK => by
      by_cases h2 : z ∈ U ∪ F '' box (ccells n (33 / 10)) 0 Hh
      · refine Or.inr (le_of_lt (not_le.1 fun h' => hzK ⟨h2, h'⟩))
      · exact Or.inl (H₀.ch_zero hc (by norm_num) (h4D hz) (fun h' => h2 (Or.inl h'))
          fun h' => h2 (Or.inr h')).eq_of_nhds⟩)
  have hi : ∀ ρ : TestOn upperHalfPlaneOpens, tsupport ρ ⊆ Rr n U F → Integrable fun z => d z * ρ z :=
    fun ρ hρ => by
      refine Continuous.integrable_of_hasCompactSupport (continuous_iff_continuousAt.2 fun z => ?_)
        ρ.hasCompactSupport.mul_left
      by_cases hz : z ∈ tsupport ρ
      · exact (hdc z (hR4 (hρ hz))).mul ρ.contDiff.continuous.continuousAt
      · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with w hw
        rw [hw, Pi.zero_apply, mul_zero]
  refine h.func (ℓ := fun ρ => ∫ z, d z * ρ z) (hφ.trans subset_union_left) Vs_sub hRo
    (H₀.Rg_sub (by norm_num)) H₀.openD hD₀ (fun ρ ρ' h1 h2 => ?_)
    (fun ρ hρ => hb ρ (hρ.trans hR4) fun z hz =>
      (H₀.ch_one' (by norm_num) (by norm_num) hc1 (hρ (subset_tsupport _ hz))).eq_of_nhds)
    fun g hg => ?_
  · rw [← integral_sub (hi ρ h1) (hi ρ' h2)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show d z * (ρ z - ρ' z) = _
    ring
  · have h5 : Rr n U F ⊆ H := (H₀.Rg_sub (by norm_num)).trans hD₀
    rw [coe_lapTest (U := ⟨Rr n U F, hRo⟩) h5]
    exact HarmLoc.integral_mul_cmTest_of_harmonic hRo (fun z hz => hd.harm z (hR4 hz)) _ hg.2.2

end IGBlueprint.Lib.Wid.N11_1FinCap
