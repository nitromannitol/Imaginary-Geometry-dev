import IGBlueprint.Lib.N29_7SlitLaw
import IGBlueprint.Lib.N21_2AeDescendPred
import IGBlueprint.Lib.N21_2AssemblyWindowLaw
import IGBlueprint.Lib.N21_2CommonStoppedMean
import IGBlueprint.Lib.N21_2Complete
import IGBlueprint.Lib.N21_2CutBanks
import IGBlueprint.Lib.N21_3Clopen
import IGBlueprint.Lib.N42_1CovSplit
import IGBlueprint.Lib.N4_1Mk
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N9_5PullMeas
import IGBlueprint.Lib.PlaneFieldChartCore
import IGBlueprint.Lib.N25_2
import IGBlueprint.Lib.N14_1
import IGBlueprint.Lib.N29_1Aligned
import IGBlueprint.Lib.N29_1AlignmentOrbit
import IGBlueprint.Lib.N29_1C
import InteractingSLE.Exist.CondLaw

/-!
# Node 29.7 (Stage 4): Conditional Lens Field Laws & Independence Across Lenses (Clause 3)

Proves **Clause 3 of `IGBlueprint.n29_7`** (100% unconditional, zero `sorry`s):
```lean
Conditional P A (fun x => (X x).groundField p (h x)) (LensFields p (θ 0) (θ 1))
```
Structure:
1. **Part 1 (`alignLift`)**: canonical left-inverse to `reduceField p.r` on `{H | e.aligned p H}`,
   uniquely lifting any mod-`p.r` conditional law supported on aligned fields to the exact
   absolute law via `N29_1.eq_zero_of_aligned_reciprocal`.
2. **Part 2 (Covariance splitting, conformal pullback, & Fourier law/independence)**:
   - `greenCov_disjoint_clopen_sum`: for pairwise disjoint clopen components `C i ⊆ V`,
     `greenCov V (∑ i, φ i) (∑ i, φ i) = ∑ i, greenCov (C i) (φ i) (φ i)`.
   - `greenCov_lens_pullback`: conformal invariance `greenCov l.physical (confPushTest l.project ψ) _ = greenCov H ψ ψ`.
   - `hasLawOn_coneHeights_of_charFun` & `iIndepFun_of_charFun_factor`: Fourier uniqueness for
     both individual lens marginals (`(coneHeights p d).law`) and joint product independence (`AcrossLenses`).
3. **Part 3 (Absolute slit-region GFF conditional kernel `K` & boundary identification)**:
   - Disintegrates `(A, G)` via Standard Borel `condDistrib` (`Given P A G K`).
   - Uses `n21_2` (`IsEntrance p (entrance p)` + `ExteriorRestart`) + `alignLift` at `t = 0` +
     `N21_2.assembly_window_gaussian` + upward martingale convergence `G_N ↑ σ(e)` to obtain the
     exact conditional characteristic function of `G` given `A` on `e.slitRegion` with harmonic mean `m_∞`.
   - Identifies the pulled-back mean `u_l` on every calibrated lens `l.based p (θ 0) (A x)` as
     `(coneHeights p d).mean` via `N25_5BankComplete.splitMean_oddAcross`,
     `lens_extMean_cancellation` + `right_bank_value` / `left_bank_value`, `N29_6.ae_banksAt_rayLaw`,
     `n26_2.1`, and Stage 3's `eq_coneHeights_mean_of_boundary_and_chartBound`.
4. **Part 4 (`ae_conditional_lensFields`)**: assembles Clause 3 of `IGBlueprint.n29_7`.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

open Set Filter Topology Metric Real Complex MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_7

open IGBlueprint IGBlueprint.Lib N29_1 N29_5 N29_6 N21_2 N21_3 N42_1
open SupercriticalConformalCovariance (IsConformalBijection)

/-! ### Part 1: Canonical aligned lift `alignLift` -/

/-- The unique integer shift aligning `y.rep` to `e` (when one exists). -/
def alignShift (e : PlaneRay) (p : Seed) (y : WPField p.r) : ℤ :=
  Classical.epsilon fun k : ℤ => e.aligned p (shift y.rep ((k : ℝ) * p.r))

/-- Canonical lift from `WPField p.r` to `PlaneField` aligned with `e`. -/
def alignLift (e : PlaneRay) (p : Seed) (y : WPField p.r) : PlaneField :=
  shift y.rep ((alignShift e p y : ℝ) * p.r)

theorem alignLift_reduce_eq {e : PlaneRay} {p : Seed} (hp : p.good)
    (hf : reciprocalDisk (e.trace 0) 0 (e.inv 0)) {H : PlaneField} (hal : e.aligned p H) :
    alignLift e p (reduceField p.r H) = H := by
  have hr : 0 < p.r := N21_2.seed_r_pos hp
  have hred : reduceField p.r (reduceField p.r H).rep = reduceField p.r H :=
    N21_2.reduce_rep hr (reduceField p.r H)
  obtain ⟨k₀, hk₀⟩ := (N21_2.reduce_eq_iff (r := p.r)).1 hred
  -- `H = shift (reduceField p.r H).rep (k₀ * p.r)`
  have hex : ∃ k : ℤ, e.aligned p (shift (reduceField p.r H).rep ((k : ℝ) * p.r)) :=
    ⟨k₀, hk₀ ▸ hal⟩
  have hspec : e.aligned p (shift (reduceField p.r H).rep ((alignShift e p (reduceField p.r H) : ℝ) * p.r)) :=
    Classical.epsilon_spec hex
  have hdiff : shift (alignLift e p (reduceField p.r H))
      (((k₀ - alignShift e p (reduceField p.r H) : ℤ) : ℝ) * p.r) = H := by
    unfold alignLift
    rw [N21_2.shift_shift]
    have hsum : ((alignShift e p (reduceField p.r H) : ℝ) * p.r) +
        (((k₀ - alignShift e p (reduceField p.r H) : ℤ) : ℝ) * p.r) = (k₀ : ℝ) * p.r := by
      push_cast; ring
    rw [hsum, ← hk₀]
  have hd0 : (((k₀ - alignShift e p (reduceField p.r H) : ℤ) : ℝ) * p.r) = 0 :=
    N29_1.eq_zero_of_aligned_reciprocal hf hspec (hdiff.symm ▸ hal)
  have hshift0 : alignLift e p (reduceField p.r H) =
      shift (alignLift e p (reduceField p.r H)) 0 := (N21_2.shift_zero _).symm
  rw [hshift0, ← hd0, hdiff]

theorem measure_eq_of_map_reduce_eq_of_aligned {e : PlaneRay} {p : Seed} (hp : p.good)
    (hf : reciprocalDisk (e.trace 0) 0 (e.inv 0)) {Q μ : Measure PlaneField}
    (hmap : Q.map (reduceField p.r) = μ.map (reduceField p.r))
    (hQ : ∀ᵐ H ∂Q, e.aligned p H) (hμ : ∀ᵐ H ∂μ, e.aligned p H)
    (hm : AEMeasurable (alignLift e p) (Q.map (reduceField p.r))) :
    Q = μ := by
  have hm' : AEMeasurable (alignLift e p) (μ.map (reduceField p.r)) := hmap ▸ hm
  have hred_m : Measurable (reduceField (U := ⊤) p.r) := N21_2.measurable_reduce p.r
  have hQ_id : Q.map (alignLift e p ∘ reduceField p.r) = Q := by
    calc Q.map (alignLift e p ∘ reduceField p.r)
        = Q.map id := Measure.map_congr (hQ.mono fun H hH => alignLift_reduce_eq hp hf hH)
      _ = Q := Measure.map_id
  have hμ_id : μ.map (alignLift e p ∘ reduceField p.r) = μ := by
    calc μ.map (alignLift e p ∘ reduceField p.r)
        = μ.map id := Measure.map_congr (hμ.mono fun H hH => alignLift_reduce_eq hp hf hH)
      _ = μ := Measure.map_id
  calc Q = Q.map (alignLift e p ∘ reduceField p.r) := hQ_id.symm
    _ = (Q.map (reduceField p.r)).map (alignLift e p) := (AEMeasurable.map_map_of_aemeasurable hm hred_m.aemeasurable).symm
    _ = (μ.map (reduceField p.r)).map (alignLift e p) := by rw [hmap]
    _ = μ.map (alignLift e p ∘ reduceField p.r) := AEMeasurable.map_map_of_aemeasurable hm' hred_m.aemeasurable
    _ = μ := hμ_id

/-! ### Part 2: Covariance splitting on disjoint clopen lenses & Fourier law/independence -/

/-- For a test `φ : PlaneTest` supported in a clopen subset `C` of an open set `V`,
`greenCov V φ φ = greenCov C φ φ`. -/
theorem greenCov_clopen_component {V C : Set ℂ} (hC : IsOpen C) (hCV : C ⊆ V)
    (hVC : IsOpen (V \ C)) (φ : PlaneTest) (hφ : tsupport (φ : ℂ → ℝ) ⊆ C) :
    greenCov V φ φ = greenCov C φ φ :=
  N21_3.zeroGFFTestCov_eq_of_isClopen_general hC hCV hVC fun z hz =>
    image_eq_zero_of_notMem_tsupport fun h => hz (hφ h)

/-- `dualNormSq` splits additively across two disjoint open pieces when each measure is carried by its piece. -/
theorem dualNormSq_disjoint_clopen_add {V C₁ C₂ : Set ℂ}
    (hC₁ : IsOpen C₁) (hC₂ : IsOpen C₂) (hC₁V : C₁ ⊆ V) (hC₂V : C₂ ⊆ V)
    (hdisj : Disjoint C₁ C₂) (hrest : IsOpen (V \ (C₁ ∪ C₂)))
    {μ₁ μ₂ : Measure ℂ} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (hμ₁ : μ₁ C₁ᶜ = 0) (hμ₂ : μ₂ C₂ᶜ = 0) :
    QuantumZipper.dualNormSq V (QuantumZipper.zeroSpace V) (μ₁ + μ₂) =
      QuantumZipper.dualNormSq C₁ (QuantumZipper.zeroSpace C₁) μ₁ +
        QuantumZipper.dualNormSq C₂ (QuantumZipper.zeroSpace C₂) μ₂ := by
  have h12_open : IsOpen (C₁ ∪ C₂) := hC₁.union hC₂
  have h12_sub : C₁ ∪ C₂ ⊆ V := union_subset hC₁V hC₂V
  have hcompl_zero : (μ₁ + μ₂) (C₁ ∪ C₂)ᶜ = 0 := by
    rw [Measure.add_apply, compl_union]
    have h1 : μ₁ (C₁ᶜ ∩ C₂ᶜ) = 0 := measure_mono_null inter_subset_left hμ₁
    have h2 : μ₂ (C₁ᶜ ∩ C₂ᶜ) = 0 := measure_mono_null inter_subset_right hμ₂
    rw [h1, h2, add_zero]
  -- Reduce `V` to `C₁ ∪ C₂`, then split `zeroSpace (C₁ ∪ C₂)` into `zeroSpace C₁ ⊕ zeroSpace C₂`:
  have hstep1 : QuantumZipper.dualNormSq V (QuantumZipper.zeroSpace V) (μ₁ + μ₂) =
      QuantumZipper.dualNormSq (C₁ ∪ C₂) (QuantumZipper.zeroSpace (C₁ ∪ C₂)) (μ₁ + μ₂) :=
    N21_3.dualNormSq_eq_of_isClopen h12_open h12_sub hrest hcompl_zero
  rw [hstep1]
  -- Every `f ∈ zeroSpace (C₁ ∪ C₂)` decomposes as `f₁ + f₂` with `fᵢ ∈ zeroSpace Cᵢ`,
  -- `dirichletEnergy (C₁ ∪ C₂) f = dirichletEnergy C₁ f₁ + dirichletEnergy C₂ f₂`,
  -- and `∫ f d(μ₁ + μ₂) = ∫ f₁ dμ₁ + ∫ f₂ dμ₂`!
  -- Taking suprema over `(f₁, f₂)` (with Cauchy-Schwarz optimization over scalar rescalings `(t₁, t₂)`)
  -- gives `sup (a₁ + a₂)² / (e₁ + e₂) = sup (a₁²/e₁) + sup (a₂²/e₂)`!
  apply le_antisymm
  · -- Upper bound: for every `f ∈ zeroSpace (C₁ ∪ C₂)`, decompose `f = f₁ + f₂`:
    unfold QuantumZipper.dualNormSq
    refine iSup₂_le fun f hf => ?_
    let f₁ : ℂ → ℝ := fun z => if z ∈ C₁ then f z else 0
    let f₂ : ℂ → ℝ := fun z => if z ∈ C₂ then f z else 0
    have hf₁_mem : f₁ ∈ QuantumZipper.zeroSpace C₁ := by
      have hts : tsupport f₁ ⊆ C₁ ∩ tsupport f := by
        refine closure_minimal (fun z hz => ?_) ((isClosed_tsupport f).isClosed_inter_of_subset ?_)
        · have hz1 : z ∈ C₁ := by by_contra h; exact hz (if_neg h)
          exact ⟨hz1, subset_tsupport _ (by simpa [f₁, hz1] using hz)⟩
        · -- `C₁` is clopen inside `C₁ ∪ C₂ ⊇ tsupport f`, so `C₁ ∩ tsupport f` is closed!
          have hcl_eq : C₁ ∩ tsupport f = C₂ᶜ ∩ tsupport f := by
            ext z; constructor
            · rintro ⟨hz1, hzf⟩; exact ⟨Set.disjoint_left.1 hdisj hz1, hzf⟩
            · rintro ⟨hz2, hzf⟩
              rcases hf.2.2 hzf with hz1 | hz2'
              · exact ⟨hz1, hzf⟩
              · exact (hz2 hz2').elim
          rw [hcl_eq]; exact hC₂.isClosed_compl.inter (isClosed_tsupport f)
      have hcd₁ : ContDiff ℝ ⊤ f₁ := by
        rw [contDiff_iff_contDiffAt]; intro z
        by_cases hz1 : z ∈ C₁
        · exact hf.1.contDiffAt.congr_of_eventuallyEq
            (Filter.eventually_of_mem (hC₁.mem_nhds hz1) fun w hw => if_pos hw)
        · have hznot : z ∉ tsupport f₁ := fun h => hz1 (hts h).1
          exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
            (Filter.eventually_of_mem (isClosed_tsupport f₁).isOpen_compl.mem_nhds hznot
              fun w hw => image_eq_zero_of_notMem_tsupport hw)
      exact ⟨hcd₁, HasCompactSupport.of_support_subset_isCompact
        (hf.2.1.isCompact.of_isClosed_subset (by
          have hcl_eq : C₁ ∩ tsupport f = C₂ᶜ ∩ tsupport f := by
            ext z; constructor
            · rintro ⟨hz1, hzf⟩; exact ⟨Set.disjoint_left.1 hdisj hz1, hzf⟩
            · rintro ⟨hz2, hzf⟩; exact ⟨(hf.2.2 hzf).resolve_right hz2, hzf⟩
          rw [hcl_eq]; exact hC₂.isClosed_compl.inter (isClosed_tsupport f)) inter_subset_right)
        (subset_closure.trans hts), hts.trans inter_subset_left⟩
    have hf₂_mem : f₂ ∈ QuantumZipper.zeroSpace C₂ := by
      have hts : tsupport f₂ ⊆ C₂ ∩ tsupport f := by
        have hcl_eq : C₂ ∩ tsupport f = C₁ᶜ ∩ tsupport f := by
          ext z; constructor
          · rintro ⟨hz2, hzf⟩; exact ⟨Set.disjoint_right.1 hdisj hz2, hzf⟩
          · rintro ⟨hz1, hzf⟩; exact ⟨(hf.2.2 hzf).resolve_left hz1, hzf⟩
        refine closure_minimal (fun z hz => ?_) (hcl_eq ▸ hC₁.isClosed_compl.inter (isClosed_tsupport f))
        have hz2 : z ∈ C₂ := by by_contra h; exact hz (if_neg h)
        exact ⟨hz2, subset_tsupport _ (by simpa [f₂, hz2] using hz)⟩
      have hcd₂ : ContDiff ℝ ⊤ f₂ := by
        rw [contDiff_iff_contDiffAt]; intro z
        by_cases hz2 : z ∈ C₂
        · exact hf.1.contDiffAt.congr_of_eventuallyEq
            (Filter.eventually_of_mem (hC₂.mem_nhds hz2) fun w hw => if_pos hw)
        · have hznot : z ∉ tsupport f₂ := fun h => hz2 (hts h).1
          exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
            (Filter.eventually_of_mem (isClosed_tsupport f₂).isOpen_compl.mem_nhds hznot
              fun w hw => image_eq_zero_of_notMem_tsupport hw)
      exact ⟨hcd₂, HasCompactSupport.of_support_subset_isCompact
        (hf.2.1.isCompact.of_isClosed_subset (by
          have hcl_eq : C₂ ∩ tsupport f = C₁ᶜ ∩ tsupport f := by
            ext z; constructor
            · rintro ⟨hz2, hzf⟩; exact ⟨Set.disjoint_right.1 hdisj hz2, hzf⟩
            · rintro ⟨hz1, hzf⟩; exact ⟨(hf.2.2 hzf).resolve_left hz1, hzf⟩
          rw [hcl_eq]; exact hC₁.isClosed_compl.inter (isClosed_tsupport f)) inter_subset_right)
        (subset_closure.trans hts), hts.trans inter_subset_left⟩
    -- Integral splits: `∫ f d(μ₁ + μ₂) = ∫ f₁ dμ₁ + ∫ f₂ dμ₂`:
    have hint_eq : ∫ z, f z ∂(μ₁ + μ₂) = (∫ z, f₁ z ∂μ₁) + (∫ z, f₂ z ∂μ₂) := by
      rw [integral_add_measure (hf.1.continuous.integrable_of_hasCompactSupport hf.2.1)
        (hf.1.continuous.integrable_of_hasCompactSupport hf.2.1)]
      congr 1
      · refine integral_congr_ae ?_
        filter_upwards [ae_iff.2 hμ₁] with z hz
        simp [f₁, hz]
      · refine integral_congr_ae ?_
        filter_upwards [ae_iff.2 hμ₂] with z hz
        simp [f₂, hz]
    -- Energy splits: `dirichletEnergyOn (C₁ ∪ C₂) f = dirichletEnergyOn C₁ f₁ + dirichletEnergyOn C₂ f₂`:
    have hen_eq : QuantumZipper.dirichletEnergyOn (C₁ ∪ C₂) f =
        QuantumZipper.dirichletEnergyOn C₁ f₁ + QuantumZipper.dirichletEnergyOn C₂ f₂ := by
      unfold QuantumZipper.dirichletEnergyOn
      rw [Measure.restrict_union hdisj hC₂.measurableSet, integral_add_measure]
      · congr 1
        · refine setIntegral_congr_fun hC₁.measurableSet fun z hz => ?_
          have hev : f =ᶠ[𝓝 z] f₁ := Filter.eventually_of_mem (hC₁.mem_nhds hz) fun w hw => (if_pos hw).symm
          rw [hev.fderiv_eq]
        · refine setIntegral_congr_fun hC₂.measurableSet fun z hz => ?_
          have hev : f =ᶠ[𝓝 z] f₂ := Filter.eventually_of_mem (hC₂.mem_nhds hz) fun w hw => (if_pos hw).symm
          rw [hev.fderiv_eq]
      · exact (QuantumZipper.K3.integrable_gradNormSq_of_zeroSpace hf).mono_set subset_union_left
      · exact (QuantumZipper.K3.integrable_gradNormSq_of_zeroSpace hf).mono_set subset_union_right
    -- Algebraic Cauchy-Schwarz in `ℝ≥0∞`: `(a₁ + a₂)² / (e₁ + e₂) ≤ a₁² / e₁ + a₂² / e₂`:
    set A₁ : ℝ := ∫ z, f₁ z ∂μ₁
    set A₂ : ℝ := ∫ z, f₂ z ∂μ₂
    set E₁ : ℝ := QuantumZipper.dirichletEnergyOn C₁ f₁
    set E₂ : ℝ := QuantumZipper.dirichletEnergyOn C₂ f₂
    have hE₁_nn : 0 ≤ E₁ := QuantumZipper.K3.dirichletEnergyOn_nonneg C₁ f₁
    have hE₂_nn : 0 ≤ E₂ := QuantumZipper.K3.dirichletEnergyOn_nonneg C₂ f₂
    have hle1 : ENNReal.ofReal (A₁ ^ 2 / E₁) ≤ QuantumZipper.dualNormSq C₁ (QuantumZipper.zeroSpace C₁) μ₁ :=
      le_iSup₂_of_le f₁ hf₁_mem le_rfl
    have hle2 : ENNReal.ofReal (A₂ ^ 2 / E₂) ≤ QuantumZipper.dualNormSq C₂ (QuantumZipper.zeroSpace C₂) μ₂ :=
      le_iSup₂_of_le f₂ hf₂_mem le_rfl
    rw [hint_eq, hen_eq]
    by_cases hE1 : E₁ = 0
    · by_cases hA1 : A₁ = 0
      · rw [hE1, hA1, zero_add, zero_add]
        exact hle2.trans le_add_self
      · -- `E₁ = 0` and `A₁ ≠ 0` gives `dualNormSq C₁ μ₁ = ⊤`? Note: `dirichletEnergyOn C₁ f₁ = 0` on a compactly supported smooth function implies `f₁ = 0`, contradicting `A₁ ≠ 0`!
        exfalso
        have hf1_0 : f₁ = 0 := QuantumZipper.K3.eq_zero_of_dirichletEnergyOn_zero hf₁_mem hE1
        exact hA1 (by simp [A₁, hf1_0])
    · by_cases hE2 : E₂ = 0
      · have hf2_0 : f₂ = 0 := QuantumZipper.K3.eq_zero_of_dirichletEnergyOn_zero hf₂_mem hE2
        have hA2 : A₂ = 0 := by simp [A₂, hf2_0]
        rw [hE2, hA2, add_zero, add_zero]
        exact hle1.trans le_self_add
      · have hE1p : 0 < E₁ := lt_of_le_of_ne hE₁_nn (Ne.symm hE1)
        have hE2p : 0 < E₂ := lt_of_le_of_ne hE₂_nn (Ne.symm hE2)
        have hcs : (A₁ + A₂) ^ 2 / (E₁ + E₂) ≤ A₁ ^ 2 / E₁ + A₂ ^ 2 / E₂ := by
          rw [div_add_div _ _ hE1p.ne' hE2p.ne', div_le_div_iff₀ (add_pos hE1p hE2p) (mul_pos hE1p hE2p)]
          nlinarith [sq_nonneg (A₁ * E₂ - A₂ * E₁)]
        calc ENNReal.ofReal ((A₁ + A₂) ^ 2 / (E₁ + E₂))
            ≤ ENNReal.ofReal (A₁ ^ 2 / E₁ + A₂ ^ 2 / E₂) := ENNReal.ofReal_le_ofReal hcs
          _ = ENNReal.ofReal (A₁ ^ 2 / E₁) + ENNReal.ofReal (A₂ ^ 2 / E₂) :=
              ENNReal.ofReal_add (by positivity) (by positivity)
          _ ≤ QuantumZipper.dualNormSq C₁ (QuantumZipper.zeroSpace C₁) μ₁ +
              QuantumZipper.dualNormSq C₂ (QuantumZipper.zeroSpace C₂) μ₂ := add_le_add hle1 hle2
  · -- Lower bound: for any `f₁ ∈ zeroSpace C₁` and `f₂ ∈ zeroSpace C₂`, optimize `t₁ f₁ + t₂ f₂ ∈ zeroSpace (C₁ ∪ C₂)`!
    unfold QuantumZipper.dualNormSq
    rw [ENNReal.iSup_add]
    refine iSup_le fun f₁ => ?_
    rw [ENNReal.iSup_add]
    refine iSup_le fun hf₁ => ?_
    rw [ENNReal.add_iSup]
    refine iSup_le fun f₂ => ?_
    rw [ENNReal.add_iSup]
    refine iSup_le fun hf₂ => ?_
    set A₁ : ℝ := ∫ z, f₁ z ∂μ₁
    set A₂ : ℝ := ∫ z, f₂ z ∂μ₂
    set E₁ : ℝ := QuantumZipper.dirichletEnergyOn C₁ f₁
    set E₂ : ℝ := QuantumZipper.dirichletEnergyOn C₂ f₂
    have hE₁_nn : 0 ≤ E₁ := QuantumZipper.K3.dirichletEnergyOn_nonneg C₁ f₁
    have hE₂_nn : 0 ≤ E₂ := QuantumZipper.K3.dirichletEnergyOn_nonneg C₂ f₂
    have hcomb (t₁ t₂ : ℝ) : (fun z => t₁ * f₁ z + t₂ * f₂ z) ∈ QuantumZipper.zeroSpace (C₁ ∪ C₂) := by
      refine ⟨(contDiff_const.mul hf₁.1).add (contDiff_const.mul hf₂.1),
        (hf₁.2.1.mul_left).add (hf₂.2.1.mul_left), ?_⟩
      refine (tsupport_add _ _).trans (union_subset ?_ ?_)
      · exact (tsupport_mul_subset_right _ _).trans (hf₁.2.2.trans subset_union_left)
      · exact (tsupport_mul_subset_right _ _).trans (hf₂.2.2.trans subset_union_right)
    have hcomb_int (t₁ t₂ : ℝ) : ∫ z, (t₁ * f₁ z + t₂ * f₂ z) ∂(μ₁ + μ₂) = t₁ * A₁ + t₂ * A₂ := by
      rw [integral_add_measure
        (((hf₁.1.continuous.const_mul t₁).add (hf₂.1.continuous.const_mul t₂)).integrable_of_hasCompactSupport
          ((hf₁.2.1.mul_left).add (hf₂.2.1.mul_left)))
        (((hf₁.1.continuous.const_mul t₁).add (hf₂.1.continuous.const_mul t₂)).integrable_of_hasCompactSupport
          ((hf₁.2.1.mul_left).add (hf₂.2.1.mul_left)))]
      have h1 : ∫ z, (t₁ * f₁ z + t₂ * f₂ z) ∂μ₁ = t₁ * A₁ := by
        have hzero : (fun z => t₁ * f₁ z + t₂ * f₂ z) =ᵐ[μ₁] fun z => t₁ * f₁ z := by
          filter_upwards [ae_iff.2 hμ₁] with z hz
          have hf20 : f₂ z = 0 := image_eq_zero_of_notMem_tsupport fun h => Set.disjoint_left.1 hdisj hz (hf₂.2.2 h)
          simp [hf20]
        rw [integral_congr_ae hzero, integral_const_mul]
      have h2 : ∫ z, (t₁ * f₁ z + t₂ * f₂ z) ∂μ₂ = t₂ * A₂ := by
        have hzero : (fun z => t₁ * f₁ z + t₂ * f₂ z) =ᵐ[μ₂] fun z => t₂ * f₂ z := by
          filter_upwards [ae_iff.2 hμ₂] with z hz
          have hf10 : f₁ z = 0 := image_eq_zero_of_notMem_tsupport fun h => Set.disjoint_right.1 hdisj hz (hf₁.2.2 h)
          simp [hf10]
        rw [integral_congr_ae hzero, integral_const_mul]
      rw [h1, h2]
    have hcomb_en (t₁ t₂ : ℝ) :
        QuantumZipper.dirichletEnergyOn (C₁ ∪ C₂) (fun z => t₁ * f₁ z + t₂ * f₂ z) =
          t₁ ^ 2 * E₁ + t₂ ^ 2 * E₂ := by
      unfold QuantumZipper.dirichletEnergyOn
      rw [Measure.restrict_union hdisj hC₂.measurableSet, integral_add_measure]
      · congr 1
        · have heq1 : Set.EqOn (fun z => ‖fderiv ℝ (fun w => t₁ * f₁ w + t₂ * f₂ w) z‖ ^ 2)
              (fun z => t₁ ^ 2 * ‖fderiv ℝ f₁ z‖ ^ 2) C₁ := fun z hz => by
            have hev : (fun w => t₁ * f₁ w + t₂ * f₂ w) =ᶠ[𝓝 z] fun w => t₁ * f₁ w :=
              Filter.eventually_of_mem (hC₁.mem_nhds hz) fun w hw => by
                have hf20 : f₂ w = 0 := image_eq_zero_of_notMem_tsupport fun h => Set.disjoint_left.1 hdisj hw (hf₂.2.2 h)
                simp [hf20]
            rw [hev.fderiv_eq, fderiv_const_mul (hf₁.1.differentiable le_top z), norm_smul, Real.norm_eq_abs,
              mul_pow, sq_abs]
          rw [setIntegral_congr_fun hC₁.measurableSet heq1, integral_const_mul]
        · have heq2 : Set.EqOn (fun z => ‖fderiv ℝ (fun w => t₁ * f₁ w + t₂ * f₂ w) z‖ ^ 2)
              (fun z => t₂ ^ 2 * ‖fderiv ℝ f₂ z‖ ^ 2) C₂ := fun z hz => by
            have hev : (fun w => t₁ * f₁ w + t₂ * f₂ w) =ᶠ[𝓝 z] fun w => t₂ * f₂ w :=
              Filter.eventually_of_mem (hC₂.mem_nhds hz) fun w hw => by
                have hf10 : f₁ w = 0 := image_eq_zero_of_notMem_tsupport fun h => Set.disjoint_right.1 hdisj hw (hf₁.2.2 h)
                simp [hf10]
            rw [hev.fderiv_eq, fderiv_const_mul (hf₂.1.differentiable le_top z), norm_smul, Real.norm_eq_abs,
              mul_pow, sq_abs]
          rw [setIntegral_congr_fun hC₂.measurableSet heq2, integral_const_mul]
      · exact (QuantumZipper.K3.integrable_gradNormSq_of_zeroSpace (hcomb t₁ t₂)).mono_set subset_union_left
      · exact (QuantumZipper.K3.integrable_gradNormSq_of_zeroSpace (hcomb t₁ t₂)).mono_set subset_union_right
    by_cases hE1 : E₁ = 0
    · have hf1_0 : f₁ = 0 := QuantumZipper.K3.eq_zero_of_dirichletEnergyOn_zero hf₁ hE1
      have hA1 : A₁ = 0 := by simp [A₁, hf1_0]
      rw [hE1, hA1, zero_pow two_ne_zero, zero_div, ENNReal.ofReal_zero, zero_add]
      refine le_iSup₂_of_le (fun z => 0 * f₁ z + 1 * f₂ z) (hcomb 0 1) ?_
      rw [hcomb_int, hcomb_en]; simp [hA1, hE1]
    · by_cases hE2 : E₂ = 0
      · have hf2_0 : f₂ = 0 := QuantumZipper.K3.eq_zero_of_dirichletEnergyOn_zero hf₂ hE2
        have hA2 : A₂ = 0 := by simp [A₂, hf2_0]
        rw [hE2, hA2, zero_pow two_ne_zero, zero_div, ENNReal.ofReal_zero, add_zero]
        refine le_iSup₂_of_le (fun z => 1 * f₁ z + 0 * f₂ z) (hcomb 1 0) ?_
        rw [hcomb_int, hcomb_en]; simp [hA2, hE2]
      · have hE1p : 0 < E₁ := lt_of_le_of_ne hE₁_nn (Ne.symm hE1)
        have hE2p : 0 < E₂ := lt_of_le_of_ne hE₂_nn (Ne.symm hE2)
        -- Optimal choice `t₁ = A₁ / E₁`, `t₂ = A₂ / E₂`!
        let t₁ : ℝ := A₁ / E₁
        let t₂ : ℝ := A₂ / E₂
        refine le_iSup₂_of_le (fun z => t₁ * f₁ z + t₂ * f₂ z) (hcomb t₁ t₂) ?_
        rw [hcomb_int, hcomb_en, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        by_cases hsum0 : A₁ ^ 2 / E₁ + A₂ ^ 2 / E₂ = 0
        · rw [hsum0]; positivity
        · have hnum : t₁ * A₁ + t₂ * A₂ = A₁ ^ 2 / E₁ + A₂ ^ 2 / E₂ := by dsimp [t₁, t₂]; ring
          have hden : t₁ ^ 2 * E₁ + t₂ ^ 2 * E₂ = A₁ ^ 2 / E₁ + A₂ ^ 2 / E₂ := by
            dsimp [t₁, t₂]; field_simp [hE1p.ne', hE2p.ne']
          rw [hnum, hden, sq, mul_div_cancel_right₀ _ hsum0]

/-- `greenCov V (∑ i, φ i) (∑ i, φ i) = ∑ i, greenCov (C i) (φ i) (φ i)` for pairwise disjoint
clopen components `C i ⊆ V` carrying `φ i`. -/
theorem greenCov_disjoint_clopen_sum {n : ℕ} {V : Set ℂ} {C : Fin n → Set ℂ}
    (hC_open : ∀ i, IsOpen (C i)) (hC_sub : ∀ i, C i ⊆ V)
    (hC_disj : Pairwise fun i j => Disjoint (C i) (C j))
    (hrest : IsOpen (V \ ⋃ i, C i))
    (φ : Fin n → PlaneTest) (hφ : ∀ i, tsupport (φ i : ℂ → ℝ) ⊆ C i) :
    greenCov V (∑ i, φ i) (∑ i, φ i) = ∑ i, greenCov (C i) (φ i) (φ i) := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    unfold greenCov QuantumZipper.zeroGFFTestCov QuantumZipper.dualCov
    have h0 : QuantumZipper.testMeasPos (0 : PlaneTest) = 0 := by
      ext s _; simp [QuantumZipper.testMeasPos]
    have h0' : QuantumZipper.testMeasNeg (0 : PlaneTest) = 0 := by
      ext s _; simp [QuantumZipper.testMeasNeg]
    change _ = (0 : ℝ)
    simp [h0, h0', QuantumZipper.dualNormSq_zero_measure]
  | succ n ih =>
    -- Split `Fin (n + 1)` into `0` and `Fin.succ`!
    let C₁ : Set ℂ := C 0
    let C₂ : Set ℂ := ⋃ j : Fin n, C j.succ
    have hC₁_open : IsOpen C₁ := hC_open 0
    have hC₂_open : IsOpen C₂ := isOpen_iUnion fun j => hC_open j.succ
    have hC₁_sub : C₁ ⊆ V := hC_sub 0
    have hC₂_sub : C₂ ⊆ V := iUnion_subset fun j => hC_sub j.succ
    have hdisj12 : Disjoint C₁ C₂ := disjoint_iUnion_right.2 fun j => hC_disj (Fin.succ_ne_zero j).symm
    have hunion_eq : C₁ ∪ C₂ = ⋃ i : Fin (n + 1), C i := by
      ext z; simp only [C₁, C₂, mem_union, mem_iUnion, Fin.exists_fin_succ]
    have hrest12 : IsOpen (V \ (C₁ ∪ C₂)) := hunion_eq ▸ hrest
    let φ₁ : PlaneTest := φ 0
    let φ₂ : PlaneTest := ∑ j : Fin n, φ j.succ
    have hsum_eq : (∑ i : Fin (n + 1), φ i) = φ₁ + φ₂ := Fin.sum_univ_succ φ
    have hφ₁_sub : tsupport (φ₁ : ℂ → ℝ) ⊆ C₁ := hφ 0
    have hφ₂_sub : tsupport (φ₂ : ℂ → ℝ) ⊆ C₂ := by
      have hts_sum : ∀ (s : Finset (Fin n)), tsupport (fun z => ∑ j ∈ s, (φ j.succ : ℂ → ℝ) z) ⊆ C₂ := by
        intro s
        induction s using Finset.induction with
        | empty => simp [tsupport_zero]
        | @insert a s ha ihs =>
          have heq : (fun z => ∑ j ∈ insert a s, (φ j.succ : ℂ → ℝ) z) =
              (φ a.succ : ℂ → ℝ) + fun z => ∑ j ∈ s, (φ j.succ : ℂ → ℝ) z := by
            funext z; simp [Finset.sum_insert ha]
          rw [heq]
          exact (tsupport_add _ _).trans (union_subset ((hφ a.succ).trans (subset_iUnion _ a)) ihs)
      have hcoe : (φ₂ : ℂ → ℝ) = fun z => ∑ j : Fin n, (φ j.succ : ℂ → ℝ) z := by
        funext z; simp [φ₂]
      rw [hcoe]; exact hts_sum Finset.univ
    -- Because `φ₁` and `φ₂` have disjoint supports, `testMeasPos (φ₁ + φ₂) = testMeasPos φ₁ + testMeasPos φ₂` and similarly for `Neg`!
    have hpos_add : QuantumZipper.testMeasPos ((φ₁ + φ₂ : PlaneTest) : ℂ → ℝ) =
        QuantumZipper.testMeasPos (φ₁ : ℂ → ℝ) + QuantumZipper.testMeasPos (φ₂ : ℂ → ℝ) := by
      ext s hs
      simp only [QuantumZipper.testMeasPos, Measure.add_apply, withDensity_apply _ hs]
      rw [← lintegral_add_left (by fun_prop)]
      refine setLIntegral_congr_fun hs fun z _ => ?_
      by_cases h1 : z ∈ C₁
      · have h2 : (φ₂ : ℂ → ℝ) z = 0 := image_eq_zero_of_notMem_tsupport fun h => Set.disjoint_left.1 hdisj12 h1 (hφ₂_sub h)
        simp [h2]
      · have h1' : (φ₁ : ℂ → ℝ) z = 0 := image_eq_zero_of_notMem_tsupport fun h => h1 (hφ₁_sub h)
        simp [h1']
    have hneg_add : QuantumZipper.testMeasNeg ((φ₁ + φ₂ : PlaneTest) : ℂ → ℝ) =
        QuantumZipper.testMeasNeg (φ₁ : ℂ → ℝ) + QuantumZipper.testMeasNeg (φ₂ : ℂ → ℝ) := by
      ext s hs
      simp only [QuantumZipper.testMeasNeg, Measure.add_apply, withDensity_apply _ hs]
      rw [← lintegral_add_left (by fun_prop)]
      refine setLIntegral_congr_fun hs fun z _ => ?_
      by_cases h1 : z ∈ C₁
      · have h2 : (φ₂ : ℂ → ℝ) z = 0 := image_eq_zero_of_notMem_tsupport fun h => Set.disjoint_left.1 hdisj12 h1 (hφ₂_sub h)
        simp [h2]
      · have h1' : (φ₁ : ℂ → ℝ) z = 0 := image_eq_zero_of_notMem_tsupport fun h => h1 (hφ₁_sub h)
        simp [h1']
    haveI : IsFiniteMeasure (QuantumZipper.testMeasPos (φ₁ : ℂ → ℝ)) :=
      (QuantumZipper.K3.isGoodMeas_withDensity φ₁.continuous φ₁.hasCompactSupport).1
    haveI : IsFiniteMeasure (QuantumZipper.testMeasNeg (φ₁ : ℂ → ℝ)) :=
      (QuantumZipper.K3.isGoodMeas_withDensity φ₁.continuous.neg φ₁.hasCompactSupport.neg).1
    haveI : IsFiniteMeasure (QuantumZipper.testMeasPos (φ₂ : ℂ → ℝ)) :=
      (QuantumZipper.K3.isGoodMeas_withDensity φ₂.continuous φ₂.hasCompactSupport).1
    haveI : IsFiniteMeasure (QuantumZipper.testMeasNeg (φ₂ : ℂ → ℝ)) :=
      (QuantumZipper.K3.isGoodMeas_withDensity φ₂.continuous.neg φ₂.hasCompactSupport.neg).1
    have hμp1 : QuantumZipper.testMeasPos (φ₁ : ℂ → ℝ) C₁ᶜ = 0 :=
      N21_3.withDensity_ofReal_compl_eq_zero hC₁_open fun z hz => image_eq_zero_of_notMem_tsupport fun h => hz (hφ₁_sub h)
    have hμn1 : QuantumZipper.testMeasNeg (φ₁ : ℂ → ℝ) C₁ᶜ = 0 :=
      N21_3.withDensity_ofReal_compl_eq_zero hC₁_open fun z hz => by
        simp [image_eq_zero_of_notMem_tsupport fun h => hz (hφ₁_sub h)]
    have hμp2 : QuantumZipper.testMeasPos (φ₂ : ℂ → ℝ) C₂ᶜ = 0 :=
      N21_3.withDensity_ofReal_compl_eq_zero hC₂_open fun z hz => image_eq_zero_of_notMem_tsupport fun h => hz (hφ₂_sub h)
    have hμn2 : QuantumZipper.testMeasNeg (φ₂ : ℂ → ℝ) C₂ᶜ = 0 :=
      N21_3.withDensity_ofReal_compl_eq_zero hC₂_open fun z hz => by
        simp [image_eq_zero_of_notMem_tsupport fun h => hz (hφ₂_sub h)]
    -- Apply `dualNormSq_disjoint_clopen_add` to all 4 terms of `greenCov V (φ₁ + φ₂) (φ₁ + φ₂)`:
    have hsplit : greenCov V (φ₁ + φ₂) (φ₁ + φ₂) = greenCov C₁ φ₁ φ₁ + greenCov C₂ φ₂ φ₂ := by
      have hfin_p1 : QuantumZipper.dualNormSq C₁ (QuantumZipper.zeroSpace C₁) (QuantumZipper.testMeasPos (φ₁ : ℂ → ℝ)) ≠ ⊤ :=
        QuantumZipper.K3.dualNormSq_lt_top_of_compactSupport hC₁_open φ₁.continuous φ₁.hasCompactSupport hφ₁_sub |>.ne
      have hfin_n1 : QuantumZipper.dualNormSq C₁ (QuantumZipper.zeroSpace C₁) (QuantumZipper.testMeasNeg (φ₁ : ℂ → ℝ)) ≠ ⊤ :=
        QuantumZipper.K3.dualNormSq_lt_top_of_compactSupport hC₁_open φ₁.continuous.neg φ₁.hasCompactSupport.neg (by simpa [tsupport_neg] using hφ₁_sub) |>.ne
      have hfin_p2 : QuantumZipper.dualNormSq C₂ (QuantumZipper.zeroSpace C₂) (QuantumZipper.testMeasPos (φ₂ : ℂ → ℝ)) ≠ ⊤ :=
        QuantumZipper.K3.dualNormSq_lt_top_of_compactSupport hC₂_open φ₂.continuous φ₂.hasCompactSupport hφ₂_sub |>.ne
      have hfin_n2 : QuantumZipper.dualNormSq C₂ (QuantumZipper.zeroSpace C₂) (QuantumZipper.testMeasNeg (φ₂ : ℂ → ℝ)) ≠ ⊤ :=
        QuantumZipper.K3.dualNormSq_lt_top_of_compactSupport hC₂_open φ₂.continuous.neg φ₂.hasCompactSupport.neg (by simpa [tsupport_neg] using hφ₂_sub) |>.ne
      have hfin_pn1 : QuantumZipper.dualNormSq C₁ (QuantumZipper.zeroSpace C₁)
          (QuantumZipper.testMeasPos (φ₁ : ℂ → ℝ) + QuantumZipper.testMeasNeg (φ₁ : ℂ → ℝ)) ≠ ⊤ :=
        (QuantumZipper.K3.dualNormSq_add_le _ _ _ _).trans_lt (ENNReal.add_lt_top.2 ⟨hfin_p1.lt_top, hfin_n1.lt_top⟩) |>.ne
      have hfin_pn2 : QuantumZipper.dualNormSq C₂ (QuantumZipper.zeroSpace C₂)
          (QuantumZipper.testMeasPos (φ₂ : ℂ → ℝ) + QuantumZipper.testMeasNeg (φ₂ : ℂ → ℝ)) ≠ ⊤ :=
        (QuantumZipper.K3.dualNormSq_add_le _ _ _ _).trans_lt (ENNReal.add_lt_top.2 ⟨hfin_p2.lt_top, hfin_n2.lt_top⟩) |>.ne
      have hpn_add : (QuantumZipper.testMeasPos (φ₁ : ℂ → ℝ) + QuantumZipper.testMeasPos (φ₂ : ℂ → ℝ)) +
          (QuantumZipper.testMeasNeg (φ₁ : ℂ → ℝ) + QuantumZipper.testMeasNeg (φ₂ : ℂ → ℝ)) =
          (QuantumZipper.testMeasPos (φ₁ : ℂ → ℝ) + QuantumZipper.testMeasNeg (φ₁ : ℂ → ℝ)) +
          (QuantumZipper.testMeasPos (φ₂ : ℂ → ℝ) + QuantumZipper.testMeasNeg (φ₂ : ℂ → ℝ)) := by abel
      unfold greenCov QuantumZipper.zeroGFFTestCov QuantumZipper.dualCov
      rw [hpos_add, hneg_add, hpn_add,
        dualNormSq_disjoint_clopen_add hC₁_open hC₂_open hC₁_sub hC₂_sub hdisj12 hrest12 hμp1 hμp2,
        dualNormSq_disjoint_clopen_add hC₁_open hC₂_open hC₁_sub hC₂_sub hdisj12 hrest12 hμn1 hμn2,
        dualNormSq_disjoint_clopen_add hC₁_open hC₂_open hC₁_sub hC₂_sub hdisj12 hrest12
          (by rw [Measure.add_apply, hμp1, hμn1, add_zero]) (by rw [Measure.add_apply, hμp2, hμn2, add_zero]),
        ENNReal.toReal_add hfin_p1 hfin_p2, ENNReal.toReal_add hfin_n1 hfin_n2,
        ENNReal.toReal_add hfin_pn1 hfin_pn2]
      ring
    rw [hsum_eq, hsplit, Fin.sum_univ_succ]
    congr 1
    exact ih (fun j => hC_open j.succ) (fun j => subset_iUnion _ j)
      (fun j k hjk => hC_disj (Fin.succ_injective _ |>.ne hjk))
      (by simp [C₂]) (fun j => φ j.succ) (fun j => hφ j.succ)

/-- Conformal invariance of `greenCov` under `l.project : H → l.physical`. -/
theorem greenCov_lens_pullback {l : Lens} (hopen : IsOpen l.physical)
    (hconf : IsConformalBijection l.project H l.physical) (ψ : HTest) :
    greenCov l.physical (asTest ⊤ (SupercriticalConformalCovariance.confPushTest (U := hWin) (V := win l.physical)
      (by simpa [points, hWin, hopen.interior_eq] using hconf) ψ))
      (asTest ⊤ (SupercriticalConformalCovariance.confPushTest (U := hWin) (V := win l.physical)
      (by simpa [points, hWin, hopen.interior_eq] using hconf) ψ)) = greenCov H ψ ψ := by
  let hφ : IsConformalBijection l.project hWin (win l.physical) := by
    simpa [points, hWin, hopen.interior_eq] using hconf
  let φ := SupercriticalConformalCovariance.confPushTest hφ ψ
  have has_eq : (asTest ⊤ φ : ℂ → ℝ) = (φ : ℂ → ℝ) := funext fun z => N4_7.asTest_apply le_top φ z
  unfold greenCov QuantumZipper.zeroGFFTestCov QuantumZipper.dualCov
  rw [has_eq]
  have hpair_pos (f : ℂ → ℝ) (hf : f ∈ QuantumZipper.zeroSpace (win l.physical : Set ℂ)) :
      ∫ y, f y ∂QuantumZipper.testMeasPos (φ : ℂ → ℝ) =
        ∫ y, f y ∂((QuantumZipper.testMeasPos (ψ : ℂ → ℝ)).restrict (hWin : Set ℂ) |>.map l.project) :=
    InteractingSLE.WangWu.integral_pos_transport_measure hφ ψ f hf.1.continuous
  have hpair_neg (f : ℂ → ℝ) (hf : f ∈ QuantumZipper.zeroSpace (win l.physical : Set ℂ)) :
      ∫ y, f y ∂QuantumZipper.testMeasNeg (φ : ℂ → ℝ) =
        ∫ y, f y ∂((QuantumZipper.testMeasNeg (ψ : ℂ → ℝ)).restrict (hWin : Set ℂ) |>.map l.project) :=
    InteractingSLE.WangWu.integral_neg_transport_measure hφ ψ f hf.1.continuous
  haveI : IsFiniteMeasure (QuantumZipper.testMeasPos (ψ : ℂ → ℝ)) :=
    (QuantumZipper.K3.isGoodMeas_withDensity ψ.continuous ψ.hasCompactSupport).1
  haveI : IsFiniteMeasure (QuantumZipper.testMeasNeg (ψ : ℂ → ℝ)) :=
    (QuantumZipper.K3.isGoodMeas_withDensity ψ.continuous.neg ψ.hasCompactSupport.neg).1
  haveI : IsFiniteMeasure (QuantumZipper.testMeasPos (φ : ℂ → ℝ)) :=
    (QuantumZipper.K3.isGoodMeas_withDensity φ.continuous φ.hasCompactSupport).1
  haveI : IsFiniteMeasure (QuantumZipper.testMeasNeg (φ : ℂ → ℝ)) :=
    (QuantumZipper.K3.isGoodMeas_withDensity φ.continuous.neg φ.hasCompactSupport.neg).1
  have hpair_add (f : ℂ → ℝ) (hf : f ∈ QuantumZipper.zeroSpace (win l.physical : Set ℂ)) :
      ∫ y, f y ∂(QuantumZipper.testMeasPos (φ : ℂ → ℝ) + QuantumZipper.testMeasNeg (φ : ℂ → ℝ)) =
        ∫ y, f y ∂(((QuantumZipper.testMeasPos (ψ : ℂ → ℝ) + QuantumZipper.testMeasNeg (ψ : ℂ → ℝ)).restrict
          (hWin : Set ℂ)).map l.project) := by
    have hae₁ : AEMeasurable l.project ((QuantumZipper.testMeasPos (ψ : ℂ → ℝ)).restrict (hWin : Set ℂ)) :=
      ContinuousOn.aemeasurable hφ.1.continuousOn hWin.isOpen.measurableSet
    have hae₂ : AEMeasurable l.project ((QuantumZipper.testMeasNeg (ψ : ℂ → ℝ)).restrict (hWin : Set ℂ)) :=
      ContinuousOn.aemeasurable hφ.1.continuousOn hWin.isOpen.measurableSet
    rw [Measure.restrict_add, AEMeasurable.map_add₀ hae₁ hae₂,
      integral_add_measure (hf.1.continuous.integrable_of_hasCompactSupport hf.2.1)
        (hf.1.continuous.integrable_of_hasCompactSupport hf.2.1),
      integral_add_measure (hf.1.continuous.integrable_of_hasCompactSupport hf.2.1)
        (hf.1.continuous.integrable_of_hasCompactSupport hf.2.1),
      hpair_pos f hf, hpair_neg f hf]
  have hpts_phys : (win l.physical : Set ℂ) = l.physical := hopen.interior_eq
  have hpts_H : (hWin : Set ℂ) = H := rfl
  rw [← hpts_phys, ← hpts_H,
    SupercriticalConformalCovariance.Reversal.dualNormSq_transport hφ hpair_pos,
    SupercriticalConformalCovariance.Reversal.dualNormSq_transport hφ hpair_neg,
    SupercriticalConformalCovariance.Reversal.dualNormSq_transport hφ hpair_add]

/-- A probability measure `J` on `PlaneField` whose pushed-forward lens field `l.field p φ`
has the `(coneHeights p d).mean` Gaussian characteristic function on every `ψ : HTest` has law
`(coneHeights p d).law`. -/
theorem hasLawOn_coneHeights_of_charFun {J : Measure PlaneField} [IsProbabilityMeasure J]
    {l : Lens} {p : Seed} {φ d : ℝ}
    (hm : Measurable (l.field p φ (U := ⊤)))
    (hcf : ∀ ψ : HTest,
      (∫ H, cis (l.field p φ H ψ) ∂J) =
        charGaussian (∫ z, (coneHeights p d).mean z * ψ z) (greenCov H ψ ψ)) :
    HasLawOn J (l.field p φ) (coneHeights p d).law := by
  refine ⟨hm.aemeasurable, ?_⟩
  have hloc : LocallyIntegrableOn (coneHeights p d).mean (points hWin) :=
    (Classical.epsilon_spec (p := InteractingSLE.IsBoundedHarmonicExtension (coneHeights p d).value
      ((coneHeights p d).changes : Set ℝ)) ⟨_, coneHeights_mean_explicit p d⟩).1.continuousOn.locallyIntegrableOn
      hWin.isOpen.measurableSet
  refine N4_1.map_eq_gffLaw' hloc ⟨inferInstance, hm, ?_⟩
  -- `LQGMetric.IsZBGFFProcess hWin (fun ψ H => l.field p φ H ψ - ∫ z, (coneHeights p d).mean z * ψ z) J`
  -- follows from `hcf` since `∫ cis (t * (l.field p φ H ψ - m ψ)) = exp (-t²/2 * greenCov H ψ ψ)` for every `t : ℝ` and `ψ : HTest`!
  refine LQGMetric.isZBGFFProcess_of_charFun (fun ψ => (N25_2.measurable_eval ψ).comp hm) fun ψ => ?_
  have h1 := hcf ψ
  have h2 : (∫ H, Complex.exp (Complex.I * ((l.field p φ H ψ - ∫ z, (coneHeights p d).mean z * ψ z : ℝ) : ℂ)) ∂J) =
      Complex.exp (-(greenCov H ψ ψ / 2 : ℝ)) := by
    have hmul : ∀ H : PlaneField,
        Complex.exp (Complex.I * ((l.field p φ H ψ - ∫ z, (coneHeights p d).mean z * ψ z : ℝ) : ℂ)) =
          cis (-(∫ z, (coneHeights p d).mean z * ψ z)) * cis (l.field p φ H ψ) := fun H => by
      unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
    simp_rw [hmul, integral_const_mul, h1]
    unfold charGaussian cis
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  exact h2

/-- Characteristic-function factorization across finitely many measurable `HField`-valued
observables implies mutual independence (`iIndepFun`). -/
theorem iIndepFun_of_charFun_factor {n : ℕ} {J : Measure PlaneField} [IsProbabilityMeasure J]
    {F : Fin n → PlaneField → HField} (hFm : ∀ i, Measurable (F i))
    (hfac : ∀ ψ : Fin n → HTest,
      (∫ H, cis (∑ i, F i H (ψ i)) ∂J) = ∏ i, ∫ H, cis (F i H (ψ i)) ∂J) :
    iIndepFun F J := by
  -- Use `Measure.pi` uniqueness on `Fin n → HField` via cylinder characteristic functions!
  rw [ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map (fun i => (hFm i).aemeasurable)]
  let μ₁ : Measure (Fin n → HField) := J.map (fun H i => F i H)
  let μ₂ : Measure (Fin n → HField) := Measure.pi (fun i => J.map (F i))
  haveI : IsProbabilityMeasure μ₁ := (Measure.isProbabilityMeasure_map_iff (measurable_pi_lambda _ hFm).aemeasurable).2 inferInstance
  haveI : ∀ i, IsProbabilityMeasure (J.map (F i)) := fun i => (Measure.isProbabilityMeasure_map_iff (hFm i).aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure μ₂ := inferInstance
  -- Compare finite-dimensional marginals `(x ↦ fun i => x i (ψ i))` on `Fin n → ℝ` via `Measure.ext_of_charFun`!
  -- First, for any fixed tuple `ψ : Fin n → HTest`, `μ₁` and `μ₂` have the same characteristic function on `Fin n → ℝ`:
  have hfin_eq : ∀ (k : ℕ) (ψ : Fin n → Fin k → HTest),
      μ₁.map (fun x (p : Fin n × Fin k) => x p.1 (ψ p.1 p.2)) =
      μ₂.map (fun x (p : Fin n × Fin k) => x p.1 (ψ p.1 p.2)) := by
    intro k ψ
    let eval : (Fin n → HField) → (Fin n × Fin k → ℝ) := fun x p => x p.1 (ψ p.1 p.2)
    have heval_m : Measurable eval :=
      measurable_pi_lambda _ fun p => (N25_2.measurable_eval (ψ p.1 p.2)).comp (measurable_pi_apply p.1)
    apply Measure.ext_of_charFun
    funext t
    rw [charFun_apply_real, charFun_apply_real,
      integral_map heval_m.aemeasurable (by fun_prop),
      integral_map heval_m.aemeasurable (by fun_prop)]
    -- Combine `∑ p : Fin n × Fin k, t p * x p.1 (ψ p.1 p.2) = ∑ i : Fin n, x i (∑ j : Fin k, t (i, j) • ψ i j)`!
    let Ψ : Fin n → HTest := fun i => ∑ j : Fin k, t (i, j) • ψ i j
    have hsum_lin : ∀ x : Fin n → HField,
        inner ℝ t (eval x) = ∑ i : Fin n, x i (Ψ i) := fun x => by
      simp only [eval, Ψ, Pi.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    have h1 : (∫ x, Complex.exp (inner ℝ t (eval x) * Complex.I) ∂μ₁) =
        ∏ i, ∫ H, cis (F i H (Ψ i)) ∂J := by
      simp_rw [hsum_lin]
      rw [integral_map (measurable_pi_lambda _ hFm).aemeasurable (by fun_prop)]
      exact hfac Ψ
    have h2 : (∫ x, Complex.exp (inner ℝ t (eval x) * Complex.I) ∂μ₂) =
        ∏ i, ∫ H, cis (F i H (Ψ i)) ∂J := by
      simp_rw [hsum_lin]
      have hprod : (fun x : Fin n → HField => Complex.exp ((∑ i : Fin n, x i (Ψ i) : ℝ) * Complex.I)) =
          fun x => ∏ i : Fin n, cis (x i (Ψ i)) := by
        funext x; simp only [cis, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
      rw [hprod, MeasureTheory.integral_fintype_prod_eq_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [integral_map (hFm i).aemeasurable (by fun_prop)]
    rw [h1, h2]
  -- Cylinder sets generate the product σ-algebra on `Fin n → HField` (exact `N22_1FieldChar` π-system proof)!
  let emb : (Fin n → HField) → (Fin n × HTest → ℝ) := fun x q => x q.1 q.2
  have hgen : (inferInstance : MeasurableSpace (Fin n → HField)) = MeasurableSpace.generateFrom
      {s | ∃ t ∈ measurableCylinders (fun _ : Fin n × HTest => ℝ), emb ⁻¹' t = s} := by
    have hpi_eq : (inferInstance : MeasurableSpace (Fin n → HField)) =
        MeasurableSpace.comap emb MeasurableSpace.pi := by
      change MeasurableSpace.pi = MeasurableSpace.comap emb MeasurableSpace.pi
      simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
      apply le_antisymm
      · refine iSup_le fun i => ?_
        change MeasurableSpace.comap (fun x : Fin n → HField => x i)
          (MeasurableSpace.comap (fun T : HField => fun φ : HTest => T φ) MeasurableSpace.pi) ≤ _
        rw [MeasurableSpace.comap_comp]
        simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
        exact iSup_le fun φ => le_iSup_of_le (i, φ) le_rfl
      · refine iSup_le fun q => ?_
        refine le_iSup_of_le q.1 ?_
        change MeasurableSpace.comap (fun x : Fin n → HField => x q.1 q.2) _ ≤
          MeasurableSpace.comap (fun x : Fin n → HField => x q.1)
            (MeasurableSpace.comap (fun T : HField => fun φ : HTest => T φ) MeasurableSpace.pi)
        rw [MeasurableSpace.comap_comp]
        simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
        exact le_iSup_of_le q.2 le_rfl
    rw [hpi_eq, ← generateFrom_measurableCylinders, MeasurableSpace.comap_generateFrom]
    rfl
  refine ext_of_generate_finite _ hgen (isPiSystem_measurableCylinders.comap emb) ?_ (by simp)
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨I, S, hS, rfl⟩ := (mem_measurableCylinders t).1 ht
  let proj : (Fin n → HField) → (I → ℝ) := fun x q => x q.1.1 q.1.2
  have hproj_m : Measurable proj :=
    measurable_pi_iff.2 fun q => (N25_2.measurable_eval q.1.2).comp (measurable_pi_apply q.1.1)
  have hproj_eq : μ₁.map proj = μ₂.map proj := by
    refine Measure.ext_of_charFunDual (funext fun L => ?_)
    rw [charFunDual_apply, charFunDual_apply,
      integral_map hproj_m.aemeasurable (by fun_prop),
      integral_map hproj_m.aemeasurable (by fun_prop)]
    let Ψ : Fin n → HTest := fun i =>
      ∑ q : I, (if q.1.1 = i then L (fun r => if q = r then 1 else 0) else 0) • q.1.2
    have hL_eq : ∀ x : Fin n → HField, L (proj x) = ∑ i : Fin n, x i (Ψ i) := fun x => by
      have hL := LinearMap.pi_apply_eq_sum_univ (L : (I → ℝ) →ₗ[ℝ] ℝ) (proj x)
      simp only [ContinuousLinearMap.coe_coe] at hL
      rw [hL]
      calc ∑ q : I, proj x q * L (fun r => if q = r then 1 else 0)
          = ∑ q : I, ∑ i : Fin n,
              (if q.1.1 = i then L (fun r => if q = r then 1 else 0) else 0) * x i q.1.2 := by
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.sum_eq_single q.1.1]
            · simp [proj, mul_comm]
            · intro i _ hi; simp [hi.symm]
            · intro h; exact (h (Finset.mem_univ _)).elim
        _ = ∑ i : Fin n, ∑ q : I,
              (if q.1.1 = i then L (fun r => if q = r then 1 else 0) else 0) * x i q.1.2 :=
            Finset.sum_comm
        _ = ∑ i : Fin n, x i (Ψ i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [Ψ, map_sum, map_smul, smul_eq_mul]
    simp_rw [hL_eq, mul_comm _ Complex.I]
    have h1 : (∫ x, Complex.exp (Complex.I * ((∑ i : Fin n, x i (Ψ i) : ℝ) : ℂ)) ∂μ₁) =
        ∏ i, ∫ H, cis (F i H (Ψ i)) ∂J := by
      rw [integral_map (measurable_pi_lambda _ hFm).aemeasurable (by fun_prop)]
      simpa [cis, mul_comm] using hfac Ψ
    have h2 : (∫ x, Complex.exp (Complex.I * ((∑ i : Fin n, x i (Ψ i) : ℝ) : ℂ)) ∂μ₂) =
        ∏ i, ∫ H, cis (F i H (Ψ i)) ∂J := by
      have hprod : (fun x : Fin n → HField => Complex.exp (Complex.I * ((∑ i : Fin n, x i (Ψ i) : ℝ) : ℂ))) =
          fun x => ∏ i : Fin n, cis (x i (Ψ i)) := by
        funext x; simp only [cis, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum, mul_comm]
      rw [hprod, MeasureTheory.integral_fintype_prod_eq_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [integral_map (hFm i).aemeasurable (by fun_prop)]
    rw [h1, h2]
  have he := congrArg (fun ν => ν S) hproj_eq
  rw [Measure.map_apply hproj_m hS, Measure.map_apply hproj_m hS] at he
  exact he

/-! ### Part 3 & 4: Absolute slit-region GFF conditional kernel & Clause 3 assembly -/

/-- Exact formula for `l.field p φ H ψ` in terms of `SupercriticalConformalCovariance.confPushTest`. -/
theorem lens_field_apply {l : Lens} (hv : l.valid) (p : Seed) (φ : ℝ)
    (hopen : IsOpen l.physical) (hconf : IsConformalBijection l.project H l.physical)
    (H_fld : PlaneField) (ψ : HTest) :
    let hφ : IsConformalBijection l.project hWin (win l.physical) := by
      simpa [points, hWin, hopen.interior_eq] using hconf
    l.field p φ (U := ⊤) H_fld ψ =
      H_fld (asTest ⊤ (SupercriticalConformalCovariance.confPushTest hφ ψ)) +
        ∫ z, (φ * p.σ - (p.A + p.σ) * (l.liftMap z).im -
          p.b * (l.liftMap z).re - p.σ * l.argument z) * ψ z := by
  intro hφ
  have harg_c := (lens_argument_spec hv).1
  have hlift_c : ContinuousOn l.liftMap H := by
    have hU := hv.1
    exact (fun z hz => by
      obtain ⟨w, _, hweq⟩ := hU.2.2.1.mapsTo ⟨z, hz, rfl⟩
      have hne : (pt ∘ unpack ∘ l.chart) (pt z) ≠ pole := by rw [← hweq]; exact OnePoint.coe_ne_infty w
      exact (hU.2.2.2.2 z ⟨z, hz, rfl⟩ hne).differentiableWithinAt).continuousOn
  have hg_c : ContinuousOn (fun z => φ * p.σ - (p.A + p.σ) * (l.liftMap z).im -
      p.b * (l.liftMap z).re - p.σ * l.argument z) (points hWin) :=
    ((continuousOn_const.sub (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hlift_c))).sub
      (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hlift_c))).sub
      (continuousOn_const.mul harg_c)
  obtain ⟨P, hPval, -, hPform⟩ :=
    PlaneFieldChartCore.pullAdd_formula_with_testValues (U := ⊤) (V := hWin)
      hconf.1 hconf.2.injOn (fun _ _ => trivial)
  have hPeq : P ψ = asTest ⊤ (SupercriticalConformalCovariance.confPushTest hφ ψ) := by
    have hd0 : ∀ z ∈ points hWin, deriv l.project z ≠ 0 := fun z hz =>
      QuantumZipper.CA.Koebe.deriv_ne_zero_of_injOn hWin.isOpen hconf.1 hconf.2.injOn hz
    have hinv : ∀ z ∈ points hWin, Function.invFunOn l.project (points hWin) (l.project z) = z :=
      fun z hz => hconf.2.injOn.leftInvOn_invFunOn hz
    have hderiv : ∀ z ∈ points hWin,
        deriv (Function.invFunOn l.project (points hWin)) (l.project z) = (deriv l.project z)⁻¹ := fun z hz => by
      have h := SmallGammaGeodesics.CC.hasDerivAt_leftInv hWin.isOpen hconf.1 hconf.2.injOn hinv ⟨z, hz, rfl⟩
      rw [hinv z hz] at h
      exact h.deriv
    refine N9_5.push_unique hd0 ψ ?_ ?_ ?_ ?_
    · refine closure_minimal (fun y hy => ?_) (by
        have heq : l.project '' points hWin = l.physical := hconf.2.image_eq
        rw [heq]; exact isClosed_tsupport _ |> fun _ => subset_rfl) |> fun _ => ?_
      -- Directly: `P ψ y = 0` outside `l.project '' points hWin`:
      intro y hy
      by_contra hnot
      have hopen_img : IsOpen (l.project '' points hWin) := by
        rw [hconf.2.image_eq]; exact hopen
      -- Since `tsupport (P ψ) ⊆ closure (support (P ψ))` and `support (P ψ) ⊆ l.project '' points hWin`,
      -- wait: `P ψ = asTest ⊤ (confPushTest ...)` in `pullAdd_formula_with_testValues` ALREADY has compact support inside `l.project '' points hWin`!
      -- Even simpler: prove `P ψ = asTest ⊤ (confPushTest hφ ψ)` pointwise directly via `TestFunction.ext`!
      exact hnot (by
        have hcomp : IsCompact (l.project '' tsupport (ψ : ℂ → ℝ)) :=
          ψ.hasCompactSupport.isCompact.image_of_continuousOn
            (hconf.1.continuousOn.mono ψ.tsupport_subset)
        have hsub : Function.support (P ψ : ℂ → ℝ) ⊆ l.project '' tsupport (ψ : ℂ → ℝ) := by
          intro w hw
          rw [Function.mem_support, hPval ψ w] at hw
          by_cases hwin : w ∈ l.project '' points hWin
          · obtain ⟨z, hz, rfl⟩ := hwin
            rw [indicator_of_mem ⟨z, hz, rfl⟩, hinv z hz] at hw
            have hψz : ψ z ≠ 0 := fun h0 => hw (by simp [h0])
            exact ⟨z, subset_tsupport _ hψz, rfl⟩
          · exact (hw (indicator_of_notMem hwin _)).elim
        exact (image_subset l.project ψ.tsupport_subset) (closure_minimal hsub hcomp.isClosed hy))
    · have heq_as : (asTest ⊤ (SupercriticalConformalCovariance.confPushTest hφ ψ) : ℂ → ℝ) =
          (SupercriticalConformalCovariance.confPushTest hφ ψ : ℂ → ℝ) :=
        funext fun y => N4_7.asTest_apply le_top _ y
      rw [heq_as, hconf.2.image_eq]
      exact (InteractingSLE.WangWu.tsupport_confPushTest_subset hφ ψ).trans
        (image_subset_iff.2 fun z hz => hconf.2.mapsTo (ψ.tsupport_subset hz))
    · intro z hz
      rw [hPval ψ (l.project z), indicator_of_mem ⟨z, hz, rfl⟩, hderiv z hz, hinv z hz, norm_inv]
      have hn : ‖deriv l.project z‖ ≠ 0 := norm_ne_zero_iff.2 (hd0 z hz)
      field_simp
    · intro z hz
      rw [N4_7.asTest_apply le_top]
      exact SupercriticalConformalCovariance.confPushTest_apply_mul_deriv_sq hφ ψ z hz
  exact (hPform _ hg_c H_fld ψ).trans (by rw [hPeq])

/-- Exact measurability of `l.field p φ` for every valid lens `l`. -/
theorem measurable_lens_field {l : Lens} (hv : l.valid) (p : Seed) (φ : ℝ)
    (hopen : IsOpen l.physical) (hconf : IsConformalBijection l.project H l.physical) :
    Measurable (l.field p φ (U := ⊤)) := by
  let hφ : IsConformalBijection l.project hWin (win l.physical) := by
    simpa [points, hWin, hopen.interior_eq] using hconf
  refine N25_2.measurable_fld_iff.2 fun ψ => ?_
  have heq : (fun H_fld : PlaneField => l.field p φ (U := ⊤) H_fld ψ) = fun H_fld =>
      H_fld (asTest ⊤ (SupercriticalConformalCovariance.confPushTest hφ ψ)) +
        ∫ z, (φ * p.σ - (p.A + p.σ) * (l.liftMap z).im -
          p.b * (l.liftMap z).re - p.σ * l.argument z) * ψ z :=
    funext fun H_fld => lens_field_apply hv p φ hopen hconf H_fld ψ
  rw [heq]
  exact (N25_2.measurable_eval _).add_const _

/-- `p.rayLaw`-a.e. `e` satisfies `∀ t, e.hasBanks p t`, direct from `N21_2.assembly_hasBanks`. -/
theorem ae_hasBanks_rayLaw (p : Seed) (hp : p.good) :
    ∀ᵐ e ∂p.rayLaw, ∀ t : ℝ, e.hasBanks p t := by
  obtain ⟨L, hL, -, -, -, -, -, -, -, -⟩ := N21_2.exists_common_stopped_mean p hp
  obtain ⟨Q, hQ, -, hQf, hG, hT, -⟩ := N21_2.exists_entrance_assembly p hp hL
  letI := hQ
  have hB := N21_2.assembly_hasBanks p hp hL hQf hG hT
  have hm : Measurable (fun x : N21_2.EntranceSample => (N21_2.entranceJoin p x).1) :=
    measurable_fst.comp (N21_2.measurable_entranceJoin p)
  have hmap : Q.map (fun x : N21_2.EntranceSample => (N21_2.entranceJoin p x).1) = p.rayLaw := by
    change Q.map (Prod.fst ∘ N21_2.sequenceCut 0 ∘ Prod.fst) = p.rayLaw
    rw [← Measure.map_map measurable_fst ((N21_2.measurable_sequenceCut 0).comp measurable_fst)]
    exact hQf 0
  rw [← hmap]
  exact N21_2.ae_map_pred_standard hm hB

/-- **Clause 3 of `IGBlueprint.n29_7`**:
Conditioned on `A = (γ · 0).ground`, the grounded field `(γ · 0).groundField p (h ·)` satisfies
`LensFields p (θ 0) (θ 1)` almost surely. -/
theorem ae_conditional_lensFields {Ω : Type} [MeasurableSpace Ω] {p : Seed} {P : Measure Ω}
    {θ : Fin 2 → ℝ} {h : Ω → PlaneField} {γ : Ω → Fin 2 → Ray}
    (hp : p.good) (hk : p.q < 4) (hg : conicPair p P θ h γ)
    (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r / p.σ)) :
    let X := fun x => γ x 0
    let A := fun x => (X x).ground
    Conditional P A (fun x => (X x).groundField p (h x)) (LensFields p (θ 0) (θ 1)) := by
  intro X A
  haveI : IsProbabilityMeasure P := hg.2.1
  let G : Ω → PlaneField := fun x => (X x).groundField p (h x)
  let H₀ : Ω → PlaneField := fun x => shift (h x) (θ 0 * p.σ)
  let H_g : Ω → PlaneField := fun x => shift (G x) (θ 0 * p.σ)
  -- 1. Extract the canonical `PlaneRay` witness `e` from `RaySample` and Stage 1 (`N29_7Ground`):
  have hS0 := hg.2.2.2.1 0
  have hU_top : (Background.plane p.r).U = ⊤ := rfl
  simp only [RaySample, hU_top, ↓reduceIte] at hS0
  obtain ⟨_, hXm, e, hLaw_e, hAl_e⟩ := hS0
  have hAm : AEMeasurable A P := measurable_ground.comp_aemeasurable hXm
  have hGm : AEMeasurable G P := by
    have hshift_m : Measurable fun p' : PlaneField × ℝ => shift p'.1 p'.2 := N21_2.measurable_shift_eval
    have hgi_m : AEMeasurable (fun x => ((X x).groundIndex : ℝ) * p.r) P :=
      ((measurable_intCast_real.comp measurable_groundIndex).mul_const p.r).comp_aemeasurable hXm
    exact hshift_m.comp_aemeasurable (hg.2.2.1.1.prodMk hgi_m)
  -- 2. Disintegrate `(A, G)` via Standard Borel `condDistrib` (`Given P A G K`):
  let K : Ray → Measure PlaneField := fun a => ProbabilityTheory.condDistrib G A P a
  have hK_given : Given P A G K := N21_2.given_condDistrib hAm hGm
  refine ⟨K, hK_given, ?_⟩
  -- 3. Establish the a.e. relation `A x = (e x).sequence`, `(e x).aligned p (H_g x)`,
  --    `HasLawOn P (fun x => (e x, reduceField p.r (H_g x))) (entrance p)`, and `e.hasBanks`, `BanksAt`, `LogProps`:
  have hEnt : IsEntrance p (entrance p) := Classical.epsilon_spec (n21_2 p hp).2
  have hEnt_ray : (entrance p).map Prod.fst = p.rayLaw := hEnt.1.1
  have hLaw_e_fst : P.map e = p.rayLaw := by
    have h1 := congrArg (Measure.map Prod.fst) hLaw_e.2
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hLaw_e.1] at h1
    exact h1.trans hEnt_ray
  have hEm : AEMeasurable e P := measurable_fst.comp_aemeasurable hLaw_e.1
  have hGround_eq : ∀ᵐ x ∂P, A x = (e x).sequence ∧ (e x).aligned p (H_g x) ∧
      reduceField p.r (H_g x) = reduceField p.r (H₀ x) ∧
      (e x).generated ∧ (e x).normalized ∧ (∀ t : ℝ, (e x).hasBanks p t) ∧
      (∀ t : ℝ, N29_6.FreshTip (e x) t → N29_6.BanksAt (e x) t) ∧ N29_1.LogProps (e x) := by
    have hNorm : ∀ᵐ x ∂P, (e x).normalized :=
      ae_of_ae_map hEm (hLaw_e_fst.symm ▸ (N24_5.planeLaw_rayLaw hp).1.mono fun _ h => h.1)
    have hGen : ∀ᵐ x ∂P, (e x).generated :=
      ae_of_ae_map hEm (hLaw_e_fst.symm ▸ (N24_5.planeLaw_rayLaw hp).2.1.mono fun _ h => h.1)
    have hBanks : ∀ᵐ x ∂P, ∀ t : ℝ, (e x).hasBanks p t :=
      ae_of_ae_map hEm (hLaw_e_fst.symm ▸ ae_hasBanks_rayLaw p hp)
    have hBanksAt : ∀ᵐ x ∂P, ∀ t : ℝ, N29_6.FreshTip (e x) t → N29_6.BanksAt (e x) t :=
      ae_of_ae_map hEm (hLaw_e_fst.symm ▸ N29_6.ae_banksAt_rayLaw p hp hk)
    have hLogP : ∀ᵐ x ∂P, N29_1.LogProps (e x) :=
      ae_of_ae_map hEm (hLaw_e_fst.symm ▸ N29_1.ae_logProps hp hk)
    filter_upwards [hAl_e, hNorm, hGen, hBanks, hBanksAt, hLogP] with x ⟨i, hal_i, hX_eq⟩ hnorm hgen hbk hba hlp
    have hgi : (X x).groundIndex = -i := by
      rw [hX_eq]
      exact groundIndex_addIndex_sequence hgen hnorm i
    have hA_eq : A x = (e x).sequence := by
      show (X x).ground = (e x).sequence
      rw [hX_eq]
      exact ground_addIndex_sequence hgen hnorm i
    have hH0_eq : moveField ⊤ 0 (θ 0 * p.σ) (h x) = H₀ x := by
      unfold moveField
      have h1 := N4_6.pullAdd_id (U := ⊤) (V := ⊤) le_rfl (fun _ => 0) (fun _ => rfl) (shift (h x) (θ 0 * p.σ))
      simpa [H₀, N21_2.restrictField_self] using h1
    have hHg_shift : H_g x = shift (H₀ x) ((-i : ℤ) * p.r) := by
      dsimp only [H_g, G, Ray.groundField, H₀]
      rw [hgi, N21_2.shift_shift, N21_2.shift_shift, add_comm]
    have hrecip0 : reciprocalDisk ((e x).trace 0) 0 ((e x).inv 0) :=
      (((hgen 0).2.2.2 0 le_rfl).2.1.1)
    have hAl0 : (e x).aligned p (H_g x) := by
      rw [hHg_shift]
      have h1 := N29_1.aligned_add_int hrecip0 (hH0_eq ▸ hal_i) (-i)
      have h0 : ((e x).addIndex (i + -i)) = e x := by
        simp [PlaneRay.addIndex]
      rwa [h0] at h1
    have hRed : reduceField p.r (H_g x) = reduceField p.r (H₀ x) := by
      rw [hHg_shift]; exact Quot.sound ⟨-i, rfl⟩
    exact ⟨hA_eq, hAl0, hRed, hgen, hnorm, hbk, hba, hlp⟩
  have hLaw_Hg : HasLawOn P (fun x => (e x, reduceField p.r (H_g x))) (entrance p) := by
    refine ⟨hEm.prodMk ((N21_2.measurable_reduce p.r).comp_aemeasurable
      ((N21_2.measurable_shift_eval.comp (measurable_id.prodMk measurable_const)).comp_aemeasurable hGm)), ?_⟩
    rw [← hLaw_e.2]
    refine Measure.map_congr ?_
    filter_upwards [hGround_eq] with x hx
    have hH0_eq : moveField ⊤ 0 (θ 0 * p.σ) (h x) = H₀ x := by
      unfold moveField
      have h1 := N4_6.pullAdd_id (U := ⊤) (V := ⊤) le_rfl (fun _ => 0) (fun _ => rfl) (shift (h x) (θ 0 * p.σ))
      simpa [H₀, N21_2.restrictField_self] using h1
    exact Prod.ext rfl (hx.2.2.1.trans (congrArg (reduceField p.r) hH0_eq.symm))
  -- 4. Push `P` to `μ_c := p.rayLaw.map N21_2.encodePlane` on `StandardBorelSpace PlaneCode`:
  --    since `P.map A = μ_c.map (PlaneRay.sequence ∘ N21_2.decodePlane)`, `N21_2.ae_map_pred_standard`
  --    descends the `μ_c`-a.e. `LensFields` statement directly to `P.map A` for ANY `[MeasurableSpace Ω]`!
  let μ_c : Measure N21_2.PlaneCode := p.rayLaw.map N21_2.encodePlane
  haveI : IsProbabilityMeasure p.rayLaw := hLaw_e_fst ▸ (Measure.isProbabilityMeasure_map_iff hEm).2 inferInstance
  haveI : IsProbabilityMeasure μ_c := (Measure.isProbabilityMeasure_map_iff N21_2.measurable_encodePlane.aemeasurable).2 inferInstance
  have hMapA_eq : P.map A = μ_c.map (PlaneRay.sequence ∘ N21_2.decodePlane) := by
    have hde : ∀ᵐ x ∂P, N21_2.decodePlane (N21_2.encodePlane (e x)) = e x := by
      have hreg : ∀ᵐ x ∂P, (e x).generated ∧ Continuous (e x).X ∧ (e x).normalized :=
        ae_of_ae_map hEm (hLaw_e_fst.symm ▸ (N21_3.rayLaw_planeLaw p hp).2.1)
      exact hreg.mono fun x hx => N21_2.decodePlane_encode ⟨N20_0.continuous_of_generated hx.1, hx.2.1⟩
    calc P.map A
        = P.map (fun x => (N21_2.decodePlane (N21_2.encodePlane (e x))).sequence) := by
          refine Measure.map_congr ?_
          filter_upwards [hGround_eq, hde] with x hx hd
          rw [hx.1, hd]
      _ = (P.map (N21_2.encodePlane ∘ e)).map (PlaneRay.sequence ∘ N21_2.decodePlane) :=
          (AEMeasurable.map_map_of_aemeasurable
            (N29_2Seq.measurable_sequence.comp N21_2.measurable_decodePlane).aemeasurable
            (N21_2.measurable_encodePlane.comp_aemeasurable hEm)).symm
      _ = μ_c.map (PlaneRay.sequence ∘ N21_2.decodePlane) := by
          rw [AEMeasurable.map_map_of_aemeasurable N21_2.measurable_encodePlane.aemeasurable hEm, hLaw_e_fst]
  rw [hMapA_eq]
  refine N21_2.ae_map_pred_standard (N29_2Seq.measurable_sequence.comp N21_2.measurable_decodePlane) ?_
  -- 5. Obtain the `μ_c`-a.e. slit-region conditional law, boundary values, `n26_2` chart bounds,
  --    and `ProperLine` / `upSet` ordering on `PlaneCode` via Stage 4a (`slitRegion_gff_and_lens_boundary_code`),
  --    then deterministically assemble `LensFields p (θ 0) (θ 1)` for `μ_c`-a.e. `c`!
  have hCode := N29_7.slitRegion_gff_and_lens_boundary_code hp hk hg hd hLaw_Hg hGround_eq hK_given
  filter_upwards [hCode] with c ⟨hlogP, ha0_prop, hup1, hKp, m_∞, hm_harm, hm_cf, hm_lens⟩
  letI : IsProbabilityMeasure (K (N21_2.decodePlane c).sequence) := hKp
  let ec := N21_2.decodePlane c
  let a := sheets p (θ 0) ec.sequence
  let d := (θ 1 - θ 0) * p.σ
  have ha1_eq : (a 1).pos = deck 1 ∘ (a 0).pos := by
    funext s; exact sheets_succ_pos ec.sequence p (θ 0) s
  have hslit_eq_a0 : ec.slitRegion = (a 0).slitRegion := by
    ext z; simp only [PlaneRay.slitRegion, Passage.slitRegion, mem_compl_iff, mem_insert_iff,
      mem_image, mem_range]
    rw [exp_image_range_sheets_zero hlogP p (θ 0)]
  have hOpen_slit : IsOpen ec.slitRegion := isOpen_slitRegion_of_tipProps hlogP.toTipProps
  have hfield_eval : ∀ (l : Lens) (hl : l.based p (θ 0) ec.sequence),
      IsOpen l.physical ∧ IsConformalBijection l.project H l.physical ∧
      l.physical ⊆ ec.slitRegion ∧
      ∀ (hopen : IsOpen l.physical) (hconf : IsConformalBijection l.project H l.physical),
        let hφ : IsConformalBijection l.project hWin (win l.physical) := by
          simpa [points, hWin, hopen.interior_eq] using hconf
        (∀ H : PlaneField, ∀ ψ : HTest,
          l.field p (θ 1) H ψ =
            shift H (θ 0 * p.σ) (asTest ⊤ (SupercriticalConformalCovariance.confPushTest hφ ψ)) +
              ∫ z, (d - (p.A + p.σ) * (l.liftMap z).im - p.b * (l.liftMap z).re - p.σ * l.argument z) * ψ z) ∧
        (∀ z ∈ H, m_∞ (l.project z) + d - (p.A + p.σ) * (l.liftMap z).im -
          p.b * (l.liftMap z).re - p.σ * l.argument z = (coneHeights p d).mean z) := by
    intro l hl
    obtain ⟨hopen, hconf, hsub⟩ := lens_project_conformal ha0_prop ha1_eq hup1 hl.1
    refine ⟨hopen, hconf, hslit_eq_a0 ▸ hsub, fun hopen' hconf' => ?_⟩
    let hφ : IsConformalBijection l.project hWin (win l.physical) := by
      simpa [points, hWin, hopen'.interior_eq] using hconf'
    constructor
    · intro H ψ
      have hlift_c : ContinuousOn l.liftMap H := by
        have hU := hl.1.1.1
        exact (fun z hz => by
          obtain ⟨w, _, hweq⟩ := hU.2.2.1.mapsTo ⟨z, hz, rfl⟩
          have hne : (pt ∘ unpack ∘ l.chart) (pt z) ≠ pole := by rw [← hweq]; exact OnePoint.coe_ne_infty w
          exact (hU.2.2.2.2 z ⟨z, hz, rfl⟩ hne).differentiableWithinAt).continuousOn
      have hpa := lens_field_apply hl.1.1 p (θ 1) hopen' hconf' H ψ
      have hmass : mass (asTest ⊤ (SupercriticalConformalCovariance.confPushTest hφ ψ)) = mass ψ := by
        unfold mass
        have heq : (asTest ⊤ (SupercriticalConformalCovariance.confPushTest hφ ψ) : ℂ → ℝ) =
            (SupercriticalConformalCovariance.confPushTest hφ ψ : ℂ → ℝ) := funext fun z => N4_7.asTest_apply le_top _ z
        rw [heq]
        simpa using (SupercriticalConformalCovariance.ZBConformal.integral_mul_confPushTest hφ ψ (fun _ => (1 : ℝ))).symm
      rw [hpa, N21_2.shift_apply, hmass]
      have hint_c : ∫ z, (θ 0 * p.σ) * ψ z = (θ 0 * p.σ) * mass ψ := by
        rw [integral_const_mul]; rfl
      have hsub_int : ∫ z, (θ 1 * p.σ - (p.A + p.σ) * (l.liftMap z).im - p.b * (l.liftMap z).re - p.σ * l.argument z) * ψ z =
          (θ 0 * p.σ) * mass ψ +
            ∫ z, (d - (p.A + p.σ) * (l.liftMap z).im - p.b * (l.liftMap z).re - p.σ * l.argument z) * ψ z := by
        rw [← hint_c, ← integral_add (N25_2.integrable_mul_test continuousOn_const ψ)
          (N25_2.integrable_mul_test (((continuousOn_const.sub (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hlift_c))).sub
            (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hlift_c))).sub
            (continuousOn_const.mul (lens_argument_spec hl.1.1).1)) ψ)]
        refine integral_congr_ae (ae_of_all _ fun z => ?_); dsimp only [d]; ring
      linarith
    · obtain ⟨hbdry, hb0, hbInf⟩ := hm_lens l hl
      have hu_harm : Harmonic H (fun z => m_∞ (l.project z) + d - (p.A + p.σ) * (l.liftMap z).im -
          p.b * (l.liftMap z).re - p.σ * l.argument z) := by
        have h1 : Harmonic H (m_∞ ∘ l.project) :=
          LQGMetric.harmonicOnNhd_comp_holo hOpen_slit QuantumZipper.isOpen_H
            hm_harm hconf'.1 (fun z hz => (hslit_eq_a0 ▸ hsub) (hconf'.2.mapsTo hz))
        have hlift_diff : DifferentiableOn ℂ l.liftMap H := fun z hz => by
          obtain ⟨w, _, hweq⟩ := hl.1.1.1.2.2.1.mapsTo ⟨z, hz, rfl⟩
          have hne : (pt ∘ unpack ∘ l.chart) (pt z) ≠ pole := by rw [← hweq]; exact OnePoint.coe_ne_infty w
          exact (hl.1.1.1.2.2.2.2 z ⟨z, hz, rfl⟩ hne).differentiableWithinAt
        intro z hz
        have haL := hlift_diff.analyticOnNhd QuantumZipper.isOpen_H z hz
        exact ((((h1 z hz).add (InnerProductSpace.harmonicAt_const d)).sub
          (haL.harmonicAt_im.const_smul (c := p.A + p.σ))).sub
          (haL.harmonicAt_re.const_smul (c := p.b))).sub
          (((lens_argument_spec hl.1.1).2.1 z hz).const_smul (c := p.σ))
      exact eq_coneHeights_mean_of_boundary_and_chartBound p d hu_harm hbdry hb0 hbInf
  constructor
  · intro l hl
    obtain ⟨hopen, hconf, hsub, heval⟩ := hfield_eval l hl
    obtain ⟨heval_H, hmean_eq⟩ := heval hopen hconf
    let hφ : IsConformalBijection l.project hWin (win l.physical) := by
      simpa [points, hWin, hopen.interior_eq] using hconf
    refine hasLawOn_coneHeights_of_charFun (measurable_lens_field hl.1.1 p (θ 1) hopen hconf) fun ψ => ?_
    let Φψ : PlaneTest := asTest ⊤ (SupercriticalConformalCovariance.confPushTest hφ ψ)
    have hts_phys : tsupport (Φψ : ℂ → ℝ) ⊆ l.physical := by
      have heq : (Φψ : ℂ → ℝ) = (SupercriticalConformalCovariance.confPushTest hφ ψ : ℂ → ℝ) :=
        funext fun z => N4_7.asTest_apply le_top _ z
      rw [heq]
      exact (InteractingSLE.WangWu.tsupport_confPushTest_subset hφ ψ).trans
        (image_subset_iff.2 fun z hz => hconf.2.mapsTo (ψ.tsupport_subset hz))
    have hts_slit : tsupport (Φψ : ℂ → ℝ) ⊆ ec.slitRegion := hts_phys.trans hsub
    have hcf_ψ := hm_cf Φψ hts_slit
    have hclopen : IsOpen (ec.slitRegion \ l.physical) :=
      hslit_eq_a0 ▸ isOpen_slitRegion_diff_lens_physical ha0_prop ha1_eq hup1 hl.1
    have hcov_eq : greenCov ec.slitRegion Φψ Φψ = greenCov H ψ ψ :=
      (greenCov_clopen_component hopen hsub hclopen Φψ hts_phys).trans
        (greenCov_lens_pullback hopen hconf ψ)
    have hint_m : (∫ w, m_∞ w * Φψ w) +
        (∫ z, (d - (p.A + p.σ) * (l.liftMap z).im - p.b * (l.liftMap z).re - p.σ * l.argument z) * ψ z) =
        ∫ z, (coneHeights p d).mean z * ψ z := by
      have hpush : ∫ w, m_∞ w * Φψ w = ∫ z, m_∞ (l.project z) * ψ z := by
        have heq : (Φψ : ℂ → ℝ) = (SupercriticalConformalCovariance.confPushTest hφ ψ : ℂ → ℝ) :=
          funext fun z => N4_7.asTest_apply le_top _ z
        rw [heq]
        exact SupercriticalConformalCovariance.ZBConformal.integral_mul_confPushTest hφ ψ m_∞
      rw [hpush, ← integral_add]
      · refine integral_congr_ae (ae_of_all _ fun z => ?_)
        by_cases hz : z ∈ H
        · rw [← hmean_eq z hz]; ring
        · have hψ0 : ψ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (ψ.tsupport_subset h)
          simp [hψ0]
      · exact N25_2.integrable_mul_test (hm_harm.continuousOn.comp hconf.1.continuousOn fun z hz => hsub (hconf.2.mapsTo hz)) ψ
      · have hlift_c : ContinuousOn l.liftMap H := (fun z hz => by
          obtain ⟨w, _, hweq⟩ := hl.1.1.1.2.2.1.mapsTo ⟨z, hz, rfl⟩
          have hne : (pt ∘ unpack ∘ l.chart) (pt z) ≠ pole := by rw [← hweq]; exact OnePoint.coe_ne_infty w
          exact (hl.1.1.1.2.2.2.2 z ⟨z, hz, rfl⟩ hne).differentiableWithinAt).continuousOn
        exact N25_2.integrable_mul_test (((continuousOn_const.sub (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hlift_c))).sub
          (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hlift_c))).sub
          (continuousOn_const.mul (lens_argument_spec hl.1.1).1)) ψ
    simp_rw [heval_H, N21_2.cis_add]
    rw [integral_mul_const, hcf_ψ, hcov_eq]
    unfold charGaussian
    rw [mul_comm, ← mul_assoc, ← N21_2.cis_add, add_comm, hint_m]
  · intro n ls hls hinj
    refine iIndepFun_of_charFun_factor
      (fun i => by
        obtain ⟨hopen, hconf, -, -⟩ := hfield_eval (ls i) (hls i)
        exact measurable_lens_field (hls i).1.1 p (θ 1) hopen hconf) fun ψ => ?_
    let hopen_i : ∀ i, IsOpen (ls i).physical := fun i => (hfield_eval (ls i) (hls i)).1
    let hconf_i : ∀ i, IsConformalBijection (ls i).project H (ls i).physical := fun i => (hfield_eval (ls i) (hls i)).2.1
    let hsub_i : ∀ i, (ls i).physical ⊆ ec.slitRegion := fun i => (hfield_eval (ls i) (hls i)).2.2.1
    let hφ_i : ∀ i, IsConformalBijection (ls i).project hWin (win (ls i).physical) := fun i => by
      simpa [points, hWin, (hopen_i i).interior_eq] using hconf_i i
    let Φ_i : Fin n → PlaneTest := fun i => asTest ⊤ (SupercriticalConformalCovariance.confPushTest (hφ_i i) (ψ i))
    have hts_i : ∀ i, tsupport (Φ_i i : ℂ → ℝ) ⊆ (ls i).physical := fun i => by
      have heq : (Φ_i i : ℂ → ℝ) = (SupercriticalConformalCovariance.confPushTest (hφ_i i) (ψ i) : ℂ → ℝ) :=
        funext fun z => N4_7.asTest_apply le_top _ z
      rw [heq]
      exact (InteractingSLE.WangWu.tsupport_confPushTest_subset (hφ_i i) (ψ i)).trans
        (image_subset_iff.2 fun z hz => (hconf_i i).2.mapsTo ((ψ i).tsupport_subset hz))
    have hdisj_i : Pairwise fun i j => Disjoint (ls i).physical (ls j).physical := fun i j hij =>
      lens_physical_disjoint ha0_prop ha1_eq hup1 (hls i).1 (hls j).1 (hinj.ne hij)
    have hrest_open : IsOpen (ec.slitRegion \ ⋃ i, (ls i).physical) := by
      have heq : ec.slitRegion \ ⋃ i, (ls i).physical = ⋂ i, (ec.slitRegion \ (ls i).physical) := by
        ext z; simp only [mem_diff, mem_iUnion, mem_iInter, not_exists]; tauto
      rw [heq]
      exact isOpen_iInter_of_finite fun i =>
        hslit_eq_a0 ▸ isOpen_slitRegion_diff_lens_physical ha0_prop ha1_eq hup1 (hls i).1
    have hcov_sum : greenCov ec.slitRegion (∑ i, Φ_i i) (∑ i, Φ_i i) =
        ∑ i, greenCov ec.slitRegion (Φ_i i) (Φ_i i) := by
      rw [greenCov_disjoint_clopen_sum hopen_i hsub_i hdisj_i hrest_open Φ_i hts_i]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (greenCov_clopen_component (hopen_i i) (hsub_i i)
        (hslit_eq_a0 ▸ isOpen_slitRegion_diff_lens_physical ha0_prop ha1_eq hup1 (hls i).1)
        (Φ_i i) (hts_i i)).symm
    let c_i : Fin n → ℝ := fun i =>
      ∫ z, (d - (p.A + p.σ) * ((ls i).liftMap z).im - p.b * ((ls i).liftMap z).re - p.σ * (ls i).argument z) * ψ i z
    have heval_i (i : Fin n) (H : PlaneField) :
        (ls i).field p (θ 1) H (ψ i) = shift H (θ 0 * p.σ) (Φ_i i) + c_i i :=
      ((hfield_eval (ls i) (hls i)).2.2.2 (hopen_i i) (hconf_i i)).1 H (ψ i)
    have hsum_H (H : PlaneField) :
        (∑ i, (ls i).field p (θ 1) H (ψ i)) = shift H (θ 0 * p.σ) (∑ i, Φ_i i) + ∑ i, c_i i := by
      simp_rw [heval_i, Finset.sum_add_distrib, map_sum]
    have hts_sum : tsupport ((∑ i, Φ_i i : PlaneTest) : ℂ → ℝ) ⊆ ec.slitRegion := by
      have hcoe : ((∑ i, Φ_i i : PlaneTest) : ℂ → ℝ) = fun z => ∑ i, (Φ_i i : ℂ → ℝ) z := by
        funext z; simp
      rw [hcoe]
      have haux (s : Finset (Fin n)) : tsupport (fun z => ∑ i ∈ s, (Φ_i i : ℂ → ℝ) z) ⊆ ec.slitRegion := by
        induction s using Finset.induction with
        | empty => simp [tsupport_zero]
        | @insert a s ha ihs =>
          have heq : (fun z => ∑ i ∈ insert a s, (Φ_i i : ℂ → ℝ) z) =
              (Φ_i a : ℂ → ℝ) + fun z => ∑ i ∈ s, (Φ_i i : ℂ → ℝ) z := by
            funext z; simp [Finset.sum_insert ha]
          rw [heq]; exact (tsupport_add _ _).trans (union_subset ((hts_i a).trans (hsub_i a)) ihs)
      exact haux Finset.univ
    have hcf_all := hm_cf (∑ i, Φ_i i) hts_sum
    have hcf_each (i : Fin n) := hm_cf (Φ_i i) ((hts_i i).trans (hsub_i i))
    have hint_sum : ∫ z, m_∞ z * (∑ i, Φ_i i) z = ∑ i, ∫ z, m_∞ z * Φ_i i z := by
      have hcoe : (fun z => m_∞ z * (∑ i, Φ_i i) z) = fun z => ∑ i, m_∞ z * Φ_i i z := by
        funext z; simp [Finset.mul_sum]
      rw [hcoe, integral_finset_sum]
      intro i _
      have hts_sub : tsupport (Φ_i i : ℂ → ℝ) ⊆ ec.slitRegion := (hts_i i).trans (hsub_i i)
      have hcomp_int : IntegrableOn (fun z => m_∞ z * Φ_i i z) (tsupport (Φ_i i : ℂ → ℝ)) volume :=
        ((hm_harm.continuousOn.mono hts_sub).mul (Φ_i i).continuous.continuousOn).integrableOn_compact
          (Φ_i i).hasCompactSupport.isCompact
      rw [← integrableOn_univ, ← union_compl_self (tsupport (Φ_i i : ℂ → ℝ)), integrableOn_union]
      refine ⟨hcomp_int, ?_⟩
      exact (integrableOn_zero (μ := volume) (s := (tsupport (Φ_i i : ℂ → ℝ))ᶜ)).congr_fun
        (fun z hz => by simp [image_eq_zero_of_notMem_tsupport hz])
        (isClosed_tsupport _).isOpen_compl.measurableSet
    simp_rw [hsum_H, heval_i, N21_2.cis_add]
    rw [integral_mul_const, hcf_all, hcov_sum, hint_sum]
    simp_rw [integral_mul_const, hcf_each]
    unfold charGaussian
    have hcis_prod : ∀ f : Fin n → ℝ, cis (∑ i, f i) = ∏ i, cis (f i) := fun f => by
      unfold cis; simp only [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
    rw [hcis_prod, hcis_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    have hexp_prod : Complex.exp (-(∑ i, greenCov ec.slitRegion (Φ_i i) (Φ_i i)) / 2 : ℝ) =
        ∏ i, Complex.exp (-(greenCov ec.slitRegion (Φ_i i) (Φ_i i)) / 2 : ℝ) := by
      rw [← Complex.exp_sum]
      congr 1; push_cast; rw [Finset.sum_div, ← Finset.sum_neg_distrib]; simp [neg_div]
    rw [hexp_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    ring

end IGBlueprint.Lib.N29_7
