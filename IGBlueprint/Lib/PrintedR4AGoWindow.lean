import IGBlueprint.Lib.PrintedR4AGoJoint
import IGBlueprint.Lib.PrintedR4AThinAE
import IGBlueprint.Lib.PrintedR4AGaugeT
import IGBlueprint.Lib.PrintedR4ACanon
import IGBlueprint.Lib.PrintedR4APInt
import QuantumZipper.Proofs.Thm11.CharFunRhs

/-!
# The two joint laws of field and stopped drive in one window

Two couplings of a field with a drive stopped at a sequence of times. Suppose the law of the stopped
drive of the first is absolutely continuous with respect to that of the second, and on the event that
the hull lies in a closed set and misses the singular point, both fields have the canonical
conditional characteristic function given the stopped drive. Then every statement about field and
stopped drive which holds almost surely on that event for the second coupling holds there for the
first.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace Complex Metric
open scoped Classical NNReal ENNReal Real ComplexConjugate
open QuantumZipper (H fwdHull)
open InteractingSLE InteractingSLE.StoppedPath InteractingSLE.Sec7.RandRestart LQGMetric
open SupercriticalConformalCovariance.GM24 (smoothDist)

namespace IGBlueprint.PrintedIV.R4A

variable {nL nR : ℕ}

/-- The hull at the `n`th time of a stopped state. -/
def stHull (n : ℕ) (s : C(ℝ≥0, DState nL nR) × (ℕ → ℝ≥0)) : Set ℂ :=
  fwdHull (drvC s.1 (s.2 n)) (s.2 n)

theorem stHull_subset (n : ℕ) (s : C(ℝ≥0, DState nL nR) × (ℕ → ℝ≥0)) : stHull n s ⊆ H :=
  fun _ h => h.1

/-- Missing a compact set of the half plane is measurable. -/
theorem measurableSet_disjoint_stHull_of_subset {K : Set ℂ} (hKc : IsCompact K) (hK : K ⊆ H)
    (n : ℕ) : MeasurableSet {s : C(ℝ≥0, DState nL nR) × (ℕ → ℝ≥0) | Disjoint K (stHull n s)} := by
  have e : {s : C(ℝ≥0, DState nL nR) × (ℕ → ℝ≥0) | Disjoint K (stHull n s)}
      = ⋃ N : ℕ, ⋂ j ∈ Ici N, {s | s.2 n ≤ gaugeT K j s.1} := by
    ext s
    simp only [mem_setOf_eq, mem_iUnion, mem_iInter, mem_Ici]
    constructor
    · intro h
      have h1 : K ⊆ H \ fwdHull (drvC s.1 (s.2 n)) (s.2 n) :=
        fun y hy => ⟨hK hy, Set.disjoint_left.1 h hy⟩
      exact eventually_atTop.1 (eventually_le_gaugeT hKc hK h1)
    · rintro ⟨N, hN⟩
      exact Set.disjoint_left.2 fun y hy => (subset_of_le_gaugeT hK (hN N le_rfl) hy).2
  rw [e]
  refine MeasurableSet.iUnion fun N => MeasurableSet.biInter (to_countable _) fun j _ => ?_
  exact measurableSet_le ((measurable_pi_apply n).comp measurable_snd)
    ((measurable_gaugeT hK).comp measurable_fst)

/-- Missing a compact set is measurable. -/
theorem measurableSet_disjoint_stHull {K : Set ℂ} (hKc : IsCompact K) (n : ℕ) :
    MeasurableSet {s : C(ℝ≥0, DState nL nR) × (ℕ → ℝ≥0) | Disjoint K (stHull n s)} := by
  set Kj : ℕ → Set ℂ := fun j => K ∩ {y | 1 / ((j : ℝ) + 1) ≤ y.im} with hKj
  have e : {s : C(ℝ≥0, DState nL nR) × (ℕ → ℝ≥0) | Disjoint K (stHull n s)}
      = ⋂ j : ℕ, {s | Disjoint (Kj j) (stHull n s)} := by
    ext s
    simp only [mem_setOf_eq, mem_iInter]
    refine ⟨fun h j => h.mono_left inter_subset_left, fun h => Set.disjoint_left.2 fun y hy hA => ?_⟩
    have hy0 : 0 < y.im := stHull_subset n s hA
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hy0
    exact Set.disjoint_left.1 (h j) ⟨hy, hj.le⟩ hA
  rw [e]
  refine MeasurableSet.iInter fun j => measurableSet_disjoint_stHull_of_subset
    (hKc.inter_right (isClosed_le continuous_const continuous_im)) (fun y hy => ?_) n
  exact lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / ((j : ℝ) + 1)) hy.2

/-- Lying in a closed set is measurable. -/
theorem measurableSet_stHull_subset {C : Set ℂ} (hC : IsClosed C) (n : ℕ) :
    MeasurableSet {s : C(ℝ≥0, DState nL nR) × (ℕ → ℝ≥0) | stHull n s ⊆ C} := by
  have hU : IsOpen Cᶜ := hC.isOpen_compl
  obtain ⟨F, hF, hFU, hFun, -⟩ := hU.exists_iUnion_isClosed
  set K : ℕ × ℕ → Set ℂ := fun p => F p.1 ∩ closedBall 0 p.2 with hKdef
  have e : {s : C(ℝ≥0, DState nL nR) × (ℕ → ℝ≥0) | stHull n s ⊆ C}
      = ⋂ p : ℕ × ℕ, {s | Disjoint (K p) (stHull n s)} := by
    ext s
    simp only [mem_setOf_eq, mem_iInter]
    constructor
    · intro h p
      exact Set.disjoint_left.2 fun y hy hA => hFU p.1 hy.1 (h hA)
    · intro h y hy
      by_contra hyC
      have h1 : y ∈ ⋃ i, F i := by rw [hFun]; exact hyC
      obtain ⟨i, hi⟩ := mem_iUnion.1 h1
      obtain ⟨j, hj⟩ := exists_nat_ge ‖y‖
      exact Set.disjoint_left.1 (h (i, j)) ⟨hi, mem_closedBall_zero_iff.2 hj⟩ hy
  rw [e]
  exact MeasurableSet.iInter fun p => measurableSet_disjoint_stHull
    ((isCompact_closedBall _ _).inter_left (hF p.1)) n

theorem measurable_infEDist_stHull (n : ℕ) (y : ℂ) :
    Measurable fun s : C(ℝ≥0, DState nL nR) × (ℕ → ℝ≥0) => infEDist y (stHull n s) := by
  refine measurable_of_Iio fun r => ?_
  have e : (fun s : C(ℝ≥0, DState nL nR) × (ℕ → ℝ≥0) => infEDist y (stHull n s)) ⁻¹' Iio r
      = ⋃ q ∈ {q : ℚ | ENNReal.ofReal q < r}, {s | Disjoint (closedBall y q) (stHull n s)}ᶜ := by
    ext s
    simp only [mem_preimage, mem_Iio, mem_iUnion, mem_setOf_eq, mem_compl_iff, exists_prop,
      Set.not_disjoint_iff, mem_closedBall']
    constructor
    · intro h
      obtain ⟨a, ha, hlt⟩ := infEDist_lt_iff.1 h
      rw [edist_dist] at hlt
      obtain ⟨c, hc1, hc2⟩ := exists_between hlt
      have hctop : c ≠ ⊤ := (hc2.trans_le le_top).ne
      have h3 : dist y a < c.toReal := (ENNReal.ofReal_lt_iff_lt_toReal dist_nonneg hctop).1 hc1
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h3
      have hq0 : (0 : ℝ) < q := lt_of_le_of_lt dist_nonneg hq1
      refine ⟨q, lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hq0.le).2 hq2
        |>.trans_le (ENNReal.ofReal_toReal hctop).le) hc2.le, a, hq1.le, ha⟩
    · rintro ⟨q, hq, a, ha, haA⟩
      refine lt_of_le_of_lt ((infEDist_le_edist_of_mem haA).trans ?_) hq
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal ha
  rw [e]
  exact MeasurableSet.biUnion (to_countable _) fun q _ =>
    (measurableSet_disjoint_stHull (isCompact_closedBall _ _) n).compl

/-- Thin neighbourhoods of the hull is a measurable property. -/
theorem measurableSet_thin_stHull {V : Set ℂ} (hV : MeasurableSet V) (n : ℕ) :
    MeasurableSet {s : C(ℝ≥0, DState nL nR) × (ℕ → ℝ≥0) |
      Tendsto (fun m : ℕ => (m + 1) * volume.real
        (V ∩ cthickening (5 * (2 ^ m)⁻¹) (stHull n s))) atTop (𝓝 0)} := by
  have hj : Measurable fun q : (C(ℝ≥0, DState nL nR) × (ℕ → ℝ≥0)) × ℂ =>
      infEDist q.2 (stHull n q.1) := by
    have h := measurable_uncurry_of_continuous_of_measurable
      (u := fun (y : ℂ) (s : C(ℝ≥0, DState nL nR) × (ℕ → ℝ≥0)) => infEDist y (stHull n s))
      (fun _ => continuous_infEDist) (fun y => measurable_infEDist_stHull n y)
    change Measurable ((Function.uncurry fun (y : ℂ) (s : C(ℝ≥0, DState nL nR) × (ℕ → ℝ≥0)) =>
      infEDist y (stHull n s)) ∘ Prod.swap)
    exact h.comp measurable_swap
  refine measurableSet_tendsto (𝓝 0) fun m => ?_
  refine measurable_const.mul (Measurable.ennreal_toReal ?_)
  have hS : MeasurableSet {q : (C(ℝ≥0, DState nL nR) × (ℕ → ℝ≥0)) × ℂ |
      q.2 ∈ V ∧ infEDist q.2 (stHull n q.1) ≤ ENNReal.ofReal (5 * (2 ^ m)⁻¹)} :=
    (measurable_snd hV).inter (measurableSet_le hj measurable_const)
  exact measurable_measure_prodMk_left (ν := volume) hS

theorem measurableSet_badCell_stHull (n : ℕ) (φ : TestOn upperHalfPlaneOpens) (m : ℕ) (k : ℤ × ℤ) :
    MeasurableSet (badCell (stHull (nL := nL) (nR := nR) n) φ m k) := by
  have hC : IsCompact (cellBox m k ∩ tsupport φ) :=
    φ.hasCompactSupport.isCompact.inter_left (isClosed_cellBox m k)
  have h0 : (0 : ℝ) ≤ (2 ^ m)⁻¹ := by positivity
  have e : badCell (stHull (nL := nL) (nR := nR) n) φ m k
      = {s | Disjoint (cthickening ((2 ^ m)⁻¹) (cellBox m k ∩ tsupport φ)) (stHull n s)}ᶜ := by
    ext s
    simp only [badCell, mem_setOf_eq, mem_compl_iff, Set.not_disjoint_iff,
      hC.cthickening_eq_biUnion_closedBall h0, mem_iUnion₂, mem_closedBall', exists_prop]
    constructor
    · rintro ⟨y, hy, a, ha, h⟩
      exact ⟨a, ⟨y, hy, h⟩, ha⟩
    · rintro ⟨a, ⟨y, hy, h⟩, ha⟩
      exact ⟨y, hy, a, ha, h⟩
  rw [e]
  exact (measurableSet_disjoint_stHull hC.cthickening n).compl

theorem measurableSet_goodCells_stHull (n : ℕ) (φ : TestOn upperHalfPlaneOpens) (m N : ℕ)
    (F : Finset (ℤ × ℤ)) :
    MeasurableSet {s | goodCells (stHull (nL := nL) (nR := nR) n) φ m N s = F} := by
  have e : {s | goodCells (stHull (nL := nL) (nR := nR) n) φ m N s = F}
      = ⋂ k : ℤ × ℤ, {s | (k ∈ cellsOf φ m N ∧ s ∉ badCell (stHull n) φ m k) ↔ k ∈ F} := by
    ext s
    simp only [mem_setOf_eq, mem_iInter, Finset.ext_iff, goodCells, Finset.mem_filter]
  rw [e]
  refine MeasurableSet.iInter fun k => ?_
  have hb := measurableSet_badCell_stHull (nL := nL) (nR := nR) n φ m k
  exact measurableSet_setOfPred.2 ((measurable_const.and (measurableSet_setOfPred.1 hb).not).iff
    measurable_const)

/-- Restricting both sides of an identity of set integrals to an event of the state. -/
theorem setIntegral_cond_preimage_congr {Ω D : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    {μ : Measure Ω} {S : Ω → D} (hS : Measurable S) {E G : Set D} (hG : MeasurableSet G)
    {f g : Ω → ℂ} (h : ∫ o in S ⁻¹' (G ∩ E), f o ∂μ = ∫ o in S ⁻¹' (G ∩ E), g o ∂μ) :
    ∫ o in S ⁻¹' G, f o ∂μ[|S ⁻¹' E] = ∫ o in S ⁻¹' G, g o ∂μ[|S ⁻¹' E] := by
  simp only [ProbabilityTheory.cond, Measure.restrict_smul, Measure.restrict_restrict (hS hG),
    ← preimage_inter]
  rw [integral_smul_measure, integral_smul_measure, h]

/-- **The transfer in one window.** -/
theorem window_transfer {κ α β : ℝ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {z : ℂ} (hz : 0 < z.im)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P Q : Measure Ω} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hPQ : P ≪ Q) (hQP : Q ≪ P)
    {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'} [IsProbabilityMeasure μ]
    {h : Ω → DistOn upperHalfPlaneOpens} {h' : Ω' → DistOn upperHalfPlaneOpens}
    (hhm : ∀ φ, Measurable fun o => h o φ) (hh'm : Measurable h')
    {u0 q0 K : ℂ → ℝ} (hu0 : ContinuousOn u0 H)
    (hX : IsZBGFFProcess upperHalfPlaneOpens (fun φ o => h o φ - ∫ y, u0 y * φ y) P)
    (hq0 : ContinuousOn q0 H)
    (hX' : IsZBGFFProcess upperHalfPlaneOpens (fun φ p => h' p φ - ∫ y, q0 y * φ y) μ)
    (hmK : ContinuousOn (fun y => mirrorPart α β z y - K y) H)
    (n : ℕ) {Z : Ω' → C(ℝ≥0, DState nL nR)} {c : ℕ → Ω' → ℝ≥0}
    {Y : Ω → C(ℝ≥0, DState nL nR)} {σ : ℕ → Ω → ℝ≥0} (mZ : Measurable Z)
    (mc : ∀ k, Measurable (c k)) (mY : Measurable Y) (mσ : ∀ k, Measurable (σ k))
    (hac : μ.map (fun p => (Z p, fun k => c (min k n) p))
      ≪ P.map (fun o => (Y o, fun k => σ (min k n) o)))
    (hvol : ∀ᵐ o ∂P, ∀ V : Set ℂ, IsCompact V → V ⊆ H → Tendsto (fun m : ℕ => (m + 1) * volume.real
      (V ∩ cthickening (5 * (2 ^ m)⁻¹) (fwdHull (drvC (Y o) (σ n o)) (σ n o)))) atTop (𝓝 0))
    (h0Z : ∀ᵐ p ∂μ, (Z p 0).1 = 0) (h0Y : ∀ᵐ o ∂P, (Y o 0).1 = 0)
    (hk1 : ∀ (φ : TestOn upperHalfPlaneOpens) (G : Set (C(ℝ≥0, DState nL nR) × (ℕ → ℝ≥0))),
      MeasurableSet G → (∀ s ∈ G, Disjoint (tsupport φ) (stHull n s)) →
      ∫ p in (fun p => (Z p, fun k => c (min k n) p)) ⁻¹' G, cexp (I * (h' p φ : ℂ)) ∂μ
        = ∫ p in (fun p => (Z p, fun k => c (min k n) p)) ⁻¹' G,
            canonVal κ α β 1 ρL ρR z φ (Z p, c n p) ∂μ)
    {C : Set ℂ} (hC : IsClosed C)
    (hk2 : ∀ (φ : TestOn upperHalfPlaneOpens) (G : Set (C(ℝ≥0, DState nL nR) × (ℕ → ℝ≥0))),
      MeasurableSet G →
      (∀ s ∈ G, Disjoint (tsupport φ) (stHull n s) ∧ stHull n s ⊆ C ∧ z ∈ H \ stHull n s) →
      ∫ o in (fun o => (Y o, fun k => σ (min k n) o)) ⁻¹' G,
          cexp (I * ((h o φ + ∫ y, (mirrorPart α β z y - K y) * φ y : ℝ) : ℂ)) ∂Q
        = ∫ o in (fun o => (Y o, fun k => σ (min k n) o)) ⁻¹' G,
            canonVal κ α β 1 ρL ρR z φ (Y o, σ n o) ∂Q)
    {A : Set (DistOn upperHalfPlaneOpens × (C(ℝ≥0, DState nL nR) × (ℕ → ℝ≥0)))}
    (hA : MeasurableSet A)
    (hQA : ∀ᵐ o ∂Q, stHull n (Y o, fun k => σ (min k n) o) ⊆ C →
      z ∉ stHull n (Y o, fun k => σ (min k n) o) →
      (h o + smoothDist upperHalfPlaneOpens (fun y => mirrorPart α β z y - K y),
        (Y o, fun k => σ (min k n) o)) ∈ A) :
    ∀ᵐ p ∂μ, stHull n (Z p, fun k => c (min k n) p) ⊆ C →
      z ∉ stHull n (Z p, fun k => c (min k n) p) → (h' p, (Z p, fun k => c (min k n) p)) ∈ A := by
  set S1 : Ω' → C(ℝ≥0, DState nL nR) × (ℕ → ℝ≥0) := fun p => (Z p, fun k => c (min k n) p) with hS1d
  set S2 : Ω → C(ℝ≥0, DState nL nR) × (ℕ → ℝ≥0) := fun o => (Y o, fun k => σ (min k n) o) with hS2d
  have hS1 : Measurable S1 := mZ.prodMk (measurable_pi_iff.2 fun k => mc _)
  have hS2 : Measurable S2 := mY.prodMk (measurable_pi_iff.2 fun k => mσ _)
  have e1n : ∀ p, (S1 p).2 n = c n p := fun p => by simp [hS1d]
  have e2n : ∀ o, (S2 o).2 n = σ n o := fun o => by simp [hS2d]
  set E : Set (C(ℝ≥0, DState nL nR) × (ℕ → ℝ≥0)) :=
    {s | (s.1 0).1 = 0 ∧ stHull n s ⊆ C ∧ z ∉ stHull n s} with hEd
  have hzm : MeasurableSet
      {s : C(ℝ≥0, DState nL nR) × (ℕ → ℝ≥0) | z ∉ stHull n s} := by
    have := measurableSet_disjoint_stHull (nL := nL) (nR := nR) (K := {z}) isCompact_singleton n
    simpa only [Set.disjoint_singleton_left] using this
  have hEm : MeasurableSet E := by
    refine MeasurableSet.inter ?_ ((measurableSet_stHull_subset hC n).inter hzm)
    exact measurableSet_eq_fun (measurable_fst.comp
      ((continuous_eval_const (0 : ℝ≥0)).measurable.comp measurable_fst))
      measurable_const
  suffices hmain : ∀ᵐ p ∂μ, S1 p ∈ E → (h' p, S1 p) ∈ A by
    filter_upwards [hmain, h0Z] with p hp h0 h1 h2 using hp ⟨h0, h1, h2⟩
  by_cases hμE : μ (S1 ⁻¹' E) = 0
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hμE] with p hp h using absurd h hp
  have hPE : P (S2 ⁻¹' E) ≠ 0 := by
    intro h0
    refine hμE ?_
    have h1 : P.map S2 E = 0 := by rw [Measure.map_apply hS2 hEm]; exact h0
    have h2 := hac h1
    rwa [Measure.map_apply hS1 hEm] at h2
  have hQE : Q (S2 ⁻¹' E) ≠ 0 := fun h0 => hPE (hPQ h0)
  set μ1 := μ[|S1 ⁻¹' E] with hμ1
  set μ2 := Q[|S2 ⁻¹' E] with hμ2
  have : IsProbabilityMeasure μ1 := cond_isProbabilityMeasure hμE
  have : IsProbabilityMeasure μ2 := cond_isProbabilityMeasure hQE
  have hμ1ac : μ1 ≪ μ := cond_absolutelyContinuous
  have hμ2ac : μ2 ≪ Q := cond_absolutelyContinuous
  set h2 : Ω → DistOn upperHalfPlaneOpens := fun o =>
    h o + smoothDist upperHalfPlaneOpens (fun y => mirrorPart α β z y - K y) with hh2d
  have h2app : ∀ o (φ : TestOn upperHalfPlaneOpens),
      h2 o φ = h o φ + ∫ y, (mirrorPart α β z y - K y) * φ y := by
    intro o φ
    change h o φ + smoothDist upperHalfPlaneOpens _ φ = _
    rw [SupercriticalConformalCovariance.GM24.smoothDist_apply (B := upperHalfPlaneOpens) hmK]
    exact congrArg _ (integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _))
  set Kv : TestOn upperHalfPlaneOpens → C(ℝ≥0, DState nL nR) × (ℕ → ℝ≥0) → ℂ := fun ψ s =>
    if ‖canonVal κ α β 1 ρL ρR z ψ (s.1, s.2 n)‖ ≤ 1
    then canonVal κ α β 1 ρL ρR z ψ (s.1, s.2 n) else 0 with hKv
  have hcm : ∀ ψ : TestOn upperHalfPlaneOpens,
      Measurable fun s : C(ℝ≥0, DState nL nR) × (ℕ → ℝ≥0) =>
        canonVal κ α β 1 ρL ρR z ψ (s.1, s.2 n) := fun ψ =>
    measurable_canonVal measurable_fst ((measurable_pi_apply n).comp measurable_snd)
      ψ.continuous.measurable
  have hzH : z ∈ H := hz
  have hbound : ∀ (ψ : TestOn upperHalfPlaneOpens) s, s ∈ E →
      Disjoint (tsupport ψ) (stHull n s) → Kv ψ s = canonVal κ α β 1 ρL ρR z ψ (s.1, s.2 n) := by
    intro ψ s hs hd
    refine if_pos (norm_canonVal_le hs.1 ⟨hzH, hs.2.2⟩ fun y hy => ?_)
    exact ⟨ψ.tsupport_subset hy, Set.disjoint_left.1 hd hy⟩
  have key : μ1.map (fun p => (h' p, S1 p)) ≪ μ2.map (fun o => (h2 o, S2 o)) := by
    refine map_pair_absolutelyContinuous_of_kernel (U := upperHalfPlaneOpens) (h1 := h') (h2 := h2)
      (S1 := S1) (S2 := S2) (Good := fun ψ s => Disjoint (tsupport ψ) (stHull n s)) (K := Kv)
      (fun ψ => (measurable_distOn_iff.1 hh'm) ψ)
      (fun ψ => by simp only [h2app]; exact (hhm ψ).add_const _) hS1 hS2 ?_
      (fun ψ => Measurable.ite (measurableSet_le (hcm ψ).norm measurable_const) (hcm ψ)
        measurable_const)
      (fun ψ s => ?_) (fun ψ G hG hGood => ?_) (fun ψ G hG hGood => ?_) (fun φ => ?_)
    · refine Measure.AbsolutelyContinuous.mk fun B hB h0 => ?_
      rw [Measure.map_apply hS2 hB, hμ2, cond_apply (hS2 hEm), mul_eq_zero] at h0
      have h1 : Q (S2 ⁻¹' E ∩ S2 ⁻¹' B) = 0 :=
        h0.resolve_left (ENNReal.inv_ne_zero.2 (measure_ne_top _ _))
      have h3 : P.map S2 (E ∩ B) = 0 := by
        rw [Measure.map_apply hS2 (hEm.inter hB)]
        exact hPQ h1
      have h4 := hac h3
      rw [Measure.map_apply hS1 (hEm.inter hB)] at h4
      rw [Measure.map_apply hS1 hB, hμ1, cond_apply (hS1 hEm), ← preimage_inter, h4, mul_zero]
    · simp only [hKv]
      split_ifs with h1
      · exact h1
      · simp
    · refine setIntegral_cond_preimage_congr hS1 hG ?_
      rw [hk1 ψ (G ∩ E) (hG.inter hEm) fun s hs => hGood s hs.1]
      refine setIntegral_congr_fun (hS1 (hG.inter hEm)) fun p hp => ?_
      rw [hbound ψ (S1 p) hp.2 (hGood _ hp.1), e1n]
    · refine setIntegral_cond_preimage_congr hS2 hG ?_
      simp only [h2app]
      rw [hk2 ψ (G ∩ E) (hG.inter hEm) fun s hs => ⟨hGood s hs.1, hs.2.2.1, hzH, hs.2.2.2⟩]
      refine setIntegral_congr_fun (hS2 (hG.inter hEm)) fun o ho => ?_
      rw [hbound ψ (S2 o) ho.2 (hGood _ ho.1), e2n]
    · have hsupp : IsCompact (tsupport φ) := φ.hasCompactSupport.isCompact
      obtain ⟨δ, hδ, hδH⟩ :=
        hsupp.exists_cthickening_subset_open QuantumZipper.isOpen_H (φ.tsupport_subset)
      set V := cthickening δ (tsupport φ) with hVd
      have hV : IsCompact V := hsupp.cthickening
      obtain ⟨R, hR⟩ := hsupp.isBounded.exists_norm_le
      obtain ⟨N, hN⟩ := exists_nat_ge R
      have hN' : ∀ x ∈ tsupport φ, ‖x‖ ≤ N := fun x hx => (hR x hx).trans hN
      refine ⟨fun m s => cutOn φ m (goodCells (stHull n) φ m N s), fun m => ?_, fun m ψ => ?_,
        fun m s => disjoint_tsupport_cutOn_good (stHull n) φ m N s, ?_, ?_⟩
      · exact (countable_range fun F : Finset (ℤ × ℤ) => cutOn φ m F).mono
          (range_subset_iff.2 fun s => mem_range_self _)
      · have e : (fun s : C(ℝ≥0, DState nL nR) × (ℕ → ℝ≥0) =>
              cutOn φ m (goodCells (stHull n) φ m N s)) ⁻¹' {ψ}
            = ⋃ F ∈ {F : Finset (ℤ × ℤ) | cutOn φ m F = ψ},
                {s | goodCells (stHull n) φ m N s = F} := by
          ext s
          simp
        rw [e]
        exact MeasurableSet.biUnion (to_countable _) fun F _ =>
          measurableSet_goodCells_stHull n φ m N F
      · have hT := measurableSet_thin_stHull (nL := nL) (nR := nR) hV.measurableSet n
        have h1 : ∀ᵐ s ∂P.map S2, s ∈ {s | Tendsto (fun m : ℕ => (m + 1) * volume.real
            (V ∩ cthickening (5 * (2 ^ m)⁻¹) (stHull n s))) atTop (𝓝 0)} := by
          refine (ae_map_iff hS2.aemeasurable hT).2 ?_
          filter_upwards [hvol] with o ho
          have := ho V hV hδH
          simpa only [mem_setOf_eq, stHull, e2n] using this
        have h3 := ae_of_ae_map hS1.aemeasurable (hac.ae_le h1)
        refine hμ1ac.ae_le ?_
        filter_upwards [h3, ae_tendsto_apply_cutOn hq0 hX' φ hN' hV hδ Subset.rfl] with p hp hc
        exact hc (stHull n (S1 p)) hp
      · have hu : ContinuousOn (fun y => u0 y + (mirrorPart α β z y - K y)) H := hu0.add hmK
        have hX2 : IsZBGFFProcess upperHalfPlaneOpens
            (fun ψ o => h2 o ψ - ∫ y, (u0 y + (mirrorPart α β z y - K y)) * ψ y) P := by
          convert hX using 1
          funext ψ o
          have i1 : Integrable fun x => u0 x * ψ x := by
            simpa only [mul_comm] using
              SupercriticalConformalCovariance.GM24.integrable_test_mul
                (B := upperHalfPlaneOpens) hu0 ψ
          have i2 : Integrable fun x => (mirrorPart α β z x - K x) * ψ x := by
            simpa only [mul_comm] using
              SupercriticalConformalCovariance.GM24.integrable_test_mul
                (B := upperHalfPlaneOpens) hmK ψ
          have e : ∫ y, (u0 y + (mirrorPart α β z y - K y)) * ψ y
              = (∫ y, u0 y * ψ y) + ∫ y, (mirrorPart α β z y - K y) * ψ y := by
            rw [← integral_add i1 i2]
            exact integral_congr_ae (Eventually.of_forall fun y => add_mul _ _ _)
          rw [h2app, e]
          ring
        refine (hμ2ac.trans hQP).ae_le ?_
        filter_upwards [hvol, ae_tendsto_apply_cutOn hu hX2 φ hN' hV hδ Subset.rfl] with o ho hc
        have h1 := ho V hV hδH
        refine hc (stHull n (S2 o)) ?_
        simpa only [stHull, e2n] using h1
  have h2ac : ∀ᵐ o ∂μ2, (h2 o, S2 o) ∈ A := by
    have h3 : ∀ᵐ o ∂μ2, o ∈ S2 ⁻¹' E := ae_cond_mem (hS2 hEm)
    filter_upwards [h3, hμ2ac.ae_le hQA] with o ho h4 using h4 ho.2.1 ho.2.2
  have hm2 : Measurable fun o => (h2 o, S2 o) :=
    (measurable_distOn_iff.2 fun ψ => by simp only [h2app]; exact (hhm ψ).add_const _).prodMk hS2
  have hm1 : Measurable fun p => (h' p, S1 p) := hh'm.prodMk hS1
  have h5 : ∀ᵐ x ∂μ2.map (fun o => (h2 o, S2 o)), x ∈ A := (ae_map_iff hm2.aemeasurable hA).2 h2ac
  have h6 : ∀ᵐ p ∂μ1, (h' p, S1 p) ∈ A := ae_of_ae_map hm1.aemeasurable (key.ae_le h5)
  rw [hμ1, ProbabilityTheory.cond, Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.2 (measure_ne_top _ _)),
    ae_restrict_iff' (hS1 hEm)] at h6
  exact h6

end IGBlueprint.PrintedIV.R4A
