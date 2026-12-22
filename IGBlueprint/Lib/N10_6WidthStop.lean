import IGBlueprint.Lib.N10_5Zone

/-!
# Node 10.6: optional stopping for a test function up to the first exit

The localization of node 10.5 (`N10_5Zone`) for an arbitrary open set `U`, gauge `Q` and test
function `Φ` of the frozen coordinates `(W - √q B, V, B)`.

* `Ord`, `StrictOrd`: the order of the force points around the driver;
* `Test`: the generator of `Φ` is nonpositive below the level `q₀` of the gauge, and `Φ + c ≥ 0`;
* `tail_exit`: **the first exit from `{Q < q₀}` with `Φ + c ≥ v`** has probability at most
  `(Φ(0) + c)/v`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N10_6

open N2_6
open N10_5 (sat integral_norm_lamG_le_of)

variable {nL nR : ℕ}

/-- The driver read from the frozen coordinates. -/
def cW (q : ℝ) (z : Co nL nR × ℝ) : ℝ := z.1.1 + Real.sqrt q * z.2

/-- The density of the frozen coordinates. -/
def cdens (q : ℝ) (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (z : Co nL nR × ℝ) : Co nL nR :=
  (∑ j, ρL j / (cW q z - z.1.2.1 j) + ∑ i, ρR i / (cW q z - z.1.2.2 i),
    fun j => 2 / (z.1.2.1 j - cW q z), fun i => 2 / (z.1.2.2 i - cW q z))

/-- The order of the force points around the driver. -/
def Ord (q : ℝ) (z : Co nL nR × ℝ) : Prop :=
  (∀ j, z.1.2.1 j ≤ cW q z) ∧ (∀ i, cW q z ≤ z.1.2.2 i) ∧ Antitone z.1.2.1 ∧ Monotone z.1.2.2

/-- The order of the force points away from the collisions. -/
def StrictOrd (q : ℝ) (z : Co nL nR × ℝ) : Prop :=
  (∀ j, z.1.2.1 j < cW q z) ∧ (∀ i, cW q z < z.1.2.2 i) ∧ Antitone z.1.2.1 ∧ Monotone z.1.2.2

/-- A test function with nonpositive generator below the level `q₀` of the gauge `Q`. -/
structure Test (q : ℝ) (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (U : Set (Co nL nR × ℝ))
    (Q Φ : Co nL nR × ℝ → ℝ) (q0 c : ℝ) : Prop where
  isOpen : IsOpen U
  compl : Uᶜ.Nonempty
  contQ : ContinuousOn Q U
  smooth : ContDiffOn ℝ 3 Φ U
  meas : Measurable Φ
  gen : ∀ z ∈ U, StrictOrd q z → Q z ≤ q0 →
    InteractingSLE.Ito.itoGen Φ z (cdens q ρL ρR z) ≤ 0
  low : ∀ z ∈ U, Ord q z → 0 ≤ Φ z + c

variable {Ω : Type*} {S : Proc Ω nL nR} {G : Set Ω} {T : ℕ → Ω → ℝ≥0}

/-- The coordinates of a path before the lifetime are ordered. -/
theorem ord_sat {ω : Ω} (hG : S.Good T ω) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < S.ζ ω) :
    Ord S.q (sat S t ω) := by
  obtain ⟨hpath, -, -⟩ := hG
  obtain ⟨-, -, -, -, -, -, hanti, hLw, hwR, hmono, -⟩ := hpath
  have hW : cW S.q (sat S t ω) = S.W t ω := by
    simp only [cW, sat, Proc.cof, sub_add_cancel]
  refine ⟨fun j => ?_, fun i => ?_, hanti t ht, hmono t ht⟩
  · rw [hW]; exact hLw t ht j
  · rw [hW]; exact hwR t ht i

/-! ### The localizing time -/

/-- The localizing time at level `n` (keep set and announcing time). -/
def ssig (U : Set (Co nL nR × ℝ)) (Q : Co nL nR × ℝ → ℝ) (S : Proc Ω nL nR) (G : Set Ω) (T : ℕ → Ω → ℝ≥0) (q0 : ℝ) (n : ℕ)
    (ω : Ω) : ℝ≥0 :=
  min (InteractingSLE.Zhan.locStop G (S.Lam G (T n)) (S.Bg G) U Q q0 n ω) (T n ω)

/-- The coordinates at the localizing time. -/
def sZ (U : Set (Co nL nR × ℝ)) (Q : Co nL nR × ℝ → ℝ) (S : Proc Ω nL nR) (G : Set Ω) (T : ℕ → Ω → ℝ≥0) (q0 : ℝ) (n : ℕ)
    (ω : Ω) : Co nL nR × ℝ :=
  (S.Lam G (T n) (ssig U Q S G T q0 n ω) ω, S.Bg G (ssig U Q S G T q0 n ω) ω)

variable {U : Set (Co nL nR × ℝ)} {Q Φ : Co nL nR × ℝ → ℝ} {q0 c : ℝ} {n : ℕ}

theorem ssig_le_T (ω : Ω) : ssig U Q S G T q0 n ω ≤ T n ω := min_le_right _ _

theorem ssig_le_n (ω : Ω) : ssig U Q S G T q0 n ω ≤ n :=
  (min_le_left _ _).trans (InteractingSLE.Zhan.locStop_le ω)

theorem isStoppingTime_ssig (hQ : ContinuousOn Q U) {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓖 : Filtration ℝ≥0 mΩ}
    (hB : InteractingSLE.IsFilteredBrownianReal 𝓖 (S.Bg G) P)
    (hG : ∀ ω ∈ G, S.Good T ω) (hGm : MeasurableSet[𝓖 0] G)
    (hΛm : ∀ t, Measurable[𝓖 t] (S.Lam G (T n) t))
    (hT : IsStoppingTime 𝓖 fun ω => (T n ω : WithTop ℝ≥0)) :
    IsStoppingTime 𝓖 fun ω => (ssig U Q S G T q0 n ω : WithTop ℝ≥0) := by
  have hloc := InteractingSLE.Zhan.isStoppingTime_locStop (L := q0) (n := n) hB
    (Proc.continuous_Bg hG) hQ hΛm (Proc.continuous_Lam hG n) hGm
  simp only [ssig, WithTop.coe_min]
  exact hloc.min hT

theorem mem_keepSet_of_le_ssig (hQ : ContinuousOn Q U) (hq : 0 < S.q) (hG : ∀ ω ∈ G, S.Good T ω)
    (hX0 : S.z0 ∉ InteractingSLE.Zhan.exitSet U Q q0 n)
    {ω : Ω} {t : ℝ≥0} (ht : t ≤ ssig U Q S G T q0 n ω) :
    (S.Lam G (T n) t ω, S.Bg G t ω) ∈ InteractingSLE.Zhan.keepSet U Q q0 n :=
  InteractingSLE.Zhan.pathX_mem_keepSet (Proc.continuous_Bg hG) hQ
    (Proc.continuous_Lam hG n) (Proc.Lam_zero hq hG n) (Proc.Bg_zero hq hG) hX0
    (ht.trans (min_le_left _ _))

/-! ### The drift and optional stopping -/

/-- **The generator of the test function is nonpositive** for almost every time up to `ssig`. -/
theorem ae_itoGen_le (hok : Test S.q S.ρL S.ρR U Q Φ q0 c) (hq : 0 < S.q)
    (hG : ∀ ω ∈ G, S.Good T ω)
    (hX0 : S.z0 ∉ InteractingSLE.Zhan.exitSet U Q q0 n) (ω : Ω) :
    ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) (ssig U Q S G T q0 n ω))),
      InteractingSLE.Ito.itoGen Φ (S.Lam G (T n) s.toNNReal ω, S.Bg G s.toNNReal ω)
        (S.lamG G s ω) ≤ 0 := by
  by_cases hω : ω ∈ G
  swap
  · have h0 : ssig U Q S G T q0 n ω = 0 := by
      simp only [ssig, InteractingSLE.Zhan.locStop, hω, ↓reduceIte]
      exact min_eq_left zero_le
    rw [h0]
    have h0' : volume (Icc (0 : ℝ) ((0 : ℝ≥0) : ℝ)) = 0 := by simp
    refine (ae_restrict_iff' measurableSet_Icc).2 ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0'] with s hs h
    exact absurd h hs
  obtain ⟨hpath, -, hTm⟩ := hG ω hω
  obtain ⟨-, -, -, -, -, -, hanti, hLw, hwR, hmono, -, -, -, -, -, hcolL, hcolR, -⟩ := hpath
  have hnull : ∀ᵐ s : ℝ ∂volume, 0 ≤ s → (s.toNNReal : ℝ≥0∞) < S.ζ ω →
      (∀ j, S.W s.toNNReal ω ≠ S.VL j s.toNNReal ω) ∧
        ∀ i, S.W s.toNNReal ω ≠ S.VR i s.toNNReal ω := by
    have hL : ∀ j, ∀ᵐ s : ℝ ∂volume, 0 ≤ s → (s.toNNReal : ℝ≥0∞) < S.ζ ω →
        S.W s.toNNReal ω ≠ S.VL j s.toNNReal ω := fun j => by
      rw [ae_iff]
      refine measure_mono_null (fun s hs => ?_) (hcolL j)
      simp only [mem_ofPred_eq, not_forall, not_not] at hs
      obtain ⟨h0, hζ, he⟩ := hs
      exact ⟨h0, hζ, he⟩
    have hR : ∀ i, ∀ᵐ s : ℝ ∂volume, 0 ≤ s → (s.toNNReal : ℝ≥0∞) < S.ζ ω →
        S.W s.toNNReal ω ≠ S.VR i s.toNNReal ω := fun i => by
      rw [ae_iff]
      refine measure_mono_null (fun s hs => ?_) (hcolR i)
      simp only [mem_ofPred_eq, not_forall, not_not] at hs
      obtain ⟨h0, hζ, he⟩ := hs
      exact ⟨h0, hζ, he⟩
    filter_upwards [ae_all_iff.2 hL, ae_all_iff.2 hR] with s h1 h2 h0 hζ
    exact ⟨fun j => h1 j h0 hζ, fun i => h2 i h0 hζ⟩
  refine (ae_restrict_iff' measurableSet_Icc).2 ?_
  filter_upwards [hnull] with s hs hsI
  set t := s.toNNReal with htdef
  have hts : t ≤ ssig U Q S G T q0 n ω := Real.toNNReal_le_iff_le_coe.2 hsI.2
  have htT : t ≤ T n ω := hts.trans (ssig_le_T ω)
  have htζ : (t : ℝ≥0∞) < S.ζ ω := lt_of_le_of_lt (ENNReal.coe_le_coe.2 htT) (hTm n)
  have hs' := hs hsI.1 htζ
  have hkeep := mem_keepSet_of_le_ssig hok.contQ hq hG hX0 hts
  set z : Co nL nR × ℝ := (S.Lam G (T n) t ω, S.Bg G t ω) with hzdef
  have hU : z ∈ U := InteractingSLE.Zhan.mem_of_one_div_le_infDist hkeep.1
  have hWz : cW S.q z = S.W t ω := by
    rw [hzdef, Proc.Lam_of_le hω htT]
    simp only [cW, Proc.cof, Proc.Bg, hω, ↓reduceIte, sub_add_cancel]
  have eR : ∀ i, z.1.2.2 i = S.VR i t ω := fun i => by
    rw [hzdef, Proc.Lam_of_le hω htT]; rfl
  have eL : ∀ j, z.1.2.1 j = S.VL j t ω := fun j => by
    rw [hzdef, Proc.Lam_of_le hω htT]; rfl
  have hlam : S.lamG G s ω = cdens S.q S.ρL S.ρR z := by
    simp only [Proc.lamG, hω, ↓reduceIte, cdens, Proc.lamc]
    simp only [← htdef, hWz, eR, eL]
  rw [hlam]
  refine hok.gen z hU ⟨fun j => ?_, fun i => ?_, fun i j hij => ?_, fun i j hij => ?_⟩ hkeep.2.2
  · rw [hWz, eL]
    exact lt_of_le_of_ne (hLw t htζ j) (Ne.symm (hs'.1 j))
  · rw [hWz, eR]
    exact lt_of_le_of_ne (hwR t htζ i) (hs'.2 i)
  · rw [eL, eL]
    exact hanti t htζ hij
  · rw [eR, eR]
    exact hmono t htζ hij

theorem measurable_sZ (hQ : ContinuousOn Q U) (hG : ∀ ω ∈ G, S.Good T ω) {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {𝓖 : Filtration ℝ≥0 mΩ} (hGm : MeasurableSet[𝓖 0] G)
    (hW : InteractingSLE.AdaptedBefore 𝓖 S.ζ S.W)
    (hVL : ∀ j, InteractingSLE.AdaptedBefore 𝓖 S.ζ (S.VL j))
    (hVR : ∀ i, InteractingSLE.AdaptedBefore 𝓖 S.ζ (S.VR i))
    (hBm : ∀ t, Measurable[𝓖 t] (S.B t))
    (hBg : InteractingSLE.IsFilteredBrownianReal 𝓖 (S.Bg G) P)
    (hT : ∀ m, IsStoppingTime 𝓖 fun ω => (T m ω : WithTop ℝ≥0)) :
    Measurable (sZ U Q S G T q0 n) := by
  have hΛm : ∀ t, Measurable[𝓖 t] (S.Lam G (T n) t) :=
    Proc.measurable_Lam hW hVL hVR hBm hGm hG (hT n)
  have hBgm : ∀ t, Measurable[𝓖 t] (S.Bg G t) := fun t => hBg.2.1 t
  have hσ : IsStoppingTime 𝓖 fun ω => (ssig U Q S G T q0 n ω : WithTop ℝ≥0) :=
    isStoppingTime_ssig hQ hBg hG hGm hΛm (hT n)
  have hK : ∀ s, Measurable[𝓖 s] fun ω => ((S.Lam G (T n) s ω, S.Bg G s ω) : Co nL nR × ℝ) :=
    fun s => (hΛm s).prodMk (hBgm s)
  have h := InteractingSLE.Ito.measurable_stopped_of_agree
    (X := fun s ω => ((S.Lam G (T n) s ω, S.Bg G s ω) : Co nL nR × ℝ)) hσ hK MeasurableSet.univ 0
    (fun _ _ _ _ => rfl)
    (fun ω _ => ((Proc.continuous_Lam hG n ω).prodMk (Proc.continuous_Bg hG ω)).continuousOn) n
  convert h.mono (𝓖.le n) le_rfl using 1
  funext ω
  simp only [sZ, mem_univ, ↓reduceIte, min_eq_right (ssig_le_n ω)]

/-- **Optional stopping for the test function.** -/
theorem integral_test_le {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓖 : Filtration ℝ≥0 mΩ} (hok : Test S.q S.ρL S.ρR U Q Φ q0 c)
    (hq : 0 < S.q) (hG : ∀ ω ∈ G, S.Good T ω) (hGm : MeasurableSet[𝓖 0] G)
    (hW : InteractingSLE.AdaptedBefore 𝓖 S.ζ S.W)
    (hVL : ∀ j, InteractingSLE.AdaptedBefore 𝓖 S.ζ (S.VL j))
    (hVR : ∀ i, InteractingSLE.AdaptedBefore 𝓖 S.ζ (S.VR i))
    (hBm : ∀ t, Measurable[𝓖 t] (S.B t))
    (hBg : InteractingSLE.IsFilteredBrownianReal 𝓖 (S.Bg G) P)
    (hT : ∀ m, IsStoppingTime 𝓖 fun ω => (T m ω : WithTop ℝ≥0))
    (hX0 : S.z0 ∉ InteractingSLE.Zhan.exitSet U Q q0 n) :
    Integrable (fun ω => Φ (sZ U Q S G T q0 n ω)) P ∧
      ∫ ω, Φ (sZ U Q S G T q0 n ω) ∂P ≤ Φ S.z0 := by
  have hΛm : ∀ t, Measurable[𝓖 t] (S.Lam G (T n) t) :=
    Proc.measurable_Lam hW hVL hVR hBm hGm hG (hT n)
  have hσ : IsStoppingTime 𝓖 fun ω => (ssig U Q S G T q0 n ω : WithTop ℝ≥0) :=
    isStoppingTime_ssig hok.contQ hBg hG hGm hΛm (hT n)
  have hZm : Measurable (sZ U Q S G T q0 n) :=
    measurable_sZ hok.contQ hG hGm hW hVL hVR hBm hBg hT
  have hwm : Measurable fun ω => Φ (sZ U Q S G T q0 n ω) := hok.meas.comp hZm
  have hcd : ContDiffOn ℝ 3 Φ U := hok.smooth
  have hnorm : ∀ ω, ‖((S.Lam G (T n) (ssig U Q S G T q0 n ω) ω,
      S.Bg G (ssig U Q S G T q0 n ω) ω) : Co nL nR × ℝ)‖ ≤ n := fun ω =>
    (mem_keepSet_of_le_ssig hok.contQ hq hG hX0 (ω := ω) le_rfl).2.1
  have hOS := integral_stopped_le_of_drift (P := P) (𝓖 := 𝓖) (B := S.Bg G) (U := U)
    (Φ := Φ) (Kc := InteractingSLE.Zhan.keepSet U Q q0 n)
    (σ := fun ω => ssig U Q S G T q0 n ω) (N := (n : ℝ≥0)) (Λ := S.Lam G (T n)) (lam := S.lamG G)
    (z₀ := S.z0)
    hBg (Proc.continuous_Bg hG) hok.isOpen hcd
    (InteractingSLE.Zhan.isCompact_keepSet hok.contQ)
    InteractingSLE.Zhan.keepSet_subset hσ (fun ω => ssig_le_n ω)
    (Proc.measurable_Lam_stopped hG hσ n hΛm)
    (fun ω => Proc.intervalIntegrable_lamG hG n ω (ssig_le_T ω))
    (fun ω t ht => Proc.Lam_eq hq hG n ω t (ht.trans (ssig_le_T ω)))
    (fun ω => integral_norm_lamG_le_of hG (ssig_le_T ω) (hnorm ω))
    (fun ω t ht => mem_keepSet_of_le_ssig hok.contQ hq hG hX0 ht)
    (fun ω => Prod.ext (Proc.Lam_zero hq hG n ω) (Proc.Bg_zero hq hG ω))
    (ae_itoGen_le hok hq hG hX0)
    hwm
  obtain ⟨Cb, hCb⟩ := (InteractingSLE.Zhan.isCompact_keepSet (L := q0) (n := n)
    hok.contQ).exists_bound_of_continuousOn
    (hcd.continuousOn.mono InteractingSLE.Zhan.keepSet_subset)
  exact ⟨Integrable.of_bound hwm.aestronglyMeasurable Cb (Eventually.of_forall fun ω =>
    hCb _ (mem_keepSet_of_le_ssig hok.contQ hq hG hX0 (ω := ω) le_rfl)), hOS⟩

/-! ### The tail at the first exit from the zone -/

/-- **The first exit with a large value of the test function.** For an evolution starting below
the level `q₀` of the gauge, the probability that the coordinates stay in `U` up to some time `t`
before the lifetime, with `Q < q₀` before `t`, and that `Q ≥ q₀` and `Φ + c ≥ v` at `t`, is at most
`(Φ(0) + c)/v`. -/
theorem tail_exit {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} (S : Proc Ω nL nR)
    (hE : InteractingSLE.IsIntegratedSLEEvolution S.q S.xL S.xR S.ρL S.ρR P F S.W S.VL S.VR
      S.B S.ζ)
    (hthr : ¬ InteractingSLE.ForceWord.ThresholdCondition S.ρL S.ρR 0 S.xL S.xR)
    (hq : 0 < S.q) {U : Set (Co nL nR × ℝ)} {Q Φ : Co nL nR × ℝ → ℝ} {q0 c v : ℝ}
    (hok : Test S.q S.ρL S.ρR U Q Φ q0 c) (hz0 : S.z0 ∈ U) (hQ0 : Q S.z0 < q0) (hv : 0 < v) :
    P {ω | ∃ t : ℝ≥0, (t : ℝ≥0∞) < S.ζ ω ∧ (∀ s ≤ t, sat S s ω ∈ U) ∧
        (∀ s < t, Q (sat S s ω) < q0) ∧ q0 ≤ Q (sat S t ω) ∧ v ≤ Φ (sat S t ω) + c} ≤
      ENNReal.ofReal ((Φ S.z0 + c) / v) := by
  have hX := InteractingSLE.Coupling.isMeasurableKilledDriving_of_adaptedBefore hE.2.1 hE.2.2.1
    hE.2.2.2.1
  obtain ⟨T, ⟨hTs, hTm, hTlt, hTex⟩, -⟩ :=
    hE.exists_isAnnouncingSeq_drivingFiltration hq hthr hX
  have hTG : ∀ m, IsStoppingTime (InteractingSLE.usualAugmentation F P)
      fun ω => (T m ω : WithTop ℝ≥0) := fun m =>
    InteractingSLE.Ito.isStoppingTime_usualAugmentation_of_drivingFiltration hE hX (hTs m)
  have hgood : ∀ᵐ ω ∂P, S.Good T ω ∧
      ∀ t : ℝ≥0, (t : ℝ≥0∞) < S.ζ ω → ∃ k, t ≤ T k ω := by
    filter_upwards [hE.2.2.2.2, hE.1.1.cont, ae_all_iff.2 hTlt, hTex] with ω h1 h2 h3 h4
    exact ⟨⟨h1, h2, h3⟩, h4⟩
  obtain ⟨G, hGmeas, hGae, hGgood⟩ := OnGood.exists_good hgood
  have hG : ∀ ω ∈ G, S.Good T ω := fun ω hω => (hGgood ω hω).1
  have hGc : P Gᶜ = 0 := ae_iff.1 hGae
  have hGm0 : MeasurableSet[InteractingSLE.usualAugmentation F P 0] G := by
    have h := InteractingSLE.Ito.measurableSet_usualAugmentation_of_null (𝓕 := F) hGmeas.compl
      hGc 0
    simpa only [compl_compl] using h.compl
  have hBA := InteractingSLE.Ito.isFilteredBrownianReal_usualAugmentation hE.1
  have hBg : InteractingSLE.IsFilteredBrownianReal (InteractingSLE.usualAugmentation F P)
      (S.Bg G) P := by
    have h := (InteractingSLE.Ito.isFilteredBrownianReal_modify hBA hGmeas hGc
      (fun ω hω => (hG ω hω).2.1)).1
    rw [InteractingSLE.Ito.nullAugmented_usualAugmentation] at h
    exact h
  have hle := InteractingSLE.Ito.le_usualAugmentation F P
  have hWA : InteractingSLE.AdaptedBefore (InteractingSLE.usualAugmentation F P) S.ζ S.W :=
    InteractingSLE.Ito.adaptedBefore_mono hle hE.2.1
  have hVLA : ∀ j, InteractingSLE.AdaptedBefore (InteractingSLE.usualAugmentation F P) S.ζ
      (S.VL j) := fun j => InteractingSLE.Ito.adaptedBefore_mono hle (hE.2.2.1 j)
  have hVRA : ∀ i, InteractingSLE.AdaptedBefore (InteractingSLE.usualAugmentation F P) S.ζ
      (S.VR i) := fun i => InteractingSLE.Ito.adaptedBefore_mono hle (hE.2.2.2.1 i)
  have hBm : ∀ t, Measurable[InteractingSLE.usualAugmentation F P t] (S.B t) :=
    fun t => hBA.2.1 t
  -- the levels at which the start is kept
  obtain ⟨k0, hk0⟩ := eventually_atTop.1
    (eventually_notMem_exitSet hok.isOpen hok.compl hz0 hQ0)
  set f : ℕ → Ω → ℝ := fun k ω => Φ (sZ U Q S G T q0 k ω) + c with hf
  have hfm : ∀ k, Measurable (f k) := fun k => (hok.meas.comp
    (measurable_sZ hok.contQ hG hGm0 hWA hVLA hVRA hBm hBg hTG)).add_const c
  have hnn : ∀ k, k0 ≤ k → ∀ᵐ ω ∂P, 0 ≤ f k ω := by
    intro k hk
    filter_upwards [hGae] with ω hω
    have hσT : ssig U Q S G T q0 k ω ≤ T k ω := ssig_le_T ω
    have hkeep := mem_keepSet_of_le_ssig (T := T) hok.contQ hq hG (hk0 k hk) (ω := ω) le_rfl
    have hZ : sZ U Q S G T q0 k ω = sat S (ssig U Q S G T q0 k ω) ω := by
      simp only [sZ, Proc.Lam_of_le hω hσT, Proc.Bg, hω, ↓reduceIte, sat]
    have hU : sZ U Q S G T q0 k ω ∈ U :=
      InteractingSLE.Zhan.mem_of_one_div_le_infDist hkeep.1
    refine hok.low _ hU ?_
    rw [hZ]
    exact ord_sat (hG ω hω)
      (lt_of_le_of_lt (ENNReal.coe_le_coe.2 hσT) ((hG ω hω).2.2 k))
  have hmom : ∀ k, k0 ≤ k → ∫⁻ ω, ENNReal.ofReal (f k ω) ∂P ≤ ENNReal.ofReal (Φ S.z0 + c) := by
    intro k hk
    obtain ⟨hint, hle'⟩ := integral_test_le (n := k) hok hq hG hGm0 hWA hVLA hVRA hBm hBg hTG
      (hk0 k hk)
    have hfi : Integrable (f k) P := hint.add (integrable_const c)
    rw [← ofReal_integral_eq_lintegral_ofReal hfi (hnn k hk)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : ∫ ω, f k ω ∂P = ∫ ω, Φ (sZ U Q S G T q0 k ω) ∂P + c := by
      show ∫ ω, (Φ (sZ U Q S G T q0 k ω) + c) ∂P = _
      rw [integral_add hint (integrable_const c)]
      simp
    exact h1.le.trans (by linarith)
  set Ev : ℕ → Set Ω := fun N => {ω | ∀ k, max N k0 ≤ k → v ≤ f k ω} with hEv
  have hmono : Monotone Ev := fun N N' hNN' ω hω k hk =>
    hω k ((max_le_max hNN' le_rfl).trans hk)
  have hsub : P {ω | ∃ t : ℝ≥0, (t : ℝ≥0∞) < S.ζ ω ∧ (∀ s ≤ t, sat S s ω ∈ U) ∧
      (∀ s < t, Q (sat S s ω) < q0) ∧ q0 ≤ Q (sat S t ω) ∧ v ≤ Φ (sat S t ω) + c} ≤
      P (⋃ N, Ev N) := by
    refine measure_mono_ae ?_
    filter_upwards [hGae] with ω hω
    rintro ⟨t, htζ, hreg, hlt, hQt, hLt⟩
    obtain ⟨hgω, hex⟩ := hGgood ω hω
    obtain ⟨hpc, hBc, -⟩ := hgω
    have hlt' : ∀ s, s ≤ t → (s : ℝ≥0∞) < S.ζ ω := fun s hs =>
      lt_of_le_of_lt (ENNReal.coe_le_coe.2 hs) htζ
    have hYc : ContinuousOn (fun s => sat S s ω) (Icc 0 t) :=
      ((Proc.continuousOn_cof hpc hBc).mono fun s hs => hlt' s hs.2).prodMk
        hBc.continuousOn
    set K := (fun s => sat S s ω) '' Icc 0 t with hKdef
    have hK : IsCompact K := isCompact_Icc.image_of_continuousOn hYc
    have hKne : K.Nonempty := ⟨_, 0, ⟨le_rfl, zero_le⟩, rfl⟩
    have hpos : ∀ p ∈ K, 0 < infDist p Uᶜ := by
      rintro _ ⟨s, hs, rfl⟩
      exact (hok.isOpen.isClosed_compl.notMem_iff_infDist_pos
        hok.compl).1 (fun h => h (hreg s hs.2))
    obtain ⟨p0, hp0K, hmin⟩ := hK.exists_isMinOn hKne (continuous_infDist_pt _).continuousOn
    have hδ := hpos p0 hp0K
    obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn continuousOn_id
    obtain ⟨N1, hN1⟩ := exists_nat_one_div_lt hδ
    obtain ⟨N2, hN2⟩ := exists_nat_gt R
    obtain ⟨N3, hN3⟩ := exists_nat_ge (t : ℝ)
    obtain ⟨k1, hk1⟩ := hex t htζ
    refine mem_iUnion.2 ⟨max (max N1 N2) (max N3 k1), fun k hk => ?_⟩
    have hk' : max (max N1 N2) (max N3 k1) ≤ k := (le_max_left _ _).trans hk
    have hkN1 : N1 ≤ k := (le_max_left _ _).trans ((le_max_left _ _).trans hk')
    have hkN2 : N2 ≤ k := (le_max_right _ _).trans ((le_max_left _ _).trans hk')
    have hkN3 : N3 ≤ k := (le_max_left _ _).trans ((le_max_right _ _).trans hk')
    have hkk1 : k1 ≤ k := (le_max_right _ _).trans ((le_max_right _ _).trans hk')
    have htk : t ≤ T k ω := hk1.trans (hTm ω hkk1)
    have htk' : (t : ℝ) ≤ k := hN3.trans (by exact_mod_cast hkN3)
    have htk'' : t ≤ (k : ℝ≥0) := by exact_mod_cast htk'
    have hX : ∀ s, s ≤ T k ω →
        InteractingSLE.Zhan.pathX (S.Lam G (T k)) (S.Bg G) s ω = sat S s ω := fun s hs => by
      simp only [InteractingSLE.Zhan.pathX, Proc.Lam_of_le hω hs, Proc.Bg, hω, ↓reduceIte, sat]
    -- the localizing time is `t`
    have hloc : InteractingSLE.Zhan.locStop G (S.Lam G (T k)) (S.Bg G) U Q q0 k ω
        = t := by
      unfold InteractingSLE.Zhan.locStop
      simp only [hω, ↓reduceIte]
      refine le_antisymm (hittingBtwn_le_of_mem zero_le htk'' ?_) ?_
      · rw [hX t htk]
        exact Or.inr (Or.inr ⟨hreg t le_rfl, hQt⟩)
      · refine le_hittingBtwn_of_not htk'' fun s hst => ?_
        rw [hX s (hst.le.trans htk)]
        have hsK : sat S s ω ∈ K := ⟨s, ⟨zero_le, hst.le⟩, rfl⟩
        rintro (h | h | ⟨-, h⟩)
        · have h5 : infDist p0 Uᶜ ≤ infDist (sat S s ω) Uᶜ := hmin hsK
          have h6 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((N1 : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by
              have : (N1 : ℝ) ≤ k := by exact_mod_cast hkN1
              linarith)
          linarith
        · have h5 : ‖sat S s ω‖ ≤ R := hR _ hsK
          have h6 : (N2 : ℝ) ≤ k := by exact_mod_cast hkN2
          linarith
        · linarith [hlt s hst]
    have hσ : ssig U Q S G T q0 k ω = t := by
      rw [ssig, hloc]
      exact min_eq_left htk
    have hZ : sZ U Q S G T q0 k ω = sat S t ω := by
      simp only [sZ, hσ]
      exact hX t htk
    show v ≤ Φ (sZ U Q S G T q0 k ω) + c
    rw [hZ]
    exact hLt
  refine hsub.trans ?_
  rw [hmono.measure_iUnion]
  refine iSup_le fun N => ?_
  have hAN : Ev N ⊆ {ω | v ≤ f (max N k0) ω} := fun ω hω => hω _ le_rfl
  exact (measure_mono hAN).trans (tail_of_moment (hfm _).aemeasurable hv
    (hmom _ (le_max_right _ _)))

end IGBlueprint.Lib.N10_6
