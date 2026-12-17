import IGBlueprint.Lib.N6_2After
import IGBlueprint.Lib.N6_2Runs
import IGBlueprint.Lib.N2_6
import InteractingSLE.Spec.Supplement.RLCJSwallow
import InteractingSLE.Spec.Supplement.CounterflowSeedGermLocal
import InteractingSLE.Spec.Supplement.CounterflowSeedGermTwoSeed

/-!
# Node 6.2: early contacts on every run, through the two-seed word

The printed proof (IG.tex, lemma "Visits at launch"): for the two-seed word a weight below
`κ/2 - 2` gives swallowed points, whose swallowing times land on the ray; scaling makes them
arbitrarily early; the bounded drift comparison carries this to every finite word.

* `SwalGerm w`: for every `T > 0` some `x > 0` is swallowed by time `T`. It only depends on the
  germ of the driver (`swalGerm_congr`).
* `ae_swalGerm_twoSeed`: the two-seed word with `-2 < r_R < κ/2 - 2` has this germ almost surely,
  for every `κ > 0` (Leo's `RLCJ.ae_swallowed_twoSeed`, exact scaling `Germ.measure_swalSet_eq`).
* `ae_of_twoSeed'`: Leo's localization `Germ.ae_of_twoSeed` (the Girsanov cover of the seed
  groups), for an evolution whose start is not a threshold state; the lifetime may be finite.
* `le_cflow`, `contact_of_swallow`: the gap of a right mark at `0` lies below the centred flow of
  every alive `x > 0`, so it vanishes when `x` is swallowed.
* `early_neg`: the input `hrun` of `N6_2After.n6_2_of_run` when `w.cum s.opp 0 < 0`;
  `n6_2_full`: node 6.2.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N6_2Germ

open IGBlueprint InteractingSLE InteractingSLE.MartChar.RealFlow InteractingSLE.CfNoReturn

/-! ## The germ property -/

/-- For every `T > 0` some positive point is swallowed by time `T`. -/
def SwalGerm (w : ℝ≥0 → ℝ) : Prop :=
  ∀ T : ℝ≥0, 0 < T → ∃ x : ℝ, 0 < x ∧ ZhanGT4.IsSwallowedBy (fun s : ℝ => w s.toNNReal) x T

theorem swalGerm_congr {w w' : ℝ≥0 → ℝ}
    (hag : ∃ ε : ℝ≥0, 0 < ε ∧ ∀ s : ℝ≥0, s < ε → w s = w' s) (h : SwalGerm w) :
    SwalGerm w' := by
  obtain ⟨ε, hε, hag⟩ := hag
  intro T hT
  have hε2 : (0 : ℝ≥0) < ε / 2 := half_pos hε
  obtain ⟨x, hx, hs⟩ := h (min T (ε / 2)) (lt_min hT hε2)
  refine ⟨x, hx, LP.LP4HB.isSwallowedBy_mono (min T (ε / 2)).coe_nonneg
    (by exact_mod_cast min_le_left T (ε / 2)) (LP.LP4HB.isSwallowedBy_congr (fun r hr => ?_) hs)⟩
  apply hag
  have h1 : r ≤ ((ε / 2 : ℝ≥0) : ℝ) :=
    hr.2.trans (by exact_mod_cast min_le_right T (ε / 2))
  have h2 : ((ε / 2 : ℝ≥0) : ℝ) < ε := by
    rw [NNReal.coe_div]
    have : (0 : ℝ) < ε := NNReal.coe_pos.2 hε
    push_cast
    linarith
  rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hr.1]
  linarith

/-! ## The two-seed word -/

section TwoSeed

variable {κ rL rR : ℝ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {VL VR : Fin 1 → ℝ≥0 → Ω → ℝ}
  {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}

theorem good_twoSeed [IsProbabilityMeasure P] (hκ : 0 < κ) (hL : -2 < rL) (hR : -2 < rR)
    (hE : IsIntegratedSLEEvolution κ LP.twoSeedXL LP.twoSeedXR (fun _ => rL) (fun _ => rR) P 𝓕
      W VL VR B ζ) :
    ∀ᵐ ω ∂P, (Continuous fun t => W t ω) ∧ W 0 ω = 0 := by
  filter_upwards [Sec2.Assembly2.ae_lifetime_eq_top_twoSeed hκ hE hL hR, hE.2.2.2.2] with ω hζ hp
  rw [hζ] at hp
  exact ⟨continuousOn_univ.1 (by simpa using hp.2.2.2.1), hp.1⟩

/-- **The two-seed germ**: for `κ > 0`, `r_L > -2`, `-2 < r_R < κ/2 - 2`, almost surely some
positive point is swallowed by every time `T > 0`. -/
theorem ae_swalGerm_twoSeed [IsProbabilityMeasure P] (hκ : 0 < κ) (hL : -2 < rL) (hR : -2 < rR)
    (hRc : rR < κ / 2 - 2)
    (hE : IsIntegratedSLEEvolution κ LP.twoSeedXL LP.twoSeedXR (fun _ => rL) (fun _ => rR) P 𝓕
      W VL VR B ζ) :
    ∀ᵐ ω ∂P, SwalGerm (fun t => W t ω) := by
  have hgood := good_twoSeed hκ hL hR hE
  have hrs : ∀ᵐ ω ∂P, ∃ x : ℝ, 0 < x ∧ ∃ T : ℝ≥0,
      ZhanGT4.IsSwallowedBy (fun s : ℝ => W s.toNNReal ω) x T := by
    filter_upwards [RLCJ.ae_swallowed_twoSeed hκ hL hR hRc hE] with ω h
    exact ⟨1, one_pos, h 1 one_pos⟩
  set A : ℕ → Set Ω := fun n => {ω | (Continuous fun t => W t ω) ∧ W 0 ω = 0 ∧
    (fun t => W t ω) ∈ Germ.swalSet ((n : ℝ≥0) + 1)} with hA
  have hAmono : Monotone A := by
    intro m n hmn ω hω
    obtain ⟨hw, hw0, hs⟩ := hω
    exact ⟨hw, hw0, Germ.swalSet_mono hw hw0 (by exact_mod_cast Nat.add_le_add_right hmn 1) hs⟩
  have hAeq : ∀ n, P (A n) = P {ω | (fun t => W t ω) ∈ Germ.swalSet 1} := fun n => by
    rw [← Germ.measure_swalSet_eq hκ hL hR hE (T := (n : ℝ≥0) + 1) (by positivity)]
    refine measure_congr (Filter.eventuallyEqSet_iff.2 ?_)
    filter_upwards [hgood] with ω ⟨hw, hw0⟩
    simp only [hA, mem_ofPred_eq, hw, hw0, true_and]
  have hU : ∀ᵐ ω ∂P, ω ∈ ⋃ n, A n := by
    filter_upwards [hrs, hgood] with ω hω ⟨hw, hw0⟩
    obtain ⟨x, hx, T, hT⟩ := hω
    obtain ⟨n, hn⟩ := exists_nat_ge (T : ℝ)
    refine mem_iUnion.2 ⟨n, hw, hw0, (Germ.mem_swalSet_iff hw hw0).2 ⟨x, hx, ?_⟩⟩
    refine LP.LP4HB.isSwallowedBy_mono T.coe_nonneg ?_ hT
    push_cast
    linarith
  have h1 : P {ω | (fun t => W t ω) ∈ Germ.swalSet 1} = 1 := by
    have hUe : P (⋃ n, A n) = 1 := by
      rw [measure_congr (ae_eq_univ.2 (ae_iff.1 hU)), measure_univ]
    rw [hAmono.measure_iUnion] at hUe
    simp only [hAeq, ciSup_const] at hUe
    exact hUe
  have hall : ∀ n : ℕ, ∀ᵐ ω ∂P, (fun t => W t ω) ∈ Germ.swalSet ((n : ℝ≥0) + 1)⁻¹ :=
    fun n => by
      refine Germ.ae_mem_of_measure_eq_one hκ hL hR hE (Germ.measurableSet_swalSet _) ?_
      rw [Germ.measure_swalSet_eq hκ hL hR hE (inv_ne_zero (by positivity)), h1]
  filter_upwards [ae_all_iff.2 hall, hgood] with ω hω hg
  obtain ⟨hw, hw0⟩ := hg
  intro T hT
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < T from hT)
  have hs := hω n
  rw [Germ.mem_swalSet_iff hw hw0] at hs
  obtain ⟨x, hx, hsw⟩ := hs
  refine ⟨x, hx, LP.LP4HB.isSwallowedBy_mono (by positivity) ?_ hsw⟩
  rw [NNReal.coe_inv]
  push_cast
  rw [← one_div]
  exact hn.le

end TwoSeed

/-! ## Localization to the two-seed word -/

/-- Leo's `Germ.ae_of_twoSeed` for an evolution whose start is not a threshold state (the
lifetime may be finite): a germ property of the driver that holds almost surely for every
evolution of the two-seed word with the seed weights holds almost surely for the driver. -/
theorem ae_of_twoSeed' {a : ℝ} (ha : 0 < a) {nL nR : ℕ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ}
    {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} (hF : IsOrderedForceWord xL xR) {pL : Fin nL}
    {pR : Fin nR} (hpL : xL pL = 0) (hpR : xR pR = 0)
    (hthr : ¬ ForceWord.ThresholdCondition ρL ρR 0 xL xR)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ}
    {VR : Fin nR → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
    (hE : IsIntegratedSLEEvolution a xL xR ρL ρR P 𝓕 W VL VR B ζ)
    {Φ : (ℝ≥0 → ℝ) → Prop}
    (hΦ : ∀ w w' : ℝ≥0 → ℝ, (∃ ε : ℝ≥0, 0 < ε ∧ ∀ s : ℝ≥0, s < ε → w s = w' s) → Φ w → Φ w')
    (h2 : ∀ (Q : Measure Ω) [IsProbabilityMeasure Q] (𝓖 : Filtration ℝ≥0 mΩ)
      (Gw : ℝ≥0 → Ω → ℝ) (Gl Gr : Fin 1 → ℝ≥0 → Ω → ℝ) (Bh : ℝ≥0 → Ω → ℝ) (ζG : Ω → ℝ≥0∞),
      IsIntegratedSLEEvolution a LP.twoSeedXL LP.twoSeedXR (fun _ => Sec2.seedSum xL ρL)
        (fun _ => Sec2.seedSum xR ρR) Q 𝓖 Gw Gl Gr Bh ζG → ∀ᵐ ω ∂Q, Φ (fun t => Gw t ω)) :
    ∀ᵐ ω ∂P, Φ (fun t => W t ω) := by
  classical
  set f : Fin nL ⊕ Fin nR → ℝ := Sum.elim (fun i => if xL i = 0 then 1 else -xL i)
    (fun j => if xR j = 0 then 1 else xR j) with hf
  have hfpos : ∀ k, 0 < f k := by
    rintro (i | j)
    · simp only [hf, Sum.elim_inl]
      split_ifs with h
      · exact one_pos
      · exact neg_pos.2 (lt_of_le_of_ne (hF.2.1 i) h)
    · simp only [hf, Sum.elim_inr]
      split_ifs with h
      · exact one_pos
      · exact lt_of_le_of_ne (hF.2.2.2 j) (Ne.symm h)
  obtain ⟨δ, hδ, hδf⟩ := Sec2.Assembly.exists_pos_forall_lt' f hfpos
  have hδL : ∀ i, xL i ≠ 0 → δ < -xL i := fun i hi => by
    simpa only [hf, Sum.elim_inl, hi, ↓reduceIte] using hδf (Sum.inl i)
  have hδR : ∀ j, xR j ≠ 0 → δ < xR j := fun j hj => by
    simpa only [hf, Sum.elim_inr, hj, ↓reduceIte] using hδf (Sum.inr j)
  obtain ⟨𝓖, h𝓖, W', VL', VR', B', ζ', hE', hW'c, hVL'c, hVR'c, hB'c, hW'0, hVL'0, hVR'0, hζ'0,
    hnull, hWW'⟩ := Germ.exists_good_modification_ae hthr hE
  obtain ⟨Q, hQ, Gw, Gl, Gr, Bh, ζG, hPQ, hG, hag⟩ := Germ.exists_twoSeed_agree ha hF hδ hδL hδR
    hpL hpR hthr hE' hW'c hVL'c hVR'c hB'c hW'0 hVL'0 hVR'0 hζ'0 hnull
  have hΦG := h2 Q 𝓖 Gw Gl Gr Bh ζG hG
  filter_upwards [hPQ.ae_le hΦG, hPQ.ae_le hag, hWW'] with ω hφ hagω hww'
  obtain ⟨ε, hε, hεag⟩ := hagω
  exact hΦ _ _ ⟨ε, hε, fun s hs => (hεag s hs).trans (hww' s)⟩ hφ

/-! ## A right mark at `0` meets the driver when a positive point is swallowed -/

/-- **Comparison**: a solution `Z` of the gap equation of a right mark at `0` stays below the
centred flow of every alive point `y ≥ 0`. -/
theorem le_cflow {w Z : ℝ → ℝ} (hw : Continuous w) {y t : ℝ} (hy : 0 ≤ y) (ht : 0 ≤ t)
    (h : Alive w y t) (hZc : ContinuousOn Z (Icc 0 t))
    (hZ : ∀ s ∈ Icc 0 t, Z s = -w s + ∫ r in (0 : ℝ)..s, 2 / Z r)
    (hZi : IntervalIntegrable (fun r => 2 / Z r) volume 0 t) :
    ∀ s ∈ Icc 0 t, Z s ≤ cflow w y s := by
  have hX := h.isPosSol hw
  have hXi : IntervalIntegrable (fun r => 2 / cflow w y r) volume 0 t :=
    (h.continuousOn_inv hw).intervalIntegrable_of_Icc ht
  set D : ℝ → ℝ := fun s => Z s - cflow w y s with hD
  have hDeq : ∀ s ∈ Icc 0 t, D s =
      -y + ((∫ r in (0 : ℝ)..s, 2 / Z r) - ∫ r in (0 : ℝ)..s, 2 / cflow w y r) := by
    intro s hs
    simp only [hD]
    rw [hZ s hs, (hX.2 s hs).2]
    ring
  intro s₀ hs₀
  by_contra hcon
  push Not at hcon
  have hD0 : 0 < D s₀ := sub_pos.2 hcon
  have hsub : Icc 0 s₀ ⊆ Icc 0 t := Icc_subset_Icc_right hs₀.2
  have hDc : ContinuousOn D (Icc 0 s₀) := (hZc.sub hX.1).mono hsub
  set S : Set ℝ := Icc 0 s₀ ∩ D ⁻¹' Iic 0 with hS
  have hSc : IsClosed S := hDc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have h0S : (0 : ℝ) ∈ S := by
    refine ⟨⟨le_rfl, hs₀.1⟩, ?_⟩
    show D 0 ≤ 0
    have := hDeq 0 ⟨le_rfl, ht⟩
    simp only [intervalIntegral.integral_same, sub_self, add_zero] at this
    linarith
  have hbdd : BddAbove S := ⟨s₀, fun r hr => hr.1.2⟩
  have hr₁S : sSup S ∈ S := hSc.csSup_mem ⟨0, h0S⟩ hbdd
  set r₁ := sSup S with hr₁
  have hr₁0 : 0 ≤ r₁ := hr₁S.1.1
  have hr₁s : r₁ ≤ s₀ := hr₁S.1.2
  have hpos : ∀ r ∈ Ioc r₁ s₀, 0 < D r := by
    intro r hr
    by_contra hle
    push Not at hle
    have hrS : r ∈ S := ⟨⟨hr₁0.trans hr.1.le, hr.2⟩, hle⟩
    exact absurd (le_csSup hbdd hrS) (not_le.2 hr.1)
  have hsub1 : uIcc 0 s₀ ⊆ uIcc 0 t := by
    rw [uIcc_of_le hs₀.1, uIcc_of_le ht]; exact hsub
  have hsub2 : uIcc 0 r₁ ⊆ uIcc 0 t := by
    rw [uIcc_of_le hr₁0, uIcc_of_le ht]; exact Icc_subset_Icc_right (hr₁s.trans hs₀.2)
  have hsub3 : uIcc r₁ s₀ ⊆ uIcc 0 t := by
    rw [uIcc_of_le hr₁s, uIcc_of_le ht]; exact Icc_subset_Icc hr₁0 hs₀.2
  have eZ := intervalIntegral.integral_interval_sub_left (hZi.mono_set hsub1) (hZi.mono_set hsub2)
  have eX := intervalIntegral.integral_interval_sub_left (hXi.mono_set hsub1) (hXi.mono_set hsub2)
  have hnn : 0 ≤ ∫ r in r₁..s₀, (2 / cflow w y r - 2 / Z r) := by
    rw [intervalIntegral.integral_of_le hr₁s]
    refine setIntegral_nonneg measurableSet_Ioc fun r hr => ?_
    have hr' : r ∈ Icc 0 t := ⟨hr₁0.trans hr.1.le, hr.2.trans hs₀.2⟩
    have hXr := (hX.2 r hr').1
    have hDr := hpos r hr
    simp only [hD] at hDr
    exact sub_nonneg.2 (div_le_div_of_nonneg_left zero_le_two hXr (by linarith))
  rw [intervalIntegral.integral_sub (hXi.mono_set hsub3) (hZi.mono_set hsub3)] at hnn
  have h1 := hDeq s₀ hs₀
  have h2 := hDeq r₁ ⟨hr₁0, hr₁s.trans hs₀.2⟩
  have h3 : D r₁ ≤ 0 := hr₁S.2
  linarith

/-- **Contact at a swallowing time**: if a positive point is swallowed at `σ`, a right mark started
at `0` (its equation assumed up to `σ`) meets the driver at `σ`. -/
theorem contact_of_swallow {w v : ℝ≥0 → ℝ} (hwc : Continuous w) (hvc : Continuous v)
    (hw0 : w 0 = 0) {σ : ℝ≥0} (hle : ∀ t : ℝ≥0, t ≤ σ → w t ≤ v t)
    (hv : ∀ t : ℝ≥0, t ≤ σ →
      v t = ∫ s in (0 : ℝ)..(t : ℝ), 2 / (v s.toNNReal - w s.toNNReal))
    (hint : IntervalIntegrable (fun s : ℝ => 2 / (v s.toNNReal - w s.toNNReal)) volume 0 σ)
    {x : ℝ} (hx : 0 < x) (hsw : RealSwallowAt (fun s : ℝ => w s.toNNReal) x σ) : v σ = w σ := by
  set W : ℝ → ℝ := fun s => w s.toNNReal with hWdef
  set Z : ℝ → ℝ := fun s => v s.toNNReal - w s.toNNReal with hZdef
  have hW : Continuous W := hwc.comp continuous_real_toNNReal
  have hZc : Continuous Z := (hvc.comp continuous_real_toNNReal).sub hW
  have hW0x : W 0 < x := by
    simp only [hWdef, Real.toNNReal_zero, hw0]
    exact hx
  have hZeq : ∀ s ∈ Icc (0 : ℝ) σ, Z s = -W s + ∫ r in (0 : ℝ)..s, 2 / Z r := by
    intro s hs
    have hsσ : s.toNNReal ≤ σ := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hs.1]; exact hs.2
    have h := hv _ hsσ
    rw [Real.coe_toNNReal _ hs.1] at h
    simp only [hZdef, hWdef]
    rw [h]
    ring
  by_contra hne
  have hg : 0 < Z σ := by
    simp only [hZdef, Real.toNNReal_coe]
    exact sub_pos.2 (lt_of_le_of_ne (hle σ le_rfl) (Ne.symm hne))
  obtain ⟨η, hη, hηZ⟩ := Metric.continuousAt_iff.1 hZc.continuousAt (Z σ / 2) (half_pos hg)
  have hσ0 : (0 : ℝ) < σ := hsw.1
  set s₀ : ℝ := max 0 ((σ : ℝ) - η / 2) with hs₀
  have hs₀0 : 0 ≤ s₀ := le_max_left _ _
  have hs₀σ : s₀ < σ := max_lt hσ0 (by linarith)
  have hbig : ∀ u ∈ Icc s₀ (σ : ℝ), Z σ / 2 ≤ Z u := by
    intro u hu
    have hd : dist u σ < η := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [le_max_right 0 ((σ : ℝ) - η / 2), hu.1, hu.2]
    have := hηZ hd
    rw [Real.dist_eq, abs_lt] at this
    linarith [this.1]
  obtain ⟨u₀, hu₀⟩ := hsw.2.1 s₀ ⟨hs₀0, hs₀σ⟩
  have hA0 : Alive W x s₀ := N2_6.alive_of_isForwardSol hs₀0 hW0x hu₀
  have hAσ : Alive W x σ := hA0.of_forall_le_cflow hW hs₀0 (half_pos hg) fun u hu hAu => by
    have hu0 : 0 ≤ u := hs₀0.trans hu.1
    have hsub : uIcc 0 u ⊆ uIcc 0 (σ : ℝ) := by
      rw [uIcc_of_le hu0, uIcc_of_le σ.coe_nonneg]; exact Icc_subset_Icc_right hu.2
    have hcmp := le_cflow hW hx.le hu0 hAu hZc.continuousOn
      (fun s hs => hZeq s ⟨hs.1, hs.2.trans hu.2⟩) (hint.mono_set hsub) u ⟨hu0, le_rfl⟩
    exact (hbig u hu).trans hcmp
  obtain ⟨u, hu⟩ := N2_6.isForwardSol_of_alive hAσ
  exact hsw.2.2 ⟨u, hu⟩

/-- **Pathwise early contacts** from the germ property. -/
theorem early_of_germ {a : ℝ} {nL nR : ℕ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ}
    {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {w : ℝ≥0 → ℝ} {vL : Fin nL → ℝ≥0 → ℝ}
    {vR : Fin nR → ℝ≥0 → ℝ} {b : ℝ≥0 → ℝ} {ζ : ℝ≥0∞}
    (hp : IsIntegratedSLEPath a xL xR ρL ρR w vL vR b ζ) (hζ : 0 < ζ) (hwc : Continuous w)
    {j : Fin nR} (hj : xR j = 0) (hvc : Continuous (vR j)) (hG : SwalGerm w) :
    ∀ δ : ℝ, 0 < δ → ∃ t : ℝ≥0, 0 < t ∧ (t : ℝ) < δ ∧ vR j t = w t := by
  obtain ⟨T₀, hT₀, hT₀ζ, -, -⟩ := N6_2Runs.exists_small hp hζ
  obtain ⟨hw0, -, -, -, -, -, -, -, hwvR, -, -, hiR, -, -, hveq, -⟩ := id hp
  intro δ hδ
  set T : ℝ≥0 := min T₀ (δ / 2).toNNReal with hT
  have hT0 : 0 < T := lt_min hT₀ (Real.toNNReal_pos.2 (by linarith))
  have hTδ : (T : ℝ) < δ := by
    have : (T : ℝ) ≤ δ / 2 := by
      rw [hT, NNReal.coe_min, Real.coe_toNNReal _ (by linarith)]
      exact min_le_right _ _
    linarith
  have hTζ : (T : ℝ≥0∞) < ζ := lt_of_le_of_lt (ENNReal.coe_le_coe.2 (min_le_left _ _)) hT₀ζ
  obtain ⟨x, hx, hsw⟩ := hG T hT0
  have hWc : Continuous fun s : ℝ => w s.toNNReal := hwc.comp continuous_real_toNNReal
  have hW0 : (fun s : ℝ => w s.toNNReal) 0 = 0 := by simp [hw0]
  obtain ⟨σ, ⟨hσ0, hσT⟩, hσ⟩ := exists_realSwallowAt hWc hW0 hx T.coe_nonneg hsw
  set σN : ℝ≥0 := σ.toNNReal with hσN
  have hσσ : (σN : ℝ) = σ := Real.coe_toNNReal _ hσ0.le
  have hσNT : σN ≤ T := by rw [← NNReal.coe_le_coe, hσσ]; exact hσT
  have hlt : ∀ t : ℝ≥0, t ≤ σN → (t : ℝ≥0∞) < ζ := fun t ht =>
    lt_of_le_of_lt (ENNReal.coe_le_coe.2 (ht.trans hσNT)) hTζ
  have hc := contact_of_swallow (v := vR j) hwc hvc hw0 (σ := σN)
    (fun t ht => hwvR t (hlt t ht) j)
    (fun t ht => by
      have h := hveq t (hlt t ht) j
      rw [hj, zero_add] at h
      exact h)
    (N6_2Runs.int_two_div (hiR σN (hlt σN le_rfl) j)) hx (by rw [hσσ]; exact hσ)
  refine ⟨σN, ?_, ?_, hc⟩
  · rw [← NNReal.coe_pos, hσσ]; exact hσ0
  · rw [hσσ]; exact lt_of_le_of_lt hσT hTδ

/-- **Early contacts for an evolution with marks at `0` on both sides**, every `κ > 0`, when the
right seed weight is below `κ/2 - 2`. -/
theorem ae_early_evol {κ : ℝ} (hκ : 0 < κ) {nL nR : ℕ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ}
    {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} (hF : IsOrderedForceWord xL xR) {pL : Fin nL}
    {pR : Fin nR} (hpL : xL pL = 0) (hpR : xR pR = 0)
    (hthr : ¬ ForceWord.ThresholdCondition ρL ρR 0 xL xR) (hRc : Sec2.seedSum xR ρR < κ / 2 - 2)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ}
    {VR : Fin nR → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
    (hE : IsIntegratedSLEEvolution κ xL xR ρL ρR P 𝓕 W VL VR B ζ)
    (hc : ∀ᵐ ω ∂P, (Continuous fun t => W t ω) ∧ Continuous fun t => VR pR t ω) :
    ∀ᵐ ω ∂P, ∀ δ : ℝ, 0 < δ → ∃ t : ℝ≥0, 0 < t ∧ (t : ℝ) < δ ∧ VR pR t ω = W t ω := by
  obtain ⟨hsL, hsR⟩ := (Sec2.not_thr_iff_seedSum xL xR ρL ρR).1 hthr
  have hG := ae_of_twoSeed' hκ hF hpL hpR hthr hE (Φ := SwalGerm)
    (fun _ _ hag h => swalGerm_congr hag h)
    (fun _ _ _ _ _ _ _ _ hG => ae_swalGerm_twoSeed hκ hsL hsR hRc hG)
  filter_upwards [hG, hE.2.2.2.2, hc] with ω hg hp hcω
  exact early_of_germ hp (N6_2Runs.life_pos hp hthr) hcω.1 hpR hcω.2 hg

/-! ## Runs -/

/-- **Early contacts on every run** when the other side carries a negative weight at `0`. -/
theorem early_neg {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.ready) (s : Side)
    (hs : w.cum s 0 < avoid k) (hother : w.cum s.opp 0 < 0) (e : Experiment)
    (X : e.space → Stage) (hR : Runs k w e.law X) :
    ∀ᵐ ω ∂e.law, ∀ δ : ℝ, 0 < δ → ∃ t : ℝ≥0, 0 < t ∧ (t : ℝ) < δ ∧
      (X ω).V s 0 t = (X ω).W t := by
  obtain ⟨-, ⟨F, B, hP, hE⟩, hae⟩ := hR
  have := hP
  have hk0 := hk.1
  have hav : avoid k = k / 2 - 2 := rfl
  cases s with
  | right =>
    obtain ⟨h0, hx0⟩ := N6_2Core.first_mark_zero hw.1 (N6_2Core.cum_neg hk hs)
    obtain ⟨h0L, hx0L⟩ := N6_2Core.first_mark_zero (s := .left) hw.1 hother
    have hF : IsOrderedForceWord w.xL w.xR := hw.1
    have hRc : Sec2.seedSum w.xR w.ρR < k / 2 - 2 := by
      have e1 : Sec2.seedSum w.xR w.ρR = w.cum .right 0 := (N6_2Runs.cum_eq_right w).symm
      rw [e1, ← hav]
      exact hs
    have hc : ∀ᵐ ω ∂e.law, (Continuous fun t => (X ω).W t) ∧
        Continuous fun t => (X ω).right w ⟨0, h0⟩ t := by
      filter_upwards [hae] with ω h
      exact ⟨h.1.1, h.1.2.1 .right 0⟩
    exact ae_early_evol hk0 hF (pL := ⟨0, h0L⟩) (pR := ⟨0, h0⟩) hx0L hx0 hw.2 hRc hE hc
  | left =>
    obtain ⟨h0, hx0⟩ := N6_2Core.first_mark_zero hw.1 (N6_2Core.cum_neg hk hs)
    obtain ⟨h0R, hx0R⟩ := N6_2Core.first_mark_zero (s := .right) hw.1 hother
    have hF : IsOrderedForceWord (-w.xR) (-w.xL) :=
      ⟨hw.1.2.2.1.neg, fun i => by simp only [Pi.neg_apply, neg_nonpos]; exact hw.1.2.2.2 i,
        hw.1.1.neg, fun i => by simp only [Pi.neg_apply, neg_nonneg]; exact hw.1.2.1 i⟩
    have hthr : ¬ ForceWord.ThresholdCondition w.ρR w.ρL 0 (-w.xR) (-w.xL) := by
      obtain ⟨a1, a2⟩ := (Sec2.not_thr_iff_seedSum w.xL w.xR w.ρL w.ρR).1 hw.2
      refine (Sec2.not_thr_iff_seedSum (-w.xR) (-w.xL) w.ρR w.ρL).2 ⟨?_, ?_⟩
      · rw [Sec2.seedSum, N6_2Runs.sum_filter_neg]; exact a2
      · rw [Sec2.seedSum, N6_2Runs.sum_filter_neg]; exact a1
    have hRc : Sec2.seedSum (-w.xL) w.ρL < k / 2 - 2 := by
      rw [Sec2.seedSum, N6_2Runs.sum_filter_neg, ← N6_2Runs.cum_eq_left, ← hav]
      exact hs
    have hpL : (-w.xR) ⟨0, h0R⟩ = 0 := by
      simp only [Pi.neg_apply, neg_eq_zero]; exact hx0R
    have hpR : (-w.xL) ⟨0, h0⟩ = 0 := by
      simp only [Pi.neg_apply, neg_eq_zero]; exact hx0
    have hc : ∀ᵐ ω ∂e.law, (Continuous fun t => -(X ω).W t) ∧
        Continuous fun t => -(X ω).left w ⟨0, h0⟩ t := by
      filter_upwards [hae] with ω h
      exact ⟨h.1.1.neg, (h.1.2.1 .left 0).neg⟩
    have h := ae_early_evol hk0 hF hpL hpR hthr hRc hE.reflect hc
    filter_upwards [h] with ω hω δ hδ
    obtain ⟨t, ht, htδ, he⟩ := hω δ hδ
    refine ⟨t, ht, htδ, ?_⟩
    have he' : -(X ω).V .left 0 t = -(X ω).W t := he
    exact neg_inj.1 he'

/-- **Early contacts on every run** (the input `hrun` of `N6_2After.n6_2_of_run`). -/
theorem hrun_all {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.ready) (s : Side)
    (hs : w.cum s 0 < avoid k) (e : Experiment) (X : e.space → Stage) (hR : Runs k w e.law X) :
    ∀ᵐ ω ∂e.law, ∀ δ : ℝ, 0 < δ → ∃ t : ℝ≥0, 0 < t ∧ (t : ℝ) < δ ∧
      (X ω).V s 0 t = (X ω).W t := by
  rcases le_or_gt 0 (w.cum s.opp 0) with h | h
  · exact N6_2Runs.early_of_runs hk hw s hs h e X hR
  · exact early_neg hk hw s hs h e X hR

/-- **Node 6.2.** -/
theorem n6_2_full (k : ℝ) (w : Word) (s : Side) (hk : ordinary k) (hw : w.ready)
    (h : w.cum s 0 < avoid k) :
    ∀ᵐ c ∂chordal k w, ∀ ε : ℝ, 0 < ε →
      ∃ t ∈ Ioo (0 : ℝ) (min 1 ε), c.run t ∈ s.physicalRay :=
  N6_2After.n6_2_of_run k w s hk hw h fun e X hR => hrun_all hk hw s h e X hR

end IGBlueprint.Lib.N6_2Germ
