import IGBlueprint.Lib.N27_3K6Prob

/-!
# K6, part A.4: the observable is almost surely bounded on the picture

On every picture `LowPic` (inner gap positive, no mark at the driver after the rational time `q`, bounded drift
energy after `q`) the observable `H(log o - log e)`, hence the ratio `(V^j - W)/(V^j - V^k)`, stays bounded.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal
open IGBlueprint IGBlueprint.Lib.N27_3Fin
open IGBlueprint.Lib.N27_5Fin (Cut Lead GoodLine regions)
open IGBlueprint.Lib.N28_2Fin (IsPath Fine)

namespace IGBlueprint.Lib.N27_3K6

open InteractingSLE InteractingSLE.Supp7 InteractingSLE.Supp7.G12Low
open InteractingSLE.Supp7.G12 (rhoY)
open InteractingSLE.Supp8.GB5 (IsGBGood)

variable {nL nR : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} {κ : ℝ}
  {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {k j₀ : Fin nR} {S : ℝ}
  {G : Set Ω} {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ}
  {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {T : ℕ → Ω → ℝ≥0} {q : ℝ≥0} {C n K m : ℕ}

theorem hY_nonneg {ω : Ω} (s : ℝ≥0) : 0 ≤ hY W VR k j₀ ω s := hH_nonneg _

section Fixed

variable (hE : IsIntegratedSLEEvolution κ xL xR ρL ρR P 𝓕 W VL VR B ζ) (hGm : MeasurableSet G)
  (hGc : P Gᶜ = 0) (hgood : ∀ ω ∈ G, IsGBGood κ xL xR ρL ρR W VL VR B ζ T ω)
  (hT : ∀ n, IsStoppingTime (usualAugmentation 𝓕 P) fun ω => (T n ω : WithTop ℝ≥0))
  (hTn : ∀ n ω, T n ω ≤ n) (hTm : ∀ ω, Monotone fun n => T n ω) (hy : 0 < xR j₀) (hxk : 0 < xR k)
  (hkj : k ≤ j₀) (hkjx : xR k < xR j₀)

include hE hGm hGc hgood hT hTn hTm hy hxk hkj hkjx in
/-- **The probability bound** for a fixed restart time, energy bound, initial bound and level. -/
theorem measure_hBad_le [IsProbabilityMeasure P] (hord : IsOrderedForceWord xL xR) (hκ : 0 < κ) (hκ4 : κ ≤ 4)
    (hS : S ≤ κ / 2 - 4) (hρ : rhoY xR ρR j₀ = 0) (hK : 0 < K) (hmK : m ≤ K) :
    P {ω | ω ∈ G ∧ ∃ Te : ℝ≥0, LowPic κ ρL xR ρR k j₀ S W VL VR ζ q C ω Te ∧ (∀ s ≤ q, hY W VR k j₀ ω s < m) ∧
        ∃ t : ℝ≥0, q ≤ t ∧ t < Te ∧ (K : ℝ) ≤ hY W VR k j₀ ω t} ≤
      ENNReal.ofReal (((m : ℝ) + C + 1) / K) := by
  set N₀ := ⌈(q : ℝ)⌉₊
  set Bn : ℕ → Set Ω := fun n => hSet κ xL xR ρL ρR k j₀ S G W VL VR B ζ T q C n m ∩
    {ω | (K : ℝ) ≤ hZ κ xL xR ρL ρR k j₀ S G W VL VR B ζ T q C n K m ω} with hBn
  set A : ℕ → Set Ω := fun N => ⋂ (n : ℕ) (_ : max N N₀ ≤ n), Bn n with hA
  have hAmono : Monotone A := fun N M hNM => by
    refine iInter₂_mono' fun n hn => ⟨n, (max_le_max hNM le_rfl).trans hn, le_rfl⟩
  have hqn : ∀ n, N₀ ≤ n → q ≤ (n : ℝ≥0) := fun n hn => by
    rw [← NNReal.coe_le_coe]
    exact (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have hsub : {ω | ω ∈ G ∧ ∃ Te : ℝ≥0, LowPic κ ρL xR ρR k j₀ S W VL VR ζ q C ω Te ∧
      (∀ s ≤ q, hY W VR k j₀ ω s < m) ∧
        ∃ t : ℝ≥0, q ≤ t ∧ t < Te ∧ (K : ℝ) ≤ hY W VR k j₀ ω t} ⊆ ⋃ N, A N := by
    rintro ω ⟨hω, Te, hpic, hm, t, hqt, htTe, hKt⟩
    obtain ⟨N, hN⟩ := exists_le_lowStop hE hGm hGc hgood hord hTm hκ hkj hkjx hω hpic hqt htTe
    refine mem_iUnion.2 ⟨N, mem_iInter₂.2 fun n hn => ?_⟩
    have htσ := hN n ((le_max_left _ _).trans hn)
    have hXY : ∀ s ≤ t, hX κ xL xR ρL ρR k j₀ S G W VL VR B ζ T q C n s ω = hY W VR k j₀ ω s := fun s hs => by
      rw [hX_eq hgood hω, min_eq_left (hs.trans htσ)]
    have hcX := continuous_hX (κ := κ) (S := S) (q := q) (C := C) (n := n) hgood hTn hy hxk hkj hkjx
    -- the event
    have hmem : ω ∈ hSet κ xL xR ρL ρR k j₀ S G W VL VR B ζ T q C n m := by
      intro hle
      obtain ⟨s, hs, hms⟩ := (MathFin.exitTime_le_iff hcX m q ω).1 hle
      rw [hXY s (hs.2.trans hqt), abs_of_nonneg (hY_nonneg _)] at hms
      exact absurd hms (not_le.2 (hm s hs.2))
    -- the exit time of level `K`
    have hex : MathFin.exitTime (hX κ xL xR ρL ρR k j₀ S G W VL VR B ζ T q C n) K ω ≤ t :=
      (MathFin.exitTime_le_iff hcX K t ω).2 ⟨t, ⟨zero_le, le_rfl⟩, by
        rw [hXY t le_rfl, abs_of_nonneg (hY_nonneg _)]; exact hKt⟩
    set σ := hStop κ xL xR ρL ρR k j₀ S G W VL VR B ζ T q C n K ω with hσ
    have hσe : (σ : WithTop ℝ≥0) = MathFin.exitTime (hX κ xL xR ρL ρR k j₀ S G W VL VR B ζ T q C n) K ω := by
      rw [hσ, hStop, Sec2.TwoSeed.coe_capTime]
      exact min_eq_right (hex.trans (by exact_mod_cast htσ))
    have hσt : σ ≤ t := by rw [← hσe] at hex; exact_mod_cast hex
    obtain ⟨s, hs, hKs⟩ := (MathFin.exitTime_le_iff hcX K σ ω).1 hσe.ge
    rw [hXY s (hs.2.trans hσt), abs_of_nonneg (hY_nonneg _)] at hKs
    have hsσ : s = σ := by
      refine le_antisymm hs.2 ?_
      have h1 : MathFin.exitTime (hX κ xL xR ρL ρR k j₀ S G W VL VR B ζ T q C n) K ω ≤ s :=
        (MathFin.exitTime_le_iff hcX K s ω).2 ⟨s, ⟨zero_le, le_rfl⟩, by
          rw [hXY s (hs.2.trans hσt), abs_of_nonneg (hY_nonneg _)]; exact hKs⟩
      rw [← hσe] at h1
      exact_mod_cast h1
    have hqσ : q ≤ σ := by
      by_contra hcon
      push Not at hcon
      have h1 := hm σ hcon.le
      rw [hsσ] at hKs
      have h2 : (m : ℝ) ≤ K := by exact_mod_cast hmK
      linarith
    refine ⟨hmem, ?_⟩
    have hb := hY_le_hZ (K := K) hE hGm hGc hgood hTn hy hxk hkj hkjx hκ hκ4 hS hρ hω hmem hqσ
    rw [hsσ] at hKs
    exact hKs.trans hb
  refine (measure_mono hsub).trans ?_
  rw [Monotone.measure_iUnion hAmono]
  refine iSup_le fun N => ?_
  refine (measure_mono (iInter₂_subset (max N N₀) le_rfl)).trans ?_
  exact measure_hZ_ge_le hE hGm hGc hgood hT hTn hy hxk hkj hkjx hκ hκ4 hS hρ
    (hqn (max N N₀) (le_max_right N N₀)) hK

end Fixed

/-- **On the picture the observable is almost surely bounded** (for every rational restart time and every energy
level), and the two marks stay apart. -/
theorem ae_hY_bounded [IsProbabilityMeasure P] (hκ : 0 < κ) (hκ4 : κ ≤ 4) (hord : IsOrderedForceWord xL xR)
    (hE : IsIntegratedSLEEvolution κ xL xR ρL ρR P 𝓕 W VL VR B ζ) (hkj : k ≤ j₀) (hkjx : xR k < xR j₀)
    (hxk : 0 < xR k) (hS : S ≤ κ / 2 - 4) (hρ : rhoY xR ρR j₀ = 0) :
    ∀ᵐ ω ∂P, ∀ (q : ℚ) (C : ℕ) (Te : ℝ≥0),
      LowPic κ ρL xR ρR k j₀ S W VL VR ζ (q : ℝ).toNNReal C ω Te →
        ∃ K : ℝ, ∀ t : ℝ≥0, (q : ℝ).toNNReal ≤ t → t < Te → VR k t ω < VR j₀ t ω ∧ hY W VR k j₀ ω t < K := by
  classical
  have hy : 0 < xR j₀ := hxk.trans hkjx
  by_cases hseed : ForceWord.ThresholdCondition ρL ρR 0 xL xR
  · filter_upwards [hE.2.2.2.2] with ω hp q C Te hpic
    exfalso
    have hζ : ζ ω = 0 := by
      by_contra hne
      have h0 : ((0 : ℝ≥0) : ℝ≥0∞) < ζ ω := by rw [ENNReal.coe_zero]; exact pos_iff_ne_zero.2 hne
      have := hp.isForcePath.not_threshold h0
      have hw : W 0 ω = 0 := hp.isForcePath.w_zero
      have hL : (fun i => VL i 0 ω) = xL := funext hp.isForcePath.vL_zero
      have hR : (fun i => VR i 0 ω) = xR := funext hp.isForcePath.vR_zero
      simp only [hw, hL, hR] at this
      exact this hseed
    have h1 := hpic.2.1
    rw [hζ, nonpos_iff_eq_zero, ENNReal.coe_eq_zero] at h1
    exact absurd hpic.1 (by rw [h1]; exact not_lt.2 (zero_le (a := (q : ℝ).toNNReal)))
  obtain ⟨T, hTann, hTn⟩ := Coupling.exists_isAnnouncingSeq_le hE hκ hseed
  obtain ⟨hT, hTm, hTζ, hTcov⟩ := hTann
  have hae : ∀ᵐ ω ∂P, IsGBGood κ xL xR ρL ρR W VL VR B ζ T ω := by
    filter_upwards [hE.2.2.2.2, hE.1.1.cont, hE.1.1.eval_zero_ae_eq_zero, ae_all_iff.2 hTζ, hTcov]
      with ω h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨G, hGm, hGc, hgood⟩ : ∃ G : Set Ω, MeasurableSet G ∧ P Gᶜ = 0 ∧
      ∀ ω ∈ G, IsGBGood κ xL xR ρL ρR W VL VR B ζ T ω := by
    refine ⟨(toMeasurable P {ω | ¬ IsGBGood κ xL xR ρL ρR W VL VR B ζ T ω})ᶜ,
      (measurableSet_toMeasurable _ _).compl, ?_, fun ω hω => ?_⟩
    · rw [compl_compl, measure_toMeasurable]; exact ae_iff.1 hae
    · by_contra h; exact hω (subset_toMeasurable _ _ h)
  set Bad : ℚ → ℕ → ℕ → ℕ → Set Ω := fun q C m K => {ω | ω ∈ G ∧ ∃ Te : ℝ≥0,
    LowPic κ ρL xR ρR k j₀ S W VL VR ζ (q : ℝ).toNNReal C ω Te ∧
      (∀ s ≤ (q : ℝ).toNNReal, hY W VR k j₀ ω s < m) ∧ ∃ t : ℝ≥0, (q : ℝ).toNNReal ≤ t ∧ t < Te ∧
      ((m + K + 1 : ℕ) : ℝ) ≤ hY W VR k j₀ ω t} with hBad
  have hnull : ∀ q C m, P (⋂ K, Bad q C m K) = 0 := by
    intro q C m
    set c := (m : ℝ) + C + 1 with hc
    have hc0 : 0 ≤ c := by positivity
    have hle : ∀ K : ℕ, P (⋂ K', Bad q C m K') ≤ ENNReal.ofReal (c / ((K : ℝ) + 1)) := fun K => by
      refine (measure_mono (iInter_subset _ K)).trans ?_
      refine (measure_hBad_le (q := (q : ℝ).toNNReal) (C := C) (K := m + K + 1) (m := m) hE hGm hGc hgood hT hTn
        hTm hy hxk hkj hkjx hord hκ hκ4 hS hρ (by omega) (by omega)).trans (ENNReal.ofReal_le_ofReal ?_)
      refine div_le_div_of_nonneg_left hc0 (by positivity) ?_
      push_cast
      linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have h0 : Tendsto (fun K : ℕ => c / ((K : ℝ) + 1)) atTop (𝓝 0) := by
      have := (tendsto_const_div_atTop_nhds_zero_nat c).comp (tendsto_add_atTop_nat 1)
      refine this.congr fun K => ?_
      simp only [Function.comp, Nat.cast_add, Nat.cast_one]
    have htend : Tendsto (fun K : ℕ => ENNReal.ofReal (c / ((K : ℝ) + 1))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal h0
    exact le_antisymm (ge_of_tendsto' htend hle) (zero_le (a := P (⋂ K, Bad q C m K)))
  have hall : ∀ᵐ ω ∂P, ∀ q C m, ω ∉ ⋂ K, Bad q C m K := by
    rw [ae_all_iff]; intro q
    rw [ae_all_iff]; intro C
    rw [ae_all_iff]; intro m
    exact compl_mem_ae_iff.2 (hnull q C m)
  have hGae : ∀ᵐ ω ∂P, ω ∈ G := compl_compl G ▸ compl_mem_ae_iff.2 hGc
  filter_upwards [hall, hGae] with ω hω hωG q C Te hpic
  suffices hs : ∃ K : ℝ, ∀ t : ℝ≥0, (q : ℝ).toNNReal ≤ t → t < Te → hY W VR k j₀ ω t < K by
    obtain ⟨K, hK⟩ := hs
    refine ⟨K, fun t hqt ht => ⟨?_, hK t hqt ht⟩⟩
    obtain ⟨N, hN⟩ := exists_le_lowStop hE hGm hGc hgood hord hTm hκ hkj hkjx hωG hpic hqt ht
    exact sub_pos.1 (gaps_pos hgood hTn hy hxk hkj hkjx hωG (hN N le_rfl)).2
  by_contra hcon
  push Not at hcon
  -- the bound up to `q`
  have hF := (hgood ω hωG).1.isForcePath
  have hlt : ∀ s ≤ (q : ℝ).toNNReal, (s : ℝ≥0∞) < ζ ω := fun s hs =>
    lt_of_lt_of_le (by exact_mod_cast hs.trans_lt hpic.1) hpic.2.1
  have hcont : ContinuousOn (hY W VR k j₀ ω) (Icc 0 (q : ℝ).toNNReal) := by
    have hW := hF.continuousOn_w.mono fun s (hs : s ∈ Icc 0 (q : ℝ).toNNReal) => hlt s hs.2
    have hV := fun j => (hF.continuousOn_vR j).mono fun s (hs : s ∈ Icc 0 (q : ℝ).toNNReal) => hlt s hs.2
    refine (contDiff_hH (n := 0)).continuous.comp_continuousOn
      ((((hV k).sub hW).log fun s hs => (sub_pos.2 (hpic.2.2.1 s (hs.2.trans_lt hpic.1))).ne').sub
        (((hV j₀).sub (hV k)).log fun s hs => ?_))
    obtain ⟨N, hN⟩ := exists_le_lowStop hE hGm hGc hgood hord hTm hκ hkj hkjx hωG hpic le_rfl hpic.1
    exact (gaps_pos hgood hTn hy hxk hkj hkjx hωG (hs.2.trans (hN N le_rfl))).2.ne'
  obtain ⟨c, hc⟩ := (isCompact_Icc.image_of_continuousOn hcont).bddAbove
  obtain ⟨m, hm⟩ := exists_nat_gt c
  refine hω q C m (mem_iInter.2 fun K => ⟨hωG, Te, hpic, fun s hs => ?_, ?_⟩)
  · exact (hc (mem_image_of_mem _ ⟨zero_le, hs⟩)).trans_lt hm
  · obtain ⟨t, h1, h2, h3⟩ := hcon ((m + K + 1 : ℕ) : ℝ)
    exact ⟨t, h1, h2, h3⟩

end IGBlueprint.Lib.N27_3K6
