import InteractingSLE.Spec.Coupling.Assembly11B
import InteractingSLE.Spec.Coupling.SafeStop
import InteractingSLE.Spec.Coupling.AnnounceLifetime

/-!
# Node 2.2, item 6: a locally exhausting family of protected stops

Leo's rational-ball family of safe stops (`exists_safeFamilyLoc`) keeps only the avoidance of the hull. Here the same
construction keeps the safety data (`IsSafeAt` with deterministic `δ = m/(n+1)` and horizon `n`) and cuts each safe
stop at the exit of the driving coordinates from a ball of radius `R` (Leo's `exitStop`). The members are then
**protected** for every test supported in their compact set (`IsTestProtected` with deterministic `δ, R, N`), and they
still exhaust locally: for `t < ζ`, a compact `K` avoiding `K_t` and an open `O ⊇ K`, some member has `K ⊆ U_i`,
`K̄_i ⊆ O` and `t ≤ s_i` (`exists_protFamily`).
-/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Topology QuantumZipper
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N2_2Fam

open InteractingSLE InteractingSLE.Coupling InteractingSLE.Ito

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} {nL nR : ℕ}
  {κ : ℝ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ}
  {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ}
  {ζ : Ω → ℝ≥0∞}

/-- The index of the protected family: a rational ball set, a safety index and an exit level. -/
abbrev PIdx := RatBallSet × ℕ × ℕ

/-- **A locally exhausting family of protected stops.** -/
theorem exists_protFamily (hE : IsIntegratedSLEEvolution κ xL xR ρL ρR P 𝓕 W VL VR B ζ) (hκ : 0 < κ)
    {T : ℕ → Ω → ℝ≥0} (hT : IsAnnouncingSeq (usualAugmentation 𝓕 P) P ζ T) :
    ∃ (s : PIdx → Ω → ℝ≥0) (δ R N : PIdx → ℝ),
      (∀ i, 0 < δ i) ∧
      (∀ i, IsStoppingTime (usualAugmentation 𝓕 P) fun ω => (s i ω : WithTop ℝ≥0)) ∧
      (∀ i, ∀ᵐ ω ∂P, (s i ω : ℝ≥0∞) < ζ ω ∧
        Disjoint (ballsK i.1.1) (fwdHull (fun r : ℝ => W r.toNNReal ω) (s i ω))) ∧
      (∀ i (φ : ℂ → ℝ), tsupport φ ⊆ ballsK i.1.1 →
        ∀ᵐ ω ∂P, IsTestProtected W VL VR B ζ φ (s i) (δ i) (R i) (N i) ω) ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω → ∀ K : Set ℂ, IsCompact K → K ⊆ H →
        Disjoint K (fwdHull (fun r : ℝ => W r.toNNReal ω) t) → ∀ O : Set ℂ, IsOpen O → K ⊆ O →
          ∃ i, K ⊆ ballsU i.1.1 ∧ ballsK i.1.1 ⊆ O ∧ t ≤ s i ω := by
  have hEu := isIntegratedSLEEvolution_usualAugmentation hE
  obtain ⟨hTst, hTm, hTζ, hTex⟩ := hT
  -- safe sequences for each rational ball set
  have hseq : ∀ F : RatBallSet, ∃ m : ℝ, 0 < m ∧ ∃ ρ : ℕ → Ω → ℝ≥0,
      (∀ n, IsStoppingTime (usualAugmentation 𝓕 P) fun ω => (ρ n ω : WithTop ℝ≥0)) ∧
      (∀ n : ℕ, ∀ᵐ ω ∂P,
        IsSafeAt (ballsK F.1) (m / ((n : ℝ) + 1)) n (T n ω) (ζ ω) (W · ω) (ρ n ω)) ∧
      ∀ᵐ ω ∂P, ∀ (j : ℕ) (t : ℝ≥0), t ≤ T j ω →
        (∀ z ∈ ballsK F.1, ∃ u, IsForwardSol (rpath (W · ω)) z t u) → ∀ᶠ n in atTop, t ≤ ρ n ω := by
    intro F
    obtain ⟨m, hm, hKm⟩ := exists_pos_le_im_of_isCompact (isCompact_ballsK F.1) F.2
    obtain ⟨ρ, h1, -, -, h4, h5⟩ := exists_safeSeq_of_seq hE (isCompact_ballsK F.1) F.2 hm hKm hTst
      hTm hTζ
    exact ⟨m, hm, ρ, h1, h4, h5⟩
  choose m hm ρ hρst hρsafe hρex using hseq
  -- the good safe sets (for the zero test)
  have hGs : ∀ (F : RatBallSet) (n : ℕ), ∃ G : Set Ω, MeasurableSet G ∧ P Gᶜ = 0 ∧
      MeasurableSet[nullAugmented (usualAugmentation 𝓕 P) P 0] G ∧
      ∀ ω ∈ G, IsGoodSafe κ xL xR ρL ρR W VL VR B ζ (0 : ℂ → ℝ) (ρ F n) (m F / ((n : ℝ) + 1)) n ω := by
    intro F n
    refine exists_goodSafeSet hEu ?_
    filter_upwards [hρsafe F n] with ω hS
    exact ⟨hS.1, hS.2.2.1, fun z hz => by simp at hz⟩
  choose G hGm hGc hG0 hGg using hGs
  have hGae : ∀ F n, ∀ᵐ ω ∂P, ω ∈ G F n := fun F n => by rw [ae_iff]; exact hGc F n
  set c₀ : ℕ := ⌈∑ i, |xL i| + ∑ i, |xR i|⌉₊ with hc₀
  set Rl : ℕ → ℝ := fun k => ((k + (c₀ + 1) : ℕ) : ℝ) with hRl
  set s : PIdx → Ω → ℝ≥0 := fun i ω =>
    exitStop W VL VR B (ρ i.1 i.2.1) (G i.1 i.2.1) (Rl i.2.2) (i.2.1 : ℝ≥0) ω with hs
  have hR0 : ∀ (F : RatBallSet) (n : ℕ) ω, ω ∈ G F n → ∀ k, coordSize W VL VR B 0 ω < Rl k := by
    intro F n ω hω k
    rw [IsGoodSafe.coordSize_zero hκ (hGg F n ω hω), hRl]
    have h1 := Nat.le_ceil (∑ i, |xL i| + ∑ i, |xR i|)
    have h2 : ((c₀ : ℕ) : ℝ) < ((k + (c₀ + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega)
    exact lt_of_le_of_lt h1 h2
  refine ⟨s, fun i => m i.1 / ((i.2.1 : ℝ) + 1), fun i => Rl i.2.2, fun i => (i.2.1 : ℝ),
    fun i => div_pos (hm i.1) (by positivity), fun i => ?_, fun i => ?_, fun i φ hφ => ?_, ?_⟩
  · have h := isStoppingTime_exitStop hEu (isStoppingTime_nullAugmented_usualAugmentation (hρst i.1 i.2.1))
      (hG0 i.1 i.2.1) (hGg i.1 i.2.1) (Rl i.2.2) (i.2.1 : ℝ≥0)
    rwa [nullAugmented_usualAugmentation] at h
  · filter_upwards [hρsafe i.1 i.2.1, hE.2.2.2.2] with ω hS hP
    have hle : s i ω ≤ ρ i.1 i.2.1 ω := exitStop_le _ _ ω
    have hsζ : ((s i ω : ℝ≥0) : ℝ≥0∞) < ζ ω := lt_of_le_of_lt (by exact_mod_cast hle) hS.1
    refine ⟨hsζ, Set.disjoint_left.2 fun z hz hzK => ?_⟩
    have hz' : z ∉ fwdHull (fun r : ℝ => W r.toNNReal ω) (ρ i.1 i.2.1 ω) :=
      notMem_fwdHull_of_alive hP.2.2.2.1 hS.1 (i.1.2 hz) (hS.2.2.2 z hz).1
    exact hz' ⟨hzK.1, hzK.2.trans (ENNReal.ofReal_le_ofReal (by exact_mod_cast hle))⟩
  · filter_upwards [hρsafe i.1 i.2.1, hGae i.1 i.2.1] with ω hS hω
    have hsafe : IsTestSafe W ζ φ (ρ i.1 i.2.1) (m i.1 / ((i.2.1 : ℝ) + 1)) (i.2.1 : ℝ) ω :=
      ⟨hS.1, hS.2.2.1, fun z hz => hS.2.2.2 z (hφ hz)⟩
    exact (isGoodTest_of_le (hGg i.1 i.2.1 ω hω).1 (hGg i.1 i.2.1 ω hω).2.1 hsafe (hφ.trans i.1.2)
      (exitStop_le _ _ ω) fun r hr =>
        coordSize_le_of_le_exitStop (hGg i.1 i.2.1) hω (hR0 i.1 i.2.1 ω hω i.2.2) hr).2.2
  · have hsafeAll : ∀ᵐ ω ∂P, ∀ (F : RatBallSet) (n : ℕ),
        IsSafeAt (ballsK F.1) (m F / ((n : ℝ) + 1)) n (T n ω) (ζ ω) (W · ω) (ρ F n ω) :=
      ae_all_iff.2 fun F => ae_all_iff.2 fun n => hρsafe F n
    have hGall : ∀ᵐ ω ∂P, ∀ (F : RatBallSet) (n : ℕ), ω ∈ G F n :=
      ae_all_iff.2 fun F => ae_all_iff.2 fun n => hGae F n
    filter_upwards [ae_all_iff.2 hρex, hTex, hE.2.2.2.2, hsafeAll, hGall] with ω hex hTω hP hSa hGa
    intro t ht K hK hKH hdis O hO hKO
    have hwt := continuousOn_rpath hP.2.2.2.1 ht
    set O' : Set ℂ := O ∩ (H \ fwdHull (clampDrv (rpath (W · ω)) t) t) with hO'_def
    have hO' : IsOpen O' := hO.inter
      (FwdHolo.isOpen_compl_fwdHull (continuous_clampDrv t.coe_nonneg hwt) t.coe_nonneg)
    have hKO' : K ⊆ O' := fun z hz => ⟨hKO hz,
      mem_diff_fwdHull_clampDrv t.coe_nonneg hwt (hKH hz)
        (exists_isForwardSol_of_mem t.coe_nonneg ⟨hKH hz, fun h' => hdis.ne_of_mem hz h' rfl⟩)⟩
    obtain ⟨F₀, hKF, hFO⟩ := exists_rationalBalls hK hO' hKO'
    set F : RatBallSet := ⟨F₀, hFO.trans (inter_subset_right.trans sdiff_subset)⟩
    have halive : ∀ z ∈ ballsK F.1, ∃ u, IsForwardSol (rpath (W · ω)) z t u := fun z hz => by
      obtain ⟨u, hu⟩ := exists_isForwardSol_of_mem t.coe_nonneg (hFO hz).2
      exact ⟨u, (isForwardSol_iff_of_eqOn (clampDrv_eqOn (W := rpath (W · ω))) u).1 hu⟩
    obtain ⟨j, hj⟩ := hTω t ht
    obtain ⟨n, hn⟩ := (hex F j t hj halive).exists
    have hρn : ρ F n ω ≤ (n : ℝ≥0) := by
      have := (hSa F n).2.2.1
      exact_mod_cast this
    have hev := eventually_exitStop_eq (hGg F n) (ω := ω) hρn
    have hev' := (tendsto_add_atTop_nat (c₀ + 1)).eventually hev
    obtain ⟨k, hk⟩ := hev'.exists
    refine ⟨(F, n, k), hKF, hFO.trans inter_subset_left, ?_⟩
    have e : s (F, n, k) ω = ρ F n ω := by
      simp only [hs, hRl]
      exact hk
    rw [e]
    exact hn

end IGBlueprint.Lib.N2_2Fam
