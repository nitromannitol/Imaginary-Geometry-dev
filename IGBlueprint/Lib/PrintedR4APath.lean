import IGBlueprint.Lib.PrintedR4ATrace

/-!
# The pathwise conditions of the limit driving function

Under the limit law the driving function and the force points satisfy the integral equations before
the lifetime, and at a finite end of the lifetime either the height of the image of the point tends
to zero or every limit of the state satisfies the threshold condition.
-/

set_option autoImplicit false

open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal
open QuantumZipper (H fwdHull fwdMap)
open InteractingSLE InteractingSLE.StoppedPath

namespace IGBlueprint.PrintedIV.R4A

variable {nL nR : ℕ}

/-- The equation of a force point holds at every time of the stopped path. -/
theorem PointSLE.eq_all {x : ℝ} {g : DState nL nR → ℝ} {f : C(ℝ≥0, DState nL nR)} {s : ℝ≥0}
    (h : PointSLE x g f s) (hg : Continuous g) {t : ℝ≥0} (ht : t ≤ s) :
    IntervalIntegrable (fun r : ℝ => 2 / (g (f r.toNNReal) - (f r.toNNReal).1)) volume 0 t ∧
      g (f t) = x + ∫ r in (0 : ℝ)..t, 2 / (g (f r.toNNReal) - (f r.toNNReal).1) := by
  have hI : IntervalIntegrable (fun r : ℝ => 2 / (g (f r.toNNReal) - (f r.toNNReal).1))
      volume 0 s := by
    refine (h.int.const_mul (-2)).congr fun r _ => ?_
    show -2 * ((f r.toNNReal).1 - g (f r.toNNReal))⁻¹ = _
    rw [← neg_sub, inv_neg, div_eq_mul_inv]
    ring
  have hsub : ∀ u : ℝ≥0, u ≤ s → uIcc (0 : ℝ) u ⊆ uIcc (0 : ℝ) s := fun u hu => by
    rw [uIcc_of_le u.coe_nonneg, uIcc_of_le s.coe_nonneg]
    exact Icc_subset_Icc le_rfl (by exact_mod_cast hu)
  refine ⟨hI.mono_set (hsub t ht), ?_⟩
  set F : ℝ → ℝ := fun u => g (f u.toNNReal) -
    (x + ∫ r in (0 : ℝ)..u, 2 / (g (f r.toNNReal) - (f r.toNNReal).1)) with hF
  have hFc : ContinuousOn F (Icc 0 (s : ℝ)) := by
    refine ((hg.comp (f.continuous.comp continuous_real_toNNReal)).continuousOn).sub
      (continuousOn_const.add ?_)
    have h1 := intervalIntegral.continuousOn_primitive_interval' hI left_mem_uIcc
    rwa [uIcc_of_le s.coe_nonneg] at h1
  have hF0 : ∀ q : ℚ, 0 ≤ (q : ℝ) → (q : ℝ) ≤ 1 → F ((q : ℝ) * s) = 0 := by
    intro q h0 h1
    have e : ((q : ℝ) * s).toNNReal = (q : ℝ).toNNReal * s := by
      rw [Real.toNNReal_mul h0, Real.toNNReal_coe]
    have e' : ((((q : ℝ).toNNReal * s : ℝ≥0)) : ℝ) = (q : ℝ) * s := by
      rw [NNReal.coe_mul, Real.coe_toNNReal _ h0]
    have := h.eq q h0 h1
    rw [e'] at this
    simp only [hF, e, this, sub_self]
  have htR : (t : ℝ) ∈ Icc 0 (s : ℝ) := ⟨t.coe_nonneg, by exact_mod_cast ht⟩
  have key : F t = 0 := by
    rcases eq_or_ne s 0 with hs | hs
    · have h0 : (t : ℝ) = ((0 : ℚ) : ℝ) * s := by
        have : t = 0 := le_antisymm (ht.trans hs.le) zero_le
        simp [this]
      rw [h0]
      exact hF0 0 (by simp) (by simp)
    have hs0 : (0 : ℝ) < s := by exact_mod_cast pos_iff_ne_zero.2 hs
    set q : ℕ → ℚ := fun n => (⌊(t : ℝ) / s * n⌋₊ : ℚ) / n with hq
    have hqR : ∀ n, ((q n : ℚ) : ℝ) = (⌊(t : ℝ) / s * n⌋₊ : ℝ) / n := fun n => by
      simp [hq]
    have hρ0 : (0 : ℝ) ≤ (t : ℝ) / s := div_nonneg t.coe_nonneg hs0.le
    have hρ1 : (t : ℝ) / s ≤ 1 := (div_le_one hs0).2 htR.2
    have h0 : ∀ n, (0 : ℝ) ≤ (q n : ℝ) := fun n => by rw [hqR]; positivity
    have h1 : ∀ n, (q n : ℝ) ≤ 1 := fun n => by
      rw [hqR]
      refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
      exact (Nat.floor_le (mul_nonneg hρ0 (Nat.cast_nonneg _))).trans
        (mul_le_of_le_one_left (Nat.cast_nonneg _) hρ1)
    have hlim : Tendsto (fun n => (q n : ℝ) * s) atTop (𝓝 (t : ℝ)) := by
      have h2 : Tendsto (fun n : ℕ => (q n : ℝ)) atTop (𝓝 ((t : ℝ) / s)) := by
        simp only [hqR]
        exact (tendsto_nat_floor_mul_div_atTop hρ0).comp tendsto_natCast_atTop_atTop
      have h3 := h2.mul_const (s : ℝ)
      rwa [div_mul_cancel₀ _ hs0.ne'] at h3
    have hin : ∀ n, (q n : ℝ) * s ∈ Icc 0 (s : ℝ) := fun n =>
      ⟨mul_nonneg (h0 n) hs0.le, mul_le_of_le_one_left hs0.le (h1 n)⟩
    have h4 : Tendsto (fun n => F ((q n : ℝ) * s)) atTop (𝓝 (F t)) :=
      (hFc t htR).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall hin⟩)
    refine tendsto_nhds_unique h4 (tendsto_const_nhds.congr fun n => ?_)
    rw [hF0 _ (h0 n) (h1 n)]
  have := sub_eq_zero.1 key
  simpa [Real.toNNReal_coe] using this

/-- **The limit drive satisfies the pathwise conditions.** -/
theorem limit_singularPath {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {κ : ℝ} {X Br : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ}
    {VR : Fin nR → ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {M : ℝ≥0 → Ω → ℝ} {σ : ℕ → Ω → ℝ≥0} {z : ℂ}
    {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {vL₀ : Fin nL → ℝ} {vR₀ : Fin nR → ℝ}
    {Q : Measure (SkelObs (DState nL nR))}
    {Z : ℕ → SkelObs (DState nL nR) → C(ℝ≥0, DState nL nR)}
    {c : ℕ → SkelObs (DState nL nR) → ℝ≥0} {Y : ℕ → Ω → C(ℝ≥0, DState nL nR)}
    (hL : LimitDrive P X VL VR ζ M σ z ρL ρR (0, vL₀, vR₀) Q Z c Y) (hz : 0 < z.im)
    (h0 : ∀ᵐ o ∂P, M 0 o = 1)
    (hI : ∀ᵐ o ∂P, IsIntegratedSLEPath κ vL₀ vR₀ ρL ρR (fun t => X t o) (fun i t => VL i t o)
      (fun i t => VR i t o) (fun t => Br t o) (ζ o)) :
    ∀ᵐ y ∂Q, SingularPath vL₀ vR₀ ρL ρR z (fun t => (limPath Z t y).1)
      (fun i t => (limPath Z t y).2.1 i) (fun i t => (limPath Z t y).2.2 i) (limLife c y) := by
  obtain ⟨K, hK, hKN, hcover⟩ := exists_compacts_belowThreshold ρL ρR
  have haway : ∀ᵐ y ∂Q, ∀ k m e : ℕ, ∀ t : ℝ≥0, 0 < t → t ≤ m → (t : ℝ≥0∞) = limLife c y →
      (∀ J, 1 / ((e : ℝ) + 1) ≤ stateIm z (Z J y, c J y)) →
      ∀ L ∈ K k, ¬ Tendsto (fun s => limPath Z s y) (𝓝[<] t) (𝓝 L) :=
    ae_all_iff.2 fun k => ae_all_iff.2 fun m => ae_all_iff.2 fun e =>
      hL.away (K k) (hK k) (hKN k) m _ (by positivity)
  filter_upwards [haway, hL.consistent, hL.start, hL.ae_stopped hz hI, hL.ae_pos hz h0 hI,
    hL.ae_lt_limLife hz h0 hI] with y haw hcons hstart hst hpos hlt
  have hc : ContinuousOn (fun t => limPath Z t y) {t : ℝ≥0 | (t : ℝ≥0∞) < limLife c y} := by
    intro t ht
    obtain ⟨n, hn⟩ := lt_limLife_iff.1 ht
    refine (ContinuousAt.congr (Z n y).continuous.continuousAt ?_).continuousWithinAt
    filter_upwards [Iio_mem_nhds hn] with s hs
    exact (limPath_eq hcons (le_of_lt hs)).symm
  have hzero : limPath Z 0 y = (0, vL₀, vR₀) := by
    rw [limPath_eq hcons (n := 0) zero_le, hstart 0]
  have hpos' : ∀ n, ∀ t ≤ c n y, 0 < stateIm z (Z n y, t) := fun n t ht =>
    lt_of_lt_of_le (hst n).2 (stateIm_anti hz ht (hst n).2)
  -- the height of the image of the point, read on the stopped paths
  have hIm : ∀ n, ∀ t : ℝ≥0, t ≤ c n y →
      (fwdMap (fun s : ℝ => (limPath Z s.toNNReal y).1) t z).im = stateIm z (Z n y, t) := by
    intro n t ht
    unfold stateIm
    rw [InteractingSLE.Ito.fwdMap_congr_of_eqOn
      (W' := fun r : ℝ => (Z n y (min r.toNNReal t)).1 - (Z n y 0).1)]
    intro r hr
    have hr' : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hr.2
    have e0 : (Z n y 0).1 = 0 := by rw [hstart n]
    simp only [min_eq_left hr', e0, sub_zero]
    rw [limPath_eq hcons (hr'.trans ht)]
  have hInt : ∀ (x : ℝ) (g : DState nL nR → ℝ), Continuous g →
      (∀ n, PointSLE x g (Z n y) (c n y)) → ∀ t : ℝ≥0, (t : ℝ≥0∞) < limLife c y →
      IntervalIntegrable (fun s : ℝ => ((limPath Z s.toNNReal y).1
          - g (limPath Z s.toNNReal y))⁻¹) volume 0 t ∧
        g (limPath Z t y) = x + ∫ s in (0 : ℝ)..t,
          2 / (g (limPath Z s.toNNReal y) - (limPath Z s.toNNReal y).1) := by
    intro x g hg hp t ht
    obtain ⟨n, hn⟩ := lt_limLife_iff.1 ht
    have heq : ∀ s ∈ uIcc (0 : ℝ) t, limPath Z s.toNNReal y = Z n y s.toNNReal := by
      intro s hs
      rw [uIcc_of_le t.coe_nonneg] at hs
      exact limPath_eq hcons ((Real.toNNReal_le_iff_le_coe.2 hs.2).trans hn.le)
    have h1 := (PointSLE.eq_all (hp n) hg hn.le).2
    constructor
    · have h2 : IntervalIntegrable (fun r : ℝ => ((Z n y r.toNNReal).1
          - g (Z n y r.toNNReal))⁻¹) volume 0 t := by
        refine (hp n).int.mono_set ?_
        rw [uIcc_of_le t.coe_nonneg, uIcc_of_le (c n y).coe_nonneg]
        exact Icc_subset_Icc le_rfl (by exact_mod_cast hn.le)
      refine h2.congr fun s hs => ?_
      show ((Z n y s.toNNReal).1 - g (Z n y s.toNNReal))⁻¹ = _
      rw [heq s (uIoc_subset_uIcc hs)]
    · rw [limPath_eq hcons hn.le, h1]
      refine congrArg (x + ·) (intervalIntegral.integral_congr fun s hs => ?_)
      show 2 / (g (Z n y s.toNNReal) - (Z n y s.toNNReal).1) = _
      rw [heq s hs]
  have hnull : ∀ (x : ℝ) (g : DState nL nR → ℝ), (∀ n, PointSLE x g (Z n y) (c n y)) →
      volume {s : ℝ | 0 ≤ s ∧ (s.toNNReal : ℝ≥0∞) < limLife c y ∧
        (limPath Z s.toNNReal y).1 = g (limPath Z s.toNNReal y)} = 0 := by
    intro x g hp
    refine measure_mono_null (t := ⋃ n, {r : ℝ | 0 ≤ r ∧ r.toNNReal ≤ c n y ∧
      (Z n y r.toNNReal).1 = g (Z n y r.toNNReal)}) (fun r hr => ?_)
      (measure_iUnion_null fun n => (hp n).null)
    obtain ⟨n, hn⟩ := lt_limLife_iff.1 hr.2.1
    refine mem_iUnion.2 ⟨n, hr.1, hn.le, ?_⟩
    rw [← limPath_eq hcons hn.le]
    exact hr.2.2
  have hgL : ∀ i : Fin nL, Continuous fun p : DState nL nR => p.2.1 i := fun i =>
    (continuous_apply i).comp (continuous_fst.comp continuous_snd)
  have hgR : ∀ i : Fin nR, Continuous fun p : DState nL nR => p.2.2 i := fun i =>
    (continuous_apply i).comp (continuous_snd.comp continuous_snd)
  refine ⟨congrArg Prod.fst hzero, fun i => congrFun (congrArg (fun p => p.2.1) hzero) i,
    fun i => congrFun (congrArg (fun p => p.2.2) hzero) i,
    continuous_fst.comp_continuousOn hc, fun i => (hgL i).comp_continuousOn hc,
    fun i => (hgR i).comp_continuousOn hc, fun t ht => ?_, fun t ht => ?_, ?_, ?_,
    fun t ht => ?_, fun h => absurd h hpos.ne', ?_⟩
  · obtain ⟨n, hn⟩ := lt_limLife_iff.1 ht
    have h := (hst n).1.order t hn.le
    rw [← limPath_eq hcons hn.le] at h
    exact h
  · exact ⟨fun i => hInt _ _ (hgL i) (fun n => (hst n).1.left i) t ht,
      fun i => hInt _ _ (hgR i) (fun n => (hst n).1.right i) t ht⟩
  · exact fun i => hnull _ _ (fun n => (hst n).1.left i)
  · exact fun i => hnull _ _ (fun n => (hst n).1.right i)
  · obtain ⟨n, hn⟩ := lt_limLife_iff.1 ht
    constructor
    · have h := (hst n).1.below t hn.le
      rw [← limPath_eq hcons hn.le] at h
      exact h
    · rw [fwdHull_limPath_eq hcons (fun J => by rw [hstart J]) hn.le ht]
      exact (mem_compl_hull_of_stateIm_pos hz (Z n y) (hpos' n t hn.le)).2
  · intro T hT0 hT
    refine or_iff_not_imp_right.2 fun hn => ?_
    push Not at hn
    obtain ⟨w₀, a, b, htend, hth⟩ := hn
    have htend' : Tendsto (fun s => limPath Z s y) (𝓝[<] T) (𝓝 (w₀, a, b)) := htend
    have hsmall : ∀ ε : ℝ, 0 < ε → ∃ t : ℝ≥0, t < T ∧
        (fwdMap (fun s : ℝ => (limPath Z s.toNNReal y).1) t z).im < ε := by
      intro ε hε
      by_contra hcon
      push Not at hcon
      obtain ⟨e, he⟩ := exists_nat_one_div_lt hε
      have hJ : ∀ J, 1 / ((e : ℝ) + 1) ≤ stateIm z (Z J y, c J y) := by
        intro J
        have hcT : c J y < T := ENNReal.coe_lt_coe.1 (hT ▸ hlt J)
        rw [← hIm J _ le_rfl]
        exact he.le.trans (hcon _ hcT)
      obtain ⟨k, hk⟩ := mem_iUnion.1 (hcover (show ((w₀, a, b) : DState nL nR) ∈
        belowThreshold ρL ρR from hth))
      obtain ⟨m, hm⟩ := exists_nat_ge T
      exact haw k m e T hT0 hm hT hJ _ hk htend'
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨t₀, ht₀, hlt₀⟩ := hsmall ε hε
    have hev : Ioo (t₀ : ℝ) T ∈ 𝓝[<] (T : ℝ) := Ioo_mem_nhdsLT (by exact_mod_cast ht₀)
    filter_upwards [hev] with s hs
    have hs0 : 0 ≤ s := t₀.coe_nonneg.trans hs.1.le
    obtain ⟨u, rfl⟩ : ∃ u : ℝ≥0, (u : ℝ) = s := ⟨⟨s, hs0⟩, rfl⟩
    have htu : t₀ ≤ u := by exact_mod_cast hs.1.le
    have huT : (u : ℝ≥0∞) < limLife c y := hT ▸ ENNReal.coe_lt_coe.2 (by exact_mod_cast hs.2)
    obtain ⟨n, hn⟩ := lt_limLife_iff.1 huT
    rw [hIm n u hn.le, Real.dist_eq, sub_zero, abs_of_pos (hpos' n u hn.le)]
    rw [hIm n t₀ (htu.trans hn.le)] at hlt₀
    exact lt_of_le_of_lt (stateIm_anti hz htu (hpos' n u hn.le)) hlt₀

end IGBlueprint.PrintedIV.R4A
