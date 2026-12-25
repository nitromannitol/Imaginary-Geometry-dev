import InteractingSLE.Spec.Dimension.Finite
import InteractingSLE.Spec.Zhan.TransienceTrace

/-!
# The neighbourhoods of a flow line with force points have small area

For an `SLE_κ(ρ)` evolution with `κ ≤ 4` and admissible weights: almost surely, for every time `t` and
every compact `V ⊆ ℍ`, the area of the part of `V` within `5·2⁻ⁿ` of the hull at time `t` is
`o (1/n)`. The proof covers the trace in a compact set by finitely many conformal images of pieces of
ordinary `SLE_κ` and uses the box counting bound for these.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set Topology Real Metric
open scoped NNReal ENNReal
open QuantumZipper QuantumZipper.RS InteractingSLE InteractingSLE.Dimension

namespace IGBlueprint.PrintedIV.R4A

/-- `E` is covered by about `2^{nd}` disks of radius about `2⁻ⁿ`. -/
def BoxThin (d : ℝ) (E : Set ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∃ s : Finset ℂ,
    (s.card : ℝ) ≤ C * ((2 : ℝ) ^ n) ^ d ∧ E ⊆ ⋃ c ∈ s, closedBall c (C * (2 ^ n)⁻¹)

theorem BoxThin.mono {d : ℝ} {E F : Set ℂ} (h : BoxThin d F) (hEF : E ⊆ F) : BoxThin d E := by
  obtain ⟨C, hC, h⟩ := h
  exact ⟨C, hC, h.mono fun n ⟨s, hs, hsub⟩ => ⟨s, hs, hEF.trans hsub⟩⟩

theorem boxThin_empty (d : ℝ) : BoxThin d ∅ :=
  ⟨0, le_rfl, Eventually.of_forall fun n => ⟨∅, by simp, empty_subset _⟩⟩

theorem BoxThin.union {d : ℝ} {E F : Set ℂ} (hE : BoxThin d E) (hF : BoxThin d F) :
    BoxThin d (E ∪ F) := by
  classical
  obtain ⟨C, hC, hE⟩ := hE
  obtain ⟨D, hD, hF⟩ := hF
  refine ⟨C + D, add_nonneg hC hD, ?_⟩
  filter_upwards [hE, hF] with n ⟨s, hs, hsE⟩ ⟨t, ht, htF⟩
  have ha : (0 : ℝ) ≤ ((2 : ℝ) ^ n)⁻¹ := by positivity
  refine ⟨s ∪ t, ?_, union_subset ?_ ?_⟩
  · rw [add_mul]
    refine le_trans ?_ (add_le_add hs ht)
    exact_mod_cast Finset.card_union_le s t
  · refine hsE.trans (iUnion₂_subset fun c hc => ?_)
    refine (closedBall_subset_closedBall (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hD) ha)).trans ?_
    exact subset_biUnion_of_mem (u := fun c => closedBall c ((C + D) * ((2 : ℝ) ^ n)⁻¹))
      (Finset.mem_coe.2 (Finset.mem_union_left t hc))
  · refine htF.trans (iUnion₂_subset fun c hc => ?_)
    refine (closedBall_subset_closedBall (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hC) ha)).trans ?_
    exact subset_biUnion_of_mem (u := fun c => closedBall c ((C + D) * ((2 : ℝ) ^ n)⁻¹))
      (Finset.mem_coe.2 (Finset.mem_union_right s hc))

theorem tendsto_mul_two_pow_inv (C : ℝ) :
    Tendsto (fun n : ℕ => C * ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0) := by
  have h := (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt
    (one_lt_two (α := ℝ)))).const_mul C
  rwa [mul_zero] at h

/-- Box counting of a trace in a compact subset of the half-plane. -/
theorem boxThin_of_hasInteriorDimBound {d : ℝ} {W : ℝ → ℝ} (h : HasInteriorDimBound d W)
    {K : Set ℂ} (hK : IsCompact K) (hKH : K ⊆ H) : BoxThin d (trace W '' Ici 0 ∩ K) := by
  classical
  refine ⟨1, zero_le_one, ?_⟩
  filter_upwards [h.2 K hK hKH] with n ⟨hfin, hcard⟩
  refine ⟨hfin.toFinset.image (dyadicCenter n), ?_, fun x hx => ?_⟩
  · rw [one_mul]
    refine le_trans ?_ hcard
    rw [dyadicCount, ncard_eq_toFinset_card _ hfin]
    exact_mod_cast Finset.card_image_le
  · have h1 := mem_dyadicSquare_floor n x
    set k := (⌊x.re * 2 ^ n⌋, ⌊x.im * 2 ^ n⌋)
    have hk : k ∈ dyadicHits n (trace W '' Ici 0 ∩ K) := ⟨x, h1, hx⟩
    refine mem_biUnion (x := dyadicCenter n k)
      (Finset.mem_image_of_mem _ (hfin.mem_toFinset.2 hk)) ?_
    rw [mem_closedBall, one_mul]
    exact (dist_dyadicCenter_le h1).trans_eq (by rw [one_div])

/-- A holomorphic map keeps box counting on compact subsets of its domain. -/
theorem BoxThin.image {d : ℝ} {K : Set ℂ} (hE : BoxThin d K) (hK : IsCompact K) {f : ℂ → ℂ}
    {U : Set ℂ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hKU : K ⊆ U) :
    BoxThin d (f '' K) := by
  classical
  obtain ⟨C, hC, hE⟩ := hE
  obtain ⟨r, hr, hrU⟩ := hK.exists_cthickening_subset_open hU hKU
  have hKr : IsCompact (cthickening r K) := hK.cthickening
  have hd : ContinuousOn (deriv f) (cthickening r K) :=
    (hf.deriv hU).continuousOn.mono hrU
  obtain ⟨L, hL⟩ := hKr.exists_bound_of_continuousOn hd
  set L' := max L 0 with hL'
  have hL0 : 0 ≤ L' := le_max_right _ _
  refine ⟨max C (L' * (2 * C)), le_trans hC (le_max_left _ _), ?_⟩
  have hsm : ∀ᶠ n : ℕ in atTop, 2 * C * ((2 : ℝ) ^ n)⁻¹ ≤ r :=
    (tendsto_mul_two_pow_inv (2 * C)).eventually_le_const hr
  filter_upwards [hE, hsm] with n ⟨s, hs, hsub⟩ hn
  have ha : (0 : ℝ) ≤ ((2 : ℝ) ^ n)⁻¹ := by positivity
  -- one point of `K` in every disk which meets `K`
  set t := s.filter fun c => (K ∩ closedBall c (C * (2 ^ n)⁻¹)).Nonempty with ht
  have hp : ∀ c ∈ t, ∃ p, p ∈ K ∩ closedBall c (C * (2 ^ n)⁻¹) :=
    fun c hc => (Finset.mem_filter.1 hc).2
  choose! p hp using hp
  refine ⟨t.image fun c => f (p c), ?_, ?_⟩
  · have h1 : ((t.image fun c => f (p c)).card : ℝ) ≤ s.card := by
      exact_mod_cast Finset.card_image_le.trans (Finset.card_filter_le _ _)
    exact h1.trans (hs.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 (hsub hx)
  have hct : c ∈ t := Finset.mem_filter.2 ⟨hc, x, hx, hxc⟩
  refine mem_biUnion (x := f (p c)) (Finset.mem_image_of_mem _ hct) ?_
  have hpc := hp c hct
  have hxp : dist x (p c) ≤ 2 * C * (2 ^ n)⁻¹ := by
    have h1 := dist_triangle_right x (p c) c
    have h2 := mem_closedBall.1 hxc
    have h3 := mem_closedBall.1 hpc.2
    linarith
  have hball : closedBall (p c) (2 * C * (2 ^ n)⁻¹) ⊆ cthickening r K :=
    fun y hy => mem_cthickening_of_dist_le y (p c) r K hpc.1 ((mem_closedBall.1 hy).trans hn)
  have h0 : (0 : ℝ) ≤ 2 * C * (2 ^ n)⁻¹ := by positivity
  have hlip := (convex_closedBall (p c) (2 * C * (2 ^ n)⁻¹)).norm_image_sub_le_of_norm_deriv_le
    (𝕜 := ℂ) (f := f) (C := L')
    (fun y hy => (hf y (hrU (hball hy))).differentiableAt (hU.mem_nhds (hrU (hball hy))))
    (fun y hy => (hL y (hball hy)).trans (le_max_left _ _))
    (mem_closedBall_self h0) (mem_closedBall.2 hxp)
  rw [mem_closedBall, dist_eq_norm]
  refine hlip.trans ?_
  rw [← dist_eq_norm]
  refine le_trans (mul_le_mul_of_nonneg_left hxp hL0) ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) ha

/-- The area of the neighbourhoods of a thin set. -/
theorem BoxThin.tendsto_volume {d : ℝ} (hd : d < 2) {E : Set ℂ} (hE : BoxThin d E) {m : ℝ}
    (hm : 0 ≤ m) :
    Tendsto (fun n : ℕ => (n + 1) * volume.real (cthickening (m * (2 ^ n)⁻¹) E)) atTop (𝓝 0) := by
  classical
  obtain ⟨C, hC, hE⟩ := hE
  set q : ℝ := (2 : ℝ) ^ (d - 2) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos two_pos _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hlim : Tendsto (fun n : ℕ => C * (π * (C + m) ^ 2) * ((n + 1) * q ^ n)) atTop (𝓝 0) := by
    have h1 := (tendsto_self_mul_const_pow_of_abs_lt_one
      (r := q) (by rwa [abs_of_pos hq0])).add (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1)
    rw [add_zero] at h1
    have h2 := h1.const_mul (C * (π * (C + m) ^ 2))
    rw [mul_zero] at h2
    exact h2.congr fun n => by ring
  refine squeeze_zero' (Eventually.of_forall fun n =>
    mul_nonneg (by positivity) measureReal_nonneg) ?_ hlim
  filter_upwards [hE] with n ⟨s, hs, hsub⟩
  set a : ℝ := (2 ^ n)⁻¹ with ha
  have ha0 : 0 ≤ a := by positivity
  set B := ⋃ c ∈ s, closedBall c (C * a) with hB
  have hBc : IsCompact B := s.isCompact_biUnion fun c _ => isCompact_closedBall _ _
  have h1 : cthickening (m * a) E ⊆ ⋃ c ∈ s, closedBall c ((C + m) * a) := by
    refine (cthickening_subset_of_subset _ hsub).trans ?_
    rw [hBc.cthickening_eq_biUnion_closedBall (mul_nonneg hm ha0)]
    refine iUnion₂_subset fun y hy => ?_
    obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.1 hy
    refine Subset.trans (fun x hx => ?_) (subset_biUnion_of_mem
      (u := fun c => closedBall c ((C + m) * a)) (Finset.mem_coe.2 hc))
    rw [mem_closedBall] at hx hyc ⊢
    have := dist_triangle x y c
    linarith
  have h2 : volume.real (cthickening (m * a) E) ≤ (s.card : ℝ) * (π * ((C + m) * a) ^ 2) := by
    have hfin : volume (⋃ c ∈ s, closedBall c ((C + m) * a)) ≠ ⊤ :=
      (s.isCompact_biUnion fun c _ => isCompact_closedBall _ _).measure_lt_top.ne
    refine (measureReal_mono h1 hfin).trans ((measureReal_biUnion_finset_le _ _).trans_eq ?_)
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun c _ => ?_
    have h0 : (0 : ℝ) ≤ (C + m) * a := mul_nonneg (add_nonneg hC hm) ha0
    rw [measureReal_def, Complex.volume_closedBall]
    simp [ENNReal.toReal_ofReal h0, mul_comm]
  have h3 : ((2 : ℝ) ^ n) ^ d * a ^ 2 = q ^ n := by
    have e1 : ((2 : ℝ) ^ n) ^ d = ((2 : ℝ) ^ d) ^ n := by
      rw [← Real.rpow_natCast 2 n, ← Real.rpow_mul zero_le_two, mul_comm,
        Real.rpow_mul zero_le_two, Real.rpow_natCast]
    have e2 : q = (2 : ℝ) ^ d * (2 ^ 2)⁻¹ := by
      rw [hq, Real.rpow_sub two_pos, Real.rpow_two, div_eq_mul_inv]
    have e3 : a ^ 2 = ((2 ^ 2 : ℝ)⁻¹) ^ n := by
      rw [ha, inv_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm]
    rw [e1, e2, mul_pow, e3]
  have h4 : volume.real (cthickening (m * a) E) ≤ C * (π * (C + m) ^ 2) * q ^ n := by
    refine h2.trans ?_
    refine (mul_le_mul_of_nonneg_right hs (by positivity)).trans_eq ?_
    rw [← h3]
    ring
  refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq ?_
  ring

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **The trace with force points is thin in every compact subset of the half-plane.** -/
theorem ae_boxThin_trace [IsProbabilityMeasure P] {κ : ℝ} (hκ : 0 < κ) (hκ4 : κ ≤ 4)
    {nL nR : ℕ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ}
    (hF : IsOrderedForceWord xL xR) (hadm : Sec4.HasAdmissiblePartialSums κ ρL ρR xL xR)
    {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
    (hE : IsIntegratedSLEEvolution κ xL xR ρL ρR P 𝓕 W VL VR B ζ) :
    ∀ᵐ ω ∂P, ∀ (t₀ : ℝ≥0) (V : Set ℂ), IsCompact V → V ⊆ H →
      BoxThin (interiorDimBound κ) (fwdHull (fun s : ℝ => W s.toNNReal ω) t₀ ∩ V) := by
  have hκ8 : κ < 8 := by linarith
  have hδ : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hloc := fun p : ℚ × ℕ =>
    exists_brownian_localization hκ hE ((p.1 : ℝ).toNNReal) (p.2 : ℝ≥0) (hδ p.2)
  choose X hXm μ hμprob hμBM hac hXeq using hloc
  have hgood : ∀ p : ℚ × ℕ, ∀ᵐ ω ∂P, (∀ u : ℝ, 0 ≤ u → Tendsto
        (fun y : ℝ => fwdMapInv (drive κ canonBM (X p ω)) u (y * Complex.I)) (𝓝[>] 0)
        (𝓝 (trace (drive κ canonBM (X p ω)) u))) ∧
      ContinuousOn (trace (drive κ canonBM (X p ω))) (Ici 0) ∧
      HasInteriorDimBound (interiorDimBound κ) (drive κ canonBM (X p ω)) := fun p => by
    have := hμprob p
    exact ae_trace_good_of_absolutelyContinuous hκ hκ8 (hXm p).aemeasurable (hμBM p) (hac p)
  filter_upwards [ae_all_iff.2 hgood, ae_all_iff.2 hXeq,
    Zhan.IsIntegratedSLEEvolution.ae_simple_trace hκ hκ4 hF hadm hE, hE.2.2.2.2]
    with ω hg hx hs hp t₀ V hV hVH
  obtain ⟨hζ, hmarks, η, hη0, hinj, hηH, hhull⟩ := hs
  have hη : IsGeneratingTrace (fun t => W t ω) (ζ ω) η := by rw [hζ]; exact hη0
  have hw : ContinuousOn (fun t => W t ω) {t | (t : ℝ≥0∞) < ζ ω} := hp.2.2.2.1
  have hw0 : W 0 ω = 0 := hp.1
  have htop : ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω := fun t => by
    rw [hζ]; exact ENNReal.coe_lt_top
  have hηc : Continuous η :=
    continuousOn_univ.1 (hη.2.1.mono fun t _ => (htop t).le)
  set T : Set ℝ≥0 := Icc 0 t₀ ∩ η ⁻¹' V with hT
  have hTc : IsCompact T := isCompact_Icc.inter_right (hV.isClosed.preimage hηc)
  have key : BoxThin (interiorDimBound κ) (η '' T) := by
    refine hTc.induction_on (p := fun S => BoxThin (interiorDimBound κ) (η '' S)) ?_
      (fun S S' hSS' h => h.mono (image_mono hSS'))
      (fun S S' h h' => by rw [image_union]; exact h.union h') ?_
    · rw [image_empty]; exact boxThin_empty _
    intro t₁ ht₁T
    have hzH : η t₁ ∈ H := hVH ht₁T.2
    have ht₁ : 0 < t₁ := by
      refine pos_iff_ne_zero.2 fun h0 => ?_
      rw [h0, hη.1] at hzH
      exact lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from hzH)
    have hgL : ∀ i, W t₁ ω ≠ VL i t₁ ω := fun i => ((hmarks t₁ ht₁).1 i).ne'
    have hgR : ∀ i, W t₁ ω ≠ VR i t₁ ω := fun i => ((hmarks t₁ ht₁).2 i).ne
    obtain ⟨ε, hε, hεgap⟩ := exists_gap_half_lt hw hp.2.2.2.2.1 hp.2.2.2.2.2.1 (htop t₁)
    have ht₁r : (0 : ℝ) < t₁ := by exact_mod_cast ht₁
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max ((t₁ : ℝ) - ε) 0 < t₁ from
      max_lt (by linarith) ht₁r)
    have hq0 : (0 : ℝ) < q := lt_of_le_of_lt (le_max_right _ _) hq1
    set a : ℝ≥0 := (q : ℝ).toNNReal with ha
    have haq : (a : ℝ) = q := Real.coe_toNNReal _ hq0.le
    have hat₁ : a < t₁ := by rw [← NNReal.coe_lt_coe, haq]; exact hq2
    set t₂ : ℝ≥0 := t₁ + (ε / 2).toNNReal with ht₂
    have ht₂r : (t₂ : ℝ) = t₁ + ε / 2 := by
      rw [ht₂, NNReal.coe_add, Real.coe_toNNReal _ (half_pos hε).le]
    have ht₁₂ : t₁ < t₂ := by rw [← NNReal.coe_lt_coe, ht₂r]; linarith
    have hevn : ∀ᶠ n : ℕ in atTop, ((∀ i, 1 / ((n : ℝ) + 1) < |W t₁ ω - VL i t₁ ω| / 2) ∧
        ∀ i, 1 / ((n : ℝ) + 1) < |W t₁ ω - VR i t₁ ω| / 2) ∧ t₂ - a ≤ (n : ℝ≥0) := by
      have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      refine ((Filter.eventually_all.2 fun i => h0.eventually (gt_mem_nhds ?_)).and
        (Filter.eventually_all.2 fun i => h0.eventually (gt_mem_nhds ?_))).and
        ((tendsto_natCast_atTop_atTop (R := ℝ≥0)).eventually_ge_atTop (t₂ - a))
      · exact half_pos (abs_pos.2 (sub_ne_zero.2 (hgL i)))
      · exact half_pos (abs_pos.2 (sub_ne_zero.2 (hgR i)))
    obtain ⟨n, ⟨hnL, hnR⟩, hnT⟩ := hevn.exists
    have hat₂ : a ≤ t₂ := (hat₁.trans ht₁₂).le
    -- the localized driver on `[a, t₂]`
    have hid : ∀ t : ℝ≥0, a + t ≤ t₂ → W (a + t) ω - W a ω = Real.sqrt κ * (X (q, n) ω).1 t := by
      intro t ht
      have htn : t ≤ (n : ℝ≥0) := by
        refine le_trans ?_ hnT
        rw [le_tsub_iff_left hat₂]
        exact ht
      refine hx (q, n) t htn (htop _) fun s hs1 hs2 => ?_
      have hsd : dist s t₁ < ε := by
        rw [NNReal.dist_eq, abs_lt]
        have h1 : (a : ℝ) ≤ s := by exact_mod_cast hs1
        have h2 : (s : ℝ) ≤ t₂ := by exact_mod_cast hs2.trans ht
        constructor <;> [linarith [le_max_left ((t₁ : ℝ) - ε) 0]; linarith]
      obtain ⟨hL, hR⟩ := hεgap s hsd
      constructor
      · intro i
        rcases hL i with h | h
        · exact ((hnL i).trans h).le
        · exact absurd h (hgL i)
      · intro i
        rcases hR i with h | h
        · exact ((hnR i).trans h).le
        · exact absurd h (hgR i)
    -- the frozen driver
    obtain ⟨t₃, ht₂t₃, ht₃ζ⟩ := exists_real_btwn_of_lt (htop t₂)
    have ht₃ : 0 ≤ t₃ := (NNReal.coe_nonneg _).trans ht₂t₃.le
    set W' := frozenDrive (fun t => W t ω) t₃ with hW'def
    have hW' : Continuous W' := continuous_frozenDrive_of_lt hw ht₃ζ
    have hW'0 : W' 0 = 0 := by rw [hW'def, frozenDrive_zero ht₃]; exact hw0
    have hL := hη.isLoewnerTraceLT ht₃ζ
    set A : ℝ := (a : ℝ) with hA
    have hA0 : 0 ≤ A := NNReal.coe_nonneg _
    set D := drive κ canonBM (X (q, n) ω) with hD
    have hDc : Continuous D := continuous_drive_path (X (q, n) ω).2
    have hS' : Continuous (shiftDrive W' A) := continuous_shiftDrive hW' A
    set g := fwdMap W' A with hg'
    set f := fwdMapInv W' A with hf'
    have himg : ∀ t : ℝ≥0, a < t → t ≤ t₂ →
        trace D ((t : ℝ) - A) ∈ H ∧ η t = f (trace D ((t : ℝ) - A)) := by
      intro t hat ht
      set u : ℝ := (t : ℝ) - A with hu
      have hu0 : 0 ≤ u := by rw [hu, hA]; exact sub_nonneg.2 (by exact_mod_cast hat.le)
      have hAu : A + u = t := by rw [hu]; ring
      have htr2 : (t : ℝ) ≤ t₂ := by exact_mod_cast ht
      have hAut₃ : A + u < t₃ := by rw [hAu]; exact lt_of_le_of_lt htr2 ht₂t₃
      have hEq : EqOn (shiftDrive W' A) D (Icc 0 u) := by
        intro r hr
        have hr0 : 0 ≤ r := hr.1
        have h1 : A + r ∈ Icc (0 : ℝ) t₃ := ⟨add_nonneg hA0 hr0, by linarith [hr.2]⟩
        have h2 : A ∈ Icc (0 : ℝ) t₃ := ⟨hA0, by linarith [hr.2]⟩
        have hle : a + r.toNNReal ≤ t₂ := by
          rw [← NNReal.coe_le_coe, NNReal.coe_add, Real.coe_toNNReal _ hr0]
          linarith [hr.2]
        simp only [shiftDrive, hD, drive, canonBM]
        rw [hW'def, frozenDrive_eq h1, frozenDrive_eq h2, hA, toNNReal_coe_add hr0,
          Real.toNNReal_coe]
        exact hid _ hle
      have hD0 : D 0 = 0 := by rw [← hEq ⟨le_rfl, hu0⟩, shiftDrive_zero]
      have htr : trace (shiftDrive W' A) u = trace D u :=
        trace_congr_drive hS' (shiftDrive_zero _ _) hDc hD0 hu0 hEq
      have hInv : EqOn (fwdMapInv (shiftDrive W' A) u) (fwdMapInv D u) H :=
        RegCont.fwdMapInv_congr hS' (shiftDrive_zero _ _) hDc hD0 hEq ⟨hu0, le_rfl⟩
      have hlimS : Tendsto (fun y : ℝ => fwdMapInv (shiftDrive W' A) u (y * Complex.I)) (𝓝[>] 0)
          (𝓝 (trace (shiftDrive W' A) u)) := by
        rw [htr]
        refine ((hg (q, n)).1 u hu0).congr' (eventually_mem_nhdsWithin.mono fun y hy => ?_)
        exact (hInv (mul_I_mem_H hy)).symm
      have hq : (fun s : ℝ => η s.toNNReal) (A + u) ∈ H := by
        simp only [hAu, Real.toNNReal_coe]
        exact hηH t (lt_of_le_of_lt zero_le hat)
      rcases hL.mem_image_or_mem_prefix hW' hW'0 hA0 hu0 hAut₃ hlimS hq with ⟨hpH, heq⟩ | hold
      · refine ⟨htr ▸ hpH, ?_⟩
        simp only [hAu, Real.toNNReal_coe] at heq
        rw [heq, htr]
      · exfalso
        obtain ⟨r, hr, hrη⟩ := hold
        simp only [hAu, Real.toNNReal_coe] at hrη
        have hr' : r.toNNReal ≤ a := by
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr.1]; exact hr.2
        have := hinj hrη
        rw [this] at hr'
        exact absurd hat (not_lt.2 hr')
    -- the piece near `t₁`
    obtain ⟨t₄, haq4, ht41⟩ := exists_between hat₁
    set S : Set ℝ≥0 := Icc t₄ t₂ ∩ T with hS
    have hSc : IsCompact S := hTc.inter_left isClosed_Icc
    refine ⟨S, ?_, ?_⟩
    · exact inter_mem (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds ht41 ht₁₂)) self_mem_nhdsWithin
    have hmapg : ∀ t ∈ S, g (η t) = trace D ((t : ℝ) - A) ∧ η t ∈ H \ fwdHull W' A := by
      intro t ht
      obtain ⟨h1, h2⟩ := himg t (lt_of_lt_of_le haq4 ht.1.1) ht.1.2
      refine ⟨by rw [h2, hg', hf', fwdMap_fwdMapInv hW' hW'0 hA0 h1], ?_⟩
      rw [h2, ← image_fwdMapInv_H hW' hW'0 hA0]
      exact mem_image_of_mem _ h1
    have hsubU : η '' S ⊆ H \ fwdHull W' A := by
      rintro _ ⟨t, ht, rfl⟩
      exact (hmapg t ht).2
    set K := g '' (η '' S) with hK
    have hKc : IsCompact K :=
      (hSc.image hηc).image_of_continuousOn
        ((FwdHolo.differentiableOn_fwdMap hW' hA0).continuousOn.mono hsubU)
    have hKH : K ⊆ H := by
      rintro _ ⟨z, hz, rfl⟩
      exact FwdHolo.mapsTo_fwdMap hW' hA0 (hsubU hz)
    have hKtr : K ⊆ trace D '' Ici 0 ∩ K := by
      refine fun x hx' => ⟨?_, hx'⟩
      obtain ⟨_, ⟨t, ht, rfl⟩, rfl⟩ := hx'
      refine ⟨(t : ℝ) - A, ?_, (hmapg t ht).1.symm⟩
      rw [mem_Ici, hA, sub_nonneg]
      exact_mod_cast (lt_of_lt_of_le haq4 ht.1.1).le
    have hthin : BoxThin (interiorDimBound κ) K :=
      (boxThin_of_hasInteriorDimBound (hg (q, n)).2.2 hKc hKH).mono hKtr
    have hfK : f '' K = η '' S := by
      rw [hK, image_image, image_image]
      refine image_congr fun t ht => ?_
      obtain ⟨h1, h2⟩ := himg t (lt_of_lt_of_le haq4 ht.1.1) ht.1.2
      rw [(hmapg t ht).1, ← h2]
    rw [← hfK]
    exact hthin.image hKc QuantumZipper.isOpen_H (differentiableOn_fwdMapInv hW' hW'0 hA0) hKH
  refine key.mono ?_
  rintro z ⟨hz, hzV⟩
  rw [hhull t₀] at hz
  obtain ⟨t, ht, rfl⟩ := hz
  exact ⟨t, ⟨⟨zero_le, ht.2⟩, hzV⟩, rfl⟩

/-- **The area estimate.** -/
theorem ae_tendsto_volume_near_fwdHull [IsProbabilityMeasure P] {κ : ℝ} (hκ : 0 < κ)
    (hκ4 : κ ≤ 4) {nL nR : ℕ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ}
    {ρR : Fin nR → ℝ} (hF : IsOrderedForceWord xL xR)
    (hadm : Sec4.HasAdmissiblePartialSums κ ρL ρR xL xR)
    {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
    (hE : IsIntegratedSLEEvolution κ xL xR ρL ρR P 𝓕 W VL VR B ζ) :
    ∀ᵐ ω ∂P, ∀ (t : ℝ≥0) (V : Set ℂ), IsCompact V → V ⊆ H →
      Tendsto (fun n : ℕ => (n + 1) * volume.real
        (V ∩ cthickening (5 * (2 ^ n)⁻¹) (fwdHull (fun s : ℝ => W s.toNNReal ω) t)))
        atTop (𝓝 0) := by
  filter_upwards [ae_boxThin_trace hκ hκ4 hF hadm hE] with ω h t V hV hVH
  obtain ⟨δ, hδ, hδH⟩ := hV.exists_cthickening_subset_open QuantumZipper.isOpen_H hVH
  set A := fwdHull (fun s : ℝ => W s.toNNReal ω) t with hA
  have hthin := h t (cthickening δ V) hV.cthickening hδH
  have hlim := hthin.tendsto_volume
    (Dimension.interiorDimBound_lt_two (show κ < 8 by linarith)) (m := 6) (by norm_num)
  refine squeeze_zero' (Eventually.of_forall fun n =>
    mul_nonneg (by positivity) measureReal_nonneg) ?_ hlim
  filter_upwards [(tendsto_mul_two_pow_inv 6).eventually_le_const hδ] with n hn
  have ha : (0 : ℝ) < (2 ^ n)⁻¹ := by positivity
  refine mul_le_mul_of_nonneg_left (measureReal_mono ?_ ?_) (by positivity)
  swap
  · refine ((Bornology.IsBounded.cthickening ?_).measure_lt_top).ne
    exact hV.cthickening.isBounded.subset inter_subset_right
  rintro x ⟨hxV, hx⟩
  have h1 : x ∈ thickening (6 * (2 ^ n)⁻¹) A :=
    cthickening_subset_thickening' (by positivity) (by linarith) A hx
  obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.1 h1
  refine mem_cthickening_of_dist_le x y _ _ ⟨hy, ?_⟩ hxy.le
  exact mem_cthickening_of_dist_le y x δ V hxV (by rw [dist_comm]; linarith)

end IGBlueprint.PrintedIV.R4A
