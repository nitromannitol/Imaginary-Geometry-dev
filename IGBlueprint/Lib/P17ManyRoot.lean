import IGBlueprint.Lib.BoundaryPointManyStmt
import IGBlueprint.Lib.P17ManyEstimateStmt
import IGBlueprint.Lib.P17ManyCompare
import IGBlueprint.Lib.P17ManyGap
import IGBlueprint.Lib.P17ManyTrace
import InteractingSLE.Frozen.Spec.IsIntegratedSLEEvolution_ae_exists_isGeneratingTrace
import InteractingSLE.Spec.Sec2.T24BrPullback
import InteractingSLE.Spec.ZhanGT4.A1DualComap

/-!
# No accumulation with many force points, from the estimate

`noAccumulationMany_of_estimate`: the estimate `ManyEstimateStmt` implies `NoAccumulationManyStmt`.
-/

set_option autoImplicit false

noncomputable section

namespace IGBlueprint.Lib.BoundaryPoint.Many

open MeasureTheory Set Filter Topology
open InteractingSLE InteractingSLE.MartChar.RealFlow
open scoped NNReal ENNReal

theorem noAccumulationMany_of_estimate (hest : ManyEstimateStmt) : NoAccumulationManyStmt := by
  intro κ y nL nR xL xR ρL ρR hκ hy h1 h2 Ω _ P _ 𝓕 W VL VR B ζ hE
  have hy2 : y / 2 ∈ Ioo (0 : ℝ) y := ⟨half_pos hy, half_lt_self hy⟩
  by_cases hF : IsOrderedForceWord xL xR
  swap
  · obtain ⟨-, -, -, -, hpath⟩ := hE
    filter_upwards [hpath] with ω hp hall
    obtain ⟨s, hs, -⟩ := hall _ hy2
    obtain ⟨hw0, hvL0, hvR0, -, -, -, hanti, hvLw, hwvR, hmono, -⟩ := hp
    have h0 : ((0 : ℝ≥0) : ℝ≥0∞) < ζ ω := lt_of_le_of_lt (ENNReal.coe_le_coe.2 zero_le) hs
    refine hF ⟨?_, fun i => ?_, ?_, fun i => ?_⟩
    · intro i j hij
      have h' : VL j 0 ω ≤ VL i 0 ω := hanti 0 h0 hij
      rwa [show VL i 0 ω = xL i from hvL0 i, show VL j 0 ω = xL j from hvL0 j] at h'
    · have h' : VL i 0 ω ≤ W 0 ω := hvLw 0 h0 i
      rwa [show VL i 0 ω = xL i from hvL0 i, show W 0 ω = 0 from hw0] at h'
    · intro i j hij
      have h' : VR i 0 ω ≤ VR j 0 ω := hmono 0 h0 hij
      rwa [show VR i 0 ω = xR i from hvR0 i, show VR j 0 ω = xR j from hvR0 j] at h'
    · have h' : W 0 ω ≤ VR i 0 ω := hwvR 0 h0 i
      rwa [show VR i 0 ω = xR i from hvR0 i, show W 0 ω = 0 from hw0] at h'
  have htrace := hE.ae_exists_isGeneratingTrace hκ hF
  obtain ⟨hbm, haW, haVL, haVR, hpath⟩ := hE
  -- a point above the near force points, and one below the far ones
  set S : Finset ℝ := insert 0 ((Finset.univ.filter fun i => xR i < y).image xR) with hS
  have hSne : S.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  have hSlt : S.max' hSne < y := by
    refine (Finset.max'_lt_iff _ _).2 fun z hz => ?_
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact hy
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hz
      exact (Finset.mem_filter.1 hi).2
  have hS0 : 0 ≤ S.max' hSne := S.le_max' 0 (Finset.mem_insert_self _ _)
  set x0 : ℝ := (S.max' hSne + y) / 2 with hx0
  have hx0y : x0 < y := by rw [hx0]; linarith
  have hx00 : 0 < x0 := by rw [hx0]; linarith
  set F : Finset ℝ := insert (y + 1) ((Finset.univ.filter fun i => y < xR i).image xR) with hFs
  have hFne : F.Nonempty := ⟨y + 1, Finset.mem_insert_self _ _⟩
  have hFgt : y < F.min' hFne := by
    refine (Finset.lt_min'_iff _ _).2 fun z hz => ?_
    rcases Finset.mem_insert.1 hz with rfl | hz
    · linarith
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hz
      exact (Finset.mem_filter.1 hi).2
  set v : ℝ := (y + F.min' hFne) / 2 with hv
  have hyv : y < v := by rw [hv]; linarith
  have hvfar : ∀ i, y < xR i → v < xR i := by
    intro i hi
    have : F.min' hFne ≤ xR i := F.min'_le _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)))
    rw [hv]; linarith
  set xn : ℕ → ℝ := fun n => y - (y - x0) / (n + 2) with hxn
  have hxnx0 : ∀ n, x0 < xn n := by
    intro n
    have : (y - x0) / ((n : ℝ) + 2) < y - x0 := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [mul_nonneg (sub_pos.2 hx0y).le (Nat.cast_nonneg (α := ℝ) n)]
    simp only [hxn]; linarith
  have hxnmem : ∀ n, xn n ∈ Ioo (0 : ℝ) y := by
    intro n
    have : (0 : ℝ) < (y - x0) / ((n : ℝ) + 2) := div_pos (sub_pos.2 hx0y) (by positivity)
    exact ⟨hx00.trans (hxnx0 n), by simp only [hxn]; linarith⟩
  have hxnnear : ∀ n i, xR i < y → xR i < xn n := by
    intro n i hi
    have : xR i ≤ S.max' hSne := S.le_max' _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)))
    exact lt_trans (by rw [hx0]; linarith) (hxnx0 n)
  -- the conull set of good paths
  have hgood : ∀ᵐ ω ∂P, Continuous (B · ω) ∧ B 0 ω = 0 ∧
      IsIntegratedSLEPath κ xL xR ρL ρR (W · ω) (fun i t => VL i t ω)
        (fun i t => VR i t ω) (B · ω) (ζ ω) := by
    filter_upwards [hbm.1.cont, hbm.1.toIsPreBrownianReal.eval_zero_ae_eq_zero, hpath]
      with ω h1 h2 h3 using ⟨h1, h2, h3⟩
  set Nn := toMeasurable P {ω | ¬ (Continuous (B · ω) ∧ B 0 ω = 0 ∧
    IsIntegratedSLEPath κ xL xR ρL ρR (W · ω) (fun i t => VL i t ω)
      (fun i t => VR i t ω) (B · ω) (ζ ω))} with hN
  have hN0 : P Nn = 0 := by rw [hN, measure_toMeasurable]; exact ae_iff.1 hgood
  set G : Set Ω := Nnᶜ with hG
  have hGm : MeasurableSet G := (measurableSet_toMeasurable _ _).compl
  have hGae : ∀ᵐ ω ∂P, ω ∈ G := by
    rw [ae_iff]
    simpa only [hG, mem_compl_iff, not_not, setOf_mem_eq] using hN0
  have hGp : ∀ ω ∈ G, Continuous (B · ω) ∧ B 0 ω = 0 ∧
      IsIntegratedSLEPath κ xL xR ρL ρR (W · ω) (fun i t => VL i t ω)
        (fun i t => VR i t ω) (B · ω) (ζ ω) := fun ω hω => by
    by_contra hc
    exact hω (subset_toMeasurable _ _ hc)
  have hmp := InteractingSLE.Sec2.T24Bridge.measurePreserving_conull_subtype hGm hGae
  haveI : IsProbabilityMeasure (P.comap ((↑) : G → Ω)) := ⟨by
    rw [← preimage_univ (f := ((↑) : G → Ω)),
      hmp.measure_preimage MeasurableSet.univ.nullMeasurableSet, measure_univ]⟩
  have hbm' := InteractingSLE.ZhanGT4.A1Dual.isFilteredBrownianReal_comap
    (π := ((↑) : G → Ω)) measurable_subtype_coe hmp.map_eq hbm
  have hpull : ∀ (X : ℝ≥0 → Ω → ℝ), AdaptedBefore 𝓕 ζ X → ∀ (t : ℝ≥0) (A : Set ℝ),
      MeasurableSet A → MeasurableSet[(𝓕 t).comap ((↑) : G → Ω)]
        {g : G | (t : ℝ≥0∞) < ζ g ∧ X t g ∈ A} := fun X hX t A hA => ⟨_, hX t A hA, rfl⟩
  have key := hest κ y xL xR ρL ρR hκ hy h1 h2 hF (P.comap ((↑) : G → Ω)) _
    (fun t (g : G) => W t g) (fun i t (g : G) => VL i t g) (fun i t (g : G) => VR i t g)
    (fun t (g : G) => B t g) (fun g : G => ζ g) hbm' (hpull W haW)
    (fun i => hpull (VL i) (haVL i)) (fun i => hpull (VR i) (haVR i)) (fun g => hGp g g.2)
  set a : ℝ := exponent κ (∑ i with xR i < y, ρR i)
    ((∑ i with xR i ≤ y, ρR i) - (∑ i with xR i < y, ρR i)) with ha
  have ha0 : 0 < a := by
    rw [ha]
    unfold exponent
    exact div_pos (mul_pos (by linarith) (by linarith)) hκ
  have hnull : ∀ N : ℕ, ∀ᵐ g ∂(P.comap ((↑) : G → Ω)), g ∉ ⋂ n,
      hitBand (fun t (g : G) => W t g) (fun i t (g : G) => VR i t g) (fun g : G => ζ g) xR y
        (xn n) N := by
    intro N
    obtain ⟨C, hC⟩ := key N
    refine measure_eq_zero_iff_ae_notMem.1 (le_antisymm ?_ zero_le)
    have t1 : Tendsto (fun n : ℕ => y - xn n) atTop (𝓝 0) := by
      have : Tendsto (fun n : ℕ => (y - x0) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        Tendsto.const_div_atTop (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop) _
      simpa [hxn] using this
    have t2 : Tendsto (fun n : ℕ => C * (y - xn n) ^ a) atTop (𝓝 0) := by
      have := (t1.rpow_const (p := a) (Or.inr ha0.le)).const_mul C
      rwa [Real.zero_rpow ha0.ne', mul_zero] at this
    have t3 : Tendsto (fun n : ℕ => ENNReal.ofReal (C * (y - xn n) ^ a)) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal t2
    exact ge_of_tendsto' t3 fun n =>
      (measure_mono (iInter_subset _ n)).trans (hC _ (hxnmem n) (hxnnear n))
  have hsub : ∀ᵐ (g : G) ∂(P.comap ((↑) : G → Ω)),
      ¬ ∀ x ∈ Ioo (0 : ℝ) y, (g : Ω) ∈ HitsBefore W ζ x y := by
    filter_upwards [ae_all_iff.2 hnull, hmp.quasiMeasurePreserving.ae htrace] with g hg1 hg2 hall
    obtain ⟨-, η, hgt, htr⟩ := hg2
    obtain ⟨-, -, hp⟩ := hGp g g.2
    obtain ⟨hw0, -, -, hwc, -, hvRc, -, -, hwvR, -, -, hgapR, -, -, hvReq, -, hcolR, -⟩ := hp
    obtain ⟨T, -, ⟨W', hW'c, hW'w, hvT⟩, hτ⟩ :=
      exists_trace_bound hgt hwc hw0 htr hy hyv fun x hx => hall x hx
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := (T : ℝ))).exists_bound_of_continuousOn
      hW'c.continuousOn
    obtain ⟨Xv, hXv⟩ := hvT
    obtain ⟨ε, hε, hεX⟩ := hXv.exists_pos_le T.coe_nonneg
    set δ : Fin nR → ℝ := fun i => (xR i - v) * Real.exp (-(2 / ε ^ 2) * T) with hδ
    have hδ0 : ∀ i, y < xR i → 0 < δ i := fun i hi =>
      mul_pos (sub_pos.2 (hvfar i hi)) (Real.exp_pos _)
    have hsum0 : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i => y < xR i), (δ i)⁻¹ :=
      Finset.sum_nonneg fun i hi => (inv_pos.2 (hδ0 i (Finset.mem_filter.1 hi).2)).le
    obtain ⟨N, hNge⟩ := exists_nat_ge
      ((T : ℝ) + |M| + ∑ i ∈ Finset.univ.filter (fun i => y < xR i), (δ i)⁻¹)
    refine hg1 N (mem_iInter.2 fun n => ⟨hall _ (hxnmem n), fun r hr halive => ?_⟩)
    have hrT : r ≤ T := hτ _ (hxnmem n) r halive
    have hTN : (T : ℝ) ≤ N := by linarith [abs_nonneg M]
    refine ⟨(NNReal.coe_le_coe.2 hrT).trans hTN, ?_, fun i hi Z hZ => ?_⟩
    · have hmem : (r : ℝ) ∈ Icc (0 : ℝ) T := ⟨r.coe_nonneg, NNReal.coe_le_coe.2 hrT⟩
      have h3 := hM _ hmem
      rw [hW'w r hrT hr, Real.norm_eq_abs] at h3
      exact h3.trans (by linarith [le_abs_self M, T.coe_nonneg])
    have hlt : ∀ s ∈ Icc (0 : ℝ) r, (s.toNNReal : ℝ≥0∞) < ζ g := fun s hs =>
      lt_of_le_of_lt (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hs.2)) hr
    set Wr : ℝ → ℝ := fun u => W u.toNNReal g with hWr
    have hWW : ∀ s ∈ Icc (0 : ℝ) r, W' s = Wr s := by
      intro s hs
      have h3 := hW'w s.toNNReal
        ((Real.toNNReal_le_iff_le_coe.2 hs.2).trans hrT) (hlt s hs)
      rwa [Real.coe_toNNReal s hs.1] at h3
    have hrT' : (r : ℝ) ≤ T := NNReal.coe_le_coe.2 hrT
    have hsubr : Icc (0 : ℝ) r ⊆ Icc (0 : ℝ) T := Icc_subset_Icc_right hrT'
    have hXc : ContinuousOn Xv (Icc 0 r) := hXv.1.mono hsubr
    have hXeq : ∀ s ∈ Icc (0 : ℝ) r, Xv s = v - Wr s + 2 * ∫ u in (0 : ℝ)..s, (Xv u)⁻¹ := by
      intro s hs
      rw [(hXv.2 s (hsubr hs)).2, hWW s hs, ← intervalIntegral.integral_const_mul]
      simp only [div_eq_mul_inv]
    have hXpos : ∀ s ∈ Icc (0 : ℝ) r, 0 < Xv s := fun s hs => (hXv.2 s (hsubr hs)).1
    have hXi : IntervalIntegrable (fun s => (Xv s)⁻¹) volume 0 r :=
      (hXc.inv₀ fun s hs => (hXpos s hs).ne').intervalIntegrable_of_Icc r.coe_nonneg
    have hZc : ContinuousOn Z (Icc 0 r) := hZ.1
    have hZeq : ∀ s ∈ Icc (0 : ℝ) r, Z s = y - Wr s + 2 * ∫ u in (0 : ℝ)..s, (Z u)⁻¹ := by
      intro s hs
      rw [(hZ.2 s hs).2, ← intervalIntegral.integral_const_mul]
      simp only [div_eq_mul_inv, hWr]
    have hZi : IntervalIntegrable (fun s => (Z s)⁻¹) volume 0 r :=
      (hZc.inv₀ fun s hs => (hZ.2 s hs).1.ne').intervalIntegrable_of_Icc r.coe_nonneg
    set D : ℝ → ℝ := fun s => VR i s.toNNReal g - W s.toNNReal g with hD
    have hDc : ContinuousOn D (Icc 0 r) :=
      ((hvRc i).comp continuous_real_toNNReal.continuousOn fun s hs => hlt s hs).sub
        (hwc.comp continuous_real_toNNReal.continuousOn fun s hs => hlt s hs)
    have hDi : IntervalIntegrable (fun s => (D s)⁻¹) volume 0 r := by
      have e : (fun s => (D s)⁻¹)
          = -(fun s : ℝ => (W s.toNNReal g - VR i s.toNNReal g)⁻¹) := funext fun s => by
        simp only [Pi.neg_apply, hD]
        rw [← inv_neg, neg_sub]
      rw [e]
      exact (hgapR r hr i).neg
    have hDeq : ∀ s ∈ Icc (0 : ℝ) r, D s = xR i - Wr s + 2 * ∫ u in (0 : ℝ)..s, (D u)⁻¹ := by
      intro s hs
      have h3 : VR i s.toNNReal g = xR i + ∫ u in (0 : ℝ)..(s.toNNReal : ℝ),
          2 / (VR i u.toNNReal g - W u.toNNReal g) := hvReq s.toNNReal (hlt s hs) i
      rw [Real.coe_toNNReal s hs.1] at h3
      rw [← intervalIntegral.integral_const_mul]
      simp only [hD, hWr, ← div_eq_mul_inv]
      rw [h3]; ring
    have hD0 : ∀ s ∈ Icc (0 : ℝ) r, 0 ≤ D s := fun s hs =>
      sub_nonneg.2 (hwvR s.toNNReal (hlt s hs) i)
    have hDne : ∀ᵐ s ∂volume, s ∈ Ioc (0 : ℝ) r → D s ≠ 0 := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hcolR i)] with s hs hsI h0
      exact hs ⟨hsI.1.le, hlt s ⟨hsI.1.le, hsI.2⟩, (sub_eq_zero.1 h0).symm⟩
    have hrmem : (r : ℝ) ∈ Icc (0 : ℝ) r := ⟨r.coe_nonneg, le_rfl⟩
    have hZX := loewner_le hZc hXc hZi hXi hZeq hXeq hyv.le (fun s hs => (hXpos s hs).le)
      (Eventually.of_forall fun s hs => (hXpos s ⟨hs.1.le, hs.2⟩).ne') r hrmem
    have hXD := loewner_le hXc hDc hXi hDi hXeq hDeq (hvfar i hi).le hD0 hDne
    have hgap := gap_ge r.coe_nonneg hε hXc hDc hXeq hDeq (fun s hs => hεX s (hsubr hs)) hXD
    have h4 : δ i ≤ (xR i - v) * Real.exp (-(2 / ε ^ 2) * r) := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (sub_nonneg.2 (hvfar i hi).le)
      have : (0 : ℝ) ≤ 2 / ε ^ 2 := by positivity
      nlinarith
    have h5 : (N : ℝ)⁻¹ ≤ δ i := by
      refine inv_le_of_inv_le₀ (hδ0 i hi) ?_
      have h6 : (δ i)⁻¹ ≤ ∑ j ∈ Finset.univ.filter (fun j => y < xR j), (δ j)⁻¹ :=
        Finset.single_le_sum (f := fun j => (δ j)⁻¹)
          (fun j hj => (inv_pos.2 (hδ0 j (Finset.mem_filter.1 hj).2)).le)
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)
      linarith [abs_nonneg M, T.coe_nonneg]
    have hDr : D r = VR i r g - W r g := by simp only [hD, Real.toNNReal_coe]
    show (N : ℝ)⁻¹ ≤ VR i r g - W r g - Z r
    rw [← hDr]
    linarith
  have h3 := (ae_restrict_iff_subtype
    (p := fun ω => ¬ ∀ x ∈ Ioo (0 : ℝ) y, ω ∈ HitsBefore W ζ x y) hGm).2 hsub
  rwa [Measure.restrict_eq_self_of_ae_mem hGae] at h3

end IGBlueprint.Lib.BoundaryPoint.Many
