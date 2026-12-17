import IGBlueprint.Lib.N10_5Zone

/-!
# Node 10.5, case (d): the group test away from the zone

Where the left weight `λ` of the group test is small (the left point is near the driver compared
with the outer right point), its generator is nonpositive for every ratio `D/Y`, with no condition
on the right weights beyond their absolute sum (`itoGen_sobs_le_far`). Together with
`itoGen_sobs_le` the test is a supermartingale on `{D ≤ q₀ Y} ∪ {λ ≤ λ₁}`.

* `sdrift_far_le`: the real inequality;
* `itoGen_sobs_le_far`: the generator bound at the coordinate density.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N10_5

open N2_6

variable {nL nR : ℕ}

/-- **The drift inequality of the group test for a small left weight** `l ≤ λ₁`, in the reduced
variables of `sdrift_le`, for every `u ≥ 1`. -/
theorem sdrift_far_le {p a ε q l u w Sρ Lt A Bc l1 : ℝ} (hp : 0 < p) (ha : 0 ≤ a)
    (hq : 0 < q) (hq4 : q ≤ 4) (hl0 : 0 ≤ l) (hl1 : l ≤ l1) (hu1 : 1 ≤ u) (hw : 0 ≤ w)
    (hS : -(A * u) ≤ Sρ) (hL : Lt ≤ Bc) (hA : 0 ≤ A) (hB : 0 ≤ Bc)
    (hlA : l1 * (A + 2) ≤ 1 / 2) (hlB : l1 * (Bc + 2) ≤ 1) (hp8 : 8 * p ≤ 1) (ha8 : 8 * a ≤ 1)
    (hεp : 2 * ε ≤ p) :
    p * (-2 * u - l * (2 + Sρ) + l * w * Lt - 2 * w * (1 - l) +
      q / 2 * (p * l ^ 2 + a * l * (1 - l) + l)) + 2 * ε * w ≤ 0 := by
  have hl10 : 0 ≤ l1 := hl0.trans hl1
  have hl1' : l ≤ 1 := by nlinarith
  -- the terms
  have h1 : -l * Sρ ≤ l * (A * u) := by nlinarith
  have h2 : l * w * Lt ≤ l * w * Bc := mul_le_mul_of_nonneg_left hL (mul_nonneg hl0 hw)
  have hpl : p * l ^ 2 ≤ p := by
    have : l ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hal : a * l * (1 - l) ≤ a := by
    have : l * (1 - l) ≤ 1 := by nlinarith
    nlinarith
  have hpos : 0 ≤ p * l ^ 2 + a * l * (1 - l) + l := by
    have : 0 ≤ a * l * (1 - l) := mul_nonneg (mul_nonneg ha hl0) (by linarith)
    nlinarith
  have h3 : q / 2 * (p * l ^ 2 + a * l * (1 - l) + l) ≤ 2 * (p * l ^ 2 + a * l * (1 - l) + l) :=
    mul_le_mul_of_nonneg_right (by linarith) hpos
  have h4 : l * (A * u) ≤ l1 * (A * u) := mul_le_mul_of_nonneg_right hl1 (by positivity)
  have h5 : l * w * Bc ≤ l1 * w * Bc := by
    have := mul_le_mul_of_nonneg_right hl1 (mul_nonneg hw hB)
    nlinarith
  have h6 : l * w ≤ l1 * w := mul_le_mul_of_nonneg_right hl1 hw
  -- the inner bracket is at most `-1 - w`
  have hin : -2 * u - l * (2 + Sρ) + l * w * Lt - 2 * w * (1 - l) +
      q / 2 * (p * l ^ 2 + a * l * (1 - l) + l) ≤ -1 - w := by
    have hu : u * (l1 * (A + 2)) ≤ u * (1 / 2) := mul_le_mul_of_nonneg_left hlA (by linarith)
    have hwB : w * (l1 * (Bc + 2)) ≤ w * 1 := mul_le_mul_of_nonneg_left hlB hw
    nlinarith
  have hpi := mul_le_mul_of_nonneg_left hin hp.le
  have hεw : 2 * ε * w ≤ p * w := mul_le_mul_of_nonneg_right hεp hw
  nlinarith

/-- **The group test has nonpositive generator where its left weight is small**: at every state
with the right points in `[V₀, P]` beyond the driver and the left points at or left of `M` before
it, with `λ ≤ λ₁`, for `0 < q ≤ 4`, when `λ₁ (Σ|ρR| + 2) ≤ 1/2`, `λ₁ (Σ|ρL| + 2) ≤ 1`,
`p, a ≤ 1/8` and `2ε ≤ p`. -/
theorem itoGen_sobs_le_far (S : SData nL nR) (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) {l1 : ℝ}
    (hq : 0 < S.q) (hq4 : S.q ≤ 4) (hp : 0 < S.p) (ha : 0 < S.a) (ha1 : S.a ≤ 1) (hx : 0 < S.x)
    (hp8 : 8 * S.p ≤ 1) (ha8 : 8 * S.a ≤ 1) (hεp : 2 * S.ε ≤ S.p)
    (hlA : l1 * ((∑ i, |ρR i|) + 2) ≤ 1 / 2) (hlB : l1 * ((∑ j, |ρL j|) + 2) ≤ 1)
    {z : Co nL nR × ℝ} (hz : z ∈ sRegion S)
    (hR : ∀ i, s0 S z ≤ z.1.2.2 i ∧ z.1.2.2 i ≤ sP S z) (h0W : sW S z < s0 S z)
    (hL : ∀ j, z.1.2.1 j ≤ sM S z) (hMW : sM S z < sW S z) (hl : slam S z ≤ l1) :
    InteractingSLE.Ito.itoGen (sobs S) z (sdens S ρL ρR z) ≤ 0 := by
  obtain ⟨u, w, Sρ, Lt, he, hu1, -, hw0, hS, hLB, -⟩ :=
    itoGen_sobs_red S ρL ρR hq.le ha ha1 hx hz hR h0W hL hMW
  rw [he]
  refine mul_nonpos_of_nonneg_of_nonpos (div_nonneg (Real.exp_pos _).le (sq_nonneg _)) ?_
  obtain ⟨hl0, -⟩ := slam_pos S hx hz
  have hr : -(∑ i, |ρR i|) ≤ ∑ i, ρR i := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun i _ => neg_abs_le _
  have hS' : -((∑ i, |ρR i|) * u) ≤ Sρ := by nlinarith
  exact sdrift_far_le hp ha.le hq hq4 hl0.le hl hu1 hw0 hS' hLB
    (Finset.sum_nonneg fun i _ => abs_nonneg _) (Finset.sum_nonneg fun j _ => abs_nonneg _) hlA hlB hp8 ha8 hεp

/-! ### Off the zone: the time and the right growth are bounded by the group diameter -/

section Path

variable {Ω : Type*} {S : Proc Ω nL nR} {ω : Ω}

/-- **The time spent with `D ≥ q₀ Y` and the right growth there.** Before the lifetime, on the set
`A` of times in `[0, t]` with `q₀ (P - W) ≤ P - V₀`, the right growth satisfies
`∫_A (2 q₀/(P - W) + 2 q₀²/D(0)) ≤ 2 D(0)`: both the right growth and `|A|·q₀²/D(0)` are
at most `D(0)`, since
`D(0) - D(t) = ∫ 2D/((V₀ - W)(P - W))`. -/
theorem band_bound (h : S.Path ω) {i0 iP : Fin nR} (hi0 : ∀ i, i0 ≤ i) (hiP : ∀ i, i ≤ iP)
    {t : ℝ≥0} (ht : (t : ℝ≥0∞) < S.ζ ω) {q0 : ℝ} (hq0 : 0 < q0)
    (hD0 : 0 < S.xR iP - S.xR i0) :
    (∫⁻ s in {s : ℝ | s ∈ Icc 0 (t : ℝ) ∧ q0 * (S.VR iP s.toNNReal ω - S.W s.toNNReal ω) ≤
        S.VR iP s.toNNReal ω - S.VR i0 s.toNNReal ω},
      ENNReal.ofReal (2 * q0 / (S.VR iP s.toNNReal ω - S.W s.toNNReal ω) +
        2 * q0 ^ 2 / (S.xR iP - S.xR i0))) ≤ ENNReal.ofReal (2 * (S.xR iP - S.xR i0)) := by
  have hpath := h
  obtain ⟨-, -, hR0, -, -, hcR, -, -, hwR, hmono, -, hintR, -, -, hvReq, -, hcolR, -⟩ := hpath
  set D0 := S.xR iP - S.xR i0 with hD0def
  set A := {s : ℝ | s ∈ Icc 0 (t : ℝ) ∧ q0 * (S.VR iP s.toNNReal ω - S.W s.toNNReal ω) ≤
    S.VR iP s.toNNReal ω - S.VR i0 s.toNNReal ω} with hA
  have hlt : ∀ s ∈ Icc (0 : ℝ) t, (s.toNNReal : ℝ≥0∞) < S.ζ ω := fun s hs =>
    lt_of_le_of_lt (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hs.2)) ht
  -- the integrand
  set f : ℝ → ℝ := fun s => 2 / (S.VR i0 s.toNNReal ω - S.W s.toNNReal ω) -
    2 / (S.VR iP s.toNNReal ω - S.W s.toNNReal ω) with hf
  have iR : ∀ i, IntervalIntegrable
      (fun s : ℝ => 2 / (S.VR i s.toNNReal ω - S.W s.toNNReal ω)) volume 0 t := fun i => by
    simpa only [Proc.two_div_eq] using (hintR t ht i).const_mul (-2)
  have hfi : IntervalIntegrable f volume 0 t := (iR i0).sub (iR iP)
  have hint : ∫ s in (0 : ℝ)..t, f s = D0 - (S.VR iP t ω - S.VR i0 t ω) := by
    rw [intervalIntegral.integral_sub (iR i0) (iR iP)]
    have e1 := hvReq t ht iP
    have e2 := hvReq t ht i0
    rw [hD0def]
    linarith
  have hDt : 0 ≤ S.VR iP t ω - S.VR i0 t ω := sub_nonneg.2 (hmono t ht (hiP i0))
  -- `D` is at most `D(0)`
  have hDle : ∀ s ∈ Icc (0 : ℝ) t,
      S.VR iP s.toNNReal ω - S.VR i0 s.toNNReal ω ≤ D0 := fun s hs => by
    have := right_gap_le h (hi0 iP) (zero_le (a := s.toNNReal)) (hlt s hs)
    have e1 : S.VR iP 0 ω = S.xR iP := hR0 iP
    have e2 : S.VR i0 0 ω = S.xR i0 := hR0 i0
    rw [e1, e2] at this
    exact this
  -- pointwise, off the collisions
  have hnull : ∀ᵐ s : ℝ ∂volume, 0 ≤ s → (s.toNNReal : ℝ≥0∞) < S.ζ ω →
      S.W s.toNNReal ω ≠ S.VR i0 s.toNNReal ω := by
    rw [ae_iff]
    refine measure_mono_null (fun s hs => ?_) (hcolR i0)
    simp only [mem_ofPred_eq, not_forall, not_not] at hs
    obtain ⟨h0, hζ, he⟩ := hs
    exact ⟨h0, hζ, he⟩
  have hpt : ∀ᵐ s : ℝ ∂volume, s ∈ Icc (0 : ℝ) t →
      0 ≤ f s ∧ (s ∈ A → 2 * q0 / (S.VR iP s.toNNReal ω - S.W s.toNNReal ω) +
        2 * q0 ^ 2 / D0 ≤ 2 * f s) := by
    filter_upwards [hnull] with s hs hsI
    have hne := hs hsI.1 (hlt s hsI)
    set W := S.W s.toNNReal ω
    set V := S.VR i0 s.toNNReal ω
    set P := S.VR iP s.toNNReal ω
    have hWV : W < V := lt_of_le_of_ne (hwR _ (hlt s hsI) i0) hne
    have hVP : V ≤ P := hmono _ (hlt s hsI) (hiP i0)
    have hVW : 0 < V - W := sub_pos.2 hWV
    have hY : 0 < P - W := by linarith
    have hfe : f s = 2 * (P - V) / ((V - W) * (P - W)) := by
      rw [show f s = 2 / (V - W) - 2 / (P - W) from rfl]
      field_simp
      ring
    refine ⟨by rw [hfe]; positivity, fun hsA => ?_⟩
    have hq : q0 * (P - W) ≤ P - V := hsA.2
    have hD : 0 < P - V := lt_of_lt_of_le (mul_pos hq0 hY) hq
    have hDD : P - V ≤ D0 := hDle s hsI
    have hf1 : 2 * (P - V) / ((P - W) * (P - W)) ≤ f s := by
      rw [hfe]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_right (by linarith) hY.le)
    have hf2 : 2 * q0 / (P - W) ≤ 2 * (P - V) / ((P - W) * (P - W)) := by
      rw [div_le_div_iff₀ hY (by positivity)]
      nlinarith [mul_pos hq0 hY]
    have hf3 : 2 * q0 ^ 2 / D0 ≤ 2 * (P - V) / ((P - W) * (P - W)) := by
      rw [div_le_div_iff₀ hD0 (by positivity)]
      have h1 : q0 * (P - W) * (q0 * (P - W)) ≤ (P - V) * (P - V) :=
        mul_le_mul hq hq (by positivity) hD.le
      have h2 : (P - V) * (P - V) ≤ (P - V) * D0 := mul_le_mul_of_nonneg_left hDD hD.le
      nlinarith
    linarith
  -- integrate
  have hAs : A ⊆ Icc (0 : ℝ) t := fun s hs => hs.1
  have hlin : ∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal (2 * f s) =
      ENNReal.ofReal (2 * (D0 - (S.VR iP t ω - S.VR i0 t ω))) := by
    rw [← hint, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le t.coe_nonneg]
    refine (ofReal_integral_eq_lintegral_ofReal ((hfi.1).const_mul 2) ?_).symm
    refine (ae_restrict_iff' measurableSet_Ioc).2 ?_
    filter_upwards [hpt] with s hs hsI
    exact mul_nonneg zero_le_two (hs (Ioc_subset_Icc_self hsI)).1
  calc ∫⁻ s in A, ENNReal.ofReal (2 * q0 / (S.VR iP s.toNNReal ω - S.W s.toNNReal ω) +
        2 * q0 ^ 2 / D0)
      ≤ ∫⁻ s in A, ENNReal.ofReal (2 * f s) := by
        refine lintegral_mono_ae ?_
        have hAm : MeasurableSet A := by
          have hc : ContinuousOn (fun s : ℝ => S.VR iP s.toNNReal ω - S.VR i0 s.toNNReal ω -
              q0 * (S.VR iP s.toNNReal ω - S.W s.toNNReal ω)) (Icc 0 (t : ℝ)) := by
            have hsub : MapsTo (fun s : ℝ => s.toNNReal) (Icc 0 (t : ℝ))
                {u : ℝ≥0 | (u : ℝ≥0∞) < S.ζ ω} := fun s hs => hlt s hs
            have hW := h.2.2.2.1.comp continuous_real_toNNReal.continuousOn hsub
            have hP := (hcR iP).comp continuous_real_toNNReal.continuousOn hsub
            have hV := (hcR i0).comp continuous_real_toNNReal.continuousOn hsub
            exact (hP.sub hV).sub (continuousOn_const.mul (hP.sub hW))
          have := hc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := (0 : ℝ)))
          refine this.measurableSet.congr ?_
          ext s
          simp only [mem_inter_iff, mem_preimage, mem_Ici, hA, mem_ofPred_eq, sub_nonneg]
        refine (ae_restrict_iff' hAm).2 ?_
        filter_upwards [hpt] with s hs hsA
        exact ENNReal.ofReal_le_ofReal ((hs (hAs hsA)).2 hsA)
    _ ≤ ∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal (2 * f s) :=
        lintegral_mono_set' ((HasSubset.Subset.eventuallyLE hAs).trans Ioc_ae_eq_Icc.symm.le)
    _ = ENNReal.ofReal (2 * (D0 - (S.VR iP t ω - S.VR i0 t ω))) := hlin
    _ ≤ ENNReal.ofReal (2 * D0) := ENNReal.ofReal_le_ofReal (by linarith)

end Path

end IGBlueprint.Lib.N10_5
