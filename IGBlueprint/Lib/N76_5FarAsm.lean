import IGBlueprint.Lib.N76_5FarCut
import IGBlueprint.Lib.N76_5FarDom
import IGBlueprint.Lib.N76_5FarCouple
import IGBlueprint.Lib.N76_5FarMatch
import IGBlueprint.Lib.N76_5FarChart
import IGBlueprint.Lib.N76_5FarCurve
import IGBlueprint.Lib.N76_5Tail
import IGBlueprint.Lib.N76_5SeamNull
import IGBlueprint.Lib.N76_5Library
import IGBlueprint.Lib.N76_5Beadwindow
import IGBlueprint.Lib.N76_5Long
import IGBlueprint.Lib.N76_5Mark

/-!
# Lemma 76.5, the far field bound from its three statements

The bound is carried from one reference surface to the others with the same far field code.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Function
open scoped NNReal ENNReal Real ContDiff

namespace IGBlueprint.N765

open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.N76_5Tail
open IGBlueprint.Lib.N76_4Poisson
attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric

/-- The law of the axis and the field of a thin cone is finite. -/
theorem farCone_finite {γ W : ℝ} {P : Measure (C(ℝ, ℝ) × PlaneField)} (hP : thinCone γ W P) :
    IsFiniteMeasure P := by
  obtain ⟨B, X, G, hB, hX, -, -, hmap, -⟩ := hP
  refine ⟨?_⟩
  have h1 : P univ = (P.map Prod.fst) univ := by
    rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ]
  rw [h1, hmap]
  haveI : IsProbabilityMeasure B := hB.isGaussianProcess.isProbabilityMeasure
  haveI : IsProbabilityMeasure X := hX.1
  by_cases hm : AEMeasurable (fun b : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) =>
      coneAxis b.1 b.2 (W/(2*γ))) (B.prod X)
  · rw [Measure.map_apply_of_aemeasurable hm MeasurableSet.univ]
    exact measure_lt_top _ _
  · rw [Measure.map_of_not_aemeasurable_of_ne_zero hm (IsProbabilityMeasure.ne_zero _)]
    exact measure_lt_top _ _

/-- The clock of the mark is reached inside the time interval. -/
theorem farMarkClock {γ : ℝ} {D : BeadSequence} {A : Curve}
    (C : IGBlueprint.Lib.N76_5Tail.Chain γ D A) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    markClock γ D ℓ ∈ Ioo (0 : ℝ) 1 ∧ clk γ D (markClock γ D ℓ) = ℓ := by
  have c0 : clk γ D 0 = 0 := (C.seam.1 .left).2.2.1
  have hlim : Tendsto (clk γ D) (𝓝[<] 1) atTop := (C.seam.1 .left).2.2.2.2
  have h1 : ∀ᶠ t in 𝓝[<] (1 : ℝ), ℓ < clk γ D t ∧ t ∈ Ioo (0 : ℝ) 1 :=
    (hlim.eventually_gt_atTop ℓ).and (Ioo_mem_nhdsLT zero_lt_one)
  obtain ⟨b, hb, hb01⟩ := h1.exists
  have hc : ContinuousOn (clk γ D) (Icc 0 b) :=
    (clk_cont C).mono fun t ht => ⟨ht.1, ht.2.trans_lt hb01.2⟩
  obtain ⟨t, ht, e⟩ := intermediate_value_Icc hb01.1.le hc
    (show ℓ ∈ Icc (clk γ D 0) (clk γ D b) by rw [c0]; exact ⟨hℓ.le, hb.le⟩)
  have ht0 : 0 < t := by
    rcases ht.1.eq_or_lt with h | h
    · rw [← h, c0] at e; exact absurd e.symm hℓ.ne'
    · exact h
  have ht1 : t < 1 := ht.2.trans_lt hb01.2
  have hleast : IsLeast {s : ℝ | s ∈ unitInterval ∧ ℓ ≤ shoreClock γ D .left s} t := by
    refine ⟨⟨⟨ht0.le, ht1.le⟩, e.ge⟩, fun s hs => le_of_not_gt fun h => ?_⟩
    have h2 := clk_mono C ⟨hs.1.1, h.trans ht1⟩ ⟨ht0.le, ht1⟩ h
    rw [e] at h2
    exact absurd hs.2 (not_le.2 h2)
  have em : markClock γ D ℓ = t := hleast.csInf_eq
  rw [em]
  exact ⟨⟨ht0, ht1⟩, e⟩

section Loop

variable {γ : ℝ} {D : BeadSequence} {A : Curve} {n₀ : ℕ} {x₀ : ℝ} {xs : Side → ℝ}

/-- The largest modulus on the loop. -/
theorem farLoop_radius (S : Side₀ γ D A n₀ x₀ xs) :
    ∃ R : ℝ, 0 < R ∧ (∀ z : ℂ, pt z ∈ S.loop → ‖z‖ ≤ R) ∧
      ∃ z : ℂ, pt z ∈ S.loop ∧ ‖z‖ = R := by
  have hpole : pole ∉ S.loop := S.side_off (Or.inl S.pole_side)
  have hcpt : IsCompact S.loop := isCompact_Icc.image (continuous_loopPt S.M)
  have hsub : S.loop ⊆ range (pt : ℂ → Sph) := by
    intro p hp
    induction p using OnePoint.rec with
    | infty => exact absurd hp hpole
    | coe z => exact mem_range_self z
  have hK : IsCompact ((pt : ℂ → Sph) ⁻¹' S.loop) := by
    refine (OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.isCompact_iff.2 ?_
    rw [show ((↑) : ℂ → Sph) '' (pt ⁻¹' S.loop) = S.loop from image_preimage_eq_of_subset hsub]
    exact hcpt
  obtain ⟨z₀, e₀⟩ := hsub S.loop_t
  have hz₀ : z₀ ∈ (pt : ℂ → Sph) ⁻¹' S.loop := by
    change pt z₀ ∈ S.loop
    rw [e₀]; exact S.loop_t
  have h0 : z₀ ≠ 0 := by
    intro h
    rw [h] at e₀
    exact run_ne_zero S.C S.M S.t_mem e₀.symm
  obtain ⟨z, hz, hmax⟩ := hK.exists_isMaxOn ⟨z₀, hz₀⟩ continuous_norm.continuousOn
  refine ⟨‖z‖, (norm_pos_iff.2 h0).trans_le (hmax hz₀), fun w hw => hmax hw, z, hz, rfl⟩

/-- Every point further out than the loop is on the side of the pole. -/
theorem farLoop_outer (S : Side₀ γ D A n₀ x₀ xs) {R : ℝ} (hR : 0 ≤ R)
    (hloop : ∀ z : ℂ, pt z ∈ S.loop → ‖z‖ ≤ R) {w : ℂ} (hw : R < ‖w‖) : pt w ∈ S.side := by
  have hpole : pole ∉ S.loop := S.side_off (Or.inl S.pole_side)
  set E : Set ℂ := {z : ℂ | R < ‖z‖} with hE
  have hEc : IsPreconnected E := isPreconnected_outer hR
  have hinf : pole ∈ closure (pt '' E) := by
    refine mem_closure_of_tendsto (b := cocompact ℂ) (f := pt) (show Tendsto pt (cocompact ℂ) (𝓝 pole) by
      have h := OnePoint.tendsto_coe_infty (X := ℂ)
      rw [coclosedCompact_eq_cocompact] at h
      exact h) ?_
    have h1 : ∀ᶠ z in cocompact ℂ, R < ‖z‖ := tendsto_norm_cocompact_atTop.eventually_gt_atTop R
    exact h1.mono fun z hz => mem_image_of_mem _ hz
  have hO : IsPreconnected (insert pole (pt '' E)) :=
    (hEc.image pt OnePoint.continuous_coe.continuousOn).subset_closure (subset_insert _ _)
      (insert_subset hinf subset_closure)
  have hsub : insert pole (pt '' E) ⊆ S.loopᶜ := by
    rintro q (rfl | ⟨z, hz, rfl⟩)
    · exact hpole
    · exact fun hc => absurd (hloop z hc) (not_le.2 hz)
  have h2 := hO.subset_connectedComponentIn (mem_insert _ _) hsub
  rw [S.component_eq] at h2
  exact h2 (mem_insert_of_mem _ ⟨w, hw, rfl⟩)

theorem farLoop_zero (S : Side₀ γ D A n₀ x₀ xs) : pt 0 ∉ S.side := by
  have h := S.past_off_side (s := 0) ⟨le_rfl, S.t_mem.1.le⟩
  rwa [show A.run 0 = pt 0 from S.C.start] at h

/-- Up to the clock of the loop the seam stays in the disc of the loop. -/
theorem farLoop_past (S : Side₀ γ D A n₀ x₀ xs) {R : ℝ} (hR : 0 ≤ R)
    (hloop : ∀ z : ℂ, pt z ∈ S.loop → ‖z‖ ≤ R) {τ : ℝ} (hτ : τ ∈ Ico (0 : ℝ) 1)
    (hc : clk γ D τ ≤ x₀) : ∃ z : ℂ, A.run τ = pt z ∧ ‖z‖ ≤ R := by
  have hpole : pole ∉ S.loop := S.side_off (Or.inl S.pole_side)
  have hle : τ ≤ S.t₀ := by
    refine le_of_not_gt fun h => ?_
    have h1 := clk_mono S.C ⟨S.t_mem.1.le, S.t_mem.2⟩ hτ h
    rw [S.clk_t] at h1
    exact absurd hc (not_le.2 h1)
  have hne : A.run τ ≠ pole := by
    rcases hτ.1.eq_or_lt with h | h
    · rw [← h, show A.run 0 = pt 0 from S.C.start]
      exact OnePoint.coe_ne_infty _
    · exact run_ne_pole S.C ⟨h, hτ.2⟩
  obtain ⟨z, hz⟩ : ∃ z : ℂ, A.run τ = pt z := by
    rcases h : A.run τ with _ | z
    · exact absurd h hne
    · exact ⟨z, rfl⟩
  exact ⟨z, hz, S.past_radius hR hloop hpole ⟨hτ.1, hle⟩ z hz⟩

theorem farLoop_future (S : Side₀ γ D A n₀ x₀ xs) {τ : ℝ} (hτ : τ ∈ Ico (0 : ℝ) 1)
    (hc : x₀ < clk γ D τ) : A.run τ ∈ S.side := by
  have hlt : S.t₀ < τ := by
    refine lt_of_not_ge fun h => ?_
    have h1 := (clk_mono S.C).monotoneOn hτ ⟨S.t_mem.1.le, S.t_mem.2⟩ h
    rw [S.clk_t] at h1
    exact absurd hc (not_lt.2 h1)
  exact Or.inl ⟨τ, ⟨hlt, hτ.2.le⟩, rfl⟩

end Loop

/-- The constant of the far field bound, from the bound `M` of the reference surface. -/
def farConst (γ K₀ c M : ℝ) : ℝ :=
  |quantumQ γ * (M + Real.log 48 + 3 * Real.log farK + Real.log K₀ + 1) + quantumQ γ * |c| + M
    + 2 / γ * (Real.log 5 + M)| + |3 + 5 * M * Real.exp M| + 1

set_option maxHeartbeats 1000000 in
/-- The bound for one sample from a reference sample with the same far field code. -/
theorem far_det (hclock : FarClockStmt) {γ : ℝ} (hγ : 0 < γ)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφs : tsupport φ ⊆ Ioo (0 : ℝ) 1)
    {K₀ : ℝ} (hK₀ : 3000 * farK ^ 3 ≤ K₀) {B c₁ c₂ : ℤ → ℝ}
    (hb : ∀ (f : SphereMap) (V : Set Sph) (h h' : PlaneField) (lam : ℝ), FieldAgrees γ lam f V h h' →
      ∀ (O : Set ℂ), O = {z : ℂ | pt z ∈ V ∧ z ≠ 0} → IsOpen O →
      DifferentiableOn ℂ (localCoord f) O → InjOn (localCoord f) O →
      ∀ (G : ℂ → ℂ) (R R' a b : ℝ), 0 < R → 0 < R' → 0 < a → 0 < b →
      {z : ℂ | R < ‖z‖} ⊆ O → {w : ℂ | R' < ‖w‖} ⊆ localCoord f '' O →
      R' ≤ 48 * (a * R) → a * R ≤ 48 * farK ^ 2 * R' → a * b ≤ farK ^ 2 →
      1 ≤ farK ^ 2 * (a * b) →
      (∀ z ∈ O, G (localCoord f z) = z) → DifferentiableOn ℂ G (localCoord f '' O) →
      (∀ w : ℂ, 2 * R' ≤ ‖w‖ → b * ‖w‖ / farK ≤ ‖G w‖ ∧ ‖G w‖ ≤ farK * (b * ‖w‖) ∧
        b / farK ≤ ‖deriv G w‖ ∧ ‖deriv G w‖ ≤ farK * b) →
      (∀ z : ℂ, 2 * R ≤ ‖z‖ → a * ‖z‖ / farK ≤ ‖localCoord f z‖ ∧
        ‖localCoord f z‖ ≤ farK * (a * ‖z‖) ∧
        a / farK ≤ ‖deriv (localCoord f) z‖ ∧ ‖deriv (localCoord f) z‖ ≤ farK * a) →
      ∀ y : ℝ, K₀ * R ≤ Real.exp (-y) → Real.exp (-y) ≤ Real.exp 1 * (K₀ * R) →
        ∃ ψ : PlaneTest,
          tsupport ψ ⊆ {w : ℂ | c₁ ⌈Real.logb 2 R'⌉ ≤ ‖w‖ ∧ ‖w‖ ≤ c₂ ⌈Real.logb 2 R'⌉} ∧
          IGBlueprint.sobolevSq (1 / 8) ψ ≤ B ⌈Real.logb 2 R'⌉ ∧
          |h (radT hφ hφs y) - quantumQ γ * y - h' ψ + 2 / γ * Real.log lam|
            ≤ quantumQ γ * (|Real.log R'| + Real.log 48 + 3 * Real.log farK + Real.log K₀ + 1))
    {D D' : BeadSequence} {A A' : Curve} {h h' : PlaneField} (G : Good γ D A h)
    (G' : Good γ D' A' h') (axis : C(ℝ, ℝ))
    (hrad : ∀ q : ℚ, h (radT hφ hφs q)
      = smoothedAxis φ axis q + quantumQ γ * ((q : ℝ) + ∫ v, v * φ v))
    {n n' : ℕ} {lam : ℝ} (hlam : 0 < lam) {σ : ℕ → ℕ}
    (bij : BijOn σ {m | (D n).1 ≤ (D m).1} {m | (D' n').1 ≤ (D' m).1}) (base : σ n = n')
    (mono : ∀ m k, (D n).1 ≤ (D m).1 → (D m).1 < (D k).1 → (D' (σ m)).1 < (D' (σ k)).1)
    (field : ∀ m, (D n).1 ≤ (D m).1 → (D' (σ m)).2.field =
      (D m).2.field + regular quantumStrip (fun _ => 2 / γ * Real.log lam))
    (hbeads : (beadTotals γ D' (Ioo 0 (D' n').1)).1 - (beadTotals γ D' (Ioo 0 (D' n').1)).2
      = lam * ((beadTotals γ D (Ioo 0 (D n).1)).1 - (beadTotals γ D (Ioo 0 (D n).1)).2))
    (hlamj : lam = farLen γ D' n' / farLen γ D n)
    {ℓ r : ℝ} (hℓ : ℓ ∈ Icc (1 : ℝ) 2) (hat : beadAt γ r D ℓ n) {M : ℝ}
    (hV : farGood γ D' n' →
      ∃ yL yR R : ℝ, OverlapAt γ D' n' (farMeet γ D' n') yL yR ∧ 0 < R ∧
        (∀ z : ℂ, pt z ∈ overlapLoop (D' n').2 yL yR → ‖z‖ ≤ R) ∧
        (∃ z : ℂ, pt z ∈ overlapLoop (D' n').2 yL yR ∧ ‖z‖ = R) ∧
        |Real.log R| ≤ M ∧ |Real.log (farLen γ D' n')| ≤ M ∧
        (∃ τ ∈ Ico (0 : ℝ) 1, ∃ w : ℂ, A'.run τ = pt w ∧ 3 * (48 * farK ^ 5) * K₀ * R ≤ ‖w‖ ∧
          farMeet γ D' n' < clk γ D' τ ∧ clk γ D' τ ≤ farMeet γ D' n' + M) ∧
        ∀ ψ : PlaneTest,
          tsupport ψ ⊆ {w : ℂ | c₁ ⌈Real.logb 2 R⌉ ≤ ‖w‖ ∧ ‖w‖ ≤ c₂ ⌈Real.logb 2 R⌉} →
          IGBlueprint.sobolevSq (1 / 8) ψ ≤ B ⌈Real.logb 2 R⌉ → |h' ψ| ≤ M) :
    ∃ a < -Real.log ‖value (A.run (markClock γ D (ℓ / 2)))‖ - 4, ∀ y ∈ Icc a (a + 1),
      |smoothedAxis φ axis y + r| ≤ farConst γ K₀ (∫ v, v * φ v) M ∧
      |shoreClock γ D .left (A.firstRadius (Real.exp (-y))) - ℓ|
        ≤ farConst γ K₀ (∫ v, v * φ v) M * Real.exp (-γ * r / 2) := by
  have hK1 : 1 ≤ farK := one_le_farK
  have hK0 : 0 < farK := zero_lt_one.trans_le hK1
  have hK₀0 : 3000 ≤ K₀ := by
    have : (1 : ℝ) ≤ farK ^ 3 := one_le_pow₀ hK1
    linarith [mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ 3000 by norm_num)]
  set δ := Real.exp (-γ * r / 2) with hδd
  have hδ : 0 < δ := Real.exp_pos _
  set z1 := (beadTotals γ D (Ioo 0 (D n).1)).1 with hz1
  set z2 := (beadTotals γ D (Ioo 0 (D n).1)).2 with hz2
  set z1' := (beadTotals γ D' (Ioo 0 (D' n').1)).1 with hz1'
  set z2' := (beadTotals γ D' (Ioo 0 (D' n').1)).2 with hz2'
  set j := farLen γ D n with hj
  set k := ((D n).2.length γ .right univ).toReal with hk
  have hat' : (D n).1 ∈ Icc (1 : ℝ) 2 ∧ (ℓ - z1) / δ ∈ Ioo (1 : ℝ) 2 ∧
      (z2 - ℓ) / δ ∈ Ioo (0 : ℝ) (1 / 2) ∧ j / δ ∈ Ioo (4 : ℝ) 5 ∧ k / δ ∈ Ioo (8 : ℝ) 9 := hat
  obtain ⟨-, h1, h2, h3, h4⟩ := hat'
  have h1a := (lt_div_iff₀ hδ).1 h1.1
  have h1b := (div_lt_iff₀ hδ).1 h1.2
  have h2a := (lt_div_iff₀ hδ).1 h2.1
  have h2b := (div_lt_iff₀ hδ).1 h2.2
  have h3a := (lt_div_iff₀ hδ).1 h3.1
  have h3b := (div_lt_iff₀ hδ).1 h3.2
  have h4a := (lt_div_iff₀ hδ).1 h4.1
  have h4b := (div_lt_iff₀ hδ).1 h4.2
  have hj0 : 0 < j := by linarith
  have hfield : (D' n').2.field =
      (D n).2.field + regular quantumStrip (fun _ => 2 / γ * Real.log lam) := by
    have := field n le_rfl
    rwa [base] at this
  have hlen : ∀ (s : Side) (T : Set ℝ),
      ((D' n').2.length γ s T).toReal = lam * ((D n).2.length γ s T).toReal := by
    intro s T
    rw [length_scale hγ.ne' hlam hfield (G.read n) s, Measure.smul_apply, smul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hlam.le]
  have hj' : farLen γ D' n' = lam * j := hlen .left univ
  have hj'0 : 0 < farLen γ D' n' := by rw [hj']; exact mul_pos hlam hj0
  set x₀ := farMeet γ D n with hx₀
  have ex : x₀ = z1 + 3 * j / 4 := rfl
  have ex' : farMeet γ D' n' = z1' + 3 * (lam * j) / 4 := by
    change z1' + 3 * farLen γ D' n' / 4 = _
    rw [hj']
  have hgood' : farGood γ D' n' := by
    refine ⟨hj'0, ?_, ?_⟩
    · change z2' < farMeet γ D' n'
      rw [ex']
      have : 0 < lam * (z1 - z2 + 3 * j / 4) := mul_pos hlam (by linarith)
      nlinarith [this, hbeads]
    · change farMeet γ D' n' < z2' + ((D' n').2.length γ .right univ).toReal
      rw [ex', hlen .right univ, ← hk]
      have : 0 < lam * (z2 + k - z1 - 3 * j / 4) := mul_pos hlam (by linarith)
      nlinarith [this, hbeads]
  obtain ⟨yL, yR, R', hov', hR'0, hR'le, ⟨w₀, hw₀, hw₀R⟩, hlogR, hlogj,
    ⟨τ', hτ', w', hrun, hw', hx', hx'M⟩, htest⟩ := hV hgood'
  have hM : 0 ≤ M := (abs_nonneg _).trans hlogR
  have hov : OverlapAt γ D n x₀ yL yR := by
    have e1 := hov'.1
    have e2 := hov'.2
    rw [ex', ← hz1', hlen .left] at e1
    rw [ex', ← hz2', hlen .right] at e2
    have f1 : ((D n).2.length γ .left (Ioi yL)).toReal = 3 * j / 4 := by
      refine mul_left_cancel₀ hlam.ne' ?_
      linarith
    have f2 : ((D n).2.length γ .right (Iio yR)).toReal = z1 - z2 + 3 * j / 4 := by
      refine mul_left_cancel₀ hlam.ne' ?_
      nlinarith [hbeads]
    refine ⟨?_, ?_⟩
    · rw [← hz1, f1, ex]
    · rw [← hz2, f2, ex]; ring
  obtain ⟨Mp⟩ := maps_exist G.chain
  obtain ⟨Mp'⟩ := maps_exist G'.chain
  set S : Side₀ γ D A n x₀ (IGBlueprint.Lib.N76_5Tail.ends yL yR) :=
    ⟨G.chain, Mp, meet_of_overlap G.chain Mp hov⟩ with hS
  set S' : Side₀ γ D' A' n' (farMeet γ D' n') (IGBlueprint.Lib.N76_5Tail.ends yL yR) :=
    ⟨G'.chain, Mp', meet_of_overlap G'.chain Mp' hov'⟩ with hS'
  have eloop : overlapLoop (D n).2 yL yR = S.loop := overlapLoop_eq Mp
  have eloop' : overlapLoop (D' n').2 yL yR = S'.loop := overlapLoop_eq Mp'
  have eV : connectedComponentIn (overlapLoop (D n).2 yL yR)ᶜ pole = S.side := by
    rw [eloop]; exact S.component_eq
  have eV' : connectedComponentIn (overlapLoop (D' n').2 yL yR)ᶜ pole = S'.side := by
    rw [eloop']; exact S'.component_eq
  obtain ⟨f, huni, hfp, hpoleV, -, hfa, hcorr⟩ :=
    far_chart hγ.ne' G G' hlam bij base mono field hbeads hov
  rw [eV, eV'] at huni
  rw [eV] at hpoleV hfa
  obtain ⟨-, -, hbij, hcont, hdiff⟩ := huni
  rw [eloop'] at hR'le hw₀
  obtain ⟨R, hR0, hRle, v, hv, hvR⟩ := farLoop_radius S
  set O : Set ℂ := {z : ℂ | pt z ∈ S.side} with hOd
  set F := localCoord f with hFd
  have hOo : IsOpen O := S.side_open.preimage OnePoint.continuous_coe
  have hpne : ∀ z : ℂ, pt z ∈ S.side → f (pt z) ≠ pole := by
    intro z hz e
    exact OnePoint.coe_ne_infty z (hbij.injOn hz hpoleV (e.trans hfp.symm))
  have hF : ∀ z : ℂ, pt z ∈ S.side → f (pt z) = pt (F z) := by
    intro z hz
    change f (pt z) = pt (value (f (pt z)))
    rcases e : f (pt z) with _ | w
    · exact absurd e (hpne z hz)
    · rfl
  have hdF : DifferentiableOn ℂ F O := fun z hz => (hdiff z hz (hpne z hz)).differentiableWithinAt
  have hinjF : InjOn F O := by
    intro p hp q hq e
    have h1 : f (pt p) = f (pt q) := by rw [hF p hp, hF q hq, e]
    exact OnePoint.coe_injective (hbij.injOn hp hq h1)
  have himg : F '' O = {w : ℂ | pt w ∈ S'.side} := by
    refine Subset.antisymm ?_ fun w hw => ?_
    · rintro _ ⟨z, hz, rfl⟩
      change pt (F z) ∈ S'.side
      rw [← hF z hz]
      exact hbij.mapsTo hz
    obtain ⟨p, hp, e⟩ := hbij.surjOn hw
    induction p using OnePoint.rec with
    | infty =>
      rw [show (OnePoint.infty : Sph) = pole from rfl, hfp] at e
      exact absurd e.symm (OnePoint.coe_ne_infty _)
    | coe z =>
      refine ⟨z, hp, ?_⟩
      change value (f (pt z)) = w
      have e' : f (pt z) = pt w := e
      rw [e']; rfl
  have houter : {z : ℂ | R < ‖z‖} ⊆ O := fun z hz => farLoop_outer S hR0.le hRle hz
  have houter' : {w : ℂ | R' < ‖w‖} ⊆ F '' O := by
    rw [himg]
    exact fun w hw => farLoop_outer S' hR'0.le hR'le hw
  have h0 : (0 : ℂ) ∉ O := farLoop_zero S
  have h0' : (0 : ℂ) ∉ F '' O := by
    rw [himg]; exact farLoop_zero S'
  have hinf : Tendsto (fun z => ‖F z‖) (cocompact ℂ) atTop := by
    have h1 : Tendsto (fun z => f (pt z)) (cocompact ℂ) (𝓝 pole) := by
      have h2 := ((hcont.continuousAt (S.side_open.mem_nhds hpoleV)).tendsto).comp
        (show Tendsto pt (cocompact ℂ) (𝓝 pole) by
      have h := OnePoint.tendsto_coe_infty (X := ℂ)
      rw [coclosedCompact_eq_cocompact] at h
      exact h)
      rwa [hfp] at h2
    have h3 : ∀ᶠ z in cocompact ℂ, pt z ∈ S.side :=
      (tendsto_norm_cocompact_atTop.eventually_gt_atTop R).mono fun z hz => houter hz
    refine tendsto_atTop.2 fun m => ?_
    have hn : (pt '' closedBall (0 : ℂ) m)ᶜ ∈ 𝓝 (pole : Sph) :=
      (OnePoint.isOpen_compl_image_coe.2 ⟨isClosed_closedBall, isCompact_closedBall _ _⟩).mem_nhds
        OnePoint.infty_notMem_image_coe
    filter_upwards [h1.eventually hn, h3] with z hz1 hz2
    refine le_of_not_gt fun hlt => hz1 ?_
    exact ⟨F z, mem_closedBall_zero_iff.2 hlt.le, (hF z hz2).symm⟩
  have hvO : v ∉ O := fun h => S.side_off h hv
  have hwO : w₀ ∉ F '' O := by
    rw [himg]; exact fun h => S'.side_off h hw₀
  obtain ⟨a, b, ha, hb0, hab1, hab2, hab3, hab4, hGd, hGdist, hFdist⟩ :=
    far_two_sided hOo hdF hinjF.bijOn_image hR0 hR'0 houter houter' h0 h0' hinf hvO hvR hwO hw₀R
  set Gi := Function.invFunOn F O with hGi
  have hleft : ∀ z ∈ O, Gi (F z) = z := fun z hz => hinjF.leftInvOn_invFunOn hz
  -- the clock bounds
  have hbR : R ≤ b * (48 * farK ^ 4 * R') := by
    have h1 : 1 ≤ farK ^ 2 * (a * b) := hab4
    have h2 : R * 1 ≤ R * (farK ^ 2 * (a * b)) := mul_le_mul_of_nonneg_left h1 hR0.le
    have h3 : farK ^ 2 * b * (a * R) ≤ farK ^ 2 * b * (48 * farK ^ 2 * R') :=
      mul_le_mul_of_nonneg_left hab2 (by positivity)
    nlinarith [h2, h3]
  have hcover : ∀ w : ℂ, 2 * R' ≤ ‖w‖ → ∃ z : ℂ, pt z ∈ S.side ∧ F z = w ∧
      R * ‖w‖ / ((48 * farK ^ 5) * R') ≤ ‖z‖ := by
    intro w hw
    have hw1 : w ∈ F '' O := houter' (show R' < ‖w‖ by linarith)
    refine ⟨Gi w, Function.invFunOn_mem hw1, Function.invFunOn_eq hw1, ?_⟩
    refine le_trans ?_ (hGdist w hw).1
    rw [div_le_div_iff₀ (by positivity) hK0]
    have := mul_le_mul_of_nonneg_right hbR (mul_nonneg (norm_nonneg w) hK0.le)
    nlinarith [this]
  have hclk := hclock A A' (clk γ D) (clk γ D') f S.side x₀ lam (z1' - lam * z1) R R'
    (48 * farK ^ 5) K₀ (clk_cont G.chain) (clk_mono G.chain) ((G.chain.seam.1 .left).2.2.1)
    ((G.chain.seam.1 .left).2.2.2.2) (clk_mono G'.chain) G.chain.start
    (by rw [ex]; have : 0 ≤ z1 := ENNReal.toReal_nonneg; linarith [hℓ.1])
    hlam hR0 hR'0 (by have : (1 : ℝ) ≤ farK ^ 5 := one_le_pow₀ hK1; linarith)
    (by linarith) hfp (fun τ hτ hc => farLoop_past S hR0.le hRle hτ hc)
    (fun τ hτ hc => farLoop_future S hτ hc) hcorr hinjF hcover τ' hτ' w' hrun hw'
  have exx : lam * x₀ + (z1' - lam * z1) = farMeet γ D' n' := by
    rw [ex, ex']; ring
  rw [exx] at hclk
  have hclk' := hclk hx'
  -- the clock of the mark
  obtain ⟨ht01, htc⟩ := farMarkClock G.chain (show 0 < ℓ / 2 by linarith [hℓ.1])
  set t₁ := markClock γ D (ℓ / 2) with ht₁
  obtain ⟨u, hu, huR⟩ := farLoop_past S hR0.le hRle ⟨ht01.1.le, ht01.2⟩
    (show clk γ D t₁ ≤ x₀ by rw [htc, ex]; linarith [hℓ.1])
  have hu0 : u ≠ 0 := by
    intro h
    rw [h] at hu
    exact run_ne_zero S.C S.M ht01 hu
  set a₀ := -Real.log (K₀ * R) - 1 with ha₀
  have hKR : 0 < K₀ * R := mul_pos (by linarith) hR0
  refine ⟨a₀, ?_, fun y hy => ?_⟩
  · have e : value (A.run t₁) = u := by rw [hu]; rfl
    rw [e, ha₀, Real.log_mul (by positivity) hR0.ne']
    have h1 : Real.log ‖u‖ ≤ Real.log R := Real.log_le_log (norm_pos_iff.2 hu0) huR
    have h2 : 3 < Real.log K₀ := by
      rw [Real.lt_log_iff_exp_lt (by linarith)]
      have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by
        rw [← Real.exp_nat_mul]; norm_num
      have h4 : Real.exp 1 ^ 3 ≤ 3 ^ 3 :=
        pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le 3
      linarith
    linarith
  have hrange : ∀ y ∈ Icc a₀ (a₀ + 1),
      K₀ * R ≤ Real.exp (-y) ∧ Real.exp (-y) ≤ Real.exp 1 * (K₀ * R) := by
    intro y hy
    constructor
    · rw [← Real.exp_log hKR]
      exact Real.exp_le_exp.2 (by linarith [hy.2])
    · rw [← Real.exp_log hKR, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith [hy.1])
  -- the field bound at rational scales
  set C := farConst γ K₀ (∫ v, v * φ v) M with hC
  have hQ : 0 < quantumQ γ := by unfold quantumQ; positivity
  have hfieldq : ∀ q : ℚ, (q : ℝ) ∈ Icc a₀ (a₀ + 1) → |smoothedAxis φ axis q + r| ≤ C := by
    intro q hq
    have hOeq : O = {z : ℂ | pt z ∈ S.side ∧ z ≠ 0} := by
      ext z
      refine ⟨fun hz => ⟨hz, fun e => h0 (e ▸ hz)⟩, fun hz => hz.1⟩
    obtain ⟨ψ, hψs, hψn, hψ⟩ := hb f S.side h h' lam hfa O hOeq hOo hdF hinjF Gi R R' a b hR0 hR'0
      ha hb0 houter houter' hab1 hab2 hab3 hab4 hleft hGd hGdist hFdist q (hrange q hq).1
      (hrange q hq).2
    have hh' := htest ψ hψs hψn
    set c := ∫ v, v * φ v with hc
    set s := smoothedAxis φ axis q with hs
    have e1 : h (radT hφ hφs q) - quantumQ γ * q - h' ψ + 2 / γ * Real.log lam
        = (s + 2 / γ * Real.log lam) + quantumQ γ * c - h' ψ := by
      rw [hrad q]; ring
    rw [e1] at hψ
    have e2 : r - 2 / γ * Real.log lam
        = 2 / γ * (Real.log (j / δ) - Real.log (farLen γ D' n')) := by
      rw [Real.log_div hj0.ne' hδ.ne', hδd, Real.log_exp, hj', Real.log_mul hlam.ne' hj0.ne']
      field_simp
      ring
    have h5 : |Real.log (j / δ)| ≤ Real.log 5 := by
      have h6 : 1 ≤ j / δ := by linarith [h3.1]
      rw [abs_of_nonneg (Real.log_nonneg h6)]
      exact Real.log_le_log (by linarith) h3.2.le
    have h7 : |r - 2 / γ * Real.log lam| ≤ 2 / γ * (Real.log 5 + M) := by
      rw [e2, abs_mul, abs_of_pos (div_pos two_pos hγ)]
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add h5 hlogj))
        (div_pos two_pos hγ).le
    have h8 : |s + 2 / γ * Real.log lam|
        ≤ quantumQ γ * (M + Real.log 48 + 3 * Real.log farK + Real.log K₀ + 1)
          + quantumQ γ * |c| + M := by
      have h9 : quantumQ γ * (|Real.log R'| + Real.log 48 + 3 * Real.log farK + Real.log K₀ + 1)
          ≤ quantumQ γ * (M + Real.log 48 + 3 * Real.log farK + Real.log K₀ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hQ.le
      have h10 : |quantumQ γ * c| = quantumQ γ * |c| := by rw [abs_mul, abs_of_pos hQ]
      have h11 := abs_le.1 (hψ.trans h9)
      have h12 := abs_le.1 hh'
      have h13 := abs_le.1 h10.le
      refine abs_le.2 ⟨?_, ?_⟩ <;> linarith [h11.1, h11.2, h12.1, h12.2, h13.1, h13.2]
    have h14 : |s + r| ≤ quantumQ γ * (M + Real.log 48 + 3 * Real.log farK + Real.log K₀ + 1)
          + quantumQ γ * |c| + M + 2 / γ * (Real.log 5 + M) := by
      have e3 : s + r = (s + 2 / γ * Real.log lam) + (r - 2 / γ * Real.log lam) := by ring
      rw [e3]
      exact (abs_add_le _ _).trans (add_le_add h8 h7)
    refine h14.trans ((le_abs_self _).trans ?_)
    rw [hC]
    unfold farConst
    linarith [abs_nonneg (3 + 5 * M * Real.exp M)]
  have hcont_s : Continuous fun y => smoothedAxis φ axis y := by
    unfold smoothedAxis
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun y v => φ v * axis (y + v))
      ((hφ.continuous.comp continuous_snd).mul
        (axis.continuous.comp (continuous_fst.add continuous_snd))) 0 1
  have hfieldy : |smoothedAxis φ axis y + r| ≤ C := by
    have hcl : IsClosed {y : ℝ | |smoothedAxis φ axis y + r| ≤ C} :=
      isClosed_le (hcont_s.add continuous_const).abs continuous_const
    have hsub : Ioo a₀ (a₀ + 1) ∩ range ((↑) : ℚ → ℝ)
        ⊆ {y : ℝ | |smoothedAxis φ axis y + r| ≤ C} := by
      rintro _ ⟨h1, q, rfl⟩
      exact hfieldq q (Ioo_subset_Icc_self h1)
    have h1 : Ioo a₀ (a₀ + 1) ⊆ closure (Ioo a₀ (a₀ + 1) ∩ range ((↑) : ℚ → ℝ)) :=
      (Rat.denseRange_cast (𝕜 := ℝ)).open_subset_closure_inter isOpen_Ioo
    have h2 : Icc a₀ (a₀ + 1) ⊆ {y : ℝ | |smoothedAxis φ axis y + r| ≤ C} := by
      rw [← closure_Ioo (show a₀ ≠ a₀ + 1 by linarith)]
      exact closure_minimal (h1.trans (closure_minimal hsub hcl)) hcl
    exact h2 hy
  refine ⟨hfieldy, ?_⟩
  -- the clock bound
  obtain ⟨hlo, hhi⟩ := hclk' (Real.exp (-y)) (hrange y hy)
  change |clk γ D (A.firstRadius (Real.exp (-y))) - ℓ| ≤ C * δ
  set c' := clk γ D (A.firstRadius (Real.exp (-y))) with hc'
  have h15 : (clk γ D' τ' - farMeet γ D' n') / lam ≤ 5 * M * Real.exp M * δ := by
    have h16 : (clk γ D' τ' - farMeet γ D' n') / lam ≤ M / lam :=
      div_le_div_of_nonneg_right (by linarith) hlam.le
    have h17 : Real.exp (-M) ≤ farLen γ D' n' := by
      have := Real.exp_le_exp.2 (neg_le_of_abs_le hlogj)
      rwa [Real.exp_log hj'0] at this
    have h18 : M / lam = M * j / farLen γ D' n' := by
      rw [hj']; field_simp
    have h19 : M * j / farLen γ D' n' ≤ 5 * M * Real.exp M * δ := by
      rw [div_le_iff₀ hj'0]
      have h20 : 1 ≤ Real.exp M * farLen γ D' n' := by
        have := mul_le_mul_of_nonneg_left h17 (Real.exp_pos M).le
        rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
      have h21 : M * j ≤ M * (5 * δ) := mul_le_mul_of_nonneg_left h3b.le hM
      have h22 := mul_le_mul_of_nonneg_left h20 (show 0 ≤ 5 * M * δ by positivity)
      nlinarith [h21, h22]
    exact h16.trans (h18.le.trans h19)
  have h23 : |c' - ℓ| ≤ (3 + 5 * M * Real.exp M) * δ := by
    have h24 : 0 ≤ 5 * M * Real.exp M * δ := by positivity
    rw [ex] at hlo hhi
    refine abs_le.2 ⟨by linarith, by linarith⟩
  refine h23.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans ?_) hδ.le)
  rw [hC]
  unfold farConst
  linarith [abs_nonneg (quantumQ γ * (M + Real.log 48 + 3 * Real.log farK + Real.log K₀ + 1)
    + quantumQ γ * |∫ v, v * φ v| + M + 2 / γ * (Real.log 5 + M))]

theorem measurableSet_beadAt_exists (γ r : ℝ) :
    MeasurableSet {p : BeadSequence × ℝ | ∃ n, beadAt γ r p.1 p.2 n} := by
  have e : {p : BeadSequence × ℝ | ∃ n, beadAt γ r p.1 p.2 n}
      = ⋃ n, {p | beadAt γ r p.1 p.2 n} := by
    ext p; simp
  rw [e]
  refine MeasurableSet.iUnion fun n => ?_
  have h1 : Measurable fun p : BeadSequence × ℝ => beadPoint p.1 n :=
    (measurable_beadPoint n).comp measurable_fst
  have h2 : Measurable fun p : BeadSequence × ℝ => totals γ p.1 (p.1 n).1 :=
    (measurable_totals γ).comp (((measurable_pi_apply n).fst.comp measurable_fst).prodMk measurable_fst)
  have h3 : Measurable fun p : BeadSequence × ℝ =>
      (((totals γ p.1 (p.1 n).1).1.toReal, (totals γ p.1 (p.1 n).1).2.toReal), p.2) :=
    (h2.fst.ennreal_toReal.prodMk h2.snd.ennreal_toReal).prodMk measurable_snd
  have e2 : {p : BeadSequence × ℝ | beadAt γ r p.1 p.2 n}
      = {p | beadPoint p.1 n ∈ Icc (1 : ℝ) 2 ×ˢ beadWindow γ (Real.exp (-γ * r / 2)) ∧
        ((totals γ p.1 (p.1 n).1).1.toReal, (totals γ p.1 (p.1 n).1).2.toReal)
          ∈ markBox (Real.exp (-γ * r / 2)) p.2} := by
    ext p
    exact beadAt_iff γ r p.2 p.1 n
  rw [e2]
  exact (h1 (measurableSet_Icc.prod (measurableSet_beadWindow γ _))).inter
    (h3 (measurableSet_markBox _))

set_option maxHeartbeats 1000000 in
/-- **The far field bound** from its three statements. -/
theorem farFieldBound_of (hclock : FarClockStmt) (hbound : FarBoundStmt) (href : FarRefStmt)
    (hdisk : ∀ γ W : ℝ, γ ∈ Ioo 0 2 → W ∈ Ioo 0 (γ ^ 2 / 2) → DiskReadings γ W) :
    FarFieldBound := by
  intro γ W P D q Kk S _ φ hφ ε hε
  obtain ⟨hφd, hφn, -, hφs, hφ1⟩ := hφ
  have hγ : 0 < γ := S.hγ.1
  have hK1 : 1 ≤ farK := one_le_farK
  set K₀ := 3000 * farK ^ 3 with hK₀
  obtain ⟨B, c₁, c₂, hc₁, hb⟩ := hbound γ hγ φ hφd hφn hφs hφ1 farK K₀ hK1 le_rfl
  set J := (zipperOrientedLaw γ W).prod P with hJ
  set D' := S.hD.mk D with hD'
  have hD'm : Measurable D' := S.hD.measurable_mk
  have hDD : D =ᵐ[J] D' := S.hD.ae_eq_mk
  set M := J.map D with hM
  have hwedge : quantumWedge γ W M := S.hLaw
  have hMD : M = J.map D' := Measure.map_congr hDD
  have hMp : IsProbabilityMeasure M := hwedge.1
  have hJp : IsProbabilityMeasure J :=
    (Measure.isProbabilityMeasure_map_iff S.hD).1 hMp
  -- the intensity and the shore counts
  have hfin₀ : ∀ N, diskHeightLaw γ W N → BeadCounts M N →
      ∀ s (e : ℝ≥0∞), 0 < e → N {f | e < beadLen γ s f} < ⊤ := by
    intro N hN hc s e he
    have := ((hdisk γ W S.hγ S.hW).2.2.2 N hN).1
    exact long_shore_lt_top hc S.hq s he
  obtain ⟨N₀, hN₀, hcnt₀, -⟩ := bead_compensation_totals hwedge hfin₀ library_poisson
  have hfin : ∀ N, diskHeightLaw γ W N → PoissonCounts M beadMeasure
      ((volume.restrict (Ioi 0)).prod N) →
      ∀ s (e : ℝ≥0∞), 0 < e → N {f | e < beadLen γ s f} < ⊤ := by
    intro N hN hp s e he
    have := ((hdisk γ W S.hγ S.hW).2.2.2 N hN).1
    have := ((hdisk γ W S.hγ S.hW).2.2.2 N₀ hN₀).1
    rw [← far_intensity_unique hcnt₀ hp]
    exact hfin₀ N₀ hN₀ hcnt₀ s e he
  obtain ⟨N, hNs, L, c, hL, hc, hfinS, hsuf, hdom, hac⟩ :=
    far_dom hγ S.hW.2 (hdisk γ W S.hγ S.hW) (beadWindow_of hγ (hdisk γ W S.hγ S.hW)) hwedge
      library_poisson hfin
  set U : Measure ℝ := volume.restrict (Icc (1 : ℝ) 2) with hU
  have hUp : normalize U = U := by
    have : U univ = 1 := by
      rw [hU, Measure.restrict_apply_univ, Real.volume_Icc]; norm_num
    unfold normalize
    rw [this, inv_one, one_smul]
  have hmarked : marked γ W P = J.prod U := by
    unfold marked; rw [← hJ, ← hU, hUp]
  have hevent : ∀ r, event γ r D =ᵐ[J.prod U]
      (Prod.map D' id) ⁻¹' {p : BeadSequence × ℝ | ∃ n, beadAt γ r p.1 p.2 n} := by
    intro r
    have h1 : ∀ᵐ x ∂J.prod U, D x.1 = D' x.1 :=
      (Measure.quasiMeasurePreserving_fst (μ := J) (ν := U)).ae hDD
    filter_upwards [h1] with x hx
    change (∃ n, beadAt γ r (D x.1) x.2 n) = (∃ n, beadAt γ r (D' x.1) x.2 n)
    rw [hx]
  have hmap : M.prod U = (J.prod U).map (Prod.map D' id) := by
    rw [hMD, ← Measure.map_prod_map J U hD'm measurable_id, Measure.map_id]
  have hmapE : ∀ r, (M.prod U) {p | ∃ n, beadAt γ r p.1 p.2 n}
      = (J.prod U) (event γ r D) := by
    intro r
    rw [hmap, Measure.map_apply (hD'm.prodMap measurable_id) (measurableSet_beadAt_exists γ r),
      measure_congr (hevent r)]
  have hevm : ∀ r, NullMeasurableSet (event γ r D) (J.prod U) := fun r =>
    ((hD'm.prodMap measurable_id)
      (measurableSet_beadAt_exists γ r)).nullMeasurableSet.congr (hevent r).symm
  have hcond : ∀ r (T : Set MarkedConeSample),
      (J.prod U) (T ∩ event γ r D) ≤ ENNReal.ofReal ε * (J.prod U) (event γ r D) →
      conditioned γ W P D r T ≤ ENNReal.ofReal ε := by
    intro r T hT
    unfold conditioned normalize
    rw [hmarked, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      Measure.restrict_apply₀' (hevm r)]
    refine (mul_le_mul_right hT _).trans ?_
    rw [← mul_assoc, mul_comm _ (ENNReal.ofReal ε), mul_assoc]
    exact mul_le_of_le_one_right' (ENNReal.inv_mul_le_one _)
  by_cases hne : ∃ r, (M.prod U) {p | ∃ n, beadAt γ r p.1 p.2 n} ≠ 0
  swap
  · refine ⟨1, one_pos, Eventually.of_forall fun r => hcond r _ ?_⟩
    have h0 : (J.prod U) (event γ r D) = 0 := by
      rw [← hmapE r]
      exact not_not.1 fun h => hne ⟨r, h⟩
    rw [measure_mono_null inter_subset_right h0]
    exact zero_le
  have hLac := hac hne
  -- the reference readings
  have : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
  have : StandardBorelSpace (Fld quantumStrip) := LQGMetric.standardBorelSpace_distOn quantumStrip
  obtain ⟨Vr, hVm, hVr⟩ := href γ S.hγ (3 * (48 * farK ^ 5) * K₀)
    (by
      have h1 : (1 : ℝ) ≤ farK ^ 5 := one_le_pow₀ hK1
      have h2 : (1 : ℝ) ≤ farK ^ 3 := one_le_pow₀ hK1
      rw [hK₀]
      nlinarith [mul_le_mul h1 h2 zero_le_one (zero_le_one.trans h1)])
    B c₁ c₂ hc₁ (Curve × C(ℝ, ℝ) × PlaneField) D' (fun x => x.1) (fun x => x.2.2) hD'm measurable_fst
    (measurable_snd.comp measurable_snd)
  -- the good samples
  have hgood : ∀ᵐ x ∂J, D x = D' x ∧ Good γ (D' x) x.1 x.2.2 ∧
      (∀ k, beadMeasure (D' x) (farS N k) < ⊤) ∧
      (∀ n, (D' x n).1 ∈ Icc (1 : ℝ) 2 → 0 < farSize γ (beadPoint (D' x) n) →
        ∀ k, (farSuffix γ W (D' x n).1 (farSize γ (beadPoint (D' x) n)) (beadMeasure (D' x)))
          (farS N k) < ⊤) ∧
      (∀ q : ℚ, x.2.2 (radT hφd hφs q)
        = smoothedAxis φ x.2.1 q + quantumQ γ * ((q : ℝ) + ∫ v, v * φ v)) := by
    have h1 := ae_good S.hγ S.hW S.hP S.hD S.hWeld S.hField S.hLaw
      (coneSeamPremise γ W S.hγ S.hW) (hdisk γ W S.hγ S.hW)
    have h2 : ∀ᵐ E ∂J.map D', (∀ k, beadMeasure E (farS N k) < ⊤) ∧
        (∀ n, (E n).1 ∈ Icc (1 : ℝ) 2 → 0 < farSize γ (beadPoint E n) →
          ∀ k, (farSuffix γ W (E n).1 (farSize γ (beadPoint E n)) (beadMeasure E))
            (farS N k) < ⊤) := by
      rw [← hMD]; exact hfinS.and hsuf
    have h3 := ae_of_ae_map hD'm.aemeasurable h2
    have h4 : ∀ᵐ a ∂P, ∀ q : ℚ, a.2 (radT hφd hφs q)
        = smoothedAxis φ a.1 q + quantumQ γ * ((q : ℝ) + ∫ v, v * φ v) :=
      ae_all_iff.2 fun q => ae_radial_reading (hφ := hφd) (hφs := hφs) S.hP hφ1 (q : ℝ)
    have h5 : ∀ᵐ x ∂J, ∀ q : ℚ, x.2.2 (radT hφd hφs q)
        = smoothedAxis φ x.2.1 q + quantumQ γ * ((q : ℝ) + ∫ v, v * φ v) := by
      have : IsFiniteMeasure P := farCone_finite S.hP
      exact (Measure.quasiMeasurePreserving_snd (μ := zipperOrientedLaw γ W) (ν := P)).ae h4
    filter_upwards [hDD, h1, h3, h5] with x e hg hf hr
    exact ⟨e, e ▸ hg, hf.1, hf.2, hr⟩
  set SE : ℕ → Set (Curve × C(ℝ, ℝ) × PlaneField) := fun n => {x | (D' x n).1 ∈ Icc (1 : ℝ) 2 ∧
    0 < farGap γ (D' x) (D' x n).1 ∧ 0 < farSize γ (beadPoint (D' x) n)} with hSE
  set SB : ℕ → Set BeadSequence := fun n => {E | (E n).1 ∈ Icc (1 : ℝ) 2 ∧
    0 < farGap γ E (E n).1 ∧ 0 < farSize γ (beadPoint E n)} with hSB
  have hSBm : ∀ n, MeasurableSet (SB n) := by
    intro n
    have h1 : Measurable fun E : BeadSequence => totals γ E (E n).1 :=
      (measurable_totals γ).comp ((measurable_pi_apply n).fst.prodMk measurable_id)
    have h2 : Measurable fun E : BeadSequence => farGap γ E (E n).1 :=
      h1.snd.ennreal_toReal.sub h1.fst.ennreal_toReal
    have h3 : Measurable fun E : BeadSequence => farSize γ (beadPoint E n) :=
      (measurable_farSize γ).comp (measurable_beadPoint n)
    exact (measurableSet_Icc.preimage (measurable_pi_apply n).fst).inter
      ((measurableSet_lt measurable_const h2).inter (measurableSet_lt measurable_const h3))
  have hSEm : ∀ n, MeasurableSet (SE n) := fun n => hD'm (hSBm n)
  set ν : Measure ((Curve × C(ℝ, ℝ) × PlaneField) × ℕ) :=
    Measure.sum fun n => (J.restrict (SE n)).map fun x => (x, n) with hν
  set Θ : (Curve × C(ℝ, ℝ) × PlaneField) × ℕ → FarCode := fun z => farCode γ W N (D' z.1) z.2 with hΘ
  have hΘm : Measurable Θ :=
    measurable_from_prod_countable_left fun n => (measurable_farCode γ W N n).comp hD'm
  set V : (Curve × C(ℝ, ℝ) × PlaneField) × ℕ → ℝ≥0∞ := fun z => Vr z.1 z.2 with hVd
  have hVm' : Measurable V := measurable_from_prod_countable_left hVm
  set T := toMeasurable J {x : (Curve × C(ℝ, ℝ) × PlaneField) | ¬(D x = D' x ∧ Good γ (D' x) x.1 x.2.2 ∧
      (∀ k, beadMeasure (D' x) (farS N k) < ⊤) ∧
      (∀ n, (D' x n).1 ∈ Icc (1 : ℝ) 2 → 0 < farSize γ (beadPoint (D' x) n) →
        ∀ k, (farSuffix γ W (D' x n).1 (farSize γ (beadPoint (D' x) n)) (beadMeasure (D' x)))
          (farS N k) < ⊤) ∧
      (∀ q : ℚ, x.2.2 (radT hφd hφs q)
        = smoothedAxis φ x.2.1 q + quantumQ γ * ((q : ℝ) + ∫ v, v * φ v)))} with hT
  have hT0 : J T = 0 := by rw [hT, measure_toMeasurable]; exact ae_iff.1 hgood
  set G : Set ((Curve × C(ℝ, ℝ) × PlaneField) × ℕ) := {z | z.1 ∉ T ∧ z.1 ∈ SE z.2} with hG
  have hGm : MeasurableSet G := by
    have e : G = ⋃ n : ℕ, (Tᶜ ∩ SE n) ×ˢ ({n} : Set ℕ) := by
      ext ⟨x, n⟩
      simp only [hG, mem_setOf_eq, mem_iUnion, mem_prod, mem_inter_iff, mem_compl_iff,
        mem_singleton_iff]
      exact ⟨fun h => ⟨n, h, rfl⟩, fun ⟨m, h, e⟩ => e ▸ h⟩
    rw [e]
    exact MeasurableSet.iUnion fun n =>
      ((measurableSet_toMeasurable _ _).compl.inter (hSEm n)).prod (measurableSet_singleton n)
  have hGν : ∀ᵐ z ∂ν, z ∈ G := by
    refine (Measure.ae_sum_iff' hGm).2 fun n => ?_
    refine (ae_map_iff (by fun_prop) hGm).2 ?_
    have h1 : ∀ᵐ x ∂J, x ∉ T := measure_eq_zero_iff_ae_notMem.1 hT0
    filter_upwards [ae_restrict_mem (hSEm n), ae_restrict_of_ae h1] with x hx h2
    exact ⟨h2, hx⟩
  have hGgood : ∀ z ∈ G, D z.1 = D' z.1 ∧ Good γ (D' z.1) z.1.1 z.1.2.2 ∧
      (∀ k, beadMeasure (D' z.1) (farS N k) < ⊤) ∧
      (∀ n, (D' z.1 n).1 ∈ Icc (1 : ℝ) 2 → 0 < farSize γ (beadPoint (D' z.1) n) →
        ∀ k, (farSuffix γ W (D' z.1 n).1 (farSize γ (beadPoint (D' z.1) n))
          (beadMeasure (D' z.1))) (farS N k) < ⊤) ∧
      (∀ q : ℚ, z.1.2.2 (radT hφd hφs q)
        = smoothedAxis φ z.1.2.1 q + quantumQ γ * ((q : ℝ) + ∫ v, v * φ v)) := by
    intro z hz
    by_contra h
    exact hz.1 (subset_toMeasurable _ _ h)
  have hVfin : ∀ᵐ z ∂ν, V z ≠ ⊤ := by
    filter_upwards [hGν] with z hz
    have hg := (hGgood z hz).2.1
    exact ((hVr z.1 hg.chain hg.sob z.2).1).ne
  have hνmap : ν.map Θ = Measure.sum fun n => (M.restrict (SB n)).map
      fun E => farCode γ W N E n := by
    rw [hν, Measure.map_sum hΘm.aemeasurable]
    refine congrArg _ (funext fun n => ?_)
    rw [Measure.map_map hΘm (by fun_prop), hMD, Measure.restrict_map hD'm (hSBm n),
      Measure.map_map (measurable_farCode γ W N n) hD'm]
    rfl
  obtain ⟨Mb, H, hH, hLH, hcoup⟩ := far_couple ν hΘm hVm' hGν hVfin L
    (by rw [hνmap]; exact hLac) (ε := ENNReal.ofReal (ε * c))
    (ENNReal.ofReal_pos.2 (mul_pos hε.1 hc))
  refine ⟨farConst γ K₀ (∫ v, v * φ v) Mb, ?_, Eventually.of_forall fun r => hcond r _ ?_⟩
  · unfold farConst
    positivity
  have key : ∀ᵐ x ∂J.prod U, x ∈ {x : MarkedConeSample |
        ¬farBound γ r (farConst γ K₀ (∫ v, v * φ v) Mb) φ (D x.1) x} ∩ event γ r D →
      x ∈ (Prod.map D' id) ⁻¹'
        {p : BeadSequence × ℝ | ∃ n, beadAt γ r p.1 p.2 n ∧ farCode γ W N p.1 n ∈ H} := by
    have h1 : ∀ᵐ x ∂J.prod U, x.2 ∈ Icc (1 : ℝ) 2 :=
      (Measure.quasiMeasurePreserving_snd (μ := J) (ν := U)).ae (ae_restrict_mem measurableSet_Icc)
    have h2 := (Measure.quasiMeasurePreserving_fst (μ := J) (ν := U)).ae hgood
    filter_upwards [h1, h2] with x hℓ hx hbad
    obtain ⟨hbad, n, hn⟩ := hbad
    obtain ⟨eD, hg, hfS, hsf, hrd⟩ := hx
    have hn' : beadAt γ r (D' x.1) x.2 n := eD ▸ hn
    refine ⟨n, hn', not_not.1 fun hcode => hbad ?_⟩
    change ∃ a < -Real.log ‖value (x.1.1.run (markClock γ (D x.1) (x.2 / 2)))‖ - 4,
      ∀ y ∈ Icc a (a + 1),
        |smoothedAxis φ x.1.2.1 y + r| ≤ farConst γ K₀ (∫ v, v * φ v) Mb ∧
        |shoreClock γ (D x.1) .left (x.1.1.firstRadius (Real.exp (-y))) - x.2|
          ≤ farConst γ K₀ (∫ v, v * φ v) Mb * Real.exp (-γ * r / 2)
    rw [eD]
    obtain ⟨z, hz, hΘz, hVz⟩ := hcoup _ hcode
    obtain ⟨-, hg', hfS', -, -⟩ := hGgood z hz
    have hz' : (D' z.1 z.2).1 ∈ Icc (1 : ℝ) 2 ∧ 0 < farGap γ (D' z.1) (D' z.1 z.2).1 ∧
        0 < farSize γ (beadPoint (D' z.1) z.2) := hz.2
    have hj : 0 < farSize γ (beadPoint (D' x.1) n) := by
      have h3 : (D' x.1 n).2.length γ .left univ = beadLen γ .left (D' x.1 n).2.field := rfl
      have h4 : (farSize γ (beadPoint (D' x.1) n)) / Real.exp (-γ * r / 2) ∈ Ioo (4 : ℝ) 5 :=
        hn'.2.2.2.1
      have h5 := (lt_div_iff₀ (Real.exp_pos (-γ * r / 2))).1 h4.1
      exact lt_trans (mul_pos (by norm_num) (Real.exp_pos _)) h5
    obtain ⟨lam, σ, hlam, hlamj, bij, base, mono, hfld, hbeads⟩ := far_match (γ := γ) (W := W) N
      (D := D' x.1) (D' := D' z.1) (n := n) (n' := z.2) hg.chain.inj hg'.chain.inj hfS hfS'
      (hsf n hn'.1 hj) hj hz'.2.2 hΘz.symm
    have hV := (hVr z.1 hg'.chain hg'.sob z.2).2
    exact far_det hclock hγ hφd hφs le_rfl (hb) hg hg' x.1.2.1 hrd hlam bij base mono hfld hbeads
      hlamj hℓ hn' (M := Mb) (fun hgd => hV hgd Mb (by
        rw [ENNReal.ofReal_natCast]; exact hVz))
  calc (J.prod U) ({x : MarkedConeSample |
        ¬farBound γ r (farConst γ K₀ (∫ v, v * φ v) Mb) φ (D x.1) x} ∩ event γ r D)
      ≤ (J.prod U) ((Prod.map D' id) ⁻¹'
          {p : BeadSequence × ℝ | ∃ n, beadAt γ r p.1 p.2 n ∧ farCode γ W N p.1 n ∈ H}) :=
        measure_mono_ae key
    _ ≤ (M.prod U) {p | ∃ n, beadAt γ r p.1 p.2 n ∧ farCode γ W N p.1 n ∈ H} := by
        rw [hmap]
        exact Measure.le_map_apply (hD'm.prodMap measurable_id).aemeasurable _
    _ ≤ L H / ENNReal.ofReal c * (M.prod U) {p | ∃ n, beadAt γ r p.1 p.2 n} := hdom r H hH
    _ ≤ ENNReal.ofReal ε * (J.prod U) (event γ r D) := by
        rw [hmapE r]
        refine mul_le_mul_left (ENNReal.div_le_of_le_mul ?_) _
        rw [← ENNReal.ofReal_mul hε.1.le]
        exact hLH.le

end IGBlueprint.N765
