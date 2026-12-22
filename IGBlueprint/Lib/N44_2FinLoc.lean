import IGBlueprint.Lib.N44_2FinKnw
import IGBlueprint.Lib.N43_5FinNea
import IGBlueprint.Lib.N29_8FinGlob
import IGBlueprint.Lib.N29_7FinGauss

/-!
# Node 44.2, step `EdgeStep`: means of two records agree on a common component

Two records of the field, the second finer than the first. On a part `V` of the half-plane which is a component of the complement of both removed
sets, and which is seen by the first record, the conditional variances agree, so the two means agree (`loc_test`, `loc_val`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N44_2Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_5Fin (Kern)
open InteractingSLE.GFF (bumpFun bumpMass bumpMass_pos bumpTest coe_bumpTest tsupport_bumpFun_subset integral_mul_bumpFun_of_harmonic)

/-- The variance on a component. -/
theorem green_part {A V : Set ℂ} (hA : IsOpen A) (hV : IsComp A V) {φ : HTest} (hφ : tsupport (φ : ℂ → ℝ) ⊆ V) :
    greenCov A φ φ = greenCov V φ φ := by
  have hVA : V ⊆ A := SphereTopology.isComp_subset hV
  have hCo : IsOpen V := by obtain ⟨z, -, rfl⟩ := hV; exact hA.connectedComponentIn
  have h0 : ∀ x ∈ A \ V, φ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx.2 (hφ h)
  exact LQGMetric.GM.zeroGFFTestCov_union_eq_left (union_sdiff_cancel hVA).symm hCo
    (N4_5J.isOpen_diff_comp hA hV) disjoint_sdiff_right h0 h0

/-- Two conditional means with the same conditional variance on a common event. -/
theorem same_mean {Ω : Type} {𝒢₁ 𝒢 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (h1 : 𝒢₁ ≤ 𝒢)
    (h2 : 𝒢 ≤ mΩ) {Y v₁ v : Ω → ℝ} (hY : MemLp Y 2 P) {E : Set Ω} (hE : MeasurableSet[𝒢₁] E)
    (e1 : ∀ᵐ ω ∂P, ω ∈ E → condExp 𝒢₁ P (fun ω => Y ω ^ 2) ω = condExp 𝒢₁ P Y ω ^ 2 + v₁ ω)
    (e2 : ∀ᵐ ω ∂P, ω ∈ E → condExp 𝒢 P (fun ω => Y ω ^ 2) ω = condExp 𝒢 P Y ω ^ 2 + v ω)
    (e3 : ∀ᵐ ω ∂P, ω ∈ E → v₁ ω = v ω) : ∀ᵐ ω ∂P, ω ∈ E → condExp 𝒢 P Y ω = condExp 𝒢₁ P Y ω := by
  have h3 := h1.trans h2
  have hEm := h3 _ hE
  set u := condExp 𝒢₁ P Y with hu
  set r := condExp 𝒢 P Y with hr
  have mu : MemLp u 2 P := hY.condExp one_le_two
  have mr : MemLp r 2 P := hY.condExp one_le_two
  have iY := hY.integrable one_le_two
  have a1 : ∫ ω in E, u ω * r ω ∂P = ∫ ω in E, u ω * Y ω ∂P := by
    have k1 : StronglyMeasurable[𝒢] u := stronglyMeasurable_condExp.mono h1
    have k2 := condExp_mul_of_stronglyMeasurable_left k1 (mu.integrable_mul hY) iY
    have k3 := setIntegral_condExp h2 (mu.integrable_mul hY) (h1 _ hE)
    refine Eq.trans ?_ k3
    exact setIntegral_congr_ae hEm (k2.mono fun ω h _ => h.symm)
  have a2 : ∫ ω in E, u ω * u ω ∂P = ∫ ω in E, u ω * Y ω ∂P := by
    have k1 : StronglyMeasurable[𝒢₁] u := stronglyMeasurable_condExp
    have k2 := condExp_mul_of_stronglyMeasurable_left k1 (mu.integrable_mul hY) iY
    have k3 := setIntegral_condExp h3 (mu.integrable_mul hY) hE
    refine Eq.trans ?_ k3
    exact setIntegral_congr_ae hEm (k2.mono fun ω h _ => h.symm)
  have a3 : ∫ ω in E, condExp 𝒢₁ P (fun ω => Y ω ^ 2) ω ∂P = ∫ ω in E, condExp 𝒢 P (fun ω => Y ω ^ 2) ω ∂P :=
    (setIntegral_condExp h3 hY.integrable_sq hE).trans (setIntegral_condExp h2 hY.integrable_sq (h1 _ hE)).symm
  have a4 : ∫ ω in E, u ω ^ 2 ∂P = ∫ ω in E, r ω ^ 2 ∂P := by
    have k1 : ∫ ω in E, (condExp 𝒢₁ P (fun ω => Y ω ^ 2) ω - u ω ^ 2) ∂P = ∫ ω in E, (condExp 𝒢 P (fun ω => Y ω ^ 2) ω - r ω ^ 2) ∂P := by
      refine setIntegral_congr_ae hEm ?_
      filter_upwards [e1, e2, e3] with ω k1 k2 k3 hω
      rw [k1 hω, k2 hω, k3 hω]; ring
    rw [integral_sub integrable_condExp.integrableOn mu.integrable_sq.integrableOn, integral_sub integrable_condExp.integrableOn mr.integrable_sq.integrableOn, a3] at k1
    linarith
  have i1 : IntegrableOn (fun ω => (r ω - u ω) ^ 2) E P := (mr.sub mu).integrable_sq.integrableOn
  have a5 : ∫ ω in E, (r ω - u ω) ^ 2 ∂P = 0 := by
    have k1 : ∫ ω in E, (r ω - u ω) ^ 2 ∂P = ∫ ω in E, (r ω ^ 2 - 2 * (u ω * r ω) + u ω ^ 2) ∂P := by congr 1; funext ω; ring
    have i2 : IntegrableOn (fun ω => r ω ^ 2) E P := mr.integrable_sq.integrableOn
    have i3 : IntegrableOn (fun ω => 2 * (u ω * r ω)) E P := ((mu.integrable_mul mr).const_mul 2).integrableOn
    have i4 : IntegrableOn (fun ω => u ω ^ 2) E P := mu.integrable_sq.integrableOn
    have i5 : IntegrableOn (fun ω => r ω ^ 2 - 2 * (u ω * r ω)) E P := i2.sub i3
    rw [k1, integral_add i5 i4, integral_sub i2 i3, integral_const_mul, a1, ← a2, a4]
    have k2 : ∫ ω in E, u ω * u ω ∂P = ∫ ω in E, u ω ^ 2 ∂P := by congr 1; funext ω; ring
    rw [k2, a4]; ring
  have a6 := (setIntegral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun ω => sq_nonneg _) i1).1 a5
  filter_upwards [(ae_restrict_iff' hEm).1 a6] with ω h hω
  have h4 : (r ω - u ω) ^ 2 = 0 := h hω
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h4)

variable {P : Measure HField} {Y₁ Y : Type} [MeasurableSpace Y₁] [MeasurableSpace Y] {F₁ : HField → Y₁} {F : HField → Y} {S₁ : Y₁ → Set ℂ}
  {S : Y → Set ℂ} {T M : HField → HField} {m : ℂ → ℝ} {V : HField → Set ℂ}

theorem dense_rat : Dense (range fun p : ℚ × ℚ => (p.1 : ℂ) + p.2 * Complex.I) := by
  have h1 : DenseRange (Prod.map (fun q : ℚ => (q : ℝ)) fun q : ℚ => (q : ℝ)) := Rat.denseRange_cast.prodMap Rat.denseRange_cast
  have h2 : DenseRange (Complex.equivRealProdCLM.symm : ℝ × ℝ → ℂ) := Complex.equivRealProdCLM.symm.surjective.denseRange
  have h3 := h2.comp h1 Complex.equivRealProdCLM.symm.continuous
  have e : (fun p : ℚ × ℚ => (p.1 : ℂ) + p.2 * Complex.I) = Complex.equivRealProdCLM.symm ∘ Prod.map (fun q : ℚ => (q : ℝ)) fun q : ℚ => (q : ℝ) := by
    funext p
    apply Complex.ext <;> simp
  rw [e]; exact h3

/-- **A part which both records leave open**, seen by the first record. -/
structure Same (P : Measure HField) (F₁ : HField → Y₁) (S₁ : Y₁ → Set ℂ) (F : HField → Y) (S : Y → Set ℂ) (V : HField → Set ℂ) : Prop where
  le : readSigma P F₁ ≤ readSigma P F
  meas : ∀ C, IsCompact C → MeasurableSet[readSigma P F₁] {h | C ⊆ V h}
  sub : ∀ h, V h ⊆ H
  comp₁ : ∀ᵐ h ∂P, (V h).Nonempty → IsComp (H \ S₁ (F₁ h)) (V h)
  comp : ∀ᵐ h ∂P, (V h).Nonempty → IsComp (H \ S (F h)) (V h)

theorem kern_sq (hfd : GFF P id m) (k : Kern P F S M) (φ : HTest) : (condExp (readSigma P F) P fun h : HField => h φ) =ᵐ[P] (fun h => M h φ) ∧
    ∀ᵐ h ∂P, condExp (readSigma P F) P (fun h : HField => h φ ^ 2) h = condExp (readSigma P F) P (fun h : HField => h φ) h ^ 2 + greenCov (H \ S (F h)) φ φ := by
  have hP : IsProbabilityMeasure P := hfd.1
  have h1 : MemLp (fun h : HField => h φ) 2 P := N29_8Fin.memLp_gff hfd φ
  have hn : ∀ᵐ h ∂P, 0 ≤ greenCov (H \ S (F h)) φ φ := by
    filter_upwards [k.isOpen] with h hh
    exact InteractingSLE.LocalSets.zeroGFFTestCov_self_nonneg hh sdiff_subset φ
  have hk : Kn P (readSigma P F) univ (fun h : HField => h φ) (fun h => M h φ) fun h => |greenCov (H \ S (F h)) φ φ| := fun l => by
    filter_upwards [k.green.2.2 (l • φ), k.isOpen, hn] with h a1 a2 a3 _
    have e1 : (fun h : HField => cis (l * h φ)) = fun h : HField => cis (id h (l • φ)) := by
      funext h; show _ = cis (h (l • φ)); rw [map_smul, smul_eq_mul]
    rw [e1, a1, map_smul, smul_eq_mul, abs_of_nonneg a3]
    have e := InteractingSLE.LocalSets.zeroGFFTestCov_smul_self a2 sdiff_subset l φ
    exact congrArg (charGaussian (l * M h φ)) e
  obtain ⟨h2, h3⟩ := hk.mean (N30_2Ker.readSigma_le (P := P) F) MeasurableSet.univ h1 fun _ _ => abs_nonneg _
  refine ⟨h2.mono fun h hh => hh (mem_univ _), ?_⟩
  filter_upwards [h2, h3, hn] with h a1 a2 a3
  rw [a2 (mem_univ _), a1 (mem_univ _), abs_of_nonneg a3]

/-- **The means agree on the common part**, for one test. -/
theorem loc_test (hfd : GFF P id m) (k₁ : Kern P F₁ S₁ T) (k : Kern P F S M) (hs : Same P F₁ S₁ F S V) (φ : HTest) :
    ∀ᵐ h ∂P, tsupport (φ : ℂ → ℝ) ⊆ V h → M h φ = T h φ := by
  have hP : IsProbabilityMeasure P := hfd.1
  obtain ⟨a1, a2⟩ := kern_sq hfd k₁ φ
  obtain ⟨b1, b2⟩ := kern_sq hfd k φ
  by_cases h0 : tsupport (φ : ℂ → ℝ) = ∅
  · have h3 : φ = 0 := DFunLike.ext _ _ fun x => image_eq_zero_of_notMem_tsupport (by rw [h0]; exact notMem_empty x)
    refine ae_of_all _ fun h _ => ?_
    rw [h3, map_zero, map_zero]
  have h1 := same_mean hs.le (N30_2Ker.readSigma_le (P := P) F) (N29_8Fin.memLp_gff hfd φ) (hs.meas _ φ.hasCompactSupport.isCompact)
    (a2.mono fun h hh _ => hh) (b2.mono fun h hh _ => hh) (by
      filter_upwards [k₁.isOpen, k.isOpen, hs.comp₁, hs.comp] with h c1 c2 c3 c4 hh
      have h2 : (V h).Nonempty := (nonempty_iff_ne_empty.2 h0).mono hh
      rw [green_part c1 (c3 h2) hh, green_part c2 (c4 h2) hh])
  filter_upwards [h1, a1, b1] with h c1 c2 c3 hh
  rw [← c2, ← c3]; exact c1 hh

/-- **The values of the means agree on the common part.** -/
theorem loc_val (hfd : GFF P id m) (k₁ : Kern P F₁ S₁ T) (k : Kern P F S M) (hs : Same P F₁ S₁ F S V) :
    ∀ᵐ h ∂P, EqOn (hvalue (M h)) (hvalue (T h)) (V h) := by
  have h1 : ∀ᵐ h ∂P, ∀ (p : ℚ × ℚ) (n : ℕ) (hB : closedBall ((p.1 : ℂ) + p.2 * Complex.I) (1 / ((n : ℝ) + 1)) ⊆ (hWin : Set ℂ)),
      tsupport (bumpTest (D := hWin) ((p.1 : ℂ) + p.2 * Complex.I) Nat.one_div_pos_of_nat hB : ℂ → ℝ) ⊆ V h →
        M h (bumpTest _ Nat.one_div_pos_of_nat hB) = T h (bumpTest _ Nat.one_div_pos_of_nat hB) := by
    refine ae_all_iff.2 fun p => ae_all_iff.2 fun n => ?_
    by_cases hB : closedBall ((p.1 : ℂ) + p.2 * Complex.I) (1 / ((n : ℝ) + 1)) ⊆ (hWin : Set ℂ)
    · filter_upwards [loc_test hfd k₁ k hs (bumpTest _ Nat.one_div_pos_of_nat hB)] with h hh _ using hh
    · exact ae_of_all _ fun h hB' => absurd hB' hB
  filter_upwards [h1, k₁.isOpen, k.isOpen, k₁.harm, k.harm, hs.comp₁, hs.comp] with h a1 a2 a3 a4 a5 a6 a7 v hv
  have hne : (V h).Nonempty := ⟨v, hv⟩
  have c1 := a6 hne
  have c2 := a7 hne
  have hVo : IsOpen (V h) := by obtain ⟨z, -, e⟩ := c1; rw [e]; exact a2.connectedComponentIn
  obtain ⟨g₁, b1, b2⟩ := a4
  obtain ⟨g₂, b3, b4⟩ := a5
  have s1 : V h ⊆ H \ S₁ (F₁ h) := SphereTopology.isComp_subset c1
  have s2 : V h ⊆ H \ S (F h) := SphereTopology.isComp_subset c2
  have hbd : ∀ x ∈ V h, hvalue (M h) x = g₂ x ∧ hvalue (T h) x = g₁ x := fun x hx =>
    ⟨N26_2.hvalue_eq (U := hWin) a3 sdiff_subset b3 b4 (s2 hx), N26_2.hvalue_eq (U := hWin) a2 sdiff_subset b1 b2 (s1 hx)⟩
  have g1c : ContinuousOn g₁ (V h) := fun x hx => (b1 x (s1 hx)).1.continuousAt.continuousWithinAt
  have g2c : ContinuousOn g₂ (V h) := fun x hx => (b3 x (s2 hx)).1.continuousAt.continuousWithinAt
  -- the rational centres
  have key : ∀ p : ℚ × ℚ, (p.1 : ℂ) + p.2 * Complex.I ∈ V h → g₂ ((p.1 : ℂ) + p.2 * Complex.I) = g₁ ((p.1 : ℂ) + p.2 * Complex.I) := fun p hp => by
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hVo _ hp
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    have hcb : closedBall ((p.1 : ℂ) + p.2 * Complex.I) (1 / ((n : ℝ) + 1)) ⊆ V h := (closedBall_subset_ball hn).trans hb
    have hδ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
    have hs' := tsupport_bumpFun_subset (x := (p.1 : ℂ) + p.2 * Complex.I) hδ
    have hB : closedBall ((p.1 : ℂ) + p.2 * Complex.I) (1 / ((n : ℝ) + 1)) ⊆ (hWin : Set ℂ) := hcb.trans (hs.sub h)
    have d1 := a1 p n hB (hs'.trans hcb)
    have d2 := b4 (bumpTest _ hδ hB) (hs'.trans (hcb.trans s2))
    have d3 := b2 (bumpTest _ hδ hB) (hs'.trans (hcb.trans s1))
    rw [coe_bumpTest, integral_mul_bumpFun_of_harmonic a3 b3 hδ (hcb.trans s2)] at d2
    rw [coe_bumpTest, integral_mul_bumpFun_of_harmonic a2 b1 hδ (hcb.trans s1)] at d3
    have hm : 0 < (1 / ((n : ℝ) + 1)) ^ 2 * bumpMass := by have := bumpMass_pos; positivity
    exact mul_right_cancel₀ hm.ne' (d2.symm.trans (d1.trans d3))
  rw [(hbd v hv).1, (hbd v hv).2]
  have hd := dense_rat.open_subset_closure_inter hVo
  refine EqOn.of_subset_closure (s := V h ∩ range fun p : ℚ × ℚ => (p.1 : ℂ) + p.2 * Complex.I) ?_ g2c g1c inter_subset_left hd hv
  rintro _ ⟨hp, p, rfl⟩
  exact key p hp

end IGBlueprint.Lib.N44_2Fin
