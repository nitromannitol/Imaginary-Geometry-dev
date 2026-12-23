import IGBlueprint.Lib.N30_5FinMovGeo
import IGBlueprint.Lib.N30_3FinRi

/-!
# Node 30.5, `ContainedOf`: interpolations with bounded energy

`exists_trunc`: a bounded smooth function with bounded derivative which is the identity on `[-M, M]`. `glue`: if `χ` is a
cutoff and `v` a fixed function, then `v + (1 - χ) φ(g)` has energy at most a constant times `1 +` the energy of `g`.
`finite_of`: if the complete rays of a run have interpolations with bounded energy, then so has the run. Here `χ` is one
near the compact pieces, and near the support of `χ` the complete rays are finite paths.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_5FinCtd

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_5Fin IGBlueprint.Lib.N30_5FinMov
  LQGMetric LQGMetric.MarkovHarm LQGMetric.MarkovZB QuantumZipper QuantumZipper.K3

variable {U : Window}

/-- **A bounded truncation.** -/
theorem exists_trunc (M : ℝ) : ∃ φ : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ (∃ A, ∀ t, ‖deriv φ t‖ ≤ A) ∧
    (∃ B, ∀ t, ‖φ t‖ ≤ B) ∧ ∀ t, |t| ≤ M → φ t = t := by
  let ψ : ContDiffBump (0 : ℝ) := ⟨|M| + 1, |M| + 2, by positivity, by linarith⟩
  have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun t => t * ψ t := contDiff_id.mul ψ.contDiff
  have h2 : HasCompactSupport fun t => t * ψ t := ψ.hasCompactSupport.mul_left
  refine ⟨fun t => t * ψ t, h1, ?_, h2.exists_bound_of_continuous h1.continuous, fun t ht => ?_⟩
  · exact h2.deriv.exists_bound_of_continuous (h1.continuous_deriv (by simp))
  · have h3 : ψ t = 1 := ψ.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
      exact (ht.trans (le_abs_self M)).trans (by show |M| ≤ |M| + 1; linarith))
    show t * ψ t = t
    rw [h3, mul_one]

/-! ### Energies as integrals -/

theorem energy_int (f : zsSub (U : Set ℂ)) : energy (points U) f.1 = (2 * π)⁻¹ * ∫ z, ‖fderiv ℝ f.1 z‖ ^ 2 := by
  rw [N30_3FinPl.energy_gd, norm_gd_sq]; rfl

theorem int_sq (f : zsSub (U : Set ℂ)) : Integrable fun z => ‖fderiv ℝ f.1 z‖ ^ 2 := by
  have h1 : Continuous fun z => ‖fderiv ℝ f.1 z‖ ^ 2 := (f.2.1.continuous_fderiv (by simp)).norm.pow 2
  refine h1.integrable_of_hasCompactSupport ?_
  exact (f.2.2.1.fderiv (𝕜 := ℝ)).comp_left (g := fun L : ℂ →L[ℝ] ℝ => ‖L‖ ^ 2) (by simp)

/-- **Gluing with bounded energy.** -/
theorem glue (χ v : zsSub (U : Set ℂ)) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) {A B : ℝ}
    (hA : ∀ t, ‖deriv φ t‖ ≤ A) (hB : ∀ t, ‖φ t‖ ≤ B) (h0 : φ 0 = 0) : ∃ C, 0 ≤ C ∧ ∀ g : zsSub (U : Set ℂ),
    ∃ G : zsSub (U : Set ℂ), (∀ z, G.1 z = v.1 z + (1 - χ.1 z) * φ (g.1 z)) ∧
      energy (points U) G.1 ≤ C * (1 + energy (points U) g.1) := by
  obtain ⟨X, hX⟩ := χ.2.2.1.exists_bound_of_continuous χ.2.1.continuous
  have hX0 : 0 ≤ X := (norm_nonneg _).trans (hX 0)
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have he : ∀ f : zsSub (U : Set ℂ), 0 ≤ energy (points U) f.1 := fun f => by
    rw [energy_int]; exact mul_nonneg (by positivity) (integral_nonneg fun z => by positivity)
  set C : ℝ := 3 * energy (points U) v.1 + 3 * (((1 + X) * A) ^ 2) + 3 * B ^ 2 * energy (points U) χ.1 with hC
  have c1 := he v
  have c2 := he χ
  have c3 : 0 ≤ 3 * B ^ 2 * energy (points U) χ.1 := mul_nonneg (by positivity) c2
  refine ⟨C, by positivity, fun g => ?_⟩
  have s1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun z => (1 - χ.1 z) * φ (g.1 z) :=
    (contDiff_const.sub χ.2.1).mul (hφ.comp g.2.1)
  have s2 : tsupport (fun z => (1 - χ.1 z) * φ (g.1 z)) ⊆ tsupport g.1 := by
    refine closure_mono fun z hz hh => hz ?_
    show (1 - χ.1 z) * φ (g.1 z) = 0
    rw [hh, h0, mul_zero]
  let q : zsSub (U : Set ℂ) := ⟨fun z => (1 - χ.1 z) * φ (g.1 z), s1, g.2.2.1.mono' (subset_closure.trans s2),
    s2.trans g.2.2.2⟩
  refine ⟨v + q, fun z => rfl, ?_⟩
  have d : ∀ f : zsSub (U : Set ℂ), Differentiable ℝ f.1 := fun f => f.2.1.differentiable (by simp)
  have key : ∀ z, ‖fderiv ℝ (v + q).1 z‖ ^ 2 ≤ 3 * ‖fderiv ℝ v.1 z‖ ^ 2 +
      3 * ((1 + X) * A) ^ 2 * ‖fderiv ℝ g.1 z‖ ^ 2 + 3 * B ^ 2 * ‖fderiv ℝ χ.1 z‖ ^ 2 := fun z => by
    have e1 : fderiv ℝ (v + q).1 z = fderiv ℝ v.1 z + fderiv ℝ q.1 z := fderiv_add (d v z) (d q z)
    have e2 : HasFDerivAt (fun z => φ (g.1 z)) (deriv φ (g.1 z) • fderiv ℝ g.1 z) z :=
      ((hφ.differentiable (by simp) (g.1 z)).hasDerivAt).comp_hasFDerivAt z (d g z).hasFDerivAt
    have e3 : HasFDerivAt (fun z => 1 - χ.1 z) (-fderiv ℝ χ.1 z) z := (d χ z).hasFDerivAt.const_sub 1
    have e4 : fderiv ℝ q.1 z = (1 - χ.1 z) • (deriv φ (g.1 z) • fderiv ℝ g.1 z) + φ (g.1 z) • (-fderiv ℝ χ.1 z) :=
      (e3.mul e2).fderiv
    have n1 : ‖(1 - χ.1 z) • (deriv φ (g.1 z) • fderiv ℝ g.1 z)‖ ≤ (1 + X) * A * ‖fderiv ℝ g.1 z‖ := by
      rw [norm_smul, norm_smul, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ (hA _) (norm_nonneg _) (by positivity)) (norm_nonneg _)
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one]; linarith [hX z]
    have n2 : ‖φ (g.1 z) • (-fderiv ℝ χ.1 z)‖ ≤ B * ‖fderiv ℝ χ.1 z‖ := by
      rw [norm_smul, norm_neg]; exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)
    have n3 : ‖fderiv ℝ (v + q).1 z‖ ≤ ‖fderiv ℝ v.1 z‖ + (1 + X) * A * ‖fderiv ℝ g.1 z‖ + B * ‖fderiv ℝ χ.1 z‖ := by
      rw [e1, e4, ← add_assoc]
      exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl n1)) n2)
    refine (pow_le_pow_left₀ (norm_nonneg _) n3 2).trans ?_
    set a := ‖fderiv ℝ v.1 z‖
    set b := (1 + X) * A * ‖fderiv ℝ g.1 z‖ with hb
    set c := B * ‖fderiv ℝ χ.1 z‖ with hc
    have : 3 * a ^ 2 + 3 * ((1 + X) * A) ^ 2 * ‖fderiv ℝ g.1 z‖ ^ 2 + 3 * B ^ 2 * ‖fderiv ℝ χ.1 z‖ ^ 2 =
        3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 := by rw [hb, hc]; ring
    rw [this]
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]
  have hI : ∫ z, ‖fderiv ℝ (v + q).1 z‖ ^ 2 ≤ 3 * (∫ z, ‖fderiv ℝ v.1 z‖ ^ 2) +
      3 * ((1 + X) * A) ^ 2 * (∫ z, ‖fderiv ℝ g.1 z‖ ^ 2) + 3 * B ^ 2 * ∫ z, ‖fderiv ℝ χ.1 z‖ ^ 2 := by
    have i1 := (int_sq v).const_mul 3
    have i2 := (int_sq g).const_mul (3 * ((1 + X) * A) ^ 2)
    have i3 := (int_sq χ).const_mul (3 * B ^ 2)
    refine (integral_mono (int_sq _) ((i1.add i2).add i3) key).trans (le_of_eq ?_)
    rw [integral_add' (i1.add i2) i3, integral_add' i1 i2, integral_const_mul, integral_const_mul, integral_const_mul]
  have hE : energy (points U) (v + q).1 ≤ 3 * energy (points U) v.1 + 3 * ((1 + X) * A) ^ 2 * energy (points U) g.1 +
      3 * B ^ 2 * energy (points U) χ.1 := by
    simp only [energy_int]
    refine (mul_le_mul_of_nonneg_left hI (by positivity)).trans (le_of_eq (by ring))
  refine hE.trans ?_
  have c4 := he g
  have c5 : 0 ≤ 3 * ((1 + X) * A) ^ 2 := by positivity
  rw [hC]
  nlinarith [mul_nonneg c1 c4, mul_nonneg c3 c4]

/-! ### The interpolation -/

variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n} {r : SurveyRun d m Ω} {x : Ω}

omit [MeasurableSpace Ω]

/-- **Finite cost from the complete rays.** -/
theorem finite_of (H : Smp r x) {a : Charges m} (ha : a ∈ r.free x)
    (hR : ∀ i, (r.s x i).atCut = .full → ∀ L ⊆ points d.b.U, IsCompact L → ∃ k, r.pieces x i ∩ L ⊆ r.stages x k i)
    {C : ℝ} (hg : ∀ j, ∃ g : zsSub (d.b.U : Set ℂ), energy (points d.b.U) g.1 ≤ C ∧
      ∀ i, (r.s x i).atCut = .full → ∀ y ∈ r.stages x j i, ∀ᶠ y' in 𝓝 y, g.1 y' = a i) :
    finiteCost d.b.U (r.stages x) a := by
  refine ⟨exists_plate H ha, ?_⟩
  -- the compact pieces, and the cutoff
  let D : Set ℂ := ⋃ i, if (r.s x i).atCut = .full then ∅ else r.pieces x i
  have hD : IsCompact D ∧ D ⊆ points d.b.U := by
    refine ⟨isCompact_iUnion fun i => ?_, iUnion_subset fun i => ?_⟩
    · by_cases hf : (r.s x i).atCut = .full
      · rw [ite_eq_left hf]; exact isCompact_empty
      · rw [ite_eq_right hf, ← stage_cut hf 0]; exact stage_cpt H 0 i
    · by_cases hf : (r.s x i).atCut = .full
      · rw [ite_eq_left hf]; exact empty_subset _
      · rw [ite_eq_right hf]
        by_cases hi : r.active x i
        · rw [← stage_cut hf 0]; exact (stage_geom H hi 0).2.2.2
        · rw [piece_off hi]; exact empty_subset _
  obtain ⟨χ, hχ, -⟩ := N30_3Fin.exists_bump hD.1 isClosed_empty hD.2 (disjoint_empty _)
  -- the complete rays near its support
  have h1 : ∀ i, ∃ k, (r.s x i).atCut = .full → r.pieces x i ∩ tsupport χ.1 ⊆ r.stages x k i := fun i => by
    by_cases hf : (r.s x i).atCut = .full
    · obtain ⟨k, hk⟩ := hR i hf _ χ.2.2.2 χ.2.2.1
      exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun h => absurd h hf⟩
  choose k hk using h1
  set k₀ := Finset.univ.sup k
  obtain ⟨u, hu⟩ := exists_plate H ha k₀
  -- the truncation
  obtain ⟨φ, hφ, ⟨A, hA⟩, ⟨B, hB⟩, hid⟩ := exists_trunc (∑ i, |(a i : ℝ)|)
  have h0 : φ 0 = 0 := hid 0 (by rw [abs_zero]; positivity)
  have hai : ∀ i, φ (a i) = a i := fun i => hid _ (Finset.single_le_sum (f := fun i => |(a i : ℝ)|) (fun i _ => abs_nonneg _) (Finset.mem_univ i))
  have hsup : tsupport (fun z => χ.1 z * u z) ⊆ tsupport χ.1 := closure_mono fun z hz hh => hz (by
    show χ.1 z * u z = 0
    rw [hh, zero_mul])
  let v : zsSub (d.b.U : Set ℂ) := ⟨fun z => χ.1 z * u z, χ.2.1.mul hu.1, χ.2.2.1.mul_right, hsup.trans χ.2.2.2⟩
  obtain ⟨C', hC0, hC⟩ := glue χ v hφ hA hB h0
  refine ⟨C' * (1 + C), ?_⟩
  rintro _ ⟨j, rfl⟩
  obtain ⟨g, hgC, hgv⟩ := hg j
  obtain ⟨G, hG, hGe⟩ := hC g
  have hpl : plateValues d.b.U (r.stages x j) a G.1 := N30_3Fin.plateValues_of G fun i y hy => ?_
  · exact (cost_le hpl).trans (hGe.trans (mul_le_mul_of_nonneg_left (by linarith) hC0))
  by_cases hf : (r.s x i).atCut = .full
  · have h2 := hgv i hf y hy
    by_cases hyχ : y ∈ tsupport χ.1
    · have h3 : y ∈ r.stages x k₀ i :=
        stage_mono H i (Finset.le_sup (Finset.mem_univ i)) (hk i hf ⟨stage_sub j i hy, hyχ⟩)
      filter_upwards [h2, plate_near hu h3] with y' h4 h5
      rw [hG, h4, hai]
      show χ.1 y' * u y' + _ = _
      rw [h5]; ring
    · have h3 : ∀ᶠ y' in 𝓝 y, χ.1 y' = 0 := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hyχ] with y' h4
        exact image_eq_zero_of_notMem_tsupport h4
      filter_upwards [h2, h3] with y' h4 h5
      rw [hG, h4, hai]
      show χ.1 y' * u y' + _ = _
      rw [h5]; ring
  · have h2 : y ∈ D := mem_iUnion.2 ⟨i, by rw [ite_eq_right hf, ← stage_cut hf j]; exact hy⟩
    have h3 : y ∈ r.stages x k₀ i := by rw [stage_cut hf] at hy ⊢; exact hy
    filter_upwards [hχ y h2, plate_near hu h3] with y' h4 h5
    rw [hG]
    show χ.1 y' * u y' + _ = _
    rw [h4, h5]; ring

end IGBlueprint.Lib.N30_5FinCtd
