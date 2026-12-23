import IGBlueprint.Lib.N39_4FinRpr
import IGBlueprint.Lib.N39_3FinShift

/-!
# Node 39.4: the harmonic part in one ring

`one_ring`: if the coefficients of the harmonic part in the ring are square summable, then the cut deviation of the harmonic part extends to a function on the
whole ring with a dual bound. `one_dual`: a multiple of the period may be subtracted instead of the mean.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Real RealInnerProductSpace

namespace IGBlueprint.Lib.N39_4Fin

open IGBlueprint IGBlueprint.Lib LQGMetric LQGMetric.MarkovHarm LQGMetric.MarkovZB LQGMetric.MarkovExt QuantumZipper QuantumZipper.K3
open IGBlueprint.Lib.N39_3Fin

variable {U W : Window}

theorem iso_lin (hA : ZBAdmissible U) (hne : (points U).Nonempty) (X Y : EH U) (c : ℝ) :
    ∀ᵐ h ∂gffLaw U 0, Iso hA hne (X - c • Y) h = Iso hA hne X h - c * Iso hA hne Y h := by
  rw [map_sub, map_smul]
  filter_upwards [Lp.coeFn_sub (Iso hA hne X) (c • Iso hA hne Y), Lp.coeFn_smul c (Iso hA hne Y)] with h e1 e2
  rw [e1, Pi.sub_apply, e2, Pi.smul_apply, smul_eq_mul]

namespace Cut

variable {V A : RingDomain} (C : Cut V A) {x : ℂ} {r : ℝ}

/-- The operator from the ring to the harmonic vectors. -/
def Sop (hW : W ≤ U) (T : EH U →L[ℝ] EH (A.atScale x r)) : EH (A.atScale x r) →L[ℝ] EH U :=
  ((sub hW)ᗮ.starProjection).comp (ContinuousLinearMap.adjoint T)

/-- The cut test. -/
def cutT (x : ℂ) (r : ℝ) {D : Window} (θ : Test D) : Test D :=
  ⟨fun z => C.at' x r z * θ z, (C.at_smooth x r).mul θ.contDiff, θ.hasCompactSupport.mul_left,
    (tsupport_mul_subset_right (f := C.at' x r) (g := θ)).trans θ.tsupport_subset⟩

/-- The variable of a test in the part of `U` in the ring. -/
theorem one_key (hU : Bornology.IsBounded (points U)) (hne : (points U).Nonempty) (hW : W ≤ U) (hr : 0 < r)
    (hOb : Bornology.IsBounded (points (A.atScale x r))) (hOne : (points (A.atScale x r)).Nonempty) {D : Window} (hDO : D ≤ A.atScale x r)
    (hDW : D ≤ W) {T : EH U →L[ℝ] EH (A.atScale x r)} (hT : C.IsDev hr T) {v : EH U}
    (hv : ∀ u : zsSub (U : Set ℂ), ⟪v, gradLin U u⟫ = C.mn x r u.1) {K : Fld U → Fld W}
    (har : ∀ φ : Test W, (fun h => K h φ) =ᵐ[gffLaw U 0] Iso (adm_bdd hU) hne ((sub hW)ᗮ.starProjection (rz (asTest U φ)))) (θ : Test D) :
    ∀ᵐ h ∂gffLaw U 0, Iso (adm_bdd hU) hne (Sop hW T (rz (asTest (A.atScale x r) θ))) h =
      K h (asTest W (C.cutT x r θ)) - (∫ z, C.at' x r z * θ z) * Iso (adm_bdd hU) hne ((sub hW)ᗮ.starProjection v) h := by
  have hφU : ∀ z, asTest U (asTest W (C.cutT x r θ) : Test W) z = C.at' x r z * θ z := fun z => (as_val hW _ z).trans (as_val hDW (C.cutT x r θ) z)
  have hθO : ∀ z, asTest (A.atScale x r) θ z = θ z := fun z => as_val hDO θ z
  have h1 := C.adj_test hU hne hr hOb hOne hT hv (asTest (A.atScale x r) θ) (asTest U (asTest W (C.cutT x r θ) : Test W)) fun z => by rw [hφU, hθO]
  have h0 : ∫ z, C.at' x r z * asTest (A.atScale x r) θ z = ∫ z, C.at' x r z * θ z := integral_congr_ae (.of_forall fun z => congrArg (C.at' x r z * ·) (hθO z))
  rw [h0] at h1
  have h2 : Sop hW T (rz (asTest (A.atScale x r) θ)) = (sub hW)ᗮ.starProjection (rz (asTest U (asTest W (C.cutT x r θ) : Test W))) -
      (∫ z, C.at' x r z * θ z) • (sub hW)ᗮ.starProjection v :=
    (congrArg (sub hW)ᗮ.starProjection h1).trans ((map_sub _ _ _).trans (congrArg _ (map_smul _ _ _)))
  filter_upwards [iso_lin (adm_bdd hU) hne ((sub hW)ᗮ.starProjection (rz (asTest U (asTest W (C.cutT x r θ) : Test W)))) ((sub hW)ᗮ.starProjection v)
    (∫ z, C.at' x r z * θ z), har (asTest W (C.cutT x r θ))] with h e1 e2
  rw [h2, e1, e2]

/-- The function of a vector which is known on the tests of the family. -/
theorem one_fun (hOb : Bornology.IsBounded (points (A.atScale x r))) (hOne : (points (A.atScale x r)).Nonempty) {D : Window} (hDO : D ≤ A.atScale x r)
    (hDW : D ≤ W) {k : Fld W} {g : ℂ → ℝ} (hg : ContinuousOn g (points W)) (hgK : ∀ φ : Test W, k φ = ∫ z, g z * φ z) {l m₀ : ℝ}
    {ζ : EH (A.atScale x r)} (hζn : ‖ζ‖ ^ 2 ≤ l)
    (h : ∀ i : InteractingSLE.Sobolev.TestIdx D, ⟪ζ, rz (asTest (A.atScale x r) (InteractingSLE.Sobolev.testFam i : Test D))⟫ =
      k (asTest W (C.cutT x r (InteractingSLE.Sobolev.testFam i : Test D))) - (∫ z, C.at' x r z * (InteractingSLE.Sobolev.testFam i : Test D) z) * m₀) :
    ∃ w : ℂ → ℝ, MemLp w 2 ∧ (∀ φ : Test (A.atScale x r), (∫ z, w z * φ z) ^ 2 ≤ l * greenCov (points (A.atScale x r)) φ φ) ∧
      ∀ᵐ y, y ∈ points D → w y = C.at' x r y * (g y - m₀) := by
  have hχ := C.at_smooth x r
  obtain ⟨w, hw, hwφ⟩ := vec_fun hOb hOne ζ
  refine ⟨w, hw, fun φ => ?_, ?_⟩
  · rw [hwφ, cov_eq (adm_bdd hOb), real_inner_self_eq_norm_sq]
    have h3 := abs_real_inner_le_norm ζ (rz φ)
    calc ⟪ζ, rz φ⟫ ^ 2 = |⟪ζ, rz φ⟫| ^ 2 := (sq_abs _).symm
      _ ≤ (‖ζ‖ * ‖rz φ‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
      _ = ‖ζ‖ ^ 2 * ‖rz φ‖ ^ 2 := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hζn (sq_nonneg _)
  · have hgD : ContinuousOn (fun y => C.at' x r y * (g y - m₀)) (points D) :=
      hχ.continuous.continuousOn.mul ((hg.mono hDW).sub continuousOn_const)
    have l1 : LocallyIntegrableOn w (points D) := (hw.locallyIntegrable (by norm_num)).locallyIntegrableOn _
    have l2 := hgD.locallyIntegrableOn (μ := volume) D.isOpen.measurableSet
    have h3 : ∀ᵐ y, y ∈ points D → w y - C.at' x r y * (g y - m₀) = 0 := by
      refine ae_of_fam (l1.sub l2) fun i => ?_
      have hi := h i
      set θ : Test D := InteractingSLE.Sobolev.testFam i with hθ
      have e1 : ∫ z, w z * θ z = k (asTest W (C.cutT x r θ)) - (∫ z, C.at' x r z * θ z) * m₀ := by
        rw [← hi, ← hwφ]
        exact integral_congr_ae (.of_forall fun z => by change w z * θ z = w z * asTest (A.atScale x r) θ z; rw [as_val hDO])
      have i1 : Integrable fun z => w z * θ z := hw.integrable_mul (θ.continuous.memLp_of_hasCompactSupport θ.hasCompactSupport (p := 2))
      have i2 : Integrable fun z => C.at' x r z * (g z - m₀) * θ z := N25_2.integrable_mul_test hgD θ
      have i3 : Integrable fun z => g z * asTest W (C.cutT x r θ) z := N25_2.integrable_mul_test hg _
      have i4 : Integrable fun z => m₀ * (C.at' x r z * θ z) :=
        ((hχ.continuous.mul θ.continuous).integrable_of_hasCompactSupport θ.hasCompactSupport.mul_left).const_mul _
      have e2 : ∫ z, C.at' x r z * (g z - m₀) * θ z = k (asTest W (C.cutT x r θ)) - (∫ z, C.at' x r z * θ z) * m₀ := by
        rw [hgK, mul_comm (∫ z, _) m₀, ← integral_const_mul, ← integral_sub i3 i4]
        refine integral_congr_ae (.of_forall fun z => ?_)
        change _ = g z * asTest W (C.cutT x r θ) z - m₀ * (C.at' x r z * θ z)
        rw [as_val hDW]
        change _ = g z * (C.at' x r z * θ z) - _
        ring
      have e3 : ∫ z, (w z * θ z - C.at' x r z * (g z - m₀) * θ z) = 0 := by rw [integral_sub i1 i2, e1, e2, sub_self]
      refine Eq.trans (integral_congr_ae (.of_forall fun z => ?_)) e3
      exact sub_mul _ _ _
    filter_upwards [h3] with y hy hyD
    exact sub_eq_zero.1 (hy hyD)

theorem one_ring (hU : Bornology.IsBounded (points U)) (hne : (points U).Nonempty) (hW : W ≤ U) (hr : 0 < r)
    (hOb : Bornology.IsBounded (points (A.atScale x r))) (hOne : (points (A.atScale x r)).Nonempty)
    {D : Window} (hDO : D ≤ A.atScale x r) (hDW : D ≤ W) {T : EH U →L[ℝ] EH (A.atScale x r)} (hT : C.IsDev hr T) {v : EH U}
    (hv : ∀ u : zsSub (U : Set ℂ), ⟪v, gradLin U u⟫ = C.mn x r u.1) {K : Fld U → Fld W}
    (har : ∀ φ : Test W, (fun h => K h φ) =ᵐ[gffLaw U 0] Iso (adm_bdd hU) hne ((sub hW)ᗮ.starProjection (rz (asTest U φ))))
    {ι : Type} [Countable ι] (b : HilbertBasis ι ℝ (EH (A.atScale x r))) :
    ∀ᵐ h ∂gffLaw U 0, ∀ l : ℝ, 0 ≤ l → ∑' i, ENNReal.ofReal (Iso (adm_bdd hU) hne (Sop hW T (b i)) h ^ 2) ≤ ENNReal.ofReal l →
      ∀ g : ℂ → ℝ, ContinuousOn g (points W) → (∀ φ : Test W, K h φ = ∫ z, g z * φ z) →
        ∃ (w : ℂ → ℝ) (m₀ : ℝ), MemLp w 2 ∧ (∀ φ : Test (A.atScale x r), (∫ z, w z * φ z) ^ 2 ≤ l * greenCov (points (A.atScale x r)) φ φ) ∧
          ∀ᵐ y, y ∈ points D → w y = C.at' x r y * (g y - m₀) := by
  have h1 := ae_all_iff.2 fun i : InteractingSLE.Sobolev.TestIdx D =>
    iso_series (adm_bdd hU) hne b (Sop hW T) (rz (asTest (A.atScale x r) (InteractingSLE.Sobolev.testFam i : Test D)))
  have h2 := ae_all_iff.2 fun i : InteractingSLE.Sobolev.TestIdx D => C.one_key hU hne hW hr hOb hOne hDO hDW hT hv har (InteractingSLE.Sobolev.testFam i)
  filter_upwards [h1, h2] with h h1 h2 l hl hsum g hg hgK
  obtain ⟨ζ, hζ, hζn⟩ := sum_vec b _ hl hsum
  obtain ⟨w, hw⟩ := C.one_fun hOb hOne hDO hDW hg hgK hζn fun i => (h1 i ζ hζ).symm.trans (h2 i)
  exact ⟨w, _, hw⟩

/-- The dual norm of the cut function. -/
def c₅ : ℝ := (2 * π)⁻¹ * (C.B ^ 2 * (π * C.b ^ 2))

/-- **A dual bound after a period shift.** -/
theorem one_dual (hr : 0 < r) (hOb : Bornology.IsBounded (points (A.atScale x r))) (hOne : (points (A.atScale x r)).Nonempty)
    {τ l : ℝ} (hτ : 0 < τ) {w g : ℂ → ℝ} {m₀ : ℝ} (hw : MemLp w 2)
    (hd : ∀ φ : Test (A.atScale x r), (∫ z, w z * φ z) ^ 2 ≤ l * greenCov (points (A.atScale x r)) φ φ)
    (hg : ∀ᵐ y, y ∈ points (A.atScale x r ⊓ U) → w y = C.at' x r y * (g y - m₀)) :
    ∃ (f : ℂ → ℝ) (n : ℤ), Dual (A.atScale x r) f √(2 * l + 2 * τ ^ 2 * C.c₅) ∧
      ∀ᵐ y, y ∈ points (V.atScale x r ⊓ U) → y ∈ points (A.atScale x r ⊓ U) → g y = f y + n * τ := by
  have hAO := adm_bdd hOb
  have hχ := C.at_smooth x r
  have hχz : C.at' x r ∈ zeroSpace (A.atScale x r : Set ℂ) := ⟨hχ, C.at_compact hr, C.at_tsupport hr⟩
  have hc5 : 0 ≤ C.c₅ := by unfold c₅; positivity
  have h1 : ∀ φ : Test (A.atScale x r), (∫ z, C.at' x r z * φ z) ^ 2 ≤ C.c₅ * greenCov (points (A.atScale x r)) φ φ := by
    intro φ
    rw [cov_eq hAO, real_inner_self_eq_norm_sq, ← rz_inner hAO hOne φ ⟨_, hχz⟩, ← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2).trans ?_
    rw [mul_pow, mul_comm, lin_norm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (C.at_energy hr) (by positivity)) (sq_nonneg _)
  set n := round (m₀ / τ) with hn
  set k := m₀ - n * τ with hk
  have hkτ : k ^ 2 ≤ τ ^ 2 := by
    have h2 := abs_sub_round (m₀ / τ)
    have h3 : k = (m₀ / τ - round (m₀ / τ)) * τ := by rw [hk, hn]; field_simp
    rw [h3, mul_pow]
    refine mul_le_of_le_one_left (sq_nonneg _) ?_
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (h2.trans (by norm_num))
  have hχL : MemLp (C.at' x r) 2 := hχ.continuous.memLp_of_hasCompactSupport (C.at_compact hr)
  refine ⟨fun y => w y + k * C.at' x r y, n, ⟨?_, fun φ => ?_⟩, ?_⟩
  · exact ((hw.add (hχL.const_mul k)).locallyIntegrable (by norm_num)).locallyIntegrableOn _
  · have hφ : MemLp φ 2 := φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport
    have i1 : Integrable fun z => w z * φ z := hw.integrable_mul hφ
    have i2 : Integrable fun z => k * (C.at' x r z * φ z) := (hχL.integrable_mul hφ).const_mul k
    have e : ∫ z, (w z + k * C.at' x r z) * φ z = (∫ z, w z * φ z) + k * ∫ z, C.at' x r z * φ z := by
      rw [← integral_const_mul, ← integral_add i1 i2]
      exact integral_congr_ae (.of_forall fun z => by change (w z + k * C.at' x r z) * φ z = w z * φ z + k * (C.at' x r z * φ z); ring)
    have h2 := hd φ
    have h3 := h1 φ
    have h5 : 0 ≤ greenCov (points (A.atScale x r)) φ φ := by rw [cov_eq hAO, real_inner_self_eq_norm_sq]; positivity
    have h6 : (k * ∫ z, C.at' x r z * φ z) ^ 2 ≤ τ ^ 2 * (C.c₅ * greenCov (points (A.atScale x r)) φ φ) := by
      rw [mul_pow]; exact mul_le_mul hkτ h3 (sq_nonneg _) (sq_nonneg _)
    change (∫ z, (w z + k * C.at' x r z) * φ z) ^ 2 ≤ _
    have h7 : (∫ z, (w z + k * C.at' x r z) * φ z) ^ 2 ≤ (2 * l + 2 * τ ^ 2 * C.c₅) * greenCov (points (A.atScale x r)) φ φ := by
      rw [e]
      nlinarith [sq_nonneg ((∫ z, w z * φ z) - k * ∫ z, C.at' x r z * φ z)]
    rcases le_or_gt 0 (2 * l + 2 * τ ^ 2 * C.c₅) with h8 | h8
    · rwa [Real.sq_sqrt h8]
    · rw [Real.sqrt_eq_zero_of_nonpos h8.le, zero_pow two_ne_zero, zero_mul]
      exact h7.trans (mul_nonpos_of_nonpos_of_nonneg h8.le h5)
  · filter_upwards [hg] with y hy hyV hyA
    have h2 : C.at' x r y = 1 := by
      refine C.one _ (N39_2Fin.mem_base.2 ?_)
      have h3 : y ∈ {z : ℂ | ‖z - x‖ ∈ Ioo (r * V.lo) (r * V.hi)} := interior_subset hyV.1
      rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div, lt_div_iff₀ hr, div_lt_iff₀ hr, mul_comm V.lo, mul_comm V.hi]
      exact h3
    change g y = w y + k * C.at' x r y + n * τ
    rw [hy hyA, h2, hk]; ring

end Cut

end IGBlueprint.Lib.N39_4Fin
