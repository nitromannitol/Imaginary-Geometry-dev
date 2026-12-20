import IGBlueprint.Lib.N21_3Bil
import IGBlueprint.Lib.N21_3ModeMart

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory Complex
open scoped Real

/-! # Node 21.3: the bracket of a linear mode with the centre (IG.tex (firstS), `d⟨J, N⟩`)

For a mass-zero mode test `bP` and the radial centre test `ψ` (mass `1`), the plane test
`ξ bP + ω ψ` is resonant whenever `ω r ∈ 2πℤ`. Its conditional character is Gaussian with mean
`ξ m_u + ω N_u` (`m` the mode mean, `N` the centre) and variance
`ξ² V_u + 2ξω C_u + ω² P_u`, where `V`, `P` are the plane kernels of `bP`, `ψ` and `C` their
polarised cross term (`condExp_char_joint`; quadratic by `planeVar_lin`).

Differentiating the martingale identity in `ξ` at `0` with the weight
`w_u = charGaussian(ω N_u, ω² P_u)` (`setIntegral_first_eq`) gives, on every record set `A ∈ 𝓡_s`
with bounded data,

  `∫_A w_t (i m_t − ω C_t) = ∫_A w_s (i m_s − ω C_s)`   (`setIntegral_bracket_center`).

With `P_t = P_s − (t − s)` (`greenCov_fixed_sub`) this says that
`e^{iωN_t + ω²t/2}(m_t + iω C_t)` is a martingale for every `ω ∈ (2π/r)ℤ`, i.e. `d⟨m, N⟩ = −dC`;
the rate of `C` is `planeCross_mode_sub_re`/`_im`. -/

namespace IGBlueprint.Lib.N21_3

open IGBlueprint

section Abstract

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem charGaussian_split (ξ ω m c V C P : ℝ) :
    charGaussian (ω * c) (ω ^ 2 * P) *
        Complex.exp ((ξ : ℂ) * (I * m - (ω * C : ℝ)) - ((ξ ^ 2 * V / 2 : ℝ) : ℂ)) =
      charGaussian (ξ * m + ω * c) (ξ ^ 2 * V + 2 * ξ * ω * C + ω ^ 2 * P) := by
  unfold charGaussian
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **The bracket with a second Gaussian direction, abstractly.** If the characters
`Z_ξ = charGaussian(ξ m + ω c, ξ² V + 2ξω C + ω² P)` have equal integrals over `A` at the two
times `1`, `0` for every `ξ`, then with `w = charGaussian(ω c, ω² P)`
`∫_A w₁ (i m₁ − ω C₁) = ∫_A w₀ (i m₀ − ω C₀)`. -/
theorem setIntegral_bracket_of_char [IsFiniteMeasure μ] {A : Set Ω} (hA : MeasurableSet A)
    (ω : ℝ) {m V C P c : Fin 2 → Ω → ℝ} {Z : ℝ → Fin 2 → Ω → ℂ}
    (hZm : ∀ ξ i, AEStronglyMeasurable (Z ξ i) μ)
    (hZ : ∀ ξ i, Z ξ i =ᵐ[μ] fun x =>
      charGaussian (ξ * m i x + ω * c i x) (ξ ^ 2 * V i x + 2 * ξ * ω * C i x + ω ^ 2 * P i x))
    (hmart : ∀ ξ, ∫ x in A, Z ξ 1 x ∂μ = ∫ x in A, Z ξ 0 x ∂μ)
    (hmV : ∀ i, AEStronglyMeasurable (m i) μ ∧ AEStronglyMeasurable (V i) μ)
    {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ i, ∀ x ∈ A, |m i x| ≤ K ∧ |V i x| ≤ K ∧ |C i x| ≤ K ∧ |P i x| ≤ K) :
    ∫ x in A, charGaussian (ω * c 1 x) (ω ^ 2 * P 1 x) * (I * m 1 x - (ω * C 1 x : ℝ)) ∂μ =
      ∫ x in A, charGaussian (ω * c 0 x) (ω ^ 2 * P 0 x) * (I * m 0 x - (ω * C 0 x : ℝ)) ∂μ := by
  set K' := max K (max (|ω| * K) (Real.exp (ω ^ 2 * K / 2))) with hK'
  have hK'0 : 0 ≤ K' := le_max_of_le_left hK
  have hw0 : ∀ i, (fun x => charGaussian (ω * c i x) (ω ^ 2 * P i x)) =ᵐ[μ] Z 0 i := fun i =>
    (hZ 0 i).mono fun x hx => by rw [hx]; ring_nf
  have hwm : ∀ i, AEStronglyMeasurable (fun x => charGaussian (ω * c i x) (ω ^ 2 * P i x)) μ :=
    fun i => (hZm 0 i).congr (hw0 i).symm
  have hlog : ∀ i, (fun x => ω * C i x) =ᵐ[μ] fun x =>
      (-2 * Real.log ‖Z 1 i x‖ - V i x + 2 * Real.log ‖Z 0 i x‖) / 2 := fun i => by
    filter_upwards [hZ 1 i, hZ 0 i] with x h1 h0
    rw [h1, h0, norm_charGaussian_cm, norm_charGaussian_cm, Real.log_exp, Real.log_exp]
    ring
  have hcm : ∀ i, AEStronglyMeasurable (fun x => ω * C i x) μ := fun i => by
    refine AEStronglyMeasurable.congr ?_ (hlog i).symm
    have l1 := (Real.measurable_log.comp_aemeasurable (hZm 1 i).aemeasurable.norm)
    have l0 := (Real.measurable_log.comp_aemeasurable (hZm 0 i).aemeasurable.norm)
    exact (((aemeasurable_const.mul l1).sub (hmV i).2.aemeasurable).add
      (aemeasurable_const.mul l0)).div_const _ |>.aestronglyMeasurable
  have h := setIntegral_first_eq (μ := μ) hA (w := fun i x => charGaussian (ω * c i x)
      (ω ^ 2 * P i x)) (x := m) (v := V) (c := fun i x => ω * C i x) hK'0
    (fun i x hx => by
      obtain ⟨h1, h2, h3, h4⟩ := hb i x hx
      refine ⟨?_, h1.trans (le_max_left _ _), h2.trans (le_max_left _ _), ?_⟩
      · rw [norm_charGaussian_cm]
        refine le_trans ?_ ((le_max_right _ _).trans (le_max_right _ _))
        refine Real.exp_le_exp.2 ?_
        have := (abs_le.1 h4).1
        nlinarith [sq_nonneg ω]
      · rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left h3 (abs_nonneg ω)).trans
          ((le_max_left _ _).trans (le_max_right _ _)))
    (fun i => ⟨hwm i, (hmV i).1, (hmV i).2, hcm i⟩) (fun ξ => ?_)
  · exact h
  have hA' : ∀ i, (fun x => charGaussian (ω * c i x) (ω ^ 2 * P i x) *
      Complex.exp ((ξ : ℂ) * (I * m i x - (ω * C i x : ℝ)) - ((ξ ^ 2 * V i x / 2 : ℝ) : ℂ)))
      =ᵐ[μ] Z ξ i := fun i =>
    (hZ ξ i).mono fun x hx => by rw [hx]; exact charGaussian_split _ _ _ _ _ _ _
  rw [setIntegral_congr_ae hA ((hA' 1).mono fun x hx _ => hx),
    setIntegral_congr_ae hA ((hA' 0).mono fun x hx _ => hx)]
  exact hmart ξ

end Abstract

theorem charGaussian_add_period (a v : ℝ) (j : ℤ) :
    charGaussian (a + 2 * π * j) v = charGaussian a v := by
  unfold charGaussian
  rw [show I * (((a + 2 * π * j : ℝ)) : ℂ) - (v : ℂ) / 2 =
      (I * (a : ℂ) - (v : ℂ) / 2) + (j : ℂ) * (2 * π * I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem integral_lin_test (f g : LQGMetric.TestOn puncPlane) (a b : ℝ) :
    ∫ z, (a • f + b • g) z = a * (∫ z, f z) + b * ∫ z, g z := by
  have hf : Integrable f := f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  have hg : Integrable g := g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hf.const_mul a) (hg.const_mul b)]
  rfl

section Plane

variable {p : Seed} {J : Measure (PlanePair p)} (hJ : PlanePrescription p J) {δ T : ℝ}
  (hδ : δ < QuantumZipper.CA.Koebe.koebeCovConst * Real.exp (-T))
  (bP ψ : LQGMetric.TestOn puncPlane) (hbs : ∀ x, δ < ‖x‖ → bP x = 0) (hbm : ∫ z, bP z = 0)
  (hψ1 : ∫ z, ψ z = 1) (hψs : ∀ x, δ < ‖x‖ → ψ x = 0)
  (hψr : ∀ (c : Circle) (y : ℂ), ψ (c * y) = ψ y)

include hJ hδ hbs hbm hψ1 hψs hψr in
/-- **The joint conditional character of a mode test and the centre test.** -/
theorem condExp_char_joint {u : ℝ} (hu : u ≤ T) {mval : PlanePair p → ℝ}
    (hmode : ∀ᵐ x ∂J, ∀ (M : PlaneField) (n : ℤ),
      Represents M (x.1.outside u) (fun z => x.1.mean p u z + n * p.r) →
        M (planeTest bP) = mval x)
    (ξ ω : ℝ) (hω : ∃ k : ℤ, p.r * ω = 2 * π * k) :
    J[fun x : PlanePair p => x.2.character (planeTest (ξ • bP + ω • ψ)) | recFilt J p.ρ u] =ᵐ[J]
      fun x => charGaussian (ξ * mval x + ω * centerValue x.1 p u)
        (ξ ^ 2 * planeVar x.1 u bP + 2 * ξ * ω * planeCross x.1 u bP ψ +
          ω ^ 2 * planeVar x.1 u ψ) := by
  obtain ⟨k, hk⟩ := hω
  obtain ⟨M, hM, -⟩ := exists_charMart J hJ
  have hres : resonant p.r (planeTest (ξ • bP + ω • ψ)) := ⟨k, by
    rw [mass_planeTest, integral_lin_test, hbm, hψ1, ← hk]; ring⟩
  classical
  let n : PlanePair p → ℤ := fun x => if h : ∃ n : ℤ, Represents (M u x) (x.1.outside u)
    (fun z => x.1.mean p u z + n * p.r) then h.choose else 0
  filter_upwards [(hM u).2.2.2 _ hres, (hM u).1, hJ.2.2.1, hmode] with x hx hxM he hmx
  rw [hx]
  have hn : Represents (M u x) (x.1.outside u) (fun z => x.1.mean p u z + n x * p.r) := by
    simp only [n, dif_pos hxM.2]
    exact hxM.2.choose_spec
  have hB := closedBall_subset_of_le he hδ hu
  have hMφ : M u x (planeTest (ξ • bP + ω • ψ)) =
      ξ * mval x + ω * (centerValue x.1 p u + n x * p.r) := by
    rw [planeTest_lin, map_add, map_smul, map_smul, hmx _ _ hn,
      apply_fixed (reciprocalDisk_inv he u) p hB ψ hψs hψr hn, hψ1, mul_one]
    rfl
  have hsupp : ∀ {h : LQGMetric.TestOn puncPlane}, (∀ x, δ < ‖x‖ → h x = 0) →
      tsupport h ⊆ recipChart (x.1.inv u) '' ball 0 1 := fun hh =>
    (tsupport_subset_closedBall (z := 0) fun y hy => hh y (by rwa [sub_zero] at hy)).trans hB
  have hV := planeVar_lin (reciprocalDisk_inv he u) (isClosed_trace_of_admissible he u) bP ψ
    (hsupp hbs) (hsupp hψs) ξ ω
  unfold planeVar at hV
  rw [hMφ, hV]
  have e : ξ * mval x + ω * (centerValue x.1 p u + n x * p.r) =
      (ξ * mval x + ω * centerValue x.1 p u) + 2 * π * ((n x * k : ℤ) : ℝ) := by
    push_cast; linear_combination (n x : ℝ) * hk
  rw [e, charGaussian_add_period]
  rfl

include hJ hδ hbs hbm hψ1 hψs hψr in
/-- **The bracket of a mode mean with the centre** (IG.tex (firstS), `d⟨J, N⟩`): for every
`ω ∈ (2π/r)ℤ`, `s ≤ t ≤ T` and record set `A ∈ 𝓡_s` with bounded data,
`∫_A w_t (i m_t − ω C_t) = ∫_A w_s (i m_s − ω C_s)` with `w_u = charGaussian(ω N_u, ω² P_u)`. -/
theorem setIntegral_bracket_center {mval : ℝ → PlanePair p → ℝ}
    (hmode : ∀ u, u ≤ T → ∀ᵐ x ∂J, ∀ (M : PlaneField) (n : ℤ),
      Represents M (x.1.outside u) (fun z => x.1.mean p u z + n * p.r) →
        M (planeTest bP) = mval u x)
    (ω : ℝ) (hω : ∃ k : ℤ, p.r * ω = 2 * π * k) {s t : ℝ} (hst : s ≤ t) (htT : t ≤ T)
    {A : Set (PlanePair p)} (hA : MeasurableSet[recFilt J p.ρ s] A) {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ u, (u = s ∨ u = t) → ∀ x ∈ A, |mval u x| ≤ K ∧ |planeVar x.1 u bP| ≤ K ∧
      |planeCross x.1 u bP ψ| ≤ K ∧ |planeVar x.1 u ψ| ≤ K) :
    ∫ x in A, charGaussian (ω * centerValue x.1 p t) (ω ^ 2 * planeVar x.1 t ψ) *
        (I * mval t x - (ω * planeCross x.1 t bP ψ : ℝ)) ∂J =
      ∫ x in A, charGaussian (ω * centerValue x.1 p s) (ω ^ 2 * planeVar x.1 s ψ) *
        (I * mval s x - (ω * planeCross x.1 s bP ψ : ℝ)) ∂J := by
  have : IsProbabilityMeasure J := hJ.1
  obtain ⟨_, _, hmart⟩ := exists_charMart J hJ
  have hA' : MeasurableSet A := (recFilt J p.ρ).le s A hA
  let τ : Fin 2 → ℝ := ![s, t]
  have hτ : ∀ i, τ i = s ∨ τ i = t := fun i => by
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hτT : ∀ i, τ i ≤ T := fun i => (hτ i).elim (fun h => h ▸ hst.trans htT) (fun h => h ▸ htT)
  have hjoint := fun ξ ω' hω' i => condExp_char_joint hJ hδ bP ψ hbs hbm hψ1 hψs hψr (hτT i)
    (hmode (τ i) (hτT i)) ξ ω' hω'
  have hcm : ∀ (ξ ω' : ℝ) (i : Fin 2), AEStronglyMeasurable (J[fun x : PlanePair p =>
      x.2.character (planeTest (ξ • bP + ω' • ψ)) | recFilt J p.ρ (τ i)]) J := fun _ _ i =>
    stronglyMeasurable_condExp.aestronglyMeasurable.mono ((recFilt J p.ρ).le (τ i))
  have hmV : ∀ i, AEStronglyMeasurable (mval (τ i)) J ∧
      AEStronglyMeasurable (fun x => planeVar x.1 (τ i) bP) J := fun i =>
    aestronglyMeasurable_of_charGaussian fun ξ => (hcm ξ 0 i).congr
      ((hjoint ξ 0 ⟨0, by simp⟩ i).mono fun x hx => by rw [hx]; ring_nf)
  have h := setIntegral_bracket_of_char (μ := J) hA' ω (m := fun i => mval (τ i))
    (V := fun i x => planeVar x.1 (τ i) bP) (C := fun i x => planeCross x.1 (τ i) bP ψ)
    (P := fun i x => planeVar x.1 (τ i) ψ) (c := fun i x => centerValue x.1 p (τ i))
    (Z := fun ξ i => J[fun x : PlanePair p => x.2.character (planeTest (ξ • bP + ω • ψ)) |
      recFilt J p.ρ (τ i)])
    (fun ξ i => hcm ξ ω i) (fun ξ i => hjoint ξ ω hω i)
    (fun ξ => ((hmart _ ⟨hω.choose, by
      rw [mass_planeTest, integral_lin_test, hbm, hψ1, ← hω.choose_spec]; ring⟩).1.setIntegral_eq
        hst hA).symm) hmV hK (fun i x hx => hb (τ i) (hτ i) x hx)
  exact h

end Plane

section Modes

variable {p : Seed} {J : Measure (PlanePair p)} (hJ : PlanePrescription p J) {δ T : ℝ}
  (hδ0 : 0 ≤ δ) (hδ : δ < QuantumZipper.CA.Koebe.koebeCovConst * Real.exp (-T))
  {a : ℂ → ℝ} (hac : Continuous a) (hsupp : ∀ x, δ < ‖x‖ → a x = 0)
  (hrad : ∀ (c : Circle) (y : ℂ), a (c * y) = a y)
  (ψ : LQGMetric.TestOn puncPlane) (hψ1 : ∫ z, ψ z = 1) (hψs : ∀ x, δ < ‖x‖ → ψ x = 0)
  (hψr : ∀ (c : Circle) (y : ℂ), ψ (c * y) = ψ y)

include hJ hδ0 hδ hac hsupp hrad hψ1 hψs hψr in
/-- **The bracket of the cosine mode with the centre.** -/
theorem setIntegral_bracket_center_re (bP : LQGMetric.TestOn puncPlane)
    (hb : ∀ z, bP z = a z * z.re) (ω : ℝ) (hω : ∃ k : ℤ, p.r * ω = 2 * π * k) {s t : ℝ}
    (hst : s ≤ t) (htT : t ≤ T) {A : Set (PlanePair p)} (hA : MeasurableSet[recFilt J p.ρ s] A)
    {K : ℝ} (hK : 0 ≤ K)
    (hbd : ∀ u, (u = s ∨ u = t) → ∀ x ∈ A, |modeRe p a u x| ≤ K ∧ |planeVar x.1 u bP| ≤ K ∧
      |planeCross x.1 u bP ψ| ≤ K ∧ |planeVar x.1 u ψ| ≤ K) :
    ∫ x in A, charGaussian (ω * centerValue x.1 p t) (ω ^ 2 * planeVar x.1 t ψ) *
        (I * modeRe p a t x - (ω * planeCross x.1 t bP ψ : ℝ)) ∂J =
      ∫ x in A, charGaussian (ω * centerValue x.1 p s) (ω ^ 2 * planeVar x.1 s ψ) *
        (I * modeRe p a s x - (ω * planeCross x.1 s bP ψ : ℝ)) ∂J := by
  have hbs : ∀ x, δ < ‖x‖ → bP x = 0 := fun x hx => by rw [hb, hsupp x hx, zero_mul]
  have hbm : ∫ z, bP z = 0 := (mass_planeTest bP).symm.trans (mass_planeTest_re hrad bP hb)
  refine setIntegral_bracket_center hJ hδ bP ψ hbs hbm hψ1 hψs hψr (fun u hu => ?_) ω hω hst
    htT hA hK hbd
  filter_upwards [hJ.2.2.1] with x he M n hM
  exact apply_fixed_re (reciprocalDisk_inv he u) p hδ0 (closedBall_subset_of_le he hδ hu) hac
    hsupp hrad bP hb hM

include hJ hδ0 hδ hac hsupp hrad hψ1 hψs hψr in
/-- **The bracket of the sine mode with the centre.** -/
theorem setIntegral_bracket_center_im (bP : LQGMetric.TestOn puncPlane)
    (hb : ∀ z, bP z = a z * z.im) (ω : ℝ) (hω : ∃ k : ℤ, p.r * ω = 2 * π * k) {s t : ℝ}
    (hst : s ≤ t) (htT : t ≤ T) {A : Set (PlanePair p)} (hA : MeasurableSet[recFilt J p.ρ s] A)
    {K : ℝ} (hK : 0 ≤ K)
    (hbd : ∀ u, (u = s ∨ u = t) → ∀ x ∈ A, |modeIm p a u x| ≤ K ∧ |planeVar x.1 u bP| ≤ K ∧
      |planeCross x.1 u bP ψ| ≤ K ∧ |planeVar x.1 u ψ| ≤ K) :
    ∫ x in A, charGaussian (ω * centerValue x.1 p t) (ω ^ 2 * planeVar x.1 t ψ) *
        (I * modeIm p a t x - (ω * planeCross x.1 t bP ψ : ℝ)) ∂J =
      ∫ x in A, charGaussian (ω * centerValue x.1 p s) (ω ^ 2 * planeVar x.1 s ψ) *
        (I * modeIm p a s x - (ω * planeCross x.1 s bP ψ : ℝ)) ∂J := by
  have hbs : ∀ x, δ < ‖x‖ → bP x = 0 := fun x hx => by rw [hb, hsupp x hx, zero_mul]
  have hbm : ∫ z, bP z = 0 := (mass_planeTest bP).symm.trans (mass_planeTest_im hrad bP hb)
  refine setIntegral_bracket_center hJ hδ bP ψ hbs hbm hψ1 hψs hψr (fun u hu => ?_) ω hω hst
    htT hA hK hbd
  filter_upwards [hJ.2.2.1] with x he M n hM
  exact apply_fixed_im (reciprocalDisk_inv he u) p hδ0 (closedBall_subset_of_le he hδ hu) hac
    hsupp hrad bP hb hM

end Modes

/-- **The centre variance decreases at unit rate**: `P_t = P_s − (t − s)`, so the weight of
`setIntegral_bracket_center` is `w_t = e^{iωN_t + ω²(t−s)/2} e^{−ω² P_s/2}`. -/
theorem planeVar_center_sub {e : PlaneRay} (he : e.admissible) {s t δ T : ℝ} (hst : s ≤ t)
    (hδ0 : 0 ≤ δ) (hδ : δ < QuantumZipper.CA.Koebe.koebeCovConst * Real.exp (-T)) (htT : t ≤ T)
    (ψ : LQGMetric.TestOn puncPlane) (hψ0 : ∀ x, 0 ≤ ψ x) (hψ1 : ∫ z, ψ z = 1)
    (hψs : ∀ x, δ < ‖x‖ → ψ x = 0) (hψr : ∀ (c : Circle) (y : ℂ), ψ (c * y) = ψ y) :
    planeVar e t ψ = planeVar e s ψ - (t - s) := by
  have h := greenCov_fixed_sub (reciprocalDisk_inv he s) (reciprocalDisk_inv he t) hst
    (isClosed_trace_of_admissible he s) (isClosed_trace_of_admissible he t) ψ hψ0 hδ0
    (closedBall_subset_of_le he hδ htT) hψs hψr
  rw [hψ1] at h
  unfold planeVar
  linarith

end IGBlueprint.Lib.N21_3
