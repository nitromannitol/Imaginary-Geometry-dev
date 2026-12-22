import IGBlueprint.Lib.N11_3FinClsB
import IGBlueprint.Lib.N11_3FinCtgC
import IGBlueprint.Lib.N11_3FinVer

/-! # Node 11.3: two experiments which agree near the gates have close laws of the records

`bounded`: the two laws of a valid comparison are comparable, from node 11.1. `tight`: they are close if the two charts agree
in a long band around the gates. The density `D` of the initial laws is almost one off a small set, which is
small also given the record by `contig`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N11_3Fin

open IGBlueprint
open IGBlueprint.Lib.N11_1FinAff
open IGBlueprint.Lib.N11_1FinDefs (Row obs initial measurable_obs)
open IGBlueprint.Lib.N11_1Rep (Law whole all finite_records joint_eq)

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

/-- The density is almost one off a small set. -/
theorem small_set {Z Z' : Measure Y} [IsProbabilityMeasure Z] [IsProbabilityMeasure Z'] {D : Y → ℝ≥0∞} (hD : Pos D)
    (h : Z' = Z.withDensity D) {η θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (ha : 1 - η ≤ af Z Z') :
    Z {y | D y < ENNReal.ofReal (1 - θ)} ≤ ENNReal.ofReal (8 * η / θ ^ 2) := by
  set E := {y | D y < ENNReal.ofReal (1 - θ)} with hE
  have hEm : MeasurableSet E := measurableSet_lt hD.1 measurable_const
  set t : ℝ := 1 - θ / 2 with ht
  have ht0 : 0 < t := by linarith
  classical
  set f : Y → ℝ≥0∞ := fun y => if y ∈ E then ENNReal.ofReal t else 1 with hf
  have hfp : Pos f := by
    refine ⟨Measurable.ite hEm measurable_const measurable_const, fun y => ?_⟩
    simp only [hf]
    split_ifs
    · exact ⟨(ENNReal.ofReal_pos.2 ht0).ne', ENNReal.ofReal_ne_top⟩
    · exact ⟨one_ne_zero, ENNReal.one_ne_top⟩
  have h1 := aff_le (P := Z) (Q := Z') hfp
  have key : ∀ (μ : Measure Y) [IsProbabilityMeasure μ] (a : ℝ≥0∞), ∫⁻ y, (if y ∈ E then a else 1) ∂μ = a * μ E + μ Eᶜ := by
    intro μ _ a
    rw [← lintegral_add_compl _ hEm, setLIntegral_congr_fun hEm (g := fun _ => a) (fun y hy => by simp only; rw [ite_eq_left hy]),
      setLIntegral_congr_fun hEm.compl (g := fun _ => 1) (fun y hy => by simp only; rw [ite_eq_right hy]), setLIntegral_const,
      setLIntegral_const, one_mul]
  have h2 : (fun y => (f y)⁻¹) = fun y => if y ∈ E then (ENNReal.ofReal t)⁻¹ else 1 := by
    funext y; simp only [hf]; split_ifs <;> simp
  rw [key Z, h2, key Z'] at h1
  have h3 : Z' E ≤ ENNReal.ofReal (1 - θ) * Z E := by
    rw [h, withDensity_apply _ hEm, ← setLIntegral_const]
    exact setLIntegral_mono measurable_const fun y hy => le_of_lt hy
  set z := Z.real E with hz
  set z' := Z'.real E with hz'
  have e1 : Z E = ENNReal.ofReal z := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have e2 : Z' E = ENNReal.ofReal z' := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have e1' : Z Eᶜ = ENNReal.ofReal (1 - z) := by
    rw [← probReal_compl_eq_one_sub hEm]; exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have e2' : Z' Eᶜ = ENNReal.ofReal (1 - z') := by
    rw [← probReal_compl_eq_one_sub hEm]; exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have z0 : 0 ≤ z := measureReal_nonneg
  have z0' : 0 ≤ z' := measureReal_nonneg
  have z1 : z ≤ 1 := measureReal_le_one
  have z1' : z' ≤ 1 := measureReal_le_one
  have h4 : z' ≤ (1 - θ) * z := by
    rw [e1, e2, ← ENNReal.ofReal_mul (by linarith)] at h3
    exact (ENNReal.ofReal_le_ofReal_iff (by apply mul_nonneg <;> linarith)).1 h3
  have hti : 0 ≤ t⁻¹ * z' := by positivity
  rw [e1, e2, e1', e2', ← ENNReal.ofReal_inv_of_pos ht0, ← ENNReal.ofReal_mul ht0.le, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by linarith), ← ENNReal.ofReal_add hti (by linarith),
    ← ENNReal.ofReal_add (by nlinarith) (by linarith), show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
    ← ENNReal.ofReal_div_of_pos two_pos] at h1
  have h5 : af Z Z' ≤ (t * z + (1 - z) + (t⁻¹ * z' + (1 - z'))) / 2 :=
    ENNReal.toReal_le_of_le_ofReal (by apply div_nonneg <;> nlinarith) h1
  rw [e1]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [le_div_iff₀ (by positivity)]
  have h6 : (t⁻¹ - 1) * z' ≤ (t⁻¹ - 1) * ((1 - θ) * z) :=
    mul_le_mul_of_nonneg_left h4 (by rw [sub_nonneg]; exact (one_le_inv₀ ht0).2 (by linarith))
  have h7 : (t - 1) + (t⁻¹ - 1) * (1 - θ) ≤ -(θ ^ 2 / 4) := by
    have h8 : t⁻¹ * t = 1 := inv_mul_cancel₀ ht0.ne'
    have h9 : 1 ≤ t⁻¹ := (one_le_inv₀ ht0).2 (by linarith)
    have h10 : t⁻¹ - 1 = t⁻¹ * (θ / 2) := by
      have : t⁻¹ * (1 - θ / 2) = 1 := h8
      linarith
    have h11 : (t - 1) + (t⁻¹ - 1) * (1 - θ) = -(θ ^ 2 / 4) * t⁻¹ := by
      rw [h10]
      have : 1 - θ = 2 * t - 1 := by rw [ht]; ring
      rw [this, show θ = 2 * (1 - t) by rw [ht]; ring]
      field_simp
      ring
    rw [h11]
    nlinarith [sq_nonneg θ]
  nlinarith

/-- **One side of the comparison of the records.** -/
theorem one_side {Z Z' : Measure Y} [IsProbabilityMeasure Z] [IsProbabilityMeasure Z'] {D : Y → ℝ≥0∞} (hD : Pos D)
    (h : Z' = Z.withDensity D) {η θ c L K₀ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (ha : 1 - η ≤ af Z Z') (hL : 0 < L)
    (hK : 0 < K₀) (hη : 0 ≤ η) (hc : 0 ≤ c) (hsm : c / L + Real.exp L / K₀ + K₀ * (8 * η / θ ^ 2) ≤ θ) {ρ ρ' : Measure X} [IsFiniteMeasure ρ]
    {K : Kernel X Y} [IsMarkovKernel K] {J J' : Measure (X × Y)} (hJ : J = ρ.compProd K) (hJ' : J' = J.withDensity fun p => D p.2)
    (hρ' : ρ' = J'.map Prod.fst) (hg : ∀ᵐ e ∂ρ, Ctg c Z (K e)) {S : Set X} (hS : MeasurableSet S) :
    ENNReal.ofReal ((1 - θ) ^ 2) * ρ S ≤ ρ' S := by
  set E := {y | D y < ENNReal.ofReal (1 - θ)} with hE
  have hEm : MeasurableSet E := measurableSet_lt hD.1 measurable_const
  have h1 := small_set hD h hθ hθ1 ha
  have h2 : ∀ᵐ e ∂ρ, ENNReal.ofReal (1 - θ) ≤ K e Eᶜ := by
    filter_upwards [hg] with e he
    have h3 : K e E ≤ ENNReal.ofReal θ := by
      refine (he L K₀ hL hK E hEm).trans ?_
      refine (add_le_add_right (mul_le_mul_right h1 _) _).trans ?_
      rw [← ENNReal.ofReal_mul hK.le, ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal hsm
    rw [prob_compl_eq_one_sub hEm, ENNReal.ofReal_sub _ hθ.le, ENNReal.ofReal_one]
    exact tsub_le_tsub_left h3 _
  have hSE : MeasurableSet (S ×ˢ Eᶜ) := hS.prod hEm.compl
  calc ENNReal.ofReal ((1 - θ) ^ 2) * ρ S = ENNReal.ofReal (1 - θ) * ∫⁻ _ in S, ENNReal.ofReal (1 - θ) ∂ρ := by
        rw [setLIntegral_const, sq, ENNReal.ofReal_mul (by linarith), mul_assoc]
    _ ≤ ENNReal.ofReal (1 - θ) * ∫⁻ e in S, K e Eᶜ ∂ρ := mul_le_mul_right (lintegral_mono_ae (ae_restrict_of_ae h2)) _
    _ = ENNReal.ofReal (1 - θ) * J (S ×ˢ Eᶜ) := by rw [hJ, Measure.compProd_apply_prod hS hEm.compl]
    _ ≤ ∫⁻ p in S ×ˢ Eᶜ, D p.2 ∂J := by
        rw [← setLIntegral_const]
        exact setLIntegral_mono (hD.1.comp measurable_snd) fun p hp => not_lt.1 hp.2
    _ = J' (S ×ˢ Eᶜ) := by rw [hJ', withDensity_apply _ hSE]
    _ ≤ ρ' S := by
        rw [hρ', Measure.map_apply measurable_fst hS]
        exact measure_mono fun p hp => hp.1

theorem withDensity_back {ν μ : Measure X} {D : X → ℝ≥0∞} (hD : Pos D) (h : ν = μ.withDensity D) :
    μ = ν.withDensity fun x => (D x)⁻¹ := by
  rw [h, withDensity_inv_same hD.1 (ae_of_all _ fun x => (hD.2 x).1) (ae_of_all _ fun x => (hD.2 x).2)]

/-- **The two laws of a comparison are comparable.** -/
theorem bounded (k δ B : ℝ) (hk : ordinary k) (hδ : 0 < δ) (hB : 0 < B) (n N : ℕ) : ∃ M : ℝ, 0 < M ∧
    ∀ C : Comparison n, C.valid N B δ → Near M (C.law k true) (C.law k false) := by
  obtain ⟨M, g, ok, m, hM, h, -⟩ := N11_1Rep.n11_1_rep k δ B hk hδ hB n N
  refine ⟨M, hM, fun C hC => ?_⟩
  obtain ⟨h1, -, -, h2, h3⟩ := h C hC
  exact Near.of_log h1 (h2.mono fun x hx => h3 x hx)

/-- **Two experiments which agree near the gates have close laws.** -/
theorem tight (k δ B : ℝ) (hk : ordinary k) (hδ : 0 < δ) (hB : 0 < B) (n N : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ R : ℝ, 0 < R ∧
    ∀ C : Comparison n, C.valid N B δ → C.before.d.agrees C.alt.d (C.before.nearby R) →
      Near ε (C.law k true) (C.law k false) := by
  obtain ⟨c, hc, hctg⟩ := contig k δ B n N hk hδ hB
  -- the numbers
  obtain ⟨θ, hθ, hθ1, hθε⟩ : ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ Real.exp (-ε) ≤ (1 - θ) ^ 2 := by
    refine ⟨1 - Real.exp (-ε / 2), by rw [sub_pos, Real.exp_lt_one_iff]; linarith, by linarith [Real.exp_pos (-ε / 2)], ?_⟩
    rw [sub_sub_cancel, ← Real.exp_nat_mul]
    exact le_of_eq (by congr 1; push_cast; ring)
  set L := 3 * (c + 1) / θ with hL
  have hL0 : 0 < L := by positivity
  set K₀ := 3 * Real.exp L / θ with hK
  have hK0 : 0 < K₀ := by positivity
  set η := θ ^ 3 / (24 * K₀) with hη
  have hη0 : 0 < η := by positivity
  have hsm : c / L + Real.exp L / K₀ + K₀ * (8 * η / θ ^ 2) ≤ θ := by
    have a1 : c / L ≤ θ / 3 := by
      rw [hL, div_div_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have a2 : Real.exp L / K₀ = θ / 3 := by
      rw [hK, div_div_eq_mul_div, div_eq_div_iff (by positivity) (by norm_num)]; ring
    have a3 : K₀ * (8 * η / θ ^ 2) = θ / 3 := by
      rw [hη]; field_simp; norm_num
    rw [a2, a3]; linarith
  obtain ⟨R, hR, hcls⟩ := cls k δ B n N hk hδ hB hη0
  refine ⟨R, hR, fun C hC ha => ?_⟩
  have haf := hcls _ _ (Pr.of hC) ha
  have hv := hC.2.2.2.1
  have hrd := fun t => all.read all.conv k δ B n N hk hδ (C.A t) C.S (hv t) hC.1
  choose h1 h2 h3 K hK d f using hrd
  obtain ⟨D, hD, z1, z2⟩ := N11_1Rep.exchange all.start all.one all.step all.fin all.cap hk hδ hC h1 h2
  have fin := fun t => finite_records hk.1 (hv t) C.S
  have hKm := fun t => Kernel.IsMarkovKernel.map (K t) (measurable_obs (k := k) (hv t))
  have hz : ∀ t, IsProbabilityMeasure (initial k (C.A t)) := fun t => (h3 t).prob' (hv t)
  have hz0 := hz false; have hz1 := hz true; have f0 := fin false; have f1 := fin true
  have m0 := hKm false; have m1 := hKm true
  have hj := fun t => joint_eq hk.1 (hv t) (h1 t) (h2 t) (d t)
  have hr : ∀ t, (C.A t).records k C.S = (N11_1FinDefs.joint k (C.A t) C.S).map Prod.fst := fun t => by
    have := hKm t; have := fin t
    rw [hj t]; exact (Measure.fst_compProd _ _).symm
  have hg : ∀ t, ∀ᵐ e ∂(C.A t).records k C.S, Ctg c (initial k (C.A t)) ((K t).map (obs k (C.A t)) e) := fun t => by
    filter_upwards [f t] with e ⟨m, hm⟩
    rw [Kernel.map_apply _ (measurable_obs (hv t))]
    exact hctg _ (hv t) e _ m hm
  have z2' := withDensity_back (hD.comp measurable_snd) z2
  have z1' := withDensity_back hD z1
  have key : ∀ {ν μ : Measure Curve}, (∀ S, MeasurableSet S → ENNReal.ofReal ((1 - θ) ^ 2) * μ S ≤ ν S) →
      μ ≤ ENNReal.ofReal (Real.exp ε) • ν := fun {ν μ} h => Measure.le_iff.2 fun S hS => by
    rw [Measure.smul_apply, smul_eq_mul]
    calc μ S = ENNReal.ofReal (Real.exp ε) * (ENNReal.ofReal (Real.exp (-ε)) * μ S) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
            ENNReal.ofReal_one, one_mul]
      _ ≤ _ := mul_le_mul_right ((mul_le_mul_left (ENNReal.ofReal_le_ofReal hθε) _).trans (h S hS)) _
  have s1 : (C.A false).records k C.S ≤ ENNReal.ofReal (Real.exp ε) • (C.A true).records k C.S := key fun S hS =>
    one_side hD z1 hθ hθ1 haf hL0 hK0 hη0.le hc hsm (hj false) z2 (hr true) (hg false) hS
  have s2 : (C.A true).records k C.S ≤ ENNReal.ofReal (Real.exp ε) • (C.A false).records k C.S := key fun S hS =>
    one_side hD.inv z1' hθ hθ1 (by rw [af_comm]; exact haf) hL0 hK0 hη0.le hc hsm (hj true) z2' (hr false) (hg true) hS
  exact Near.restrict ⟨s2, s1⟩ _

end IGBlueprint.Lib.N11_3Fin
