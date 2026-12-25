import MoT.S03F4B

/-!
# F4, part C: Cameron–Martin for the pairings, the density on fields, continuity of the density
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03F4

open MoT.S03F1 MoT.S03F2

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {U : Window} {S : Submodule ℝ (Test U)}
  {h : Ω → Fld U}

theorem aem_dens {X : Ω → ℝ} (hX : AEMeasurable X P) (E : ℝ) :
    AEMeasurable (fun ω => ENNReal.ofReal (dens X E ω)) P :=
  (Real.measurable_exp.comp_aemeasurable (hX.sub_const _)).ennreal_ofReal

theorem tilt_ac (X : Ω → ℝ) (E : ℝ) : tilt P X E ≪ P := withDensity_absolutelyContinuous _ _

theorem ac_tilt {X : Ω → ℝ} (hX : AEMeasurable X P) (E : ℝ) : P ≪ tilt P X E :=
  withDensity_absolutelyContinuous' (aem_dens hX E)
    (ae_of_all _ fun _ => (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne')

theorem map_ac {β : Type*} [MeasurableSpace β] {μ ν : Measure Ω} {f : Ω → β} (hf : AEMeasurable f μ)
    (hf' : AEMeasurable f ν) (h : μ ≪ ν) : μ.map f ≪ ν.map f := by
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
  rw [Measure.map_apply_of_aemeasurable hf' hs] at h0
  rw [Measure.map_apply_of_aemeasurable hf hs]
  exact h h0

theorem equi_of_tilt {β : Type*} [MeasurableSpace β] {X : Ω → ℝ} (hX : AEMeasurable X P) {E : ℝ}
    {f g : Ω → β} (hf : AEMeasurable f P) (h : (tilt P X E).map f = P.map g) :
    Equi (P.map g) (P.map f) := by
  have hf' : AEMeasurable f (tilt P X E) := hf.mono_ac (tilt_ac X E)
  rw [← h]
  exact ⟨map_ac hf' hf (tilt_ac X E), map_ac hf hf' (ac_tilt hX E)⟩

/-- **Cameron–Martin for the pairings.** -/
theorem law_read (H : CG S P h) {u : ℂ → ℝ} {X : Ω → ℝ} (hX : IsDir S P h u X) :
    (tilt P X (∫ ω, X ω ^ 2 ∂P)).map (fun ω (φ : S) => h ω φ.1) =
      P.map (fun ω (φ : S) => h ω φ.1 + ∫ z, u z * φ.1 z) := by
  have := H.prob
  set h' := H.meas.mk h
  have hh' : h =ᵐ[P] h' := H.meas.ae_eq_mk
  have mh' : Measurable h' := H.meas.measurable_mk
  set X' := hX.meas.mk X
  have hX' : X =ᵐ[P] X' := hX.meas.ae_eq_mk
  let Y : Unit ⊕ S → Ω → ℝ := Sum.elim (fun _ => X') fun φ ω => h' ω φ.1
  have hY : IsGaussianProcess Y P := by
    have h1 := LQGMetric.MarkovGauss.isGaussianProcess_sumElim H.process (fun φ => H.mean φ.2)
      (fun φ => H.memLp φ.2) (S := Unit) (fun _ => (hX.memLp H).toLp X) (fun _ => hX.mem_space H)
      (id : S → S)
    refine h1.congr fun x => ?_
    cases x with
    | inl s => exact (hX.memLp H).coeFn_toLp.trans hX'
    | inr φ => exact hh'.mono fun ω hω => by simp [Y, hω]
  have hm : ∀ j, Measurable (Y j) := by
    intro j
    cases j with
    | inl s => exact hX.meas.measurable_mk
    | inr φ => exact (measurable_eval φ.1).comp mh'
  have hc : ∀ j, P[Y j] = 0 := by
    intro j
    cases j with
    | inl s =>
      have h1 := (moments_of_law hX.meas (integral_nonneg fun _ => sq_nonneg _) (hX.gauss H)).2.1
      rw [← h1]
      exact integral_congr_ae (hX'.mono fun ω hω => hω.symm)
    | inr φ =>
      rw [← H.mean φ.2]
      exact integral_congr_ae (hh'.mono fun ω hω => by simp [Y, hω])
  have m2 : ∀ j, MemLp (Y j) 2 P := fun j => (hY.hasGaussianLaw_eval j).memLp_two
  have ecov : ∀ i j, cov[Y i, Y j; P] = ∫ ω, Y i ω * Y j ω ∂P := fun i j => by
    rw [covariance_eq_sub (m2 i) (m2 j), hc, zero_mul, sub_zero]; rfl
  have key := QuantumZipper.CameronMartin.map_tiltMeasure_path hY hm hc (Finsupp.single (Sum.inl ()) 1)
  have e1 : ∀ j, QuantumZipper.CameronMartin.covShift Y P (Finsupp.single (Sum.inl ()) 1) j =
      ∫ ω, Y j ω * X' ω ∂P := fun j => by
    simp only [QuantumZipper.CameronMartin.covShift, QuantumZipper.CameronMartin.covK,
      Finsupp.support_single _ one_ne_zero, Finset.sum_singleton, Finsupp.single_eq_same, one_mul]
    exact ecov j _
  have e2 : QuantumZipper.CameronMartin.tiltMeasure Y P (Finsupp.single (Sum.inl ()) 1) =
      tilt P X (∫ ω, X ω ^ 2 ∂P) := by
    refine withDensity_congr_ae ?_
    filter_upwards [hX'] with ω hω
    have e3 : QuantumZipper.CameronMartin.covNorm Y P (Finsupp.single (Sum.inl ()) 1) =
        ∫ ω, X ω ^ 2 ∂P := by
      simp only [QuantumZipper.CameronMartin.covNorm, Finsupp.support_single _ one_ne_zero,
        Finset.sum_singleton, Finsupp.single_eq_same, one_mul]
      rw [e1]
      refine integral_congr_ae (hX'.mono fun ω hω => ?_)
      show X' ω * X' ω = X ω ^ 2
      rw [hω]; ring
    unfold QuantumZipper.CameronMartin.tiltDensity
    rw [e3]
    simp only [QuantumZipper.CameronMartin.comb, Finsupp.support_single _ one_ne_zero,
      Finset.sum_singleton, Finsupp.single_eq_same, one_mul]
    show ENNReal.ofReal (Real.exp (X' ω - _)) = ENNReal.ofReal (Real.exp (X ω - _))
    rw [hω]
  rw [e2] at key
  have hp : Measurable fun (x : Unit ⊕ S → ℝ) (φ : S) => x (Sum.inr φ) :=
    measurable_pi_iff.2 fun φ => measurable_pi_apply _
  have key2 := congrArg (Measure.map fun (x : Unit ⊕ S → ℝ) (φ : S) => x (Sum.inr φ)) key
  rw [Measure.map_map hp (measurable_pi_iff.2 hm),
    Measure.map_map hp (measurable_pi_iff.2 fun j => (hm j).add_const _)] at key2
  have a1 : (tilt P X (∫ ω, X ω ^ 2 ∂P)).map (fun ω (φ : S) => h ω φ.1) =
      (tilt P X (∫ ω, X ω ^ 2 ∂P)).map (fun ω (φ : S) => h' ω φ.1) :=
    Measure.map_congr ((tilt_ac X _).ae_le (hh'.mono fun ω hω => by simp only [hω]))
  rw [a1]
  refine key2.trans (Measure.map_congr ?_)
  filter_upwards [hh'] with ω hω
  funext φ
  show h' ω φ.1 + QuantumZipper.CameronMartin.covShift Y P _ (Sum.inr φ) = _
  rw [e1, ← hω, ← hX.cov φ.1 φ.2]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hh', hX'] with ω a b
  show h' ω φ.1 * X' ω = _
  rw [← a, ← b, mul_comm]

/-- Laws on fields are determined by all pairings together. -/
theorem fld_law_of_read {Ω' : Type} [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
    {f : Ω → Fld U} {g : Ω' → Fld U} (hf : AEMeasurable f μ) (hg : AEMeasurable g ν)
    (h : μ.map (fun ω (φ : (⊤ : Submodule ℝ (Test U))) => f ω φ.1) =
      ν.map fun ω (φ : (⊤ : Submodule ℝ (Test U))) => g ω φ.1) : μ.map f = ν.map g := by
  let r : Fld U → (⊤ : Submodule ℝ (Test U)) → ℝ := fun k φ => k φ.1
  have hr : Measurable r := measurable_pi_iff.2 fun φ => measurable_eval φ.1
  have h1 : (μ.map f).map r = (ν.map g).map r := by
    rw [AEMeasurable.map_map_of_aemeasurable hr.aemeasurable hf,
      AEMeasurable.map_map_of_aemeasurable hr.aemeasurable hg]
    exact h
  ext s hs
  obtain ⟨t, ht, rfl⟩ := hs
  let q : ((⊤ : Submodule ℝ (Test U)) → ℝ) → Test U → ℝ := fun x φ => x ⟨φ, trivial⟩
  have hq : Measurable q := measurable_pi_iff.2 fun φ => measurable_pi_apply _
  have h2 := congrArg (fun m : Measure _ => m (q ⁻¹' t)) h1
  simp only [Measure.map_apply hr (hq ht)] at h2
  exact h2

/-- **Cameron–Martin for the field.** -/
theorem law_field (H : CG ⊤ P h) {u : ℂ → ℝ} (hu : LocallyIntegrableOn u (points U)) {X : Ω → ℝ}
    (hX : IsDir ⊤ P h u X) :
    (tilt P X (∫ ω, X ω ^ 2 ∂P)).map h = P.map (fun ω => h ω + regular U u) := by
  refine fld_law_of_read (H.meas.mono_ac (tilt_ac _ _))
    ((Lib.N25_2.measurable_add_fld _).comp_aemeasurable H.meas) ?_
  rw [law_read H hX]
  congr 1
  funext ω φ
  show _ = h ω φ.1 + regular U u φ.1
  rw [regular_eval hu]

theorem density_aux (hm : AEMeasurable h P) {u : ℂ → ℝ} {X : Ω → ℝ} (hX : IsDir S P h u X) (E : ℝ) :
    ∃ D : Fld U → ℝ, Measurable D ∧ X =ᵐ[P] (fun ω => D (h ω)) ∧
      (tilt P X E).map h = tilt (P.map h) D E := by
  obtain ⟨φ, -, hl⟩ := hX.lim
  have hae : ∀ n, AEMeasurable (fun ω => h ω (φ n)) P := fun n =>
    (measurable_eval _).comp_aemeasurable hm
  obtain ⟨ns, -, hns⟩ := (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero
    (fun n => (hae n).aestronglyMeasurable) hX.meas.aestronglyMeasurable hl).exists_seq_tendsto_ae
  have hs : MeasurableSet {k : Fld U | ∃ l, Tendsto (fun n => k (φ (ns n))) atTop (𝓝 l)} :=
    measurableSet_exists_tendsto fun n => measurable_eval _
  have h1 : ∀ᵐ k ∂(P.map h), ∃ l : ℝ, Tendsto (fun n => k (φ (ns n))) atTop (𝓝 l) :=
    (ae_map_iff hm hs).2 (hns.mono fun ω hω => ⟨X ω, hω⟩)
  obtain ⟨D, hD, hDl⟩ := measurable_limit_of_tendsto_metrizable_ae
    (fun n => (measurable_eval (φ (ns n))).aemeasurable) h1
  have h2 : X =ᵐ[P] fun ω => D (h ω) := by
    filter_upwards [hns, ae_of_ae_map hm hDl] with ω a b using tendsto_nhds_unique a b
  refine ⟨D, hD, h2, ?_⟩
  have hd : Measurable fun k => ENNReal.ofReal (dens D E k) :=
    (Real.measurable_exp.comp (hD.sub_const _)).ennreal_ofReal
  have e : tilt P X E = P.withDensity ((fun k => ENNReal.ofReal (dens D E k)) ∘ h) := by
    refine withDensity_congr_ae (h2.mono fun ω hω => ?_)
    simp only [dens, Function.comp, hω]
  ext s hs
  rw [e, Measure.map_apply_of_aemeasurable (hm.mono_ac (withDensity_absolutelyContinuous _ _)) hs,
    tilt, withDensity_apply _ hs, ← lintegral_indicator hs, lintegral_map' (hd.indicator hs).aemeasurable hm]
  have hn : NullMeasurableSet (h ⁻¹' s) P := hm.nullMeasurableSet_preimage hs
  rw [withDensity_apply₀ _ hn, ← lintegral_indicator₀ hn]
  rfl

/-! ## Continuity of the density -/

/-- Exponential moment of a centered Gaussian variable. -/
theorem exp_moment {X : Ω → ℝ} (hX : AEMeasurable X P)
    (hg : P.map X = gaussianReal 0 (∫ ω, X ω ^ 2 ∂P).toNNReal) :
    Integrable (fun ω => Real.exp (X ω)) P ∧
      ∫ ω, Real.exp (X ω) ∂P = Real.exp ((∫ ω, X ω ^ 2 ∂P) / 2) := by
  have h1 : Integrable (fun x : ℝ => Real.exp x) (P.map X) := by
    rw [hg]; simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := (∫ ω, X ω ^ 2 ∂P).toNNReal) 1
  refine ⟨h1.comp_aemeasurable hX, ?_⟩
  have h2 := integral_map (f := fun x : ℝ => Real.exp x) hX Real.continuous_exp.aestronglyMeasurable
  rw [← h2, hg]
  have h3 := congrFun (mgf_id_gaussianReal (μ := 0) (v := (∫ ω, X ω ^ 2 ∂P).toNNReal)) 1
  simp only [mgf, id, one_mul, zero_add, one_pow, mul_one] at h3
  rw [h3, Real.coe_toNNReal _ (integral_nonneg fun _ => sq_nonneg _)]

/-- The distance of two densities. -/
theorem dens_dist (H : CG S P h) {u v : ℂ → ℝ} (hu : LocallyIntegrableOn u (points U))
    (hv : LocallyIntegrableOn v (points U)) {X Y : Ω → ℝ} (hX : IsDir S P h u X)
    (hY : IsDir S P h v Y) :
    let A := ∫ ω, X ω ^ 2 ∂P
    let B := ∫ ω, Y ω ^ 2 ∂P
    let D := ∫ ω, (X ω - Y ω) ^ 2 ∂P
    eLpNorm (fun ω => dens X A ω - dens Y B ω) 2 P =
      ENNReal.ofReal (√(Real.exp A + Real.exp B - 2 * Real.exp ((A + B - D) / 2))) := by
  intro A B D
  have mX := hX.memLp H
  have mY := hY.memLp H
  have hv' : LocallyIntegrableOn (fun z => -v z) (points U) := hv.neg
  have hYn : IsDir S P h (fun z => -v z) fun ω => -Y ω := by
    have h0 : IsDir S P h (fun _ => 0) fun _ => 0 :=
      ⟨aemeasurable_const, ⟨fun _ => 0, fun _ => S.zero_mem, by simp⟩, fun φ _ => by simp⟩
    simpa using h0.sub H (locallyIntegrableOn_const _) hv hY
  have hXX : IsDir S P h (fun z => u z - -u z) fun ω => X ω - -X ω := by
    have h0 : IsDir S P h (fun _ => 0) fun _ => 0 :=
      ⟨aemeasurable_const, ⟨fun _ => 0, fun _ => S.zero_mem, by simp⟩, fun φ _ => by simp⟩
    have h1 : IsDir S P h (fun z => -u z) fun ω => -X ω := by
      simpa using h0.sub H (locallyIntegrableOn_const _) hu hX
    exact hX.sub H hu hu.neg h1
  have hYY := hY.sub H hv hv' hYn
  have hXY := hX.sub H hu hv' hYn
  have iXY := int_mul mX mY
  have iX := mX.integrable_sq
  have iY := mY.integrable_sq
  have eD : D = A + B - 2 * ∫ ω, X ω * Y ω ∂P := by
    have e : (fun ω => (X ω - Y ω) ^ 2) = fun ω => X ω ^ 2 + Y ω ^ 2 - 2 * (X ω * Y ω) := by
      funext ω; ring
    show ∫ ω, (X ω - Y ω) ^ 2 ∂P = _
    rw [e, integral_sub (f := fun ω => X ω ^ 2 + Y ω ^ 2) (iX.add iY) (iXY.const_mul 2),
      integral_add iX iY, integral_const_mul]
  have sXX : ∫ ω, (X ω - -X ω) ^ 2 ∂P = 4 * A := by
    rw [← integral_const_mul]; congr 1; funext ω; ring
  have sYY : ∫ ω, (Y ω - -Y ω) ^ 2 ∂P = 4 * B := by
    rw [← integral_const_mul]; congr 1; funext ω; ring
  have sXY : ∫ ω, (X ω - -Y ω) ^ 2 ∂P = 2 * A + 2 * B - D := by
    have e : (fun ω => (X ω - -Y ω) ^ 2) = fun ω => X ω ^ 2 + Y ω ^ 2 + 2 * (X ω * Y ω) := by
      funext ω; ring
    rw [e, integral_add (f := fun ω => X ω ^ 2 + Y ω ^ 2) (iX.add iY) (iXY.const_mul 2),
      integral_add iX iY, integral_const_mul]
    have := eD
    show A + B + _ = _
    linarith
  obtain ⟨jXX, wXX⟩ := exp_moment hXX.meas (hXX.gauss H)
  obtain ⟨jYY, wYY⟩ := exp_moment hYY.meas (hYY.gauss H)
  obtain ⟨jXY, wXY⟩ := exp_moment hXY.meas (hXY.gauss H)
  rw [sXX] at wXX
  rw [sYY] at wYY
  rw [sXY] at wXY
  have e : ∀ ω, (dens X A ω - dens Y B ω) ^ 2 = Real.exp (-A) * Real.exp (X ω - -X ω) +
      Real.exp (-B) * Real.exp (Y ω - -Y ω) -
        2 * Real.exp (-(A + B) / 2) * Real.exp (X ω - -Y ω) := by
    intro ω
    unfold dens
    rw [mul_assoc, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, sub_sq, ← Real.exp_nat_mul,
      ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
    push_cast
    ring_nf
  have mm : MemLp (fun ω => dens X A ω - dens Y B ω) 2 P := by
    refine (memLp_two_iff_integrable_sq ?_).2 ?_
    · exact ((Real.measurable_exp.comp_aemeasurable (hX.meas.sub_const _)).sub
        (Real.measurable_exp.comp_aemeasurable (hY.meas.sub_const _))).aestronglyMeasurable
    · simp only [e]
      exact ((jXX.const_mul _).add (jYY.const_mul _)).sub (jXY.const_mul _)
  rw [eLpNorm_two mm]
  congr 2
  simp only [e]
  rw [integral_sub (f := fun ω => Real.exp (-A) * Real.exp (X ω - -X ω) +
      Real.exp (-B) * Real.exp (Y ω - -Y ω)) ((jXX.const_mul _).add (jYY.const_mul _))
      (jXY.const_mul _), integral_add (jXX.const_mul _) (jYY.const_mul _), integral_const_mul,
    integral_const_mul, integral_const_mul, wXX, wYY, wXY, mul_assoc, ← Real.exp_add, ← Real.exp_add,
    ← Real.exp_add]
  ring_nf

/-- If `E (X_n - X)² → 0`, then the densities converge in `L²`. -/
theorem dens_lim (H : CG S P h) {u : ℕ → ℂ → ℝ} {u₀ : ℂ → ℝ}
    (hu : ∀ n, LocallyIntegrableOn (u n) (points U)) (hu₀ : LocallyIntegrableOn u₀ (points U))
    {X : ℕ → Ω → ℝ} {X₀ : Ω → ℝ} (hX : ∀ n, IsDir S P h (u n) (X n)) (hX₀ : IsDir S P h u₀ X₀)
    (hE : Tendsto (fun n => ∫ ω, X n ω ^ 2 ∂P) atTop (𝓝 (∫ ω, X₀ ω ^ 2 ∂P)))
    (hl : Tendsto (fun n => ∫ ω, (X n ω - X₀ ω) ^ 2 ∂P) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun ω => dens (X n) (∫ ω, X n ω ^ 2 ∂P) ω -
      dens X₀ (∫ ω, X₀ ω ^ 2 ∂P) ω) 2 P) atTop (𝓝 0) := by
  simp only [dens_dist H (hu _) hu₀ (hX _) hX₀]
  set B := ∫ ω, X₀ ω ^ 2 ∂P
  have hc : Continuous fun p : ℝ × ℝ =>
      ENNReal.ofReal (√(Real.exp p.1 + Real.exp B - 2 * Real.exp ((p.1 + B - p.2) / 2))) :=
    ENNReal.continuous_ofReal.comp (Real.continuous_sqrt.comp (by fun_prop))
  have h1 := (hc.tendsto (B, 0)).comp (hE.prodMk_nhds hl)
  have e : ENNReal.ofReal (√(Real.exp B + Real.exp B - 2 * Real.exp ((B + B - 0) / 2))) = 0 := by
    rw [show (B + B - 0) / 2 = B by ring, show Real.exp B + Real.exp B - 2 * Real.exp B = 0 by ring]
    simp
  simp only [e] at h1
  exact h1

end MoT.S03F4
