import IGBlueprint.Lib.N30_3FinPl
import IGBlueprint.Lib.N30_3FinAlg

/-!
# Node 30.3: the law of the integers from its translations

One fixed record. `B` is a group of displacements, each with a plate in a group `𝒱` of functions, and
the law `K` of the integers with the mean `N` has the translation rule for these plates. Then `K` is a
discrete Gaussian law with the form `plateCost`, this form is positive, and the mean moves by `plateU`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N30_3FinCo

open IGBlueprint IGBlueprint.Lib.N25_1Fin LQGMetric LQGMetric.MarkovHarm LQGMetric.MarkovZB QuantumZipper.K3

variable {m : ℕ} {U W : Window} {E : Plates m} {a b : Charges m}

/-! ### Plates -/

theorem plate_add {v w : ℂ → ℝ} (hv : plateValues U E a v) (hw : plateValues U E b w)
    (hvw : (v + w) ∈ zsSub (U : Set ℂ)) : plateValues U E (a + b) (v + w) := by
  refine ⟨hvw.1, hvw.2.1, hvw.2.2, fun i => ?_⟩
  obtain ⟨V, h1, h2, h3⟩ := hv.2.2.2 i
  obtain ⟨V', h1', h2', h3'⟩ := hw.2.2.2 i
  refine ⟨V ∩ V', h1.inter h1', subset_inter h2 h2', fun z hz => ?_⟩
  show v z + w z = ((a i + b i : ℤ) : ℝ)
  rw [h3 hz.1, h3' hz.2]; push_cast; rfl

theorem plate_sub {v w : ℂ → ℝ} (hv : plateValues U E a v) (hw : plateValues U E b w)
    (hvw : (v - w) ∈ zsSub (U : Set ℂ)) : plateValues U E (a - b) (v - w) := by
  refine ⟨hvw.1, hvw.2.1, hvw.2.2, fun i => ?_⟩
  obtain ⟨V, h1, h2, h3⟩ := hv.2.2.2 i
  obtain ⟨V', h1', h2', h3'⟩ := hw.2.2.2 i
  refine ⟨V ∩ V', h1.inter h1', subset_inter h2 h2', fun z hz => ?_⟩
  show v z - w z = ((a i - b i : ℤ) : ℝ)
  rw [h3 hz.1, h3' hz.2]; push_cast; rfl

theorem lap_add (v w : zsSub (U : Set ℂ)) : cmTestOn (v + w) = cmTestOn v + cmTestOn w := by
  refine N26_1Fin.test_ext fun z => ?_
  have h := congrArg (fun φ : TestC => φ z) (cmTest_add v.2 w.2 (v + w).2)
  simpa using h

/-- The parallelogram law of the energy left. -/
theorem plateQ_par {K : Set ℂ} (hW : points W = points U \ K) (hA : ZBAdmissible W) (v w : zsSub (U : Set ℂ)) :
    plateQ U K (v + w).1 + plateQ U K (v - w).1 = 2 * plateQ U K v.1 + 2 * plateQ U K w.1 := by
  rw [N30_3FinPl.plate_form U W K hW hA, N30_3FinPl.plate_form U W K hW hA, N30_3FinPl.plate_form U W K hW hA,
    N30_3FinPl.plate_form U W K hW hA]
  have e1 : gd (up (v + w)) = gd (up v) + gd (up w) := by rw [← map_add]; rfl
  have e2 : gd (up (v - w)) = gd (up v) - gd (up w) := by rw [← map_sub]; rfl
  have h := parallelogram_law_with_norm ℝ (gd (up v) - (rg W).starProjection (gd (up v)))
    (gd (up w) - (rg W).starProjection (gd (up w)))
  rw [e1, e2, map_add, map_sub, add_sub_add_comm, sub_sub_sub_comm, h]
  ring

theorem plateQ_nonneg {K : Set ℂ} (hW : points W = points U \ K) (hA : ZBAdmissible W) (v : zsSub (U : Set ℂ)) :
    0 ≤ plateQ U K v.1 := by
  rw [N30_3FinPl.plate_form U W K hW hA]; positivity

/-! ### The core -/

/-- **The law of the integers and the mean from the translation rule.** -/
theorem core (hE : IsCompact (⋃ i, E i)) (hW : points W = points U \ ⋃ i, E i) (hA : ZBAdmissible W)
    (B : AddSubgroup (Charges m)) (𝒱 : AddSubgroup (zsSub (U : Set ℂ))) {mm : ℂ → ℝ}
    (hmm : LocallyIntegrableOn mm (points U)) {r : ℝ} (hr : 0 < r) (K : Measure (Charges m))
    [IsProbabilityMeasure K] (N : Charges m → Fld U) (J : Charges m)
    (h1 : ∀ a ∈ B, ∃ w ∈ 𝒱, plateValues U E a w.1)
    (h2 : ∀ w ∈ 𝒱, ∀ a ∈ B, plateValues U E a w.1 →
      K {J + a} = K {J} * ENNReal.ofReal (Real.exp (-r * (N J (cmTestOn w) - ∫ z, mm z * cmTestOn w z) -
        (-r) ^ 2 * plateQ U (⋃ i, E i) w.1 / 2)) ∧
      ∀ χ : Test U, N (J + a) χ = N J χ +
        r * ((∫ z, w.1 z * χ z) - greenCov (points U \ ⋃ i, E i) (cmTestOn w) χ))
    (h3 : K {J} ≠ 0) (h4 : ∀ a, K {J + a} ≠ 0 → a ∈ B) :
    latticeLaw r B (plateCost U E) J K ∧
    ∀ a ∈ B, (∃ g, plateValues U E a g) ∧ (a ≠ 0 → 0 < plateCost U E a) ∧
      ∀ g, plateValues U E a g → plateCost U E a = plateQ U (⋃ i, E i) g ∧
        N (J + a) = N J + r • plateU U (⋃ i, E i) g := by
  set S := ⋃ i, E i with hS
  let q : zsSub (U : Set ℂ) → ℝ := fun v => plateQ U S v.1
  let G : zsSub (U : Set ℂ) → ℝ := fun v => -r * (N J (cmTestOn v) - regular U mm (cmTestOn v))
  let p : Charges m → ℝ := fun k => (K {k}).toReal
  have hcost : ∀ (a : Charges m) (v : zsSub (U : Set ℂ)), plateValues U E a v.1 → plateCost U E a = q v :=
    fun a v hv => (N30_3FinPl.plate_min U W E a v hE hW hA hv).1
  have hpJ : 0 < p J := ENNReal.toReal_pos h3 (measure_ne_top _ _)
  have hGadd : ∀ v w, G (v + w) = G v + G w := fun v w => by
    show -r * (N J (cmTestOn (v + w)) - regular U mm (cmTestOn (v + w))) = _
    rw [lap_add, map_add, map_add]
    show _ = -r * (N J (cmTestOn v) - regular U mm (cmTestOn v)) +
      -r * (N J (cmTestOn w) - regular U mm (cmTestOn w))
    ring
  have key : ∀ a ∈ B, ∀ v ∈ 𝒱, plateValues U E a v.1 →
      p (J + a) = p J * Real.exp (G v - r ^ 2 * plateCost U E a / 2) := fun a ha v hv hav => by
    show (K {J + a}).toReal = _
    rw [(h2 v hv a ha hav).1, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, hcost a v hav,
      ← N25_2.regular_apply hmm]
    show _ = (K {J}).toReal * Real.exp (-r * (N J (cmTestOn v) - regular U mm (cmTestOn v)) -
      r ^ 2 * plateQ U S v.1 / 2)
    rw [neg_sq]
  choose! w hw𝒱 hwp using h1
  have hwa : ∀ a ∈ B, ∀ b ∈ B, plateValues U E (a + b) (w a + w b).1 := fun a ha b hb =>
    plate_add (hwp a ha) (hwp b hb) (w a + w b).2
  have hws : ∀ a ∈ B, ∀ b ∈ B, plateValues U E (a - b) (w a - w b).1 := fun a ha b hb =>
    plate_sub (hwp a ha) (hwp b hb) (w a - w b).2
  have hf : ∀ a ∈ B, ∀ b ∈ B, G (w (a + b)) = G (w a) + G (w b) := fun a ha b hb => by
    have hab := B.add_mem ha hb
    have e1 := key _ hab _ (hw𝒱 _ hab) (hwp _ hab)
    rw [key _ hab _ (𝒱.add_mem (hw𝒱 a ha) (hw𝒱 b hb)) (hwa a ha b hb)] at e1
    have e2 := Real.exp_injective (mul_left_cancel₀ hpJ.ne' e1)
    rw [← hGadd]; linarith
  have hform : ∀ a ∈ B, p (J + a) = p J * Real.exp (G (w a) - r ^ 2 * plateCost U E a / 2) :=
    fun a ha => key a ha _ (hw𝒱 a ha) (hwp a ha)
  have hpar : ∀ a ∈ B, ∀ b ∈ B, plateCost U E (a + b) + plateCost U E (a - b) =
      2 * plateCost U E a + 2 * plateCost U E b := fun a ha b hb => by
    rw [hcost _ _ (hwa a ha b hb), hcost _ _ (hws a ha b hb), hcost _ _ (hwp a ha), hcost _ _ (hwp b hb)]
    exact plateQ_par hW hA (w a) (w b)
  have hQ0 : ∀ a ∈ B, 0 ≤ plateCost U E a := fun a ha => by
    rw [hcost _ _ (hwp a ha)]; exact plateQ_nonneg hW hA _
  have hp0 : ∀ a, 0 < p (J + a) ↔ 0 < K {J + a} := fun a => by
    rw [ENNReal.toReal_pos_iff]; exact ⟨fun h => h.1, fun h => ⟨h, measure_lt_top _ _⟩⟩
  have hsum : Summable p := by
    refine ENNReal.summable_toReal ?_
    have h := Measure.tsum_indicator_apply_singleton K univ MeasurableSet.univ
    simp only [indicator_univ] at h
    rw [h]; exact measure_ne_top _ _
  have hbd : ∀ a : Charges m, BddAbove (range fun _ : ℕ => plateCost U E a) := fun a =>
    ⟨plateCost U E a, by rintro _ ⟨n, rfl⟩; exact le_rfl⟩
  have hlat : latticeLaw r B (plateCost U E) J K := by
    obtain ⟨hl1, L, hL⟩ := N30_3Fin.limit_alg B r J (fun _ => p) p (fun _ => plateCost U E)
      (fun _ => hpJ) (fun _ a ha => by
        by_contra h
        refine ha (h4 a fun h0 => h ?_)
        show (K {J + a}).toReal = 0
        rw [h0]; rfl)
      (fun _ => ⟨fun a => G (w a), hf, hform⟩) (fun _ => hpar) (fun _ => hQ0) (fun _ _ => monotone_const)
      (fun _ => tendsto_const_nhds) hpJ (fun a _ _ => hbd a)
    refine ⟨inferInstance, fun a => ?_, L, fun a ha => ?_⟩
    · rw [← hp0]
      exact (hl1 a).trans ⟨fun h => h.1, fun h => ⟨h, hbd a⟩⟩
    · have h := hL a ha (hbd a)
      rw [range_const, csSup_singleton] at h
      exact h
  refine ⟨hlat, fun a ha => ⟨⟨_, hwp a ha⟩, ?_, fun g hg => ?_⟩⟩
  · exact N30_3Fin.positive_alg B r J p (plateCost U E) (fun a => G (w a)) hsum
      (fun _ => ENNReal.toReal_nonneg) hpJ hf hform hpar hQ0 a ha
  let gz : zsSub (U : Set ℂ) := ⟨g, hg.1, hg.2.1, hg.2.2.1⟩
  refine ⟨hcost a gz hg, ?_⟩
  have e1 := (h2 _ (hw𝒱 a ha) a ha (hwp a ha)).2
  have e2 : ∀ φ : Test U, N (J + a) φ = N J φ +
      r * ((∫ z, g z * φ z) - greenCov (points U \ S) (negLap g) φ) := fun φ => by
    have h := (N30_3FinPl.plate_min U W E a (w a) hE hW hA (hwp a ha)).2 gz hg φ
    rw [hW, N26_1Fin.coe_cmTestOn gz] at h
    rw [e1 φ, ← h]
  have e3 : ∀ φ : Test U, plateProj U S g φ = greenCov (points U \ S) (negLap g) φ := by
    refine Classical.epsilon_spec (p := fun v : Fld U => ∀ φ : Test U, v φ = greenCov (points U \ S) (negLap g) φ)
      ⟨regular U g - r⁻¹ • (N (J + a) - N J), fun φ => ?_⟩
    show regular U g φ - r⁻¹ * (N (J + a) φ - N J φ) = _
    rw [N26_1Fin.regular_zs gz.2.1.continuous, e2 φ]
    field_simp
    ring
  refine N25_2Pin.fld_ext fun φ => ?_
  show _ = N J φ + r * (regular U g φ - plateProj U S g φ)
  rw [e2 φ, e3 φ, N26_1Fin.regular_zs gz.2.1.continuous]

end IGBlueprint.Lib.N30_3FinCo
