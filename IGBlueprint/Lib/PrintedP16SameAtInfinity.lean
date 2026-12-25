import IGBlueprint.Lib.PrintedP16SameAtInfinityDct

/-!
# The same boundary conditions far away, in the frame of the seed
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MeasurableSpace
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin LQGMetric
open IGBlueprint.Lib.N25_7Fin (n25_7_of_prescription exists_algebra remote_ne tv_le_of_algebra)

/-- **The same boundary conditions far away**, in the frame of the seed. -/
theorem sameAtInfinity (p : Seed) (hp : p.good) (J : Measure (PlanePair p))
    (hJ : PlanePrescription p J) (hJf : J.map Prod.fst = p.rayLaw) (τ : PlaneRay → EReal)
    (hcs : CurveStop p.rayLaw τ) : SameAtInfinity p J τ := by
  obtain ⟨hτ, hbot, hstop⟩ := hcs
  have : IsProbabilityMeasure J := hJ.1
  have hr : 0 < p.r := IGBlueprint.Lib.N21_2.seed_r_pos hp
  have hW : IsWPField (wpField p.r) :=
    Classical.epsilon_spec (IGBlueprint.Lib.N21_2.exists_isWPField hr)
  have : IsProbabilityMeasure (wpField p.r) := hW.1
  have hsnd : J.map Prod.snd = wpField p.r :=
    IGBlueprint.Lib.N21_2.isWPField_unique hr hJ.2.1 hW
  set F : ℕ → MeasurableSpace (PlanePair p) :=
    fun n => readSigma J (fun x => x.1.record p.ρ (stopAt τ n x.1)) with hF
  have hmono : Monotone F := readSigma_stop_mono p hp J hJf hτ hbot
  have hGF : curveSigma p J τ = ⨆ n, F n :=
    iSup_congr fun n => readSigma_curve_record p hp J hJf (aemeasurable_stopAt hτ n)
  have hGle : curveSigma p J τ ≤ (inferInstance : MeasurableSpace (PlanePair p)) := by
    rw [hGF]; exact iSup_le fun n => IGBlueprint.Lib.N21_3.readSigma_le _ _
  have hbJ : ∀ᵐ x ∂J, τ x.1 ≠ ⊥ := by
    have h := hbot
    rw [← hJf] at h
    exact ae_of_ae_map measurable_fst.aemeasurable h
  have hτJ : ∀ᵐ x ∂J, τ x.1 = hτ.mk τ x.1 := by
    have h : ∀ᵐ e ∂J.map Prod.fst, τ e = hτ.mk τ e := by
      rw [hJf]; exact hτ.ae_eq_mk
    exact ae_of_ae_map measurable_fst.aemeasurable h
  intro ε hε
  set T : Set (PlanePair p) := {x | hτ.mk τ x.1 ≠ ⊤} with hTdef
  set S : ℕ → Set (PlanePair p) := fun m => {x | hτ.mk τ x.1 < ((m : ℝ) : EReal)} with hSdef
  have hmk : Measurable fun x : PlanePair p => hτ.mk τ x.1 := hτ.measurable_mk.comp measurable_fst
  have hT : MeasurableSet T := (hmk (measurableSet_singleton ⊤)).compl
  have hS : ∀ m, MeasurableSet (S m) := fun m => measurableSet_lt hmk measurable_const
  -- most of the finite times are below a large `m`
  obtain ⟨m, hm⟩ : ∃ m : ℕ, J.real (T \ S m) ≤ ε / 4 :=
    exists_nat_small J _ hmk (by positivity)
  -- the conditional law of the field at the stop `min τ m`
  obtain ⟨K, hK, htail⟩ := n25_7_of_prescription p hp J hJ hJf (stopAt τ m)
    (recordStop_of_curveStop p hp (aemeasurable_stopAt hτ m) (curveStop_stopAt p hbot hstop m))
  obtain ⟨hHm, -, hKm, hKp, hgiv⟩ := hK
  have hKae : ∀ᵐ x ∂J, K (x.1.record p.ρ (stopAt τ m x.1)) = hKm.mk K (hHm.mk _ x) := by
    have h1 := ae_of_ae_map hHm hKm.ae_eq_mk
    filter_upwards [h1, hHm.ae_eq_mk] with x a b
    rw [a, b]
  set B1 : Set (PlanePair p) := {x | hKm.mk K (hHm.mk _ x) univ = 1} with hB1def
  have hKH : Measurable fun x => hKm.mk K (hHm.mk
      (fun x : PlanePair p => x.1.record p.ρ (stopAt τ m x.1)) x) :=
    hKm.measurable_mk.comp hHm.measurable_mk
  have hB1 : MeasurableSet B1 :=
    ((Measure.measurable_coe MeasurableSet.univ).comp hKH) (measurableSet_singleton 1)
  let κ : Kernel (PlanePair p) (WPField p.r) :=
    ⟨B1.piecewise (fun x => hKm.mk K (hHm.mk _ x)) (fun _ => wpField p.r),
      Measurable.piecewise hB1 hKH measurable_const⟩
  have hin : ∀ x ∈ B1, κ x = hKm.mk K (hHm.mk _ x) := fun x hx => by
    change B1.piecewise (fun x => hKm.mk K (hHm.mk
      (fun x : PlanePair p => x.1.record p.ρ (stopAt τ m x.1)) x)) (fun _ => wpField p.r) x = _
    exact Set.piecewise_eq_of_mem _ _ _ hx
  have hout : ∀ x ∉ B1, κ x = wpField p.r := fun x hx => by
    change B1.piecewise (fun x => hKm.mk K (hHm.mk
      (fun x : PlanePair p => x.1.record p.ρ (stopAt τ m x.1)) x)) (fun _ => wpField p.r) x = _
    exact Set.piecewise_eq_of_notMem _ _ _ hx
  have : IsMarkovKernel κ := ⟨fun x => by
    by_cases hx : x ∈ B1
    · rw [hin x hx]
      exact ⟨hx⟩
    · rw [hout x hx]
      infer_instance⟩
  have hκ : ∀ᵐ x ∂J, κ x = K (x.1.record p.ρ (stopAt τ m x.1)) := by
    have h1 := ae_of_ae_map hHm hKp
    filter_upwards [h1, hKae] with x a b
    have hx : x ∈ B1 := by
      change hKm.mk K (hHm.mk _ x) univ = 1
      rw [← b]
      exact a.measure_univ
    rw [b]
    exact hin x hx
  clear_value κ
  -- where the time is below `m`, the information is that of the time `min τ m`
  have hsupA : ∀ E, MeasurableSet[curveSigma p J τ] E → MeasurableSet[F m] (S m ∩ E) :=
    curveSigma_below p hp J hJf τ hτ hbot m
  -- the kernel on the events of the curve up to `τ` below `m`
  have hrect : ∀ E B, MeasurableSet[curveSigma p J τ] E → MeasurableSet B →
      J (S m ∩ E ∩ Prod.snd ⁻¹' B) = ∫⁻ x in S m ∩ E, κ x B ∂J := by
    intro E B hE hB
    obtain ⟨-, D, hDobs, hD⟩ := IGBlueprint.Lib.N42_1Fin.mem_readSigma.1 (hsupA E hE)
    obtain ⟨A, hA, hAD⟩ := hDobs
    have hD' : (S m ∩ E : Set (PlanePair p)) =ᵐ[J]
        ((fun x : PlanePair p => x.1.record p.ρ (stopAt τ m x.1)) ⁻¹' A : Set (PlanePair p)) := by
      rw [hAD]
      exact eventuallyEqSet_iff.2 hD
    have e1 : J (S m ∩ E ∩ Prod.snd ⁻¹' B) =
        J ((fun x : PlanePair p => x.1.record p.ρ (stopAt τ m x.1)) ⁻¹' A ∩ Prod.snd ⁻¹' B) :=
      measure_congr (hD'.inter (ae_eq_refl (Prod.snd ⁻¹' B : Set (PlanePair p))))
    rw [e1, setLIntegral_congr hD']
    refine (hgiv A B hA hB).trans (lintegral_congr_ae (ae_restrict_of_ae (hκ.mono fun x hx => ?_)))
    change K (x.1.record p.ρ (stopAt τ m x.1)) B = κ x B
    rw [hx]
  have hpair : Measurable fun x : PlanePair p => (x, x.2) := measurable_id.prodMk measurable_snd
  have hle' : (curveSigma p J τ).prod (inferInstance : MeasurableSpace (WPField p.r)) ≤
      (Prod.instMeasurableSpace : MeasurableSpace (PlanePair p × WPField p.r)) :=
    sup_le_sup (MeasurableSpace.comap_mono hGle) le_rfl
  have hagree : ∀ C0 : Set (PlanePair p × WPField p.r),
      MeasurableSet[(curveSigma p J τ).prod (inferInstance : MeasurableSpace (WPField p.r))] C0 →
      (J.restrict (S m)).map (fun x => (x, x.2)) C0 = (J.restrict (S m) ⊗ₘ κ) C0 := by
    intro C0 hC0
    have hkey : ∀ E B, MeasurableSet[curveSigma p J τ] E → MeasurableSet B →
        (J.restrict (S m)).map (fun x => (x, x.2)) (E ×ˢ B) =
          (J.restrict (S m) ⊗ₘ κ) (E ×ˢ B) := by
      intro E B hE hB
      have hE' : MeasurableSet E := hGle _ hE
      rw [Measure.map_apply hpair (hE'.prod hB), Measure.compProd_apply_prod hE' hB,
        Measure.restrict_apply (hpair (hE'.prod hB)), Measure.restrict_restrict hE',
        inter_comm E (S m)]
      refine Eq.trans ?_ (hrect E B hE hB)
      congr 1
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_prod]
      tauto
    refine ext_on_measurableSpace_of_generate_finite Prod.instMeasurableSpace
      (image2 (· ×ˢ ·) {E | MeasurableSet[curveSigma p J τ] E}
        {B : Set (WPField p.r) | MeasurableSet B}) ?_ hle' ?_ ?_ ?_ hC0
    · rintro _ ⟨E, hE, B, hB, rfl⟩
      exact hkey E B hE hB
    · exact (@generateFrom_prod _ _ (curveSigma p J τ) _).symm
    · exact @isPiSystem_prod _ _ (curveSigma p J τ) _
    · rw [← univ_prod_univ]
      exact hkey univ univ (@MeasurableSet.univ _ (curveSigma p J τ)) MeasurableSet.univ
  have hpm : ∀ R : ℝ, Measurable fun h : WPField p.r => h.part (remote R) := fun R =>
    IGBlueprint.Lib.N25_7Fin.measurable_part hr _
  have htv : ∀ᵐ x ∂J, Tendsto (fun R => tv ((κ x).map fun h => h.part (remote R))
      ((wpField p.r).map fun h => h.part (remote R))) atTop (𝓝 0) := by
    filter_upwards [ae_of_ae_map hHm htail, hκ] with x a b
    rw [b]
    exact a
  have hd := tendsto_integral_tv_part hr (J.restrict (S m)) κ (wpField p.r)
    (ae_restrict_of_ae htv)
  filter_upwards [hd.eventually_le_const (show (0 : ℝ) < ε / 2 by positivity)] with R hR
  intro C hC
  have hC' : MeasurableSet[MeasurableSpace.comap
      (Prod.map id fun x : PlanePair p => x.2.part (remote R))
      ((curveSigma p J τ).prod (inferInstance : MeasurableSpace (ModField (remote R) p.r)))] C := by
    have h : (curveSigma p J τ).prod (outerSigma p R) ≤ MeasurableSpace.comap
        (Prod.map id fun x : PlanePair p => x.2.part (remote R))
        ((curveSigma p J τ).prod (inferInstance : MeasurableSpace (ModField (remote R) p.r))) := by
      refine (sup_le_sup le_rfl
        (MeasurableSpace.comap_mono (outerSigma_le_part p hr R))).trans (le_of_eq ?_)
      simp only [MeasurableSpace.prod, MeasurableSpace.comap_sup, MeasurableSpace.comap_comp]
      rfl
    exact h _ hC
  obtain ⟨C1, hC1, hC1C⟩ := hC'
  set C0 : Set (PlanePair p × WPField p.r) :=
    Prod.map id (fun h : WPField p.r => h.part (remote R)) ⁻¹' C1 with hC0def
  have h0 : MeasurableSet[(curveSigma p J τ).prod
      (inferInstance : MeasurableSpace (WPField p.r))] C0 := by
    let := curveSigma p J τ
    exact (measurable_id.prodMap (hpm R)) hC1
  have hm0 : MeasurableSet C0 := hle' _ h0
  have hCC : ∀ x y : PlanePair p, (x, y) ∈ C ↔ (x, y.2) ∈ C0 := fun x y => by
    rw [← hC1C]; rfl
  -- the two laws below `m`
  have a1 : J.real (S m ∩ {x | (x, x) ∈ C}) =
      (∫⁻ x, κ x (Prod.mk x ⁻¹' C0) ∂J.restrict (S m)).toReal := by
    rw [← Measure.compProd_apply hm0, ← hagree C0 h0, Measure.map_apply hpair hm0,
      Measure.restrict_apply (hpair hm0), measureReal_def, inter_comm]
    congr 2
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, hCC]
  have a2 : (J.prod J).real {q | q.1 ∈ S m ∧ q ∈ C} =
      (∫⁻ x, wpField p.r (Prod.mk x ⁻¹' C0) ∂J.restrict (S m)).toReal := by
    have e : {q : PlanePair p × PlanePair p | q.1 ∈ S m ∧ q ∈ C} =
        (S m ×ˢ univ) ∩ Prod.map id Prod.snd ⁻¹' C0 := by
      ext ⟨x, y⟩
      simp only [mem_ofPred_eq, mem_inter_iff, mem_prod, mem_univ, and_true, mem_preimage,
        Prod.map_apply, id_eq, hCC]
    have hms : MeasurableSet {q : PlanePair p × PlanePair p | q.1 ∈ S m ∧ q ∈ C} := by
      rw [e]
      exact ((hS m).prod MeasurableSet.univ).inter ((measurable_id.prodMap measurable_snd) hm0)
    rw [measureReal_def, Measure.prod_apply hms, ← lintegral_indicator (hS m)]
    congr 1
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ S m
    · rw [indicator_of_mem hx, ← hsnd,
        Measure.map_apply measurable_snd (measurable_prodMk_left hm0)]
      congr 1
      ext y
      simp only [mem_preimage, mem_ofPred_eq, hx, true_and, hCC]
    · rw [indicator_of_notMem hx]
      have : (Prod.mk x ⁻¹' {q : PlanePair p × PlanePair p | q.1 ∈ S m ∧ q ∈ C}) = ∅ := by
        ext y
        simp [hx]
      rw [this, measure_empty]
  have a3 : |J.real (S m ∩ {x | (x, x) ∈ C}) - (J.prod J).real {q | q.1 ∈ S m ∧ q ∈ C}|
      ≤ ε / 2 := by
    have mf : Measurable fun x => κ x (Prod.mk x ⁻¹' C0) :=
      Kernel.measurable_kernel_prodMk_left hm0
    have mg : Measurable fun x => wpField p.r (Prod.mk x ⁻¹' C0) :=
      measurable_measure_prodMk_left hm0
    have hi : ∀ f : PlanePair p → ℝ≥0∞, Measurable f → (∀ x, f x ≤ 1) →
        Integrable (fun x => (f x).toReal) (J.restrict (S m)) := fun f hf h1 =>
      Integrable.of_bound hf.ennreal_toReal.aestronglyMeasurable 1
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
          exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h1 x))
    have i1 := hi _ mf fun x => prob_le_one
    have i2 := hi _ mg fun x => prob_le_one
    rw [a1, a2, ← integral_toReal mf.aemeasurable
        (Eventually.of_forall fun x => measure_lt_top _ _),
      ← integral_toReal mg.aemeasurable (Eventually.of_forall fun x => measure_lt_top _ _),
      ← integral_sub i1 i2]
    have hb : ∀ x, |(κ x (Prod.mk x ⁻¹' C0)).toReal - (wpField p.r (Prod.mk x ⁻¹' C0)).toReal| ≤
        tv ((κ x).map fun h => h.part (remote R))
          ((wpField p.r).map fun h => h.part (remote R)) := fun x => by
      have ht : MeasurableSet (Prod.mk x ⁻¹' C1) :=
        measurable_prodMk_left
          ((sup_le_sup (MeasurableSpace.comap_mono hGle) le_rfl :
            (curveSigma p J τ).prod (inferInstance : MeasurableSpace (ModField (remote R) p.r)) ≤
              Prod.instMeasurableSpace) _ hC1)
      have e : Prod.mk x ⁻¹' C0 =
          (fun h : WPField p.r => h.part (remote R)) ⁻¹' (Prod.mk x ⁻¹' C1) := rfl
      rw [e, ← Measure.map_apply (hpm R) ht, ← Measure.map_apply (hpm R) ht]
      exact IGBlueprint.Lib.N25_2.le_tv ht
    refine (abs_integral_le_integral_abs).trans (le_trans ?_ hR)
    exact integral_mono (i1.sub i2).abs
      (integrable_tv_part hr R (J.restrict (S m)) κ (wpField p.r)) hb
  -- the times which are finite but not below `m`
  have b1 : |J.real {x | τ x.1 ≠ ⊤ ∧ (x, x) ∈ C} - J.real (S m ∩ {x | (x, x) ∈ C})| ≤
      J.real (T \ S m) := by
    refine abs_real_sub_le ?_ ?_
    · filter_upwards [hτJ] with x hx
      change x ∈ S m ∩ {x | (x, x) ∈ C} → x ∈ {x : PlanePair p | τ x.1 ≠ ⊤ ∧ (x, x) ∈ C}
      rintro ⟨h1, h2⟩
      exact ⟨hx ▸ ne_top_of_lt h1, h2⟩
    · filter_upwards [hτJ] with x hx
      change x ∈ {x : PlanePair p | τ x.1 ≠ ⊤ ∧ (x, x) ∈ C} →
        x ∈ (S m ∩ {x | (x, x) ∈ C}) ∪ (T \ S m)
      rintro ⟨h1, h2⟩
      by_cases h : x ∈ S m
      · exact Or.inl ⟨h, h2⟩
      · exact Or.inr ⟨show hτ.mk τ x.1 ≠ ⊤ from hx ▸ h1, h⟩
  have b2 : |(J.prod J).real {q | τ q.1.1 ≠ ⊤ ∧ q ∈ C}
        - (J.prod J).real {q | q.1 ∈ S m ∧ q ∈ C}| ≤ J.real (T \ S m) := by
    have e : (J.prod J).real ((T \ S m) ×ˢ univ) = J.real (T \ S m) := by
      rw [measureReal_prod_prod, probReal_univ, mul_one]
    rw [← e]
    have hq := (Measure.quasiMeasurePreserving_fst (μ := J) (ν := J)).ae hτJ
    refine abs_real_sub_le ?_ ?_
    · filter_upwards [hq] with q hx
      change q ∈ {q : PlanePair p × PlanePair p | q.1 ∈ S m ∧ q ∈ C} →
        q ∈ {q : PlanePair p × PlanePair p | τ q.1.1 ≠ ⊤ ∧ q ∈ C}
      rintro ⟨h1, h2⟩
      exact ⟨hx ▸ ne_top_of_lt h1, h2⟩
    · filter_upwards [hq] with q hx
      change q ∈ {q : PlanePair p × PlanePair p | τ q.1.1 ≠ ⊤ ∧ q ∈ C} →
        q ∈ {q : PlanePair p × PlanePair p | q.1 ∈ S m ∧ q ∈ C} ∪ (T \ S m) ×ˢ univ
      rintro ⟨h1, h2⟩
      by_cases h : q.1 ∈ S m
      · exact Or.inl ⟨h, h2⟩
      · exact Or.inr ⟨⟨show hτ.mk τ q.1.1 ≠ ⊤ from hx ▸ h1, h⟩, mem_univ _⟩
  rw [abs_le] at a3 b1 b2 ⊢
  constructor <;> linarith [a3.1, a3.2, b1.1, b1.2, b2.1, b2.2]

end IGBlueprint.PrintedIV
