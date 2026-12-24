/-
The window theorem for radial `SLE_q(ρ)` started from random initial data independent of the
noise: the product of a law of starts with a Brownian space.
-/
import IGBlueprint.Lib.SeamRadial
import IGBlueprint.Lib.RMkMeas

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE Complex
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N23_1
open IGBlueprint IGBlueprint.Lib ChartPath OneRad OneLaw ChartRad ChartProc ChartInst RadSew WinDet GapPath
  IGBlueprint.SeamCharts IGBlueprint.Lib.SW QuantumZipper.JS GapLimit InteractingSLE.Bessel

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {q ρ μ : ℝ}

/-- The start together with the noise up to time `t`. -/
def startFilt (hBm : ∀ r, Measurable (B r)) :
    Filtration ℝ≥0 (Prod.instMeasurableSpace : MeasurableSpace ((ℝ × ℝ) × Ω)) where
  seq t := MeasurableSpace.comap Prod.fst inferInstance ⊔
    MeasurableSpace.comap Prod.snd (natFilt hBm t)
  mono' _ _ h := sup_le_sup le_rfl (MeasurableSpace.comap_mono ((natFilt hBm).mono h))
  le' t := sup_le measurable_fst.comap_le
    ((MeasurableSpace.comap_mono ((natFilt hBm).le t)).trans measurable_snd.comap_le)

theorem isFilteredBrownianReal_start (m : Measure (ℝ × ℝ)) [IsProbabilityMeasure m]
    (hB : IsBrownianReal B P) (hBm : ∀ r, Measurable (B r)) :
    IsFilteredBrownianReal (startFilt hBm) (fun t (p : (ℝ × ℝ) × Ω) => B t p.2) (m.prod P) := by
  have hsnd : MeasurePreserving Prod.snd (m.prod P) P := measurePreserving_snd
  refine ⟨{ hasLaw := fun I => ?_, cont := ?_ }, fun t => ?_, fun s t hst => ?_⟩
  · exact (hB.toIsPreBrownianReal.hasLaw I).comp ⟨measurable_snd.aemeasurable, hsnd.map_eq⟩
  · exact hsnd.quasiMeasurePreserving.ae hB.cont
  · have h : Measurable[MeasurableSpace.comap Prod.snd (natFilt hBm t)]
        (fun p : (ℝ × ℝ) × Ω => B t p.2) :=
      (natFilt_adapted hBm t).comp (comap_measurable Prod.snd)
    exact h.mono le_sup_right le_rfl
  have h1 : Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (natFilt hBm s) P :=
    (InteractingSLE.OneForce.isFilteredBrownianReal_natFilt hB hBm).2.2 s t hst
  have hinc : Measurable fun ω => B t ω - B s ω := (hBm t).sub (hBm s)
  change Indep (MeasurableSpace.comap (fun p : (ℝ × ℝ) × Ω => B t p.2 - B s p.2) inferInstance)
    (startFilt hBm s) (m.prod P)
  refine IndepSets.indep
    (m1 := MeasurableSpace.comap (fun p : (ℝ × ℝ) × Ω => B t p.2 - B s p.2) inferInstance)
    (m2 := startFilt hBm s) (μ := m.prod P)
    (p1 := {S | MeasurableSet[MeasurableSpace.comap (fun p : (ℝ × ℝ) × Ω => B t p.2 - B s p.2)
      inferInstance] S})
    (p2 := image2 (· ×ˢ ·) {A : Set (ℝ × ℝ) | MeasurableSet A}
      {C : Set Ω | MeasurableSet[natFilt hBm s] C})
    ((hinc.comp measurable_snd).comap_le) ((startFilt hBm).le s)
    (@MeasurableSpace.isPiSystem_measurableSet _
      (MeasurableSpace.comap (fun p : (ℝ × ℝ) × Ω => B t p.2 - B s p.2) inferInstance))
    (@isPiSystem_prod _ _ inferInstance (natFilt hBm s))
    (@MeasurableSpace.generateFrom_measurableSet _
      (MeasurableSpace.comap (fun p : (ℝ × ℝ) × Ω => B t p.2 - B s p.2) inferInstance)).symm
    (@generateFrom_prod _ _ inferInstance (natFilt hBm s)).symm ?_
  refine (IndepSets_iff _ _ _).2 fun t1 t2 ht1 ht2 => ?_
  obtain ⟨E, hE, rfl⟩ := ht1
  obtain ⟨A, hA, C, hC, rfl⟩ := ht2
  set D := (fun ω => B t ω - B s ω) ⁻¹' E with hD
  have e1 : (fun p : (ℝ × ℝ) × Ω => B t p.2 - B s p.2) ⁻¹' E = univ ×ˢ D := by
    ext p; simp [hD]
  have e2 : univ ×ˢ D ∩ A ×ˢ C = A ×ˢ (D ∩ C) := by
    rw [prod_inter_prod, univ_inter]
  have h2 : P (D ∩ C) = P D * P C := (Indep_iff _ _ _).1 h1 D C ⟨E, hE, rfl⟩ hC
  rw [e1, e2, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, measure_univ, one_mul, h2]
  ring

/-- The drift of the gap along the constructed path. -/
def fE (q ρ μ : ℝ) (B : ℝ≥0 → Ω → ℝ) (p : ℝ × Ω) (r : ℝ) : ℝ :=
  (ρ + 2) / 2 * Real.cot (gapPath q ρ μ p.1 B p.2 r.toNNReal / 2) - q * μ

/-- The measurable good set of pairs `(start, sample)`: the construction is finite, its drift is
integrable, and the gap equation holds at rational times. -/
def goodSet (q ρ μ : ℝ) (B : ℝ≥0 → Ω → ℝ) : Set (ℝ × Ω) :=
  {p | Fin q ρ μ p.1 B p.2 ∧
    (∀ N : ℕ, ∫⁻ r in Icc (-(N : ℝ)) N, ‖fE q ρ μ B p r‖ₑ < ⊤) ∧
    ∀ c : ℚ, gapPath q ρ μ p.1 B p.2 (c : ℝ).toNNReal =
      p.1 + B (c : ℝ).toNNReal p.2 * -Real.sqrt q +
        ∫ r in Ioc (0 : ℝ) ((c : ℝ).toNNReal : ℝ), fE q ρ μ B p r}

theorem measurableSet_goodSet (hBm : ∀ r, Measurable (B r)) (hBc : ∀ ω, Continuous (B · ω))
    (hq : 0 < q) (hρ : -2 < ρ) : MeasurableSet (goodSet q ρ μ B) := by
  classical
  have ha : 0 < (ρ + 2) / 2 := by linarith
  have hfin := RMk.measurableSet_fin2 (μ := μ) hBm hBc hq hρ
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ≥0 → ℝ × Ω → ℝ, G = fun t p =>
      if Fin q ρ μ p.1 B p.2 then gapPath q ρ μ p.1 B p.2 t else 0 := ⟨_, rfl⟩
  have hG1 : ∀ t p, Fin q ρ μ p.1 B p.2 → G t p = gapPath q ρ μ p.1 B p.2 t := fun t p h => by
    rw [hGdef]; exact if_pos h
  have hG2 : ∀ t p, ¬ Fin q ρ μ p.1 B p.2 → G t p = 0 := fun t p h => by
    rw [hGdef]; exact if_neg h
  have hGm : ∀ t, Measurable (G t) := fun t => by
    rw [hGdef]
    exact Measurable.ite hfin (RMk.measurable_gapPath2 (μ := μ) hBm hBc hq hρ t) measurable_const
  have hGc : ∀ p, Continuous fun t => G t p := fun p => by
    by_cases h : Fin q ρ μ p.1 B p.2
    · simp only [hG1 _ p h]
      exact continuous_gLim hBc ha h.1
    · simp only [hG2 _ p h]; exact continuous_const
  have hGu : Measurable (Function.uncurry G) :=
    (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable hGc
      fun t => (hGm t).stronglyMeasurable).measurable
  let F : (ℝ × Ω) × ℝ → ℝ := fun z =>
    (ρ + 2) / 2 * Real.cot (G z.2.toNNReal z.1 / 2) - q * μ
  have hF : Measurable F := by
    have h1 : Measurable fun z : (ℝ × Ω) × ℝ => G z.2.toNNReal z.1 :=
      hGu.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)
    exact ((GapContraction.measurable_cot'.comp (h1.div_const 2)).const_mul _).sub_const _
  have hfF : ∀ p : ℝ × Ω, Fin q ρ μ p.1 B p.2 → ∀ r, fE q ρ μ B p r = F (p, r) := fun p h r => by
    simp only [fE, F, hG1 _ p h]
  have e : goodSet q ρ μ B = {p | Fin q ρ μ p.1 B p.2} ∩
      (⋂ N : ℕ, {p | ∫⁻ r in Icc (-(N : ℝ)) N, ‖F (p, r)‖ₑ < ⊤}) ∩
      (⋂ c : ℚ, {p | G (c : ℝ).toNNReal p = p.1 + B (c : ℝ).toNNReal p.2 * -Real.sqrt q +
        ∫ r in Ioc (0 : ℝ) ((c : ℝ).toNNReal : ℝ), F (p, r)}) := by
    ext p
    simp only [goodSet, mem_setOf_eq, mem_inter_iff, mem_iInter]
    rw [and_assoc]
    refine and_congr_right fun h => ?_
    have h1 : fE q ρ μ B p = fun r => F (p, r) := funext (hfF p h)
    have h2 : ∀ t, G t p = gapPath q ρ μ p.1 B p.2 t := fun t => hG1 t p h
    rw [h1]
    simp only [h2]
  rw [e]
  refine (MeasurableSet.inter hfin (MeasurableSet.iInter fun N => ?_)).inter
    (MeasurableSet.iInter fun c => ?_)
  · exact measurableSet_lt (hF.enorm.lintegral_prod_right') measurable_const
  · refine measurableSet_eq_fun (hGm _) ?_
    have hBm2 : Measurable fun p : ℝ × Ω => B (c : ℝ).toNNReal p.2 := (hBm _).comp measurable_snd
    exact (measurable_fst.add (hBm2.mul_const _)).add
      (hF.stronglyMeasurable.integral_prod_right').measurable

theorem goodE_of_goodSet (hBc : ∀ ω, Continuous (B · ω)) (hρ : -2 < ρ) {p : ℝ × Ω}
    (h : p ∈ goodSet q ρ μ B) : GoodE q ρ μ p.1 B p.2 := by
  obtain ⟨hfin, hint, heq⟩ := h
  have ha : 0 < (ρ + 2) / 2 := by linarith
  refine ⟨hfin, fun t => ?_⟩
  have hfm : Measurable (fE q ρ μ B p) := by
    have hc : Continuous fun r : ℝ => gapPath q ρ μ p.1 B p.2 r.toNNReal :=
      GapProps.continuous_gLim_real hBc ha hfin.1
    exact ((GapContraction.measurable_cot'.comp (hc.measurable.div_const 2)).const_mul _).sub_const _
  have hii : ∀ a b : ℝ, IntervalIntegrable (fE q ρ μ B p) volume a b := fun a b => by
    obtain ⟨N, hN⟩ := exists_nat_ge (max |a| |b|)
    have h1 : IntegrableOn (fE q ρ μ B p) (Icc (-(N : ℝ)) N) volume :=
      ⟨hfm.aestronglyMeasurable, hint N⟩
    rw [intervalIntegrable_iff]
    refine h1.mono_set fun r hr => ?_
    have ha1 : |a| ≤ N := (le_max_left _ _).trans hN
    have hb1 : |b| ≤ N := (le_max_right _ _).trans hN
    have h2 := abs_le.1 ha1
    have h3 := abs_le.1 hb1
    exact ⟨(le_min h2.1 h3.1).trans hr.1.le, hr.2.trans (max_le h2.2 h3.2)⟩
  have hL : Continuous fun r : ℝ => gapPath q ρ μ p.1 B p.2 r.toNNReal :=
    GapProps.continuous_gLim_real hBc ha hfin.1
  have hR : Continuous fun r : ℝ => p.1 + B r.toNNReal p.2 * -Real.sqrt q +
      ∫ u in (0 : ℝ)..(r.toNNReal : ℝ), fE q ρ μ B p u :=
    (continuous_const.add (((hBc p.2).comp continuous_real_toNNReal).mul continuous_const)).add
      ((intervalIntegral.continuous_primitive hii 0).comp
        (NNReal.continuous_coe.comp continuous_real_toNNReal))
  have hLR := Rat.denseRange_cast.equalizer hL hR (funext fun c => by
    simp only [Function.comp_apply]
    rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg _)]
    exact heq c)
  have := congrFun hLR (t : ℝ)
  simp only [Real.toNNReal_coe] at this
  exact this

theorem ae_mem_goodSet (hB : IsBrownianReal B P) (hBm : ∀ r, Measurable (B r))
    (hBc : ∀ ω, Continuous (B · ω)) (hρ : -2 < ρ) {x : ℝ} (hx : x ∈ Icc 0 (2 * π)) :
    ∀ᵐ ω ∂P, (x, ω) ∈ goodSet q ρ μ B := by
  have ha : 0 < (ρ + 2) / 2 := by linarith
  filter_upwards [ae_goodE (q := q) (μ := μ) hB hBm hBc hρ hx] with ω h
  have hg := goodGap_gapPath (μ := μ) hBc hρ h.1 h.2
  refine ⟨h.1, fun N => ?_, fun c => ?_⟩
  · have hcot : IntervalIntegrable (fun u : ℝ => Real.cot (gapPath q ρ μ x B ω u.toNNReal / 2))
        volume 0 N := by
      have := GapContraction.intervalIntegrable_cot hg.1 (hg.2.2.1 (N : ℝ≥0))
      simpa using this
    have hpos : IntervalIntegrable (fE q ρ μ B (x, ω)) volume 0 N :=
      (hcot.const_mul _).sub intervalIntegrable_const
    have hneg : IntervalIntegrable (fE q ρ μ B (x, ω)) volume (-(N : ℝ)) 0 := by
      refine (intervalIntegrable_const (c := fE q ρ μ B (x, ω) 0)).congr fun u hu => ?_
      have hu' : u ≤ 0 := by
        rw [uIoc_of_le (neg_nonpos.2 N.cast_nonneg)] at hu
        exact hu.2
      simp only [fE, Real.toNNReal_of_nonpos hu', Real.toNNReal_zero]
    have h2 := hneg.trans hpos
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by
      have := (N.cast_nonneg : (0 : ℝ) ≤ N); linarith)] at h2
    exact h2.2
  · have h2 := h.2 (c : ℝ).toNNReal
    rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg _)] at h2
    exact h2

/-- **The radial tip has shadow covers, random start.** The statement of `ae_cut_window_shadow`
for a start `(w, x)` of any law with `x ∈ [0, 2π]`, independent of the noise. -/
theorem ae_random_window_shadow {m : Measure (ℝ × ℝ)} [IsProbabilityMeasure m]
    (hm : ∀ᵐ z ∂m, z.2 ∈ Icc 0 (2 * π))
    (hq : flowing q) (hρ : -2 < ρ)
    (hB : IsBrownianReal B P) (hBm : ∀ r, Measurable (B r)) (hBc : ∀ ω, Continuous (B · ω))
    (s : ℝ≥0) (pole : ℝ) (k : ℤ) (n : ℕ) :
    ∀ᵐ z ∂m.prod P, let r := radProc q ρ μ z.1.1 z.1.2 B z.2
      AvoidsMod pole (r.V 0 s) →
      ∀ T : ℝ, 0 < T → T < 1 →
      (∀ a ∈ Icc 0 T, Yp (1/((n : ℝ)+1)/4) (pole - wOf r.W s 0 - 2*π*k)
        (wOf r.W s) a ∈ Icc (1/((n : ℝ)+1)) (2*π-1/((n : ℝ)+1))) →
      (∀ a ∈ Icc 0 T, r.V 0 (s+a.toNNReal) - r.W (s+a.toNNReal) ∈ Ioo 0 (2*π)) →
      ∀ t0 : ℝ≥0, 0 < t0 → (t0 : ℝ) ≤ T →
        ShadowCovered (radialTip (shiftW r.W s) '' Icc t0 T.toNNReal) := by
  set Q := m.prod P with hQ
  set 𝓗s : Filtration ℝ≥0 (Prod.instMeasurableSpace : MeasurableSpace ((ℝ × ℝ) × Ω)) :=
    usualAugmentation (LP.LP4HB.shiftFiltration (startFilt hBm) s) Q with h𝓗s
  let p := prmOf pole k n
  let ws : ℝ≥0 → (ℝ × ℝ) × Ω → ℝ := fun r z => wS q ρ μ z.1.1 z.1.2 B s r z.2
  let gs : ℝ≥0 → (ℝ × ℝ) × Ω → ℝ := fun r z => gS q ρ μ z.1.1 z.1.2 B s r z.2
  let βs : ℝ≥0 → (ℝ × ℝ) × Ω → ℝ := fun r z => βS B s r z.2
  have hq0 : 0 < q := hq.1
  have hφm : Measurable fun z : (ℝ × ℝ) × Ω => (z.1.2, z.2) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  obtain ⟨N, hN⟩ : ∃ N : Set ((ℝ × ℝ) × Ω), N = {z | (z.1.2, z.2) ∈ goodSet q ρ μ B}ᶜ := ⟨_, rfl⟩
  have hSm : MeasurableSet {z : (ℝ × ℝ) × Ω | (z.1.2, z.2) ∈ goodSet q ρ μ B} :=
    hφm (measurableSet_goodSet hBm hBc hq0 hρ)
  have hNm : MeasurableSet N := hN ▸ hSm.compl
  have hgood : ∀ᵐ z ∂Q, (z.1.2, z.2) ∈ goodSet q ρ μ B := by
    refine (Measure.ae_prod_iff_ae_ae
      (p := fun z : (ℝ × ℝ) × Ω => (z.1.2, z.2) ∈ goodSet q ρ μ B) hSm).2 ?_
    filter_upwards [hm] with z hz
    exact ae_mem_goodSet (q := q) (μ := μ) hB hBm hBc hρ hz
  have hN0 : Q N = 0 := by rw [hN]; exact ae_iff.1 hgood
  have hGd : MeasurableSet[𝓗s 0] Nᶜ := (Ito.measurableSet_usualAugmentation_of_null hNm hN0 0).compl
  have hGood : ∀ z ∈ Nᶜ, GoodE q ρ μ z.1.2 B z.2 := fun z hz => by
    have h : (z.1.2, z.2) ∈ goodSet q ρ μ B := by
      rw [hN, compl_compl] at hz; exact hz
    exact goodE_of_goodSet (p := (z.1.2, z.2)) hBc hρ h
  -- measurability of the two processes
  have hbm' := RMk.measurable_bsh hBm (-Real.sqrt q)
  have hbc' := RMk.continuous_bsh hBc (-Real.sqrt q)
  have hFin : ∀ t, MeasurableSet[𝓗s t] {z : (ℝ × ℝ) × Ω | Fin q ρ μ z.1.2 B z.2} := fun t => by
    have h1 : MeasurableSet {z : (ℝ × ℝ) × Ω | Fin q ρ μ z.1.2 B z.2} :=
      hφm (RMk.measurableSet_fin2 (μ := μ) hBm hBc hq0 hρ)
    have h2 : Q {z : (ℝ × ℝ) × Ω | Fin q ρ μ z.1.2 B z.2}ᶜ = 0 :=
      measure_mono_null (fun z hz => by
        intro h
        exact hz h.1) (ae_iff.1 hgood)
    simpa using (Ito.measurableSet_usualAugmentation_of_null (𝓕 :=
      LP.LP4HB.shiftFiltration (startFilt hBm) s) h1.compl h2 t).compl
  have hrad : ∀ r : ℝ≥0, Measurable[𝓗s r] (fun z : (ℝ × ℝ) × Ω =>
        (radProc q ρ μ z.1.1 z.1.2 B z.2).W (s + r)) ∧
      Measurable[𝓗s r] (fun z : (ℝ × ℝ) × Ω =>
        (radProc q ρ μ z.1.1 z.1.2 B z.2).V 0 (s + r)) := by
    intro r
    have hle : startFilt hBm (s + r) ≤ 𝓗s r :=
      Ito.le_usualAugmentation (LP.LP4HB.shiftFiltration (startFilt hBm) s) Q r
    have hφF : Measurable[startFilt hBm (s + r), natFilt hbm' (s + r)]
        (fun z : (ℝ × ℝ) × Ω => (z.1.2, z.2)) := by
      refine measurable_iff_comap_le.2 ?_
      change MeasurableSpace.comap (fun z : (ℝ × ℝ) × Ω => (z.1.2, z.2)) (⨆ (u : ℝ≥0) (_ : u ≤ s + r),
        (inferInstance : MeasurableSpace ℝ).comap (RMk.bsh (-Real.sqrt q) B u)) ≤ _
      simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
      refine iSup₂_le fun u hu => ?_
      have h1 : Measurable[startFilt hBm (s + r)] (fun z : (ℝ × ℝ) × Ω => B u z.2) := by
        have h : Measurable[MeasurableSpace.comap Prod.snd (natFilt hBm (s + r))]
            (fun z : (ℝ × ℝ) × Ω => B u z.2) :=
          ((natFilt_adapted hBm u).mono ((natFilt hBm).mono hu) le_rfl).comp
            (comap_measurable Prod.snd)
        exact h.mono le_sup_right le_rfl
      have h2 : Measurable[startFilt hBm (s + r)] (fun z : (ℝ × ℝ) × Ω => z.1.2) := by
        have h : Measurable[MeasurableSpace.comap Prod.fst inferInstance]
            (fun z : (ℝ × ℝ) × Ω => z.1.2) := measurable_snd.comp (comap_measurable Prod.fst)
        exact h.mono le_sup_left le_rfl
      exact (h1.add (h2.div_const _)).comap_le
    have hz1 : Measurable[𝓗s r] (fun z : (ℝ × ℝ) × Ω => z.1.1) := by
      have h : Measurable[MeasurableSpace.comap Prod.fst inferInstance]
          (fun z : (ℝ × ℝ) × Ω => z.1.1) := measurable_fst.comp (comap_measurable Prod.fst)
      exact (h.mono (le_sup_left : _ ≤ startFilt hBm (s + r)) le_rfl).mono hle le_rfl
    have hz2 : Measurable[𝓗s r] (fun z : (ℝ × ℝ) × Ω => z.1.2) := by
      have h : Measurable[MeasurableSpace.comap Prod.fst inferInstance]
          (fun z : (ℝ × ℝ) × Ω => z.1.2) := measurable_snd.comp (comap_measurable Prod.fst)
      exact (h.mono (le_sup_left : _ ≤ startFilt hBm (s + r)) le_rfl).mono hle le_rfl
    have ha : 0 < (ρ + 2) / 2 := by linarith
    have hG : Measurable[𝓗s r] (fun z : (ℝ × ℝ) × Ω => gapPath q ρ μ z.1.2 B z.2 (s + r)) := by
      have h := (gLim_measurable (m := q * μ) (e := -Real.sqrt q) (x := 0) (natFilt hbm')
        (natFilt_adapted hbm') hbc' ha (s + r)).comp hφF
      have h' := h.mono hle le_rfl
      convert h' using 1
      funext z
      rw [RMk.gapPath_bsh hBc hq0 hρ z.1.2 z.2]
      rfl
    have hC : Measurable[𝓗s r] (fun z : (ℝ × ℝ) × Ω =>
        cotInt (gapPath q ρ μ z.1.2 B z.2) (s + r)) := by
      have h := (measurable_cotInt_gLim (m := q * μ) (e := -Real.sqrt q) (x := 0) (natFilt hbm')
        (natFilt_adapted hbm') hbc' ha (le_refl (s + r))).comp hφF
      have h' := h.mono hle le_rfl
      convert h' using 1
      funext z
      rw [RMk.gapPath_bsh hBc hq0 hρ z.1.2 z.2]
      rfl
    constructor
    · simp only [radProc_W]
      exact Measurable.ite (hFin r) (((hz1.add hz2).add hC).sub hG) measurable_const
    · simp only [radProc_V, if_true]
      exact Measurable.ite (hFin r) ((hz1.add hz2).add hC) measurable_const
  have hwm : StronglyAdapted 𝓗s ws := fun r => (hrad r).1.stronglyMeasurable
  have hgm : StronglyAdapted 𝓗s gs := fun r => ((hrad r).2.sub (hrad r).1).stronglyMeasurable
  have hwc : ∀ z, Continuous (ws · z) := fun z => continuous_wS hBc hρ s z.2
  have hgc : ∀ z, Continuous (gs · z) := fun z => continuous_gS hBc hρ s z.2
  have hβ : IsFilteredBrownianReal 𝓗s βs Q :=
    Ito.isFilteredBrownianReal_usualAugmentation
      (LP.LP4HB.isFilteredBrownianReal_shift (isFilteredBrownianReal_start m hB hBm) s)
  have hε : 0 < p.ε := by simp only [p,prmOf]; positivity
  have hε4 : 4*p.ε ≤ π := by
    simp only [p,prmOf]
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    linarith [Real.pi_gt_three]
  have hεπ : p.ε < π := by linarith
  have h4 : 4*p.ε = 1 / ((n : ℝ)+1) := by dsimp [p,prmOf]; ring
  have hCanon := ae_canonW_holder (P := Q) (𝓗 := 𝓗s) (p := p) (μ := μ) hq hε hε4 hρ
    hwm hwc hgm hgc hβ (fun z => continuous_βS hBc s z.2) (fun z => βS_zero s z.2) hGd
    (fun z hz => goodPath_of_goodE hq.1 hρ hBc (hGood z hz) s)
    (fun z hz T hT => gapOn_of_goodE hq.1 hρ hBc (hGood z hz) s hT)
  have hNc : ∀ᵐ z ∂Q, z ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
  filter_upwards [hCanon,hNc] with z hCanon hz
  dsimp only
  intro hav T hT hTc hin hgap t0 ht0 ht0T
  have hy0 := y0_wS (q := q) (ρ := ρ) (μ := μ) (w := z.1.1) (x := z.1.2) (B := B) s pole k n z.2
  have hin' : ∀ a ∈ Icc 0 T, Yp p.ε (y0 p ws z) (rp ws z) a ∈ Icc (4*p.ε) (2*π-4*p.ε) := by
    intro a ha
    change Yp p.ε (y0 (prmOf pole k n) (wS q ρ μ z.1.1 z.1.2 B s) z.2)
      (rp (wS q ρ μ z.1.1 z.1.2 B s) z.2) a ∈ _
    rw [hy0,rp_wS,h4]
    exact hin a ha
  have hy4 : y0 p ws z ∈ Icc (4*p.ε) (2*π-4*p.ε) := by
    have h := hin' 0 ⟨le_rfl,hT.le⟩
    rwa [ChartInst.Yp_zero hwc hε hεπ] at h
  have hyI : y0 p ws z ∈ Ioo 0 (2*π) := ⟨by linarith [hy4.1],by linarith [hy4.2]⟩
  have hC := hCanon hz hy4 (sin_ne_of_avoids (B := B) s pole k n (ω := z.2) hav)
  have ha : 0 < a0F p ws gs z := aOf_pos hyI
  exact shadowCovered_radialTip (p := p) (w := ws) (g := gs) (ω := z) (hwc z) hε hεπ ha hT hTc
    hin' hgap hC ht0 ht0T

end IGBlueprint.Lib.N23_1
