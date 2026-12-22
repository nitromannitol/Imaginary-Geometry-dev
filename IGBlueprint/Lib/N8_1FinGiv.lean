import IGBlueprint.Lib.N8_1FinMart
import IGBlueprint.Lib.N7_3FinFit
import IGBlueprint.Lib.N6_2Assembly
import IGBlueprint.Lib.StrongMarkovGood

/-!
# Node 8.1: coarser observations, and a Borel set of regular stages

`given_coarsen`: a conditional law which depends on a coarser observation is a conditional law given that
observation. `Reg`: a Borel set of stages whose paths and charts stay in the closed half-plane, which
carries the stage law of every ready word.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N8_1Fin

open IGBlueprint
open IGBlueprint.Lib.N7_3Fin (cl_of_given exists_kernel_of_given Facts)
open IGBlueprint.Lib.StrongMarkov (DrvGood measurableSet_drvGood wP ηP measurable_wP continuous_wP
  wP_zero measurable_ηP continuous_ηP im_nonneg_of_rat)

section Coarsen

variable {Ω X Z Y : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace X]
  [MeasurableSpace Z] [StandardBorelSpace Z] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
  {P : Measure Ω} [IsFiniteMeasure P]

theorem given_coarsen {F : Ω → X} {G : Ω → Y} {K : X → Measure Y} (h : Given P F G K) {g : X → Z}
    (hg : Measurable g) {K' : Z → Measure Y} (hK : ∀ x, K x = K' (g x)) :
    Given P (fun ω => g (F ω)) G K' := by
  obtain ⟨L, hL, hKL⟩ := exists_kernel_of_given h
  have hKL' := ae_of_ae_map h.1 hKL
  set F0 := h.1.mk F with hF0
  set G0 := h.2.1.mk G with hG0
  have eF := h.1.ae_eq_mk
  have eG := h.2.1.ae_eq_mk
  have hF0m : Measurable F0 := h.1.measurable_mk
  have hG0m : Measurable G0 := h.2.1.measurable_mk
  have hgF : Measurable fun ω => g (F0 ω) := hg.comp hF0m
  let π : Ω → Z × Y := fun ω => (g (F0 ω), G0 ω)
  have hπ : Measurable π := hgF.prodMk hG0m
  have hQL : ∀ᵐ ω ∂P, (L (F0 ω) : Measure Y) = K' (Prod.fst (π ω)) := by
    filter_upwards [hKL', eF] with ω h1 h2
    show (L (F0 ω) : Measure Y) = K' (g (F0 ω))
    rw [← hK, show F0 ω = F ω from h2.symm, h1]
  obtain ⟨κ, hκ, hκe⟩ := AeFactor.conditional_of_ae hπ measurable_fst (G := Prod.snd) hG0m
    (Eventually.of_forall fun ω => rfl) (Q := fun ω => L (F0 ω))
    (fun A hA => (L.measurable_coe hA).comp hF0m) hQL
    (fun A₁ A hA₁ hA => by
      have h1 := h.2.2.2.2 (g ⁻¹' A₁) A (hg hA₁) hA
      have e1 : P {ω | (π ω).1 ∈ A₁ ∧ G0 ω ∈ A} = P {ω | F ω ∈ g ⁻¹' A₁ ∧ G ω ∈ A} := by
        refine measure_congr ?_
        filter_upwards [eF, eG] with ω h2 h3
        simp only [eq_iff_iff]
        show (g (F0 ω) ∈ A₁ ∧ G0 ω ∈ A) ↔ (g (F ω) ∈ A₁ ∧ G ω ∈ A)
        rw [show F0 ω = F ω from h2.symm, show G0 ω = G ω from h3.symm]
      have e2 : ((fun ω => (π ω).1) ⁻¹' A₁ : Set Ω) =ᵐ[P] F ⁻¹' (g ⁻¹' A₁) := by
        filter_upwards [eF] with ω h2
        simp only [eq_iff_iff]
        show g (F0 ω) ∈ A₁ ↔ g (F ω) ∈ A₁
        rw [show F0 ω = F ω from h2.symm]
      rw [e1, h1, Measure.restrict_congr_set e2]
      refine lintegral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [hKL', eF] with ω h2 h3
      rw [h2, show F0 ω = F ω from h3.symm]) (R := fun x μ => μ = K' x) hQL
  have hmap : (P.map π).map Prod.fst = P.map fun ω => g (F ω) := by
    rw [Measure.map_map measurable_fst hπ]
    exact Measure.map_congr (eF.mono fun ω h2 => by
      show g (F0 ω) = g (F ω)
      rw [show F0 ω = F ω from h2.symm])
  rw [hmap] at hκe
  refine ⟨hg.comp_aemeasurable h.1, h.2.1, (hmap ▸ hκ.2.2.1).congr hκe, ?_, fun A B hA hB => ?_⟩
  · have h1 := hκ.2.2.2.1
    rw [hmap] at h1
    filter_upwards [h1, hκe] with x h2 h3
    rwa [← h3]
  · have h1 := h.2.2.2.2 (g ⁻¹' A) B (hg hA) hB
    simp only [hK] at h1
    exact h1

omit [StandardBorelSpace Ω] [StandardBorelSpace Y] in
/-- A property which holds for the kernels holds for the output. -/
theorem ae_of_given {F : Ω → X} {G : Ω → Y} {K : X → Measure Y} (h : Given P F G K)
    {E : Set (X × Y)} (hE : MeasurableSet E) (he : ∀ᵐ ω ∂P, ∀ᵐ y ∂K (F ω), (F ω, y) ∈ E) :
    ∀ᵐ ω ∂P, (F ω, G ω) ∈ E := by
  obtain ⟨L, hL, hKL⟩ := exists_kernel_of_given h
  have hKL' := ae_of_ae_map h.1 hKL
  have hm := h.1.prodMk h.2.1
  have hc := (cl_of_given h hKL').test (Eᶜ.indicator 1) (measurable_one.indicator hE.compl)
  have h1 : ∫⁻ ω, ∫⁻ y, Eᶜ.indicator 1 (F ω, y) ∂L (F ω) ∂P = 0 := by
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [he, hKL'] with ω h2 h3
    rw [h3] at h2
    refine lintegral_eq_zero_of_ae_eq_zero (h2.mono fun y hy => ?_)
    exact indicator_of_notMem (fun h' : (F ω, y) ∈ Eᶜ => h' hy) _
  rw [h1] at hc
  have h2 : AEMeasurable (fun ω => Eᶜ.indicator (1 : X × Y → ℝ≥0∞) (F ω, G ω)) P :=
    (measurable_one.indicator hE.compl).comp_aemeasurable hm
  filter_upwards [(lintegral_eq_zero_iff' h2).1 hc] with ω h3
  by_contra hn
  rw [indicator_of_mem (show (F ω, G ω) ∈ Eᶜ from hn)] at h3
  exact one_ne_zero h3

end Coarsen

/-! ### Regular stages -/

/-- A Borel set of generated stages which are constant after their lifetime. -/
def Reg : Set Stage :=
  {a | a ∈ DrvGood ∧ a ∈ PathMeasurable.good ∧
    InteractingSLE.IsGeneratingTrace (fun t => wP t a) a.life (ηP a) ∧
    0 < a.life ∧ (∀ q : ℚ, 0 ≤ (a.η (q : ℝ).toNNReal).im) ∧
    (∀ q r : ℚ, a.life < ((q : ℝ).toNNReal : ℝ≥0∞) → a.life < ((r : ℝ).toNNReal : ℝ≥0∞) →
      a.W (q : ℝ).toNNReal = a.W (r : ℝ).toNNReal ∧ a.η (q : ℝ).toNNReal = a.η (r : ℝ).toNNReal)}

theorem measurableSet_reg : MeasurableSet Reg := by
  have hgen : MeasurableSet {a : Stage |
      InteractingSLE.IsGeneratingTrace (fun t => wP t a) a.life (ηP a)} :=
    InteractingSLE.Restart.RetLeaf.measurableSet_isGeneratingTrace measurable_wP continuous_wP
      wP_zero PathMeasurable.measurable_life measurable_ηP continuous_ηP
  have hW : ∀ t, Measurable fun a : Stage => a.W t := fun t =>
    (N2_3.measurable_drive_W_at t).comp N2_3.measurable_toDrive
  have hlt : ∀ q : ℚ, MeasurableSet {a : Stage | a.life < ((q : ℝ).toNNReal : ℝ≥0∞)} := fun q =>
    measurableSet_lt PathMeasurable.measurable_life measurable_const
  refine measurableSet_setOfPred.2 (Measurable.and (measurableSet_setOfPred.1 measurableSet_drvGood)
    (Measurable.and (measurableSet_setOfPred.1 PathMeasurable.measurableSet_good)
    (Measurable.and (measurableSet_setOfPred.1 hgen) (Measurable.and (measurableSet_setOfPred.1
      (measurableSet_lt measurable_const PathMeasurable.measurable_life))
    (Measurable.and (Measurable.forall fun q => ?_) (Measurable.forall fun q =>
      Measurable.forall fun r => Measurable.imp (measurableSet_setOfPred.1 (hlt q))
        (Measurable.imp (measurableSet_setOfPred.1 (hlt r)) (Measurable.and
          (measurableSet_setOfPred.1 (measurableSet_eq_fun (hW _) (hW _)))
          (measurableSet_setOfPred.1 (measurableSet_eq_fun (PathMeasurable.measurable_eta_at _)
            (PathMeasurable.measurable_eta_at _)))))))))))
  exact measurableSet_setOfPred.1 (measurableSet_le measurable_const
    (Complex.measurable_im.comp (PathMeasurable.measurable_eta_at _)))

/-- A continuous path which takes one value at the rational times after `L` is constant after `L`. -/
theorem const_after {E : Type*} [TopologicalSpace E] [T2Space E] {f : ℝ≥0 → E} (hf : Continuous f)
    {L : ℝ≥0} (h : ∀ q r : ℚ, L < (q : ℝ).toNNReal → L < (r : ℝ).toNNReal →
      f (q : ℝ).toNNReal = f (r : ℝ).toNNReal) {t : ℝ≥0} (ht : L ≤ t) : f t = f L := by
  obtain ⟨q, hq⟩ := exists_rat_gt (L : ℝ)
  have hq' : L < (q : ℝ).toNNReal := by rwa [Real.lt_toNNReal_iff_coe_lt]
  have key : ∀ t, L ≤ t → f t = f (q : ℝ).toNNReal := by
    intro t ht
    have h1 : ∀ n : ℕ, ∃ r : ℚ, (t : ℝ) < r ∧ (r : ℝ) < t + 1 / ((n : ℝ) + 1) := fun n =>
      exists_rat_btwn (by linarith [show 0 < 1 / ((n : ℝ) + 1) by positivity])
    choose r hr1 hr2 using h1
    have h2 : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 (t : ℝ)) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun n => (hr1 n).le)
        fun n => (hr2 n).le
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (t : ℝ)
    have h3 := (hf.tendsto _).comp ((continuous_real_toNNReal.tendsto _).comp h2)
    rw [Real.toNNReal_coe] at h3
    refine tendsto_nhds_unique h3 (tendsto_const_nhds.congr fun n => ?_)
    refine h q (r n) hq' ?_
    rw [Real.lt_toNNReal_iff_coe_lt]
    exact lt_of_le_of_lt (NNReal.coe_le_coe.2 ht) (hr1 n)
  rw [key t ht, key L le_rfl]

theorem reg_facts {a : Stage} (h : a ∈ Reg) : a.path.trace ⊆ closure half ∧
    (a.life ≠ ⊤ → ContinuousOn (a.zipChart a.life.toNNReal) (closure half) ∧
      MapsTo (a.zipChart a.life.toNNReal) (closure half) (closure half)) := by
  obtain ⟨hd, hg, hgen, hpos, him, hfr⟩ := h
  have hη : Continuous a.η := hg.1
  have e1 : (fun t => wP t a) = a.W := by
    funext t
    simp only [wP, ite_eq_left hd]
  have e2 : ηP a = a.η := by simp only [ηP, ite_eq_left hη]
  rw [e1, e2] at hgen
  have hG : a.generated := by
    refine ⟨hgen, fun t _ => im_nonneg_of_rat hη him t, fun t ht => ?_, fun hl => ?_⟩
    · have hl : a.life ≠ ⊤ := fun e => by rw [e] at ht; exact absurd ht (by simp)
      have hlT := ENNReal.coe_toNNReal hl
      refine const_after hη (fun q r h1 h2 => (hfr q r ?_ ?_).2) ?_
      · rw [← hlT]; exact_mod_cast h1
      · rw [← hlT]; exact_mod_cast h2
      · rw [← hlT] at ht; exact_mod_cast ht
    · have h := PathMeasurable.tendsto_of_good hg
      have hp : a.endPoint = pole := by simp [Stage.endPoint, hl]
      rw [hp] at h
      exact h
  refine ⟨N4_1.trace_path_subset hG, fun hl => ?_⟩
  have hlT : a.life = a.life.toNNReal := (ENNReal.coe_toNNReal hl).symm
  have hpos' : 0 < a.life.toNNReal := ENNReal.toNNReal_pos hpos.ne' hl
  obtain ⟨η, -, hF⟩ := N7_3Fin.exists_ext Word.bare hd.1.1 hd.2 hG hlT fun t ht =>
    const_after hd.1.1 (fun q r h1 h2 => (hfr q r (by rw [hlT]; exact_mod_cast h1)
      (by rw [hlT]; exact_mod_cast h2)).1) ht
  have hc := N6_4Fin.cut_of hF.good hpos'
  exact ⟨hc.chart, N6_4Fin.Moved.chart_mapsCl hc⟩

theorem ae_reg {k : ℝ} {w : Word} (hk : ordinary k) (hw : w.ready) :
    ∀ᵐ a ∂stageLaw k w, a ∈ Reg := by
  obtain ⟨h1, h2, h3, -⟩ := rdr_spec hk hw
  have h4 : ∀ᵐ a ∂stageLaw k w, a ∈ {a | 0 < a.life → a ∈ Reg} := by
    have hm : MeasurableSet {a : Stage | 0 < a.life → a ∈ Reg} :=
      measurableSet_setOfPred.2 (Measurable.imp (measurableSet_setOfPred.1
        (measurableSet_lt measurable_const PathMeasurable.measurable_life))
        (measurableSet_setOfPred.1 measurableSet_reg))
    rw [← h2, ae_map_iff (p := fun a : Stage => a ∈ {a : Stage | 0 < a.life → a ∈ Reg}) h1.aemeasurable hm]
    filter_upwards [h3] with c hc hpos
    obtain ⟨-, hf⟩ := hc
    set a := rdr k w c
    have hd : a ∈ DrvGood := ⟨⟨hf.frozen.1, hf.frozen.2.1⟩, hf.zero⟩
    have hg := PathMeasurable.good_of_generated hf.gen
    have e1 : (fun t => wP t a) = a.W := by
      funext t
      simp only [wP, ite_eq_left hd]
    have e2 : ηP a = a.η := by simp only [ηP, ite_eq_left hg.1]
    refine ⟨hd, hg, ?_, hpos, fun q => ?_, fun q r h5 h6 => ⟨?_, ?_⟩⟩
    · rw [e1, e2]
      exact hf.gen.1
    · rcases le_or_gt (((q : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) a.life with h | h
      · exact hf.gen.2.1 _ h
      · rw [hf.gen.2.2.1 _ h.le]
        have hl : a.life ≠ ⊤ := fun e => by rw [e] at h; exact absurd h (by simp)
        exact hf.gen.2.1 _ (ENNReal.coe_toNNReal hl).le
    · rw [(hf.frozen.2.2.2 _ h5.le).1, (hf.frozen.2.2.2 _ h6.le).1]
    · rw [hf.gen.2.2.1 _ h5.le, hf.gen.2.2.1 _ h6.le]
  filter_upwards [h4, N6_2Assembly.ae_life_pos hk hw] with a h5 h6 using h5 h6

end IGBlueprint.Lib.N8_1Fin
