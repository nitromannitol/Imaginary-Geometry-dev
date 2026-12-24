import IGBlueprint.Lib.N79_2LiftRead
import IGBlueprint.Lib.N79_1FobSgn
import IGBlueprint.Lib.N36_2FinRadKer
import IGBlueprint.Lib.N40_2RepStaA
import IGBlueprint.Lib.N9_5FinField

/-!
# Node 79.1, second line, `StartStep` and `ForeHeightStep`: general tools

`given_of_comp`, `given_pull`, `given_act`, `ae_give`: conditional laws. `turnF`: a random turn of a disc field is measurable, and its law.
`exists_centred`: a Borel set which contains almost every free field, and in which the additive constant is fixed by the field of the punctured disc.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1Fst

open IGBlueprint IGBlueprint.Lib

section Cond
variable {Ω Ω' X Y Z : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

theorem given_of_comp {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → X} {G : Ω → Y} {K : X → Measure Y} (hF : AEMeasurable F P) (hG : AEMeasurable G P)
    (κ : Kernel X Y) [IsMarkovKernel κ] (hK : ∀ᵐ x ∂P.map F, κ x = K x) (h : P.map (fun ω => (F ω, G ω)) = P.map F ⊗ₘ κ) : Given P F G K := by
  refine ⟨hF, hG, κ.measurable.aemeasurable.congr hK, hK.mono fun x hx => hx ▸ inferInstance, fun A B hA hB => ?_⟩
  have e : P.map (fun ω => (F ω, G ω)) (A ×ˢ B) = (P.map F ⊗ₘ κ) (A ×ˢ B) := by rw [h]
  rw [Measure.map_apply_of_aemeasurable (hF.prodMk hG) (hA.prod hB), Measure.compProd_apply_prod hA hB, Measure.restrict_map_of_aemeasurable hF hA,
    lintegral_map' (κ.measurable_coe hB).aemeasurable (hF.mono_measure Measure.restrict_le_self)] at e
  refine e.trans (lintegral_congr_ae ?_)
  refine ae_restrict_of_ae ?_
  filter_upwards [ae_of_ae_map hF hK] with ω hω
  rw [hω]

/-- A conditional law passes back along a measurable map. -/
theorem given_pull [Nonempty Y] {P : Measure Ω} [IsFiniteMeasure P] {T : Ω → Ω'} (hT : Measurable T) {F : Ω' → X} {G : Ω' → Y} {K : X → Measure Y}
    (h : Given (P.map T) F G K) : Given P (F ∘ T) (G ∘ T) K := by
  obtain ⟨κ, hκ, hκK, hl⟩ := N1_1.map_pair_eq_compProd h
  have e1 : P.map (F ∘ T) = (P.map T).map F := (AEMeasurable.map_map_of_aemeasurable h.1 hT.aemeasurable).symm
  refine given_of_comp (h.1.comp_measurable hT) (h.2.1.comp_measurable hT) κ (by rw [e1]; exact hκK) ?_
  rw [e1, ← hl, AEMeasurable.map_map_of_aemeasurable (h.1.prodMk h.2.1) hT.aemeasurable]
  rfl

/-- The conditional law of a function of the observation and of the value. -/
theorem given_act [Nonempty Y] [Nonempty Z] {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → X} {G : Ω → Y} {K : X → Measure Y} (h : Given P F G K)
    {Φ : X × Y → Z} (hΦ : Measurable Φ) : Given P F (fun ω => Φ (F ω, G ω)) (fun x => (K x).map fun y => Φ (x, y)) := by
  obtain ⟨κ, hκ, hκK, hl⟩ := N1_1.map_pair_eq_compProd h
  have hpair : AEMeasurable (fun ω => (F ω, G ω)) P := h.1.prodMk h.2.1
  have hi : IsMarkovKernel ((Kernel.id ×ₖ κ).map Φ) := Kernel.IsMarkovKernel.map _ hΦ
  have hval : ∀ x, (Kernel.id ×ₖ κ).map Φ x = (κ x).map fun y => Φ (x, y) := fun x => by
    rw [Kernel.map_apply _ hΦ, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod, Measure.map_map hΦ measurable_prodMk_left]
    rfl
  refine given_of_comp h.1 (hΦ.comp_aemeasurable hpair) ((Kernel.id ×ₖ κ).map Φ) ?_ ?_
  · filter_upwards [hκK] with x hx
    rw [hval, hx]
  · have hT : Measurable fun w : X × Y => (w.1, Φ w) := measurable_fst.prodMk hΦ
    have hm : IsFiniteMeasure (P.map F) := inferInstance
    calc P.map (fun ω => (F ω, Φ (F ω, G ω))) = (P.map fun ω => (F ω, G ω)).map fun w : X × Y => (w.1, Φ w) :=
          (AEMeasurable.map_map_of_aemeasurable hT.aemeasurable hpair).symm
      _ = (P.map F ⊗ₘ κ).map fun w : X × Y => (w.1, Φ w) := by rw [hl]
      _ = _ := by
        ext S hS
        rw [Measure.map_apply hT hS, Measure.compProd_apply (hT hS), Measure.compProd_apply hS]
        refine lintegral_congr fun x => ?_
        have hx : Measurable fun y => Φ (x, y) := hΦ.comp measurable_prodMk_left
        rw [hval, Measure.map_apply hx (measurable_prodMk_left hS)]
        rfl

/-- A property of almost every sample holds for almost every value of the conditional law. -/
theorem ae_give [Nonempty Y] {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → X} {G : Ω → Y} {K : X → Measure Y} (h : Given P F G K) {S : Set (X × Y)}
    (hS : MeasurableSet S) (hω : ∀ᵐ ω ∂P, (F ω, G ω) ∈ S) : ∀ᵐ ω ∂P, ∀ᵐ y ∂K (F ω), (F ω, y) ∈ S := by
  obtain ⟨κ, hκ, hκK, hl⟩ := N1_1.map_pair_eq_compProd h
  have h1 : ∀ᵐ w ∂P.map (fun ω => (F ω, G ω)), w ∈ S := (ae_map_iff (h.1.prodMk h.2.1) hS).2 hω
  rw [hl] at h1
  filter_upwards [ae_of_ae_map h.1 (Measure.ae_ae_of_ae_compProd h1), ae_of_ae_map h.1 hκK] with ω h2 h3
  rwa [← h3]

end Cond

/-! ### Turns -/

/-- The turned field, plus `c s + d`. -/
def turnF (s d : ℝ) (w : DiskField × ℝ) : DiskField := pullAdd dWin (fun u => cis w.2 * u) (fun _ => w.2 * s) (shift w.1 d)

theorem measurable_shiftD (d : ℝ) : Measurable fun b : DiskField => shift b d := N25_2.measurable_add_fld _

theorem measurable_turnF (s d : ℝ) : Measurable (turnF s d) := by
  have hcis : Continuous cis := by unfold cis; fun_prop
  have h := N29_2.measurable_pullAdd_chartFamily (Ω := ℝ) (U := dWin) (V := dWin) (fun c u => cis c * u) (fun c _ => c * s)
    (fun c => (N36_2Fin.Rad.bij_turn c).1) (fun c => (N36_2Fin.Rad.bij_turn c).2.injOn) (fun c => (N36_2Fin.Rad.bij_turn c).2.mapsTo)
    (fun z _ => hcis.measurable.mul_const _) (fun _ => continuousOn_const) (fun _ _ => measurable_id.mul_const _)
  exact h.comp (((measurable_shiftD d).comp measurable_fst).prodMk measurable_snd)

/-- The field of a sum. -/
theorem regular_sum {m g : ℂ → ℝ} (hm : ContinuousOn m (points dWin)) (hg : ContinuousOn g (points dWin)) :
    regular dWin (fun z => m z + g z) = regular dWin m + regular dWin g := by
  have i1 := hm.locallyIntegrableOn (μ := volume) dWin.isOpen.measurableSet
  have i2 := hg.locallyIntegrableOn (μ := volume) dWin.isOpen.measurableSet
  have i3 : LocallyIntegrableOn (fun z => m z + g z) (points dWin) := (hm.add hg).locallyIntegrableOn dWin.isOpen.measurableSet
  refine DFunLike.ext _ _ fun φ => ?_
  show _ = regular dWin m φ + regular dWin g φ
  rw [N25_2.regular_apply i3, N25_2.regular_apply i1, N25_2.regular_apply i2,
    ← integral_add (N4_6FieldCompose.integrable_mul_test hm φ) (N4_6FieldCompose.integrable_mul_test hg φ)]
  exact integral_congr_ae (ae_of_all _ fun z => by ring)

theorem map_shiftD {m : ℂ → ℝ} (hm : ContinuousOn m (points dWin)) (d : ℝ) :
    (gffLaw dWin m).map (fun b => shift b d) = gffLaw dWin fun z => m z + d := by
  have i1 := hm.locallyIntegrableOn (μ := volume) dWin.isOpen.measurableSet
  have hs : ContinuousOn (fun z => m z + d) (points dWin) := hm.add continuousOn_const
  rw [N21_1Pair.diskGffLaw_eq_map_add i1, N21_1Pair.diskGffLaw_eq_map_add (hs.locallyIntegrableOn dWin.isOpen.measurableSet),
    Measure.map_map (measurable_shiftD d) (N25_2.measurable_add_fld _), regular_sum hm continuousOn_const]
  congr 1
  funext b
  exact add_assoc b _ _

/-- The law of the turned field. -/
theorem map_turnF {m : ℂ → ℝ} (hm : ContinuousOn m (points dWin)) (s d c : ℝ) :
    (gffLaw dWin m).map (fun b => turnF s d (b, c)) = gffLaw dWin fun z => m (cis c * z) + d + c * s := by
  have h1 : Measurable fun b : DiskField => pullAdd dWin (fun u => cis c * u) (fun _ => c * s) b := N36_2Fin.Rad.meas_rot c (c * s)
  have h2 : (gffLaw dWin m).map (fun b => turnF s d (b, c)) =
      ((gffLaw dWin m).map fun b => shift b d).map fun b => pullAdd dWin (fun u => cis c * u) (fun _ => c * s) b := (Measure.map_map h1 (measurable_shiftD d)).symm
  rw [h2, map_shiftD hm]
  exact N9_5Fin.pull_law N21_1Pair.diskWin_admissible N21_1Pair.diskWin_admissible (N36_2Fin.Rad.bij_turn c) (hm.add continuousOn_const) continuousOn_const

/-! ### The constant -/

/-- A Borel set which contains almost every free field and in which the constant is seen from the punctured disc. -/
theorem exists_centred : ∃ E : Set DiskField, MeasurableSet E ∧
    (∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {g : Ω → DiskField}, LQGMetric.IsZeroBoundaryGFF dWin g P → ∀ᵐ x ∂P, g x ∈ E) ∧
    ∀ (b b' H : DiskField) (c : ℝ), b - H ∈ E → b' - H ∈ E → restrictField punctured b = shift (restrictField punctured b') c → c = 0 := by
  obtain ⟨f, g, hfg, hmass, h1, hvar⟩ := N79_2LiftRead.exists_bank
  obtain ⟨m, hm, hbank⟩ := N79_2LiftRead.ae_subseq f hvar
  have hle : punctured ≤ dWin := N40_2Rep.punctured_le
  have hE : MeasurableSet {T : DiskField | Tendsto (fun k => T (f (m k))) atTop (𝓝 0)} :=
    measurableSet_tendsto (𝓝 (0 : ℝ)) fun k => N25_2.measurable_eval (f (m k))
  refine ⟨_, hE, fun {Ω} _ {P} _ {G} hG => ?_, fun b b' H c hb hb' he => ?_⟩
  · have h2 : P.map G = N79_2LiftRead.zb := by
      have := hG.map_eq N79_2LiftRead.zb_field
      rwa [Measure.map_id] at this
    have h3 := hbank
    rw [← h2] at h3
    exact ae_of_ae_map hG.measurable.aemeasurable h3
  · have hres : ∀ (T : DiskField) (n : ℕ), restrictField punctured T (g n) = T (f n) := fun T n => by
      rw [N2_3R.restrictField_apply hle, hfg]
    have h3 : Tendsto (fun k => (b - H) (f (m k)) - (b' - H) (f (m k))) atTop (𝓝 (0 - 0)) := Tendsto.sub hb hb'
    have h4 : (fun k => (b - H) (f (m k)) - (b' - H) (f (m k))) =ᶠ[atTop] fun _ => c := by
      filter_upwards [hm.eventually h1] with k hk
      show b (f (m k)) - H (f (m k)) - (b' (f (m k)) - H (f (m k))) = c
      rw [← hres b, he, N79_2LiftRead.shift_apply', hmass, hk, hres]
      ring
    have h5 := tendsto_nhds_unique (h3.congr' h4) tendsto_const_nhds
    linarith

end IGBlueprint.Lib.N79_1Fst
