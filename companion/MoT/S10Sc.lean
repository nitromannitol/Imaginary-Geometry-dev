import MoT.S10Sb

/-!
# S10, slit field, part c: the slit field minus the logarithm is a free field

The driver is replaced by a measurable random path `g`, independent of the field; then the reverse
coupling (Theorem 1.2 of the zipper) gives the law of `slitField - (2/γ) log|·|` modulo constants.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper (IsAdmissibleH Hbar FieldSample pairRaw revMap hTrev h0rev Qc IsFreeGFFModConstH pathOf drive ofFun coordChange)
open QuantumZipper.CharFun (Wof Y2f tdens Fm hTm pathC)
open MoT.S03F1 (kerH IsFree)
open scoped NNReal ENNReal Real

local notation "ℍu" => QuantumZipper.H

namespace MoT.S10

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {G : Ω → HField} {γ T : ℝ} {B : ℝ≥0 → Ω → ℝ}

/-- `g` is a measurable random path, independent of `G`, with the slit map of the driver `√κ B`. -/
structure Drv (κ T : ℝ) (hT : 0 ≤ T) (B : ℝ≥0 → Ω → ℝ) (G : Ω → HField) (P : Measure Ω)
    (g : Ω → C(Icc (0 : ℝ) T, ℝ)) : Prop where
  meas : Measurable g
  ind : IndepFun g G P
  eq : ∀ᵐ ω ∂P, revMap (drive κ B ω) T = revMap (Wof κ T hT (g ω)) T

theorem indep_path (T : ℝ) (hind : IndepFun (pathOf B) G P) (hc : ∀ ω, Continuous fun t => B t ω) :
    IndepFun (pathC T B hc) G P := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at hind ⊢
  intro s t hs ht
  have key : ∃ s', MeasurableSet s' ∧ pathOf B ⁻¹' s' = pathC T B hc ⁻¹' s := by
    let _ : MeasurableSpace Ω := MeasurableSpace.comap (pathOf B) MeasurableSpace.pi
    have hgm : Measurable (pathC T B hc) := ContinuousMap.measurable_iff_eval.2 fun x =>
      show Measurable ((fun f : ℝ≥0 → ℝ => f x.1.toNNReal) ∘ pathOf B) from
        (measurable_pi_apply _).comp (comap_measurable (pathOf B))
    exact hgm hs
  obtain ⟨s', hs', hpre⟩ := key
  rw [← hpre]
  exact hind s' t hs' ht

theorem exists_drv (κ : ℝ) (hT : 0 ≤ T) (hB : IsBrownianReal B P) (hBG : IndepFun (pathOf B) G P) :
    ∃ g, Drv κ T hT B G P g := by
  obtain ⟨B', h1, h2, h3⟩ := QuantumZipper.CharFun.exists_good_version hB
  have h4 : IndepFun (pathOf B') G P := hBG.congr
    (h3.mono fun ω h => (funext fun t => (h t).symm : pathOf B ω = pathOf B' ω)) (ae_eq_refl _)
  refine ⟨pathC T B' h2, QuantumZipper.CharFun.measurable_pathC T h1 h2, indep_path T h4 h2, ?_⟩
  filter_upwards [h3] with ω h
  have hd : drive κ B' ω = drive κ B ω := funext fun t => by simp [drive, h]
  rw [← hd]; exact QuantumZipper.CharFun.revMap_drive_eq κ T hT B' h2 ω

/-- The slit field of the random path `g`. -/
def sF (γ T : ℝ) (hT : 0 ≤ T) (g : Ω → C(Icc (0 : ℝ) T, ℝ)) (G : Ω → HField) (ω : Ω) : HField :=
  slitField γ (Wof (γ ^ 2) T hT (g ω)) T (G ω)

theorem slitField_congr {W W' : ℝ → ℝ} (h : revMap W T = revMap W' T) (G : HField) :
    slitField γ W T G = slitField γ W' T G := by rw [slitField, slitField, h]

theorem measurable_sF (hγ : 0 < γ) (hT : 0 ≤ T) (hm : Measurable G) {g : Ω → C(Icc (0 : ℝ) T, ℝ)}
    (hg : Measurable g) : Measurable (sF γ T hT g G) :=
  Lib.N2_3R.measurable_fld_iff.2 fun φ => by
    have h := (measurable_slit hγ hT φ).comp (hg.prodMk hm)
    exact h

theorem regular_logMean (γ : ℝ) (φ : HTest) : regular hWin (logMean γ) φ = ∫ z, logMean γ z * φ z :=
  Lib.N25_2.regular_apply (logMean_lint γ) φ

/-- The free field hidden in the slit field. -/
def sG (γ T : ℝ) (hT : 0 ≤ T) (g : Ω → C(Icc (0 : ℝ) T, ℝ)) (G : Ω → HField) (ω : Ω) : HField :=
  sF γ T hT g G ω - regular hWin (logMean γ)

theorem sG_apply (hT : 0 ≤ T) (g : Ω → C(Icc (0 : ℝ) T, ℝ)) (ω : Ω) (φ : HTest) :
    sG γ T hT g G ω φ = sF γ T hT g G ω φ - ∫ z, logMean γ z * φ z := by
  rw [← regular_logMean]; rfl

theorem sF_eq (hT : 0 ≤ T) (g : Ω → C(Icc (0 : ℝ) T, ℝ)) (ω : Ω) :
    sF γ T hT g G ω = sG γ T hT g G ω + regular hWin (logMean γ) := (sub_add_cancel _ _).symm

theorem measurable_sG (hγ : 0 < γ) (hT : 0 ≤ T) (hm : Measurable G) {g : Ω → C(Icc (0 : ℝ) T, ℝ)}
    (hg : Measurable g) : Measurable (sG γ T hT g G) :=
  Lib.N2_3R.measurable_fld_iff.2 fun φ => by
    simp_rw [sG_apply]
    exact (Lib.N2_3R.measurable_fld_iff.1 (measurable_sF hγ hT hm hg) φ).sub_const _

/-- Equal joint laws give equal laws of one coordinate. -/
theorem map_coord {ι : Type} {F F' : Ω → ι → ℝ} (hF : Measurable F) (m2 : AEMeasurable F' P)
    (h : P.map F = P.map F') (i : ι) : P.map (fun ω => F ω i) = P.map (fun ω => F' ω i) := by
  have me : Measurable fun f : ι → ℝ => f i := measurable_pi_apply i
  have k := congrArg (fun μ => μ.map fun f : ι → ℝ => f i) h
  simp only [AEMeasurable.map_map_of_aemeasurable me.aemeasurable m2, Measure.map_map me hF] at k
  exact k

theorem pairRaw_log (hγ : 0 < γ) (x : FieldSample) (φ : HTest) :
    pairRaw (ofFun (h0rev (γ ^ 2)) + x) φ = (∫ z, logMean γ z * φ z) + pairRaw x φ := by
  have h2 : pairRaw (ofFun (h0rev (γ ^ 2)) + x) φ =
      pairRaw (ofFun (h0rev (γ ^ 2))) (tf φ).1 + pairRaw x φ := by
    unfold pairRaw
    rw [Pi.add_apply, Pi.add_apply]
    exact add_sub_add_comm _ _ _ _
  rw [h2, QuantumZipper.CharFun.pairRaw_ofFun (QuantumZipper.CharFun.continuousOn_h0rev _)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  show φ z * h0rev (γ ^ 2) z = logMean γ z * φ z
  rw [h0rev, Real.sqrt_sq hγ.le, logMean, mul_comm]

theorem coupling_aem {κ : ℝ} {X : Ω → FieldSample} (hX : Measurable X) (hT : 0 ≤ T)
    {g : Ω → C(Icc (0 : ℝ) T, ℝ)} (hg : Measurable g)
    (he : ∀ᵐ ω ∂P, revMap (drive κ B ω) T = revMap (Wof κ T hT (g ω)) T) :
    AEMeasurable (fun ω => fun ρ : QuantumZipper.TestFun0 ℍu =>
      pairRaw (ofFun (hTrev κ (drive κ B ω) T) + coordChange (X ω) (revMap (drive κ B ω) T) 0) ρ.1.1) P := by
  have h1 : Measurable fun ω => (g ω, X ω) := hg.prodMk hX
  have h2 : ∀ ρ : QuantumZipper.TestFun0 ℍu, Measurable fun ω => pairRaw (Y2f κ T hT (g ω) (X ω)) ρ.1.1 :=
    fun ρ => by
      have h := (QuantumZipper.CharFun.measurable_pair_Y2f κ T hT ρ.1).comp h1
      exact h
  refine ⟨_, measurable_pi_iff.2 h2, ?_⟩
  filter_upwards [he] with ω h
  funext ρ
  rw [QuantumZipper.CharFun.hTrev_congr h, h, Y2f]

theorem slit_law (hG : IsFree hWin kerH P G) (hm : Measurable G) (hγ : 0 < γ) (hT : 0 < T)
    (hB : IsBrownianReal B P) (hBG : IndepFun (pathOf B) G P) {g : Ω → C(Icc (0 : ℝ) T, ℝ)}
    (hg : Drv (γ ^ 2) T hT.le B G P g) (φ : HTest) (hφ : ∫ z, φ z = 0) :
    P.map (fun ω => (∫ z, logMean γ z * φ z) + G ω φ) = P.map (fun ω => sF γ T hT.le g G ω φ) := by
  have := hG.prob
  have hX := smp_free hG hm
  have hXm : Measurable fun h : HField => smp h := measurable_pi_iff.2 fun μ => measurable_smp μ
  have hi : IndepFun (pathOf B) (fun ω => smp (G ω)) P := hBG.comp measurable_id hXm
  have key := QuantumZipper.theorem1_2_holds (γ ^ 2) T (pow_pos hγ 2) hT P B _ hB hX hi
  have m2 := coupling_aem (hXm.comp hm) hT.le hg.meas hg.eq
  have k2 := map_coord (measurable_pi_iff.2 fun ρ =>
    QuantumZipper.CharFun.measurable_pairRaw_lhs (γ ^ 2) hX ρ) m2 key ⟨tf φ, hφ⟩
  have e1 : (fun ω => (∫ z, logMean γ z * φ z) + G ω φ) =ᵐ[P]
      fun ω => pairRaw (ofFun (h0rev (γ ^ 2)) + smp (G ω)) φ := by
    filter_upwards [smp_pairRaw hG φ] with ω h
    rw [pairRaw_log hγ, h]
  have e2 : (fun ω => sF γ T hT.le g G ω φ) =ᵐ[P]
      fun ω => pairRaw (ofFun (hTrev (γ ^ 2) (drive (γ ^ 2) B ω) T) +
          coordChange (smp (G ω)) (revMap (drive (γ ^ 2) B ω) T) 0) φ := by
    filter_upwards [slit_random hG hm hγ hT.le hg.meas hg.ind φ, hg.eq] with ω h1 h2
    rw [QuantumZipper.CharFun.hTrev_congr h2, h2]
    exact h1
  rw [Measure.map_congr e1, Measure.map_congr e2]; exact k2

/-- **The slit field minus the logarithm is a free field on the half-plane.** -/
theorem slit_free (hG : IsFree hWin kerH P G) (hm : Measurable G) (hγ : 0 < γ) (hT : 0 < T)
    (hB : IsBrownianReal B P) (hBG : IndepFun (pathOf B) G P) {g : Ω → C(Icc (0 : ℝ) T, ℝ)}
    (hg : Drv (γ ^ 2) T hT.le B G P g) : IsFree hWin kerH P (sG γ T hT.le g G) := by
  have hsm := measurable_sF hγ hT.le hm hg.meas
  refine ⟨hG.prob, (measurable_sG hγ hT.le hm hg.meas).aemeasurable, fun φ hφ => ?_⟩
  have h := slit_law hG hm hγ hT hB hBG hg φ hφ
  set a := ∫ z, logMean γ z * φ z with ha
  have hc : Continuous fun x : ℝ => cis (x - a) := S03F1.continuous_cis.comp (continuous_id.sub continuous_const)
  have m1 : Measurable fun ω => a + G ω φ := (Lib.N2_3R.measurable_fld_iff.1 hm φ).const_add _
  have m2 : Measurable fun ω => sF γ T hT.le g G ω φ := Lib.N2_3R.measurable_fld_iff.1 hsm φ
  have h1 := integral_map (μ := P) m1.aemeasurable hc.aestronglyMeasurable
  have h2 := integral_map (μ := P) m2.aemeasurable hc.aestronglyMeasurable
  rw [h, h2] at h1
  simp_rw [sG_apply]
  rw [← ha, h1, ← hG.char φ hφ]
  simp only [add_sub_cancel_left]

end MoT.S10
