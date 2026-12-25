import MoT.S11S1B
import MoT.S07C
import MoT.S11S1A

/-!
# 11.S3, second part: the law of `H = f^* K₀ - C`

* `free_terminal`: the terminal field, given the driver;
* `free_pull`: by 7.3, in the experiment of 11.S1, `pull - m` is a free field modulo constants;
* `prezip_law_aux`: 11.S3, by equality of laws and the change of the pin to `σ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S11S1

open Anc Sk11

/-! ## The terminal field and 7.3 -/

/-- "The terminal Gaussian part is sampled independently of the stopped data": an independent free field plus a fixed locally integrable mean. -/
theorem free_terminal {Ω : Type} {𝒟 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} (hle : 𝒟 ≤ mΩ)
    {G : Ω → HField} (hG : S03F1.IsFree hWin S03F1.kerH P G) (hGm : Measurable G)
    (hi : Indep 𝒟 (MeasurableSpace.comap G inferInstance) P) {m : ℂ → ℝ} (hm : LocallyIntegrableOn m (points hWin))
    {M : Ω → ℂ → ℝ} (hM : ∀ᵐ ω ∂P, M ω = m) :
    Anc6.FreeGiven 𝒟 P hWin S03F1.kerH M (fun ω => G ω + regular hWin m) := by
  have := hG.prob
  refine ⟨hG.prob, hle, MeasurableSet.univ, ?_, fun φ hφ => ?_⟩
  · rw [Measure.restrict_univ]
    exact ((measurable_add_const _).comp hGm).aemeasurable
  have hc : Measurable fun h : HField => cis ((h + regular hWin m) φ) :=
    (S03F1.continuous_cis.measurable.comp (S03F1.measurable_eval φ)).comp (measurable_add_const _)
  have hs : StronglyMeasurable[MeasurableSpace.comap G inferInstance] fun ω => cis ((G ω + regular hWin m) φ) :=
    (hc.comp (comap_measurable G)).stronglyMeasurable
  rw [indicator_univ]
  filter_upwards [condExp_indep_eq hGm.comap_le hle hs hi.symm, hM] with ω h1 h2 _
  have e : ∀ ω, cis ((G ω + regular hWin m) φ) = cis (∫ z, m z * φ z) * cis (G ω φ) := fun ω => by
    change cis (G ω φ + regular hWin m φ) = _
    rw [Lib.N25_2.regular_apply hm φ, Lib.cis_mul_cis, add_comm]
  rw [h1, h2]
  simp only [e]
  rw [integral_const_mul, hG.char φ hφ, cis, charGaussian, charGaussian, ← Complex.exp_add]
  congr 1; push_cast; ring

theorem cis_sub_mean {h : HField} {m : ℂ → ℝ} (hm : LocallyIntegrableOn m (points hWin)) (φ : Test hWin) :
    cis ((h - regular hWin m) φ) = cis (-∫ z, m z * φ z) * cis (h φ) := by
  change cis (h φ - regular hWin m φ) = _
  rw [Lib.N25_2.regular_apply hm φ, Lib.cis_mul_cis]
  congr 1; ring

theorem locInt_logs (a b c : ℝ) : LocallyIntegrableOn (fun z : ℂ => a * Real.log ‖z‖ - b * Real.log ‖z + c‖) (points hWin) := by
  refine (((S05M6.locInt_log 0 _).smul a).sub ((S05M6.locInt_log (-c : ℂ) _).smul b)).congr (Eventually.of_forall fun z => ?_)
  simp

theorem locInt_meanS (γ w : ℝ) : LocallyIntegrableOn (meanS γ w) (points hWin) := by
  have h := locInt_logs (2 / γ) (alphaS γ w) 1
  simp only [Complex.ofReal_one] at h
  exact h

/-- 7.3 from the time `0` to the collision `T`, in the experiment of 11.S1. -/
theorem free_pull {γ w : ℝ} (hγ : 0 < γ) {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    {B U V : ℝ≥0 → Ω → ℝ} {T : Ω → ℝ≥0} {G : Ω → HField} (hD : Anc7.Driver γ (γ ^ 2 + 2 - w) P 𝓕 B U V T)
    (h0 : ∀ᵐ ω ∂P, U 0 ω = 0 ∧ V 0 ω = -1) (hT : ∀ᵐ ω ∂P, V (T ω) ω = U (T ω) ω) (hGm : Measurable G)
    (hG : S03F1.IsFree hWin S03F1.kerH P G) (hi : Indep (⨆ t, 𝓕 t) (MeasurableSpace.comap G inferInstance) P) :
    S03F1.IsFree hWin S03F1.kerH P fun ω =>
      pull γ w ((fun v : ℝ≥0 => S07A.revDrive (Anc7.line U ω) 0 (T ω) v, T ω), G ω) - regular hWin (meanS γ w) := by
  have hP := hG.prob
  have hm : LocallyIntegrableOn (fun z : ℂ => -thetaS γ w * Real.log ‖z‖) (points hWin) := by
    simpa using locInt_logs (-thetaS γ w) 0 0
  have hK := free_terminal hD.stop.measurableSpace_le hG hGm (indep_of_indep_of_le_left hi hD.stop.measurableSpace_le') hm
    (M := fun ω => Anc6.Frame.half.mean γ (γ ^ 2 + 2 - w) 0 ((V (T ω) ω - U (T ω) ω : ℝ) : ℂ)) (by
      filter_upwards [hT] with ω h
      funext z
      simp only [h, sub_self, Complex.ofReal_zero, Anc6.Frame.mean, sub_zero, thetaS, alphaS]
      ring)
  have hσ : IsStoppingTime 𝓕 fun _ : Ω => ((0 : ℝ≥0) : WithTop ℝ≥0) := isStoppingTime_const 𝓕 0
  have hF := S07C.chord_force hγ hD.brown hD.filt hD.adaptedU hD.adaptedV hD.stop hD.marked hD.drive hK hσ
  have hE : {ω | (0 : ℝ≥0) ≤ T ω} = univ := eq_univ_of_forall fun ω => (zero_le : (0 : ℝ≥0) ≤ T ω)
  rw [hE] at hF
  let X : Ω → HField := fun ω => chg γ hWin (S07A.FRev (fun t => U t.toNNReal ω) ((0 : ℝ≥0) : ℝ) (T ω))
    (G ω + regular hWin fun z => -thetaS γ w * Real.log ‖z‖)
  have hXm : AEMeasurable X P := by have h := hF.meas; rwa [Measure.restrict_univ] at h
  have hX : ∀ᵐ ω ∂P, X ω = pull γ w ((fun v : ℝ≥0 => S07A.revDrive (Anc7.line U ω) 0 (T ω) v, T ω), G ω) := by
    filter_upwards [hD.marked] with ω h
    rw [pull_rev h.contU]; rfl
  have hloc := locInt_meanS γ w
  refine ⟨hP, ?_, fun φ hφ => ?_⟩
  · have h1 : AEMeasurable (fun ω => X ω + -regular hWin (meanS γ w)) P := (measurable_add_const _).comp_aemeasurable hXm
    refine h1.congr ?_
    filter_upwards [hX] with ω h
    rw [h, sub_eq_add_neg]
  have hint : ∫ ω, cis (X ω φ) ∂P = charGaussian (∫ z, meanS γ w z * φ z) (S03F1.pair S03F1.kerH φ φ) := by
    rw [← integral_condExp hσ.measurableSpace_le]
    have h2 : ∀ᵐ ω ∂P, (P[fun ω => cis (X ω φ) | hσ.measurableSpace]) ω =
        charGaussian (∫ z, meanS γ w z * φ z) (S03F1.pair S03F1.kerH φ φ) := by
      filter_upwards [hF.char φ hφ, h0] with ω h h'
      have h3 := h (mem_univ ω)
      rw [indicator_univ] at h3
      refine h3.trans ?_
      congr 2
      funext z
      simp [h'.1, h'.2, Anc6.Frame.mean, meanS, alphaS]
    rw [integral_congr_ae h2]; simp
  have e : ∀ᵐ ω ∂P, cis ((pull γ w ((fun v : ℝ≥0 => S07A.revDrive (Anc7.line U ω) 0 (T ω) v, T ω), G ω) - regular hWin (meanS γ w)) φ) =
      cis (-∫ z, meanS γ w z * φ z) * cis (X ω φ) := by
    filter_upwards [hX] with ω h
    rw [← h, cis_sub_mean hloc]
  rw [integral_congr_ae e, integral_const_mul, hint, cis, charGaussian, charGaussian, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- To be free is a property of the law. -/
theorem isFree_of_law {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} (hP' : IsProbabilityMeasure P')
    {h : Ω → HField} {h' : Ω' → HField} (hf : S03F1.IsFree hWin S03F1.kerH P h) (hm : AEMeasurable h' P') (hl : P'.map h' = P.map h) :
    S03F1.IsFree hWin S03F1.kerH P' h' := by
  refine ⟨hP', hm, fun φ hφ => ?_⟩
  have hc : Measurable fun g : HField => cis (g φ) := S03F1.continuous_cis.measurable.comp (S03F1.measurable_eval φ)
  rw [← hf.char φ hφ, ← integral_map (f := fun g : HField => cis (g φ)) hm hc.aestronglyMeasurable, hl,
    integral_map hf.meas hc.aestronglyMeasurable]

theorem shift_sub_add (X R : HField) (c : ℝ) : shift X c = shift (X - R) c + R := by
  refine Lib.N25_2.fld_ext fun φ => ?_
  change shift X c φ = shift (X - R) c φ + R φ
  rw [S03F1.shift_eval, S03F1.shift_eval]
  change _ = X φ - R φ + _ + R φ
  ring

open scoped Classical in
theorem prezip_law_aux : ∀ {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 < w) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Ω → Stage} {G : Ω → HField} {σ : Test hWin} (hS : SlitSample γ w P S G σ),
    AEMeasurable (fun ω => pinC γ w σ (S ω) (G ω)) P ∧ AEMeasurable (fun ω => fieldJ γ w σ (S ω) (G ω)) P ∧
    HasLawOn P (fun ω => fieldS γ w σ (S ω) (G ω)) (lawS γ w σ) := by
  intro γ w hγ hw Ω _ P S G σ hS
  have hP := hS.field.prob
  obtain ⟨hstm, Ω₁, mΩ₁, P₁, 𝓕, B, U, V, T, G₁, hD, h0, hT, hG₁m, hG₁, hi, hlaw⟩ := slit_field_law_aux hγ hw
  have hfree := free_pull hγ.1 hD h0 (hT.mono fun ω h => h.2.1) hG₁m
    (hG₁.free (S03F1.ker_kerH _) (S03F1.good_of_pin .half S03F1.semi_pin.1)) hi
  -- the sample has the same law
  have hstS : AEMeasurable stoppedDrive (P.map S) := by rw [hS.chord.2]; exact hstm
  have hd : AEMeasurable (fun ω => stoppedDrive (S ω)) P := hstS.comp_aemeasurable hS.chord.1
  have hind : IndepFun (fun ω => stoppedDrive (S ω)) G P :=
    hS.indep.comp₀ (φ := stoppedDrive) (ψ := id) hS.chord.1 hS.field.meas hstS aemeasurable_id
  have hq : AEMeasurable (fun ω => (stoppedDrive (S ω), G ω)) P := hd.prodMk hS.field.meas
  have hlq : P.map (fun ω => (stoppedDrive (S ω), G ω)) = P₁.map (fun ω =>
      ((fun v : ℝ≥0 => S07A.revDrive (Anc7.line U ω) 0 (T ω) v, T ω), G₁ ω)) := by
    rw [hlaw.2, (indepFun_iff_map_prod_eq_prod_map_map hd hS.field.meas).1 hind, hS.field.map_eq, ← hS.chord.2]
    congr 1
    exact (AEMeasurable.map_map_of_aemeasurable hstS hS.chord.1).symm
  let Ψ : ((ℝ≥0 → ℝ) × ℝ≥0) × HField → HField := fun q => pull γ w q + -regular hWin (meanS γ w)
  have hΨ : Measurable Ψ := (measurable_add_const _).comp (measurable_pull γ w)
  let Y : Ω → HField := fun ω => Ψ (stoppedDrive (S ω), G ω)
  have hY : AEMeasurable Y P := hΨ.comp_aemeasurable hq
  have hYf : S03F1.IsFree hWin S03F1.kerH P Y := by
    refine isFree_of_law hP hfree hY ?_
    have e1 := AEMeasurable.map_map_of_aemeasurable hΨ.aemeasurable hq
    have e2 := AEMeasurable.map_map_of_aemeasurable hΨ.aemeasurable hlaw.1
    refine e1.symm.trans ((congrArg (Measure.map Ψ) hlq).trans (e2.trans ?_))
    exact congrArg (fun f => Measure.map f P₁) (funext fun ω => (sub_eq_add_neg _ _).symm)
  have hYe : ∀ᵐ ω ∂P, Y ω = chg γ hWin (slitMap (S ω)) (fieldK γ w (G ω)) - regular hWin (meanS γ w) := by
    have h1 : ∀ᵐ a ∂P.map S, Continuous a.W ∧ a.W 0 = 0 ∧ ∀ t, a.V .left 0 t ≤ a.W t := by
      rw [hS.chord.2]; exact stage_facts hγ hw
    filter_upwards [ae_of_ae_map hS.chord.1 h1] with ω h
    change pull γ w (stoppedDrive (S ω), G ω) + -regular hWin (meanS γ w) = _
    rw [pull_stage h.1 h.2.1, sub_eq_add_neg]
  have hpin : AEMeasurable (fun ω => Y ω σ) P := (S03F1.measurable_eval σ).comp_aemeasurable hY
  have hC : AEMeasurable (fun ω => pinC γ w σ (S ω) (G ω)) P := hpin.congr (hYe.mono fun ω h => by simp only [h]; rfl)
  refine ⟨hC, S03F1.aemeasurable_shift ((measurable_fieldK γ w).comp_aemeasurable hS.field.meas) hC.neg, ?_⟩
  -- the change of the pin
  have hgauss := S03F1.free_pin_smooth .half σ hS.mass hYf
  have hadd := measurable_add_const (regular hWin (meanS γ w))
  have hfs : (fun ω => shift (Y ω) (-(Y ω σ)) + regular hWin (meanS γ w)) =ᵐ[P] fun ω => fieldS γ w σ (S ω) (G ω) := by
    filter_upwards [hYe] with ω h
    rw [h]
    exact (shift_sub_add _ _ _).symm
  have hsum := hadd.comp_aemeasurable hgauss.meas
  refine ⟨hsum.congr hfs, ?_⟩
  rw [← Measure.map_congr hfs, lawS, ← hgauss.map_eq]
  exact (AEMeasurable.map_map_of_aemeasurable hadd.aemeasurable hgauss.meas).symm

end MoT.S11S1
