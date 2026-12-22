import IGBlueprint.Lib.N29_8FinSur
import IGBlueprint.Lib.N29_8FinOne
import IGBlueprint.S22

/-!
# Node 29.8: the residual of the survey

`Smp.survey`: given the first ray and the past of the second one up to `t`, the grounded field is a harmonic function
plus a free field with zero boundary values off both. `Smp.less`: the past of the second ray alone is less information.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace IGBlueprint.Lib.N29_8Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N22_1Fin (rayCode rayDecode RayPath rayDecode_good measurable_rayDecode measurable_rayCode
  rayDecode_rayCode good_absolute hist)

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {p : Seed} {θ : Fin 2 → ℝ} {h : Ω → PlaneField}
  {γ : Ω → Fin 2 → Ray} {e : Ω → Fin 2 → PlaneRay} {j : Ω → Fin 2 → ℤ}

/-- The codes of the first ray and of the past of the second one. -/
def rdc (e : Ω → Fin 2 → PlaneRay) (j : Ω → Fin 2 → ℤ) (t : ℝ) (x : Ω) : RayPath × RayPath :=
  (rayCode (e x 0), rayCode ((nu e j x).absolute t))

theorem Smp.off_eq (S : Smp P p θ h γ e j) (t : ℝ) : ∀ᵐ x ∂P, offC (rdc e j t x) = off (e x 0) (nu e j x) t := by
  filter_upwards [S.nice, S.nu_good] with x h1 h2
  exact offC_eq (h1 0).1 (h1 0).2 h2 ((h1 1).2.addIndex _).gen t

theorem Smp.aem_rdc (S : Smp P p θ h γ e j) (t : ℝ) : AEMeasurable (rdc e j t) P :=
  (measurable_rayCode.comp_aemeasurable (S.meas_e 0)).prodMk
    (measurable_rayCode.comp_aemeasurable (N27_3K1.aemeas_absolute S.aem_nu S.nu_good aemeasurable_const))

omit mΩ in
/-- A function of the record is known. -/
theorem aesm_read {X : Type} [MeasurableSpace X] [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Ω → X} {f : X → ℝ}
    (hF : AEMeasurable F P) (hf : Measurable f) : AEStronglyMeasurable[readSigma P F] (fun x => f (F x)) P := by
  refine ⟨fun x => f (hF.mk F x), Measurable.stronglyMeasurable fun B hB => ?_, hF.ae_eq_mk.mono fun x hx => congrArg f hx⟩
  refine N22_1Fin.mem_readSigma.2 ⟨hF.measurable_mk (hf hB), f ⁻¹' B, hf hB, ?_⟩
  filter_upwards [hF.ae_eq_mk] with x hx
  rw [hx]; rfl

theorem Smp.gc_known (S : Smp P p θ h γ e j) (t : ℝ) (φ : ℂ → ℝ) :
    AEStronglyMeasurable[readSigma P (rdc e j t)] (fun x => greenCov (off (e x 0) (nu e j x) t) φ φ) P := by
  refine (aesm_read (S.aem_rdc t) (measurable_gc φ)).congr ?_
  filter_upwards [S.off_eq t] with x hx
  rw [hx]

/-- **The residual of the survey.** The mean `gr - D` is known up to an integer. -/
theorem Smp.survey (S : Smp P p θ h γ e j) (t : ℝ) : ∃ (D pn : Ω → PlaneField) (k : Ω → ℤ), AEMeasurable D P ∧
    AEMeasurable pn P ∧ (∀ x, gr p h j x - D x = shift (pn x) (k x * p.r)) ∧
    GreenGiven P (readSigma P fun x => (rdc e j t x, pn x)) D (fun _ => 0) (fun x => off (e x 0) (nu e j x) t) ∧
    ∀ᵐ x ∂P, HarmonicDist (gr p h j x - D x) (off (e x 0) (nu e j x) t) := by
  have := S.prob
  have hr := N21_3Fin.r_pos S.good
  set Z : Ω → Reports 2 := fun x => Schedule.record ⊤ (fun _ => 0) (γ x) (two t) .all with hZ
  set A : Ω → Window := fun x => Schedule.outside ⊤ (fun _ => 0) (γ x) (two t) with hA
  obtain ⟨M, hMm, hMh, hMg⟩ : ∃ M : Ω → PlaneField, AEMeasurable M P ∧ (∀ᵐ x ∂P, HarmonicDist (M x) (points (A x))) ∧
      GreenGiven P (readSigma P fun x => (Z x, (reduceField p.r (M x)).rep)) (fun x => h x - M x) (fun _ => 0)
        (points ∘ A) := by
    obtain ⟨-, -, ⟨M, -, hM⟩, -⟩ := N25_1Fin.n25_1_general_of (fun p U m => IGBlueprint.n22_1 p U m)
      (.plane p.r) p S.good S.lt P 2 2 (fun _ => 0) θ h γ (fun _ => two t) S.fam (S.adapted_two t) .all
    have e1 : {x : Ω | Schedule.positive (two t)} = univ := eq_univ_of_forall fun x => ⟨0, fun h => nomatch h⟩
    rw [e1, Measure.restrict_univ] at hM
    exact ⟨M, hM.2.1, hM.2.2.2.1, hM.2.2.2.2⟩
  have hout : ∀ᵐ x ∂P, points (A x) = off (e x 0) (nu e j x) t := S.out_two t
  have hrec : ∀ᵐ x ∂P, Z x = [(0, .full, true, fst0 (e x 0)), (1, .cut t, true, snd0 (e x 0) (nu e j x) t)] :=
    S.rec_two.mono fun x hx => hx.2 true true t
  obtain ⟨G, hG, hGe⟩ := S.dec_two t
  set pn : Ω → PlaneField := fun x => (reduceField p.r (M x)).rep with hpn
  have hpm : AEMeasurable pn P :=
    ((N21_2.measurable_rep hr).comp (show Measurable (reduceField (U := ⊤) p.r) from fun _ h => h)).comp_aemeasurable hMm
  have hle : readSigma P (fun x => (rdc e j t x, pn x)) ≤ readSigma P (fun x => (Z x, pn x)) := by
    refine N26_1Fin.readSigma_mono (f := fun y : Reports 2 × PlaneField => (G y.1, y.2))
      ((hG.comp measurable_fst).prodMk measurable_snd) ?_
    filter_upwards [hrec, hGe] with x h1 h2
    show (G (Z x), pn x) = _
    rw [h1, h2]; rfl
  have hle2 : readSigma P (fun x => (Z x, pn x)) ≤ mΩ := N42_1Fin.readSigma_le (P := P) _
  choose m hm using fun x => N25_1Fin.exists_turn_rep hr (M x)
  refine ⟨fun x => h x - M x, pn, fun x => m x - j x 0, ?_, hpm, fun x => ?_, ?_, ?_⟩
  · have h1 := aem_fld S.meas_h hMm (aemeasurable_const (b := (0 : ℝ)))
    refine h1.congr (ae_of_all _ fun x => ?_)
    exact N25_2Pin.shift_zero _
  · refine DFunLike.ext _ _ fun φ => ?_
    have h1 : M x φ = pn x φ + m x * p.r * mass φ := by
      conv_lhs => rw [hm x]
      exact N25_2Pin.shift_apply _ _ _
    show shift (h x) (-(j x 0 : ℝ) * p.r) φ - (h x φ - M x φ) = _
    rw [N25_2Pin.shift_apply, N25_2Pin.shift_apply, h1]
    push_cast; ring
  · suffices h1 : GreenGiven P (readSigma P fun x => (rdc e j t x, pn x)) (fun x => h x - M x) (fun _ => 0)
        (points ∘ A) by
      refine ⟨h1.1, h1.2.1, fun φ => (h1.2.2 φ).trans ?_⟩
      filter_upwards [hout] with x hx
      show charGaussian _ (greenCov (points (A x)) φ φ) = _
      rw [hx]
    refine green_down hle hle2 hMg (fun φ => ?_)
    · have h2 : readSigma P (rdc e j t) ≤ readSigma P (fun x => (rdc e j t x, pn x)) :=
        N26_1Fin.readSigma_mono (f := Prod.fst) measurable_fst (ae_of_all _ fun _ => rfl)
      refine ((S.gc_known t φ).mono h2).congr ?_
      filter_upwards [hout] with x hx
      show _ = greenCov (points (A x)) φ φ
      rw [hx]
  · filter_upwards [hMh, hout] with x h1 h2
    obtain ⟨g, hg, hr⟩ := h1
    rw [h2] at hg hr
    have hO : IsOpen (off (e x 0) (nu e j x) t) := by rw [← h2]; exact (A x).isOpen
    refine ⟨fun z => g z + -(j x 0 : ℝ) * p.r, fun z hz => (hg z hz).add
      (InnerProductSpace.harmonicAt_const _), fun φ hφ => ?_⟩
    have h3 := hr φ hφ
    show shift (h x) (-(j x 0 : ℝ) * p.r) φ - (h x φ - M x φ) = _
    rw [N25_2Pin.shift_apply]
    have hgc : ContinuousOn g (off (e x 0) (nu e j x) t) := fun z hz => (hg z hz).1.continuousAt.continuousWithinAt
    have e2 : ∫ z, (g z + -(j x 0 : ℝ) * p.r) * φ z = (∫ z, g z * φ z) + ∫ z, -(j x 0 : ℝ) * p.r * φ z := by
      rw [← integral_add (integrable_mul hO hgc hφ) ((N25_1Fin.integrable_testC φ).const_mul _)]
      exact integral_congr_ae (ae_of_all _ fun z => by ring)
    rw [e2, ← h3, integral_const_mul]
    show _ = _ + _ * mass φ
    ring

theorem record_code {b : PlaneRay} (hb : b ∈ N22_1Fin.Good) (n : ℤ) (ρ t : ℝ) :
    (rayDecode (rayCode ((b.addIndex n).absolute t))).record ρ t = b.record ρ t := by
  rw [rayDecode_rayCode (good_absolute (N26_1Fin.good_addIndex hb n) t)]
  have h1 : ∀ s, cis ((b.addIndex n).U s) = cis (b.U s) := fun s => N26_1Fin.cis_add_turns _ _
  have h2 : ∀ s, ((b.addIndex n).absolute t).U s = (b.addIndex n).U (min t s) := fun _ => rfl
  have h3 : ((b.addIndex n).absolute t).w t = b.w t := by
    show -fracTurn _ = -fracTurn _
    unfold fracTurn
    rw [h2, h1, min_self]
  have h4 : ((b.addIndex n).absolute t).X t = b.X t := congrArg b.X (min_self t)
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · funext s
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show cis (((b.addIndex n).absolute t).U (min s t)) = cis (b.U (min s t))
      rw [h2, h1, min_eq_right (min_le_right s t)]
    · exact congrArg b.X (min_eq_right (min_le_right s t))
    · exact congrArg b.η (min_eq_right (min_le_right s t))
  · show CircleWord.reciprocal _ (PlaneRay.w _ t - PlaneRay.X _ t) ρ = CircleWord.reciprocal _ _ ρ
    rw [h3, h4]; rfl

/-- **The past of the second ray is less information.** -/
theorem Smp.less (S : Smp P p θ h γ e j) (t : ℝ) :
    readSigma P (fun x => hist (p := p) (fun _ => t) (frm p θ h e 1 x)) ≤ readSigma P (rdc e j t) := by
  refine N26_1Fin.readSigma_mono (f := fun c : RayPath × RayPath => (rayDecode c.2).record p.ρ t)
    ((N21_3Fin.measurable_record_const p.ρ t).comp (measurable_rayDecode.comp measurable_snd)) ?_
  filter_upwards [S.gd] with x hx
  exact record_code (hx 1) _ _ _

end IGBlueprint.Lib.N29_8Fin
