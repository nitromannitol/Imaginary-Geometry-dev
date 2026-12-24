import IGBlueprint.Lib.N77_1FinDefs
import IGBlueprint.Lib.N77_1FinKerEnt
import IGBlueprint.Lib.N77_2FinPth
import IGBlueprint.Lib.N40_3FinWall
import IGBlueprint.Lib.N29_8PlaneMeas

/-!
# Node 77.1, step (A): the canonical laws are a probability kernel

`curve_eq`: the exponential of the packed line of an origin ray is the path of the normalized ray of the turned field. The
normalized ray is one Borel function of the coefficient and of the field (`exists_graph`), and the path is a Borel function of
the coded ray on the proper rays (`exists_pathM`). So the canonical pair is one Borel function of the coefficient and of the
field, whose law does not depend on the coefficient (`kernelStep`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N77_1Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_2Fin
open IGBlueprint.Lib.N40_2Rep (planeVersion_spec)
open IGBlueprint.Lib.N29_7Fin (Fine ae_fine sheet_line)
open IGBlueprint.Lib.N29_1 (ProperLine)

/-- One curve of the canonical pair. -/
def curveAt (p : Seed) (θ : ℝ) (h : PlaneField) : Curve := ((sheets p θ (originRay p θ h).sequence 0).packedLine).map expPacked

theorem canonical_eq (p : PairParameters) (β : ℝ) : canonicalPair p β =
    (wpField (p.seed β).r).map fun h => (curveAt (p.seed β) 0 h.rep,curveAt (p.seed β) (p.d/(p.seed β).σ) h.rep) := rfl

variable {p : Seed}

theorem fine_inf {e : PlaneRay} (he : Fine e) : Tendsto e.η atTop (Bornology.cobounded ℂ) := by
  refine tendsto_norm_atTop_iff_cobounded.1 ?_
  have h : (fun t => ‖e.η t‖) = Real.exp ∘ (Complex.re ∘ e.tipLog) := funext fun t => by
    rw [←he.exp t,Complex.norm_exp]; rfl
  rw [h]
  exact Real.tendsto_exp_atTop.comp he.line.hi

/-- **The curve is the path of the normalized ray.** -/
theorem curve_eq {e : PlaneRay} (he : Fine e) (θ : ℝ) (j : ℤ) :
    ((sheets p θ (e.addIndex j).sequence 0).packedLine).map expPacked = e.path := by
  have hj := he.addIndex j
  have hl : (sheets p θ (e.addIndex j).sequence 0).pos = (e.addIndex j).tipLog := N29_7Fin.sheet_zero hj p θ
  have hp : ProperLine (sheets p θ (e.addIndex j).sequence 0).pos := hl ▸ hj.line
  refine (N77_2Fin.path_of_line hp he.gen (fine_inf he) (OrderIso.refl ℝ) fun t => ?_).symm
  rw [hl]
  exact (hj.exp t).symm

theorem ae_version (hp : p.good) (hq : p.q < 4) (θ : ℝ) {Q : PlaneRay → Prop} (h1 : ∀ᵐ e ∂p.rayLaw, Q e) :
    ∀ᵐ h ∂wpField p.r, Q (planeVersion p (h.raise (θ*p.σ))) := by
  have hr := N21_2.seed_r_pos hp
  have hF := planeVersion_spec hp hq
  have h0 : ∀ᵐ y ∂wpField p.r, Q (planeVersion p y) := by
    have h : ∀ᵐ x ∂entrance p, Q x.1 := by
      rw [← N24_5.Closed.map_fst_entrance hp] at h1
      exact ae_of_ae_map measurable_fst.aemeasurable h1
    rw [N29_2Closed.entrance_eq_map hp hF] at h
    exact ae_of_ae_map (hF.1.prodMk measurable_id).aemeasurable h
  rw [← N29_1.wpField_map_raise hp (θ * p.σ)] at h0
  exact ae_of_ae_map (N29_1.measurable_modField_raise hr (θ * p.σ)).aemeasurable h0

theorem ae_version_fine (hp : p.good) (hq : p.q < 4) (θ : ℝ) :
    ∀ᵐ h ∂wpField p.r, Fine (planeVersion p (h.raise (θ*p.σ))) := ae_version hp hq θ (ae_fine hp hq)

theorem curveAt_eq (hp : p.good) (hq : p.q < 4) (θ : ℝ) :
    ∀ᵐ h ∂wpField p.r, curveAt p θ h.rep = (planeVersion p (h.raise (θ*p.σ))).path :=
  (ae_version_fine hp hq θ).mono fun _ hf => curve_eq hf θ _

/-! ### The path of a coded ray -/

/-- The coded rays with a path to infinity. -/
def pathSet : Set RayCode := {c | (decodeRay c).generated ∧ Tendsto (decodeRay c).η atTop (Bornology.cobounded ℂ)}

theorem exists_pathM : ∃ F : RayCode → Curve, Measurable F ∧ ∀ c ∈ pathSet, F c = (decodeRay c).path := by
  refine exists_ext pathSet (fun c => (decodeRay c).path) ?_
  let R (c : pathSet) : RawCurve := N24_5Ray.rawPath c.2.1 c.2.2
  have hR : Measurable R := by
    let _ := CurveBorel.sphMetric
    refine measurable_iff_comap_le.2 ?_
    change MeasurableSpace.comap R (borel RawCurve) ≤ _
    rw [ContinuousMap.borel_eq_iSup_comap_eval,MeasurableSpace.comap_iSup]
    refine iSup_le fun u => ?_
    rw [MeasurableSpace.comap_comp]
    refine Measurable.comap_le (β := Sph) ?_
    have hc : Measurable fun c : pathSet => pt ((decodeRay c).η (Real.log ((u:ℝ)/(1-u)))) :=
      OnePoint.continuous_coe.measurable.comp ((ContinuousMap.measurable_eval _).snd.snd.comp measurable_subtype_coe)
    show Measurable fun c : pathSet => N24_5Ray.pathFun (decodeRay c) u
    unfold N24_5Ray.pathFun
    split_ifs
    · exact measurable_const
    · exact hc
    · exact measurable_const
  have h := N29_8Plane.measurable_ofRaw.comp hR
  exact (congrArg Measurable (funext fun c : pathSet => (N24_5Ray.path_eq_ofRaw c.2.1 c.2.2).symm)).mp h

/-! ### One graph for all coefficients -/

theorem gen_field {r : ℝ} (hr : 0 < r) : MeasurableSpace.CountablyGenerated (WPField r) := by
  have h1 : (inferInstance : MeasurableSpace (WPField r)) =
      MeasurableSpace.comap (ModField.rep : WPField r → PlaneField) inferInstance := by
    refine le_antisymm (fun B hB => ⟨reduceField r ⁻¹' B, hB, ?_⟩) (measurable_rep hr).comap_le
    ext x
    show reduceField r x.rep ∈ B ↔ x ∈ B
    rw [reduce_rep hr]
  have h2 : @MeasurableSpace.CountablyGenerated (WPField r) inferInstance := by
    rw [h1]; exact MeasurableSpace.CountablyGenerated.comap _
  exact h2

theorem good_nums {p : PairParameters} (hp : p.good) : 0 < p.q ∧ -2 < p.ρ := by
  have hl : 0 < lam p.q := N14_1.lam_pos' hp.1.1
  have h1 : p.ρ = ((p.r-p.d)/lam p.q-2)+(p.d/lam p.q-2)+2 := rfl
  have h4 : 0 < (p.r-p.d)/lam p.q := div_pos (by linarith [hp.2.2]) hl
  have h5 : 0 < p.d/lam p.q := div_pos hp.2.1 hl
  exact ⟨hp.1.1,by rw [h1]; linarith⟩

theorem exists_graph {q ρ : ℝ} (hq : 0 < q) (hq4 : q < 4) (hρ : -2 < ρ) : ∃ S : ℝ × WPField (sd q ρ 0).r → RayCode, Measurable S ∧
    ∀ β, ∀ᵐ h ∂wpField (sd q ρ β).r, S (β,h) = encodeRay (planeVersion (sd q ρ β) h) := by
  have hp : ∀ β, IsProbabilityMeasure (ent q ρ β) := fun β => by
    have := N24_5.Closed.isProb_entrance (sd_good hq hρ β)
    exact (Measure.isProbabilityMeasure_map_iff ((measurable_encodeRay.comp measurable_fst).prodMk measurable_snd).aemeasurable).2
      this
  have := gen_field (pos_r hq hρ)
  obtain ⟨S,hS,h⟩ := RepJointKer.exists_joint_graph (M := ent q ρ) (D := univ) ⟨⟨_,meas_ent hq hρ,fun _ _ => rfl⟩,fun β _ => hp β⟩
  refine ⟨S,hS,fun β => ?_⟩
  have hF := planeVersion_spec (sd_good hq hρ β) hq4
  have hm : Measurable fun x : PlanePair (sd q ρ β) => (encodeRay x.1,x.2) :=
    (measurable_encodeRay.comp measurable_fst).prodMk measurable_snd
  have hG : Measurable fun y : WPField (sd q ρ β).r => (planeVersion (sd q ρ β) y,y) := hF.1.prodMk measurable_id
  have h1 := h β (mem_univ β) ⟨fun y => encodeRay (planeVersion (sd q ρ β) y),measurable_encodeRay.comp hF.1,?_⟩
  · have h2 : ent q ρ β = (wpField (sd q ρ β).r).map fun y => (encodeRay (planeVersion (sd q ρ β) y),y) := by
      show (entrance (sd q ρ β)).map _ = _
      rw [N29_2Closed.entrance_eq_map (sd_good hq hρ β) hF]
      exact Measure.map_map (μ := wpField (sd q ρ β).r) hm hG
    rw [h2] at h1
    exact ae_of_ae_map (hm.comp hG).aemeasurable h1
  · refine (ae_map_iff hm.aemeasurable (measurableSet_eq_fun ((measurable_encodeRay.comp hF.1).comp measurable_snd)
      measurable_fst)).2 ?_
    filter_upwards [hF.2] with x hx
    show encodeRay (planeVersion _ x.2) = encodeRay x.1
    rw [hx]

/-- **Step (A).** -/
theorem kernelStep : KernelStep := by
  intro p hp
  obtain ⟨hq,hρ⟩ := good_nums hp
  obtain ⟨S,hS,hSe⟩ := exists_graph hq hp.1.2 hρ
  obtain ⟨F,hF,hFe⟩ := exists_pathM
  have hr := pos_r hq hρ
  let c : ℝ := p.d/(sd p.q p.ρ 0).σ*(sd p.q p.ρ 0).σ
  let c0 : ℝ := 0*(sd p.q p.ρ 0).σ
  have hprob : IsProbabilityMeasure (wpField (sd p.q p.ρ 0).r) := (N22_1Fin.isWPField_wpField hr).1
  have hR := fun d => N29_1.measurable_modField_raise hr d
  have hT : Measurable fun x : ℝ × WPField (sd p.q p.ρ 0).r => (F (S (x.1,x.2.raise c0)),F (S (x.1,x.2.raise c))) :=
    (hF.comp (hS.comp (measurable_fst.prodMk ((hR c0).comp measurable_snd)))).prodMk
      (hF.comp (hS.comp (measurable_fst.prodMk ((hR c).comp measurable_snd))))
  have key : ∀ β, canonicalPair p β = (wpField (sd p.q p.ρ 0).r).map fun h => (F (S (β,h.raise c0)),F (S (β,h.raise c))) := fun β => by
    rw [canonical_eq]
    have hg := sd_good hq hρ β
    have one : ∀ θ : ℝ, ∀ᵐ h ∂wpField (sd p.q p.ρ β).r, curveAt (sd p.q p.ρ β) θ h.rep = F (S (β,h.raise (θ*(sd p.q p.ρ β).σ))) := fun θ => by
      have h1 := hSe β
      rw [←N29_1.wpField_map_raise hg (θ*(sd p.q p.ρ β).σ)] at h1
      filter_upwards [ae_of_ae_map (N29_1.measurable_modField_raise (N21_2.seed_r_pos hg) _).aemeasurable h1,
        curveAt_eq hg hp.1.2 θ,ae_version_fine hg hp.1.2 θ,ae_version hg hp.1.2 θ (ae_cont hg)] with h a1 a2 a3 h4
      rw [a2,a1,hFe _ ⟨by rw [decode_encode h4]; exact a3.gen,by rw [decode_encode h4]; exact fine_inf a3⟩,decode_encode h4]
    refine Measure.map_congr ?_
    filter_upwards [one 0,one (p.d/(sd p.q p.ρ β).σ)] with h a b
    exact Prod.ext a b
  have hm : Measurable (canonicalPair p) :=
    (congrArg Measurable (funext key)).mpr (meas_map (μ := fun _ : ℝ => wpField (sd p.q p.ρ 0).r) measurable_const (fun _ => hprob) hT)
  refine ⟨⟨_,hm,fun _ _ => rfl⟩,fun β _ => ?_⟩
  rw [key β]
  exact (Measure.isProbabilityMeasure_map_iff (hT.comp measurable_prodMk_left).aemeasurable).2 hprob

end IGBlueprint.Lib.N77_1Fin
