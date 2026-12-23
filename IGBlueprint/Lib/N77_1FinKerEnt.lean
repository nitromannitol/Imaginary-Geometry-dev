import IGBlueprint.Lib.N21_2Fin
import IGBlueprint.Lib.N77_1FinKerJoint

/-!
# Node 77.1: the entrance law as a kernel

`glue_ent`: a glued coupling is the entrance law. `again`: resample the field from its windows; the result is again a glued
coupling, so it is the same law. The resampling kernel does not depend on the coefficient. Hence `meas_ent`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N77_1Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N20_0 IGBlueprint.Lib.N21_2Fin

variable {q ρ : ℝ}

theorem glue_ent (F : DiskFam q ρ) (hq : 0 < q) (β : ℝ) [hβ : Fact (sd q ρ β).good]
    {J : Measure (PlanePair (sd q ρ β))} (hJ : IsGlue (at' F.K β) (sd q ρ β) J) : J = entrance (sd q ρ β) := by
  have h1 := glue_prescription (at' F.K β) (DiskFam.ker (ρ := ρ) hq β) (F.eq' β) hJ
  refine (N21_3Fin.n21_3_of (fun p hp => ⟨N21_2.existsUnique_isWPField_seed hp,N21_2.exists_complete_entrance p hp⟩) _ hβ.out J h1).2.1 (.inr ?_)
  exact hJ.ae_ray (at' F.K β) (ae_canonical.mono fun e he => he.1)

/-- The field given its windows. -/
def back (q ρ : ℝ) [IsProbabilityMeasure (wpField (sd q ρ 0).r)] : Kernel (∀ n, Fld (farWin n)) PlaneField :=
  condDistrib (fun h : WPField (sd q ρ 0).r => h.rep) (fun h => wins q ρ h.rep) (wpField (sd q ρ 0).r)

/-- The coded ray with the windows. -/
def codes (q ρ : ℝ) (J : Measure (PlaneRay × WPField (sd q ρ 0).r)) : Measure (RayCode × (∀ n, Fld (farWin n))) :=
  J.map fun x => (encodeRay x.1,wins q ρ x.2.rep)

/-- Resample the field from its windows. -/
def again (q ρ : ℝ) [IsProbabilityMeasure (wpField (sd q ρ 0).r)] (N : Measure (RayCode × (∀ n, Fld (farWin n)))) :
    Measure (PlaneRay × WPField (sd q ρ 0).r) :=
  (N ⊗ₘ (back q ρ).comap Prod.snd measurable_snd).map fun x => (decodeRay x.1.1,reduceField (sd q ρ 0).r x.2)

/-- The window reading for the coefficient zero. -/
def winR (q ρ : ℝ) (n : ℕ) (x : PlaneRay × WPField (sd q ρ 0).r) : PlaneRay × Fld (farWin n) :=
  (x.1,winRestr (sd q ρ 0) n x.2.rep)

theorem again_laws (hq : 0 < q) (hρ : -2 < ρ) [IsProbabilityMeasure (wpField (sd q ρ 0).r)]
    {J : Measure (PlaneRay × WPField (sd q ρ 0).r)} [IsProbabilityMeasure J] (h2 : J.map Prod.snd = wpField (sd q ρ 0).r)
    (hdec : ∀ᵐ x ∂J, decodeRay (encodeRay x.1) = x.1) :
    IsProbabilityMeasure (again q ρ (codes q ρ J)) ∧ (again q ρ (codes q ρ J)).map Prod.fst = J.map Prod.fst ∧
      (again q ρ (codes q ρ J)).map Prod.snd = wpField (sd q ρ 0).r ∧
      ∀ n, (again q ρ (codes q ρ J)).map (winR q ρ n) = J.map (winR q ρ n) := by
  have hr := pos_r hq hρ
  have hrep : Measurable fun h : WPField (sd q ρ 0).r => h.rep := measurable_rep hr
  have hw : Measurable fun h : WPField (sd q ρ 0).r => wins q ρ h.rep := (meas_wins q ρ).comp hrep
  have hc : Measurable fun x : PlaneRay × WPField (sd q ρ 0).r => (encodeRay x.1,wins q ρ x.2.rep) :=
    (measurable_encodeRay.comp measurable_fst).prodMk (hw.comp measurable_snd)
  have hN : IsProbabilityMeasure (codes q ρ J) := (Measure.isProbabilityMeasure_map_iff hc.aemeasurable).2 inferInstance
  have hκ : IsMarkovKernel (back q ρ) := by unfold back; infer_instance
  set M := codes q ρ J ⊗ₘ (back q ρ).comap Prod.snd measurable_snd with hM
  let G (x : (RayCode × (∀ n, Fld (farWin n))) × PlaneField) : PlaneRay × WPField (sd q ρ 0).r :=
    (decodeRay x.1.1,reduceField (sd q ρ 0).r x.2)
  have hG : Measurable G := (measurable_decodeRay.comp measurable_fst.fst).prodMk ((N21_2.measurable_reduce _).comp measurable_snd)
  have hfst : M.map Prod.fst = codes q ρ J := Measure.fst_compProd _ _
  have hsnd : (codes q ρ J).map Prod.snd = (wpField (sd q ρ 0).r).map fun h => wins q ρ h.rep := by
    unfold codes
    rw [Measure.map_map measurable_snd hc,←h2]
    exact (Measure.map_map hw measurable_snd).symm
  have hsq : Measurable fun x : (RayCode × (∀ n, Fld (farWin n))) × PlaneField => (x.1.2,x.2) :=
    measurable_fst.snd.prodMk measurable_snd
  have hpair : M.map (fun x => (x.1.2,x.2)) = (wpField (sd q ρ 0).r).map fun h => (wins q ρ h.rep,h.rep) := by
    rw [hM,map_comp_kernel measurable_snd (back q ρ),hsnd]
    exact compProd_map_condDistrib hw.aemeasurable hrep.aemeasurable
  have hfit : ∀ᵐ x ∂M, wins q ρ x.2 = x.1.2 := by
    have h1 : ∀ᵐ y ∂M.map (fun x => (x.1.2,x.2)), wins q ρ y.2 = y.1 := by
      rw [hpair]
      exact (ae_map_iff (hw.prodMk hrep).aemeasurable (measurableSet_eq_fun ((meas_wins q ρ).comp measurable_snd)
        measurable_fst)).2 (.of_forall fun _ => rfl)
    exact ae_of_ae_map hsq.aemeasurable h1
  have hd1 : Measurable fun y : RayCode × (∀ n, Fld (farWin n)) => decodeRay y.1 := measurable_decodeRay.comp measurable_fst
  have hrd : Measurable fun y : (∀ n, Fld (farWin n)) × PlaneField => reduceField (sd q ρ 0).r y.2 :=
    (N21_2.measurable_reduce _).comp measurable_snd
  refine ⟨(Measure.isProbabilityMeasure_map_iff hG.aemeasurable).2 inferInstance,?_,?_,fun n => ?_⟩
  · show (M.map G).map Prod.fst = _
    have e : (M.map Prod.fst).map (fun y => decodeRay y.1) = M.map (Prod.fst ∘ G) := Measure.map_map hd1 measurable_fst
    rw [Measure.map_map measurable_fst hG,←e,hfst]
    unfold codes
    rw [Measure.map_map hd1 hc]
    exact Measure.map_congr hdec
  · show (M.map G).map Prod.snd = _
    have e : (M.map (fun x => (x.1.2,x.2))).map (fun y => reduceField (sd q ρ 0).r y.2) = M.map (Prod.snd ∘ G) :=
      Measure.map_map hrd hsq
    rw [Measure.map_map measurable_snd hG,←e,hpair,Measure.map_map hrd (hw.prodMk hrep)]
    exact (Measure.map_congr (.of_forall fun h => reduce_rep hr h)).trans Measure.map_id
  · have hwin : Measurable (winR q ρ n) := measurable_fst.prodMk ((measurable_winRestr n).comp (hrep.comp measurable_snd))
    have hT : Measurable fun y : RayCode × (∀ n, Fld (farWin n)) => (decodeRay y.1,y.2 n) :=
      hd1.prodMk ((measurable_pi_apply n).comp measurable_snd)
    show (M.map G).map _ = _
    rw [Measure.map_map hwin hG]
    have h1 : M.map (winR q ρ n ∘ G) = M.map ((fun y => (decodeRay y.1,y.2 n)) ∘ Prod.fst) := by
      refine Measure.map_congr (hfit.mono fun x hx => ?_)
      show (decodeRay x.1.1,winRestr (sd q ρ 0) n (reduceField (sd q ρ 0).r x.2).rep) = (decodeRay x.1.1,x.1.2 n)
      rw [←hx,rep_reduce hr]
      unfold wins winRestr
      rw [canon_restrict_canon hr le_top]
    rw [h1,←Measure.map_map hT measurable_fst,hfst]
    unfold codes
    rw [Measure.map_map hT hc]
    exact Measure.map_congr (hdec.mono fun x hx => Prod.ext hx rfl)

theorem again_glue (F : DiskFam q ρ) (hq : 0 < q) (hρ : -2 < ρ) (β : ℝ) [hβ : Fact (sd q ρ β).good]
    [IsProbabilityMeasure (wpField (sd q ρ 0).r)] {J : Measure (PlaneRay × WPField (sd q ρ 0).r)}
    (hJ : IsGlue (at' F.K β) (sd q ρ β) J) : IsGlue (at' F.K β) (sd q ρ β) (again q ρ (codes q ρ J)) := by
  have hp : IsProbabilityMeasure J := hJ.prob
  have h1 : J.map Prod.fst = (sd q ρ β).rayLaw := hJ.fst
  have hdec : ∀ᵐ x ∂J, decodeRay (encodeRay x.1) = x.1 := by
    have h := ae_cont hβ.out
    rw [←h1] at h
    exact (ae_of_ae_map measurable_fst.aemeasurable h).mono fun x hx => decode_encode hx
  obtain ⟨a,b,c,d⟩ := again_laws hq hρ hJ.snd hdec
  exact ⟨a,b.trans h1,c,fun n => (d n).trans (hJ.win n)⟩

theorem prob_codes (hq : 0 < q) (hρ : -2 < ρ) {J : Measure (PlaneRay × WPField (sd q ρ 0).r)} (h : IsProbabilityMeasure J) :
    IsProbabilityMeasure (codes q ρ J) :=
  (Measure.isProbabilityMeasure_map_iff ((measurable_encodeRay.comp measurable_fst).prodMk ((meas_wins q ρ).comp
    ((measurable_rep (pos_r hq hρ)).comp measurable_snd))).aemeasurable).2 inferInstance

/-- The coded entrance law, with one type for all coefficients. -/
def ent (q ρ β : ℝ) : Measure (RayCode × WPField (sd q ρ 0).r) :=
  (entrance (sd q ρ β)).map fun x => (encodeRay x.1,x.2)

/-- **The entrance law is measurable in the coefficient.** -/
theorem meas_ent (hq : 0 < q) (hρ : -2 < ρ) : Measurable (ent q ρ) := by
  obtain ⟨F⟩ := exists_fam hq ρ
  have hg : ∀ β, Fact (sd q ρ β).good := fun β => ⟨sd_good hq hρ β⟩
  have hw : IsProbabilityMeasure (wpField (sd q ρ 0).r) := inferInstance
  choose J hJ using fun β => exists_glue (p := sd q ρ β) (at' F.K β) (DiskFam.ker (ρ := ρ) hq β) (F.eq' β)
  have hJ' : ∀ β, J β = again q ρ (codes q ρ (J β)) := fun β =>
    (glue_ent F hq β (hJ β)).trans (glue_ent F hq β (again_glue F hq hρ β (hJ β))).symm
  have hs : Measurable fun β => codes q ρ (J β) := by
    refine meas_seq hq hρ (fun β => (hJ β).prob) fun n => ?_
    obtain ⟨L,hL,hLe⟩ := meas_winLaw F hq hρ n
    refine (congrArg Measurable (funext fun β => ?_)).mp hL
    have hm : Measurable fun x : PlaneRay × Fld (farWin n) => (encodeRay x.1,x.2) :=
      (measurable_encodeRay.comp measurable_fst).prodMk measurable_snd
    have hwin : Measurable fun x : PlaneRay × WPField (sd q ρ 0).r => (x.1,winRestr (sd q ρ β) n x.2.rep) :=
      measurable_fst.prodMk ((measurable_winRestr n).comp ((measurable_rep (pos_r hq hρ)).comp measurable_snd))
    have h1 := congrArg (Measure.map fun x : PlaneRay × Fld (farWin n) => (encodeRay x.1,x.2)) ((hJ β).win n)
    have h2 : AEMeasurable (fun x : PlaneRay × DiskField => (x.1,winField (sd q ρ β) n x)) (jt (at' F.K β) (sd q ρ β) (-(n:ℝ))) :=
      measurable_fst.aemeasurable.prodMk (aem_winField (at' F.K β) n)
    rw [AEMeasurable.map_map_of_aemeasurable hm.aemeasurable h2] at h1
    rw [←hLe β]
    exact h1.symm.trans (Measure.map_map hm hwin)
  have hp : ∀ β, IsProbabilityMeasure (codes q ρ (J β)) := fun β => prob_codes hq hρ (hJ β).prob
  have hκ : IsMarkovKernel (back q ρ) := by unfold back; infer_instance
  let κ : Kernel ℝ (RayCode × (∀ n, Fld (farWin n))) := ⟨_,hs⟩
  have : IsMarkovKernel κ := ⟨hp⟩
  have hG : Measurable fun x : (RayCode × (∀ n, Fld (farWin n))) × PlaneField =>
      (encodeRay (decodeRay x.1.1),reduceField (sd q ρ 0).r x.2) :=
    (measurable_encodeRay.comp (measurable_decodeRay.comp measurable_fst.fst)).prodMk ((N21_2.measurable_reduce _).comp measurable_snd)
  have hG' : Measurable fun x : (RayCode × (∀ n, Fld (farWin n))) × PlaneField =>
      (decodeRay x.1.1,reduceField (sd q ρ 0).r x.2) :=
    (measurable_decodeRay.comp measurable_fst.fst).prodMk ((N21_2.measurable_reduce _).comp measurable_snd)
  have hfin := ((κ ⊗ₖ (back q ρ).comap (fun x : ℝ × (RayCode × (∀ n, Fld (farWin n))) => x.2.2) measurable_snd.snd).map
    fun x => (encodeRay (decodeRay x.1.1),reduceField (sd q ρ 0).r x.2)).measurable
  refine (congrArg Measurable (funext fun β => ?_)).mp hfin
  rw [Kernel.map_apply _ hG,Kernel.compProd_apply_eq_compProd_sectR]
  unfold ent
  rw [←glue_ent F hq β (hJ β)]
  conv_rhs => rw [hJ' β]
  exact (Measure.map_map ((measurable_encodeRay.comp measurable_fst).prodMk measurable_snd) hG').symm

end IGBlueprint.Lib.N77_1Fin
