import IGBlueprint.Lib.N22_1FullLocalUnique
import IGBlueprint.Lib.N22_1ProperExitWitness
import IGBlueprint.Lib.N20_0Density
import IGBlueprint.Lib.N24_5H
import IGBlueprint.Lib.N25_6MaxOrdinary

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N22_1 LQGMetric

/-- Every fixed cut of the actual stationary plane law has an interior
separator, hence every rational cut on one common event does. -/
theorem rayLaw_rational_separated (p : Seed) (hp : p.good) :
    ∀ᵐ e∂p.rayLaw,∀ s : ℚ,e.X s∈Ioo 0 (2*π) := by
  letI : IsProbabilityMeasure uniformPhase := circleAngleLaw_map_phase ▸
    (Measure.isProbabilityMeasure_map_iff measurable_circlePhase.aemeasurable).2 inferInstance
  apply ae_all_iff.2
  intro s
  have hObs := ((N24_5.planeLaw_rayLaw hp).2.2 (s:ℝ)).2.1
  have hX : p.rayLaw.map (fun e=>e.X (s:ℝ))=gapLaw p.q p.ρ p.μ := by
    rw [show (fun e : PlaneRay=>e.X (s:ℝ))=Prod.snd∘(fun e=> (e.phase p.ρ (s:ℝ),e.X (s:ℝ))) from rfl,
      ←Measure.map_map measurable_snd (measurable_plane_phase_gap p.ρ s),hObs.2,Measure.map_snd_prod]
  have hE : ∀ᵐ x∂gapLaw p.q p.ρ p.μ,x∈Ioo 0 (2*π) := ae_iff.2 (gapLaw_probability hp.1 hp.2).2
  exact ae_of_ae_map ((measurable_pi_apply (s:ℝ)).comp measurable_planeX).aemeasurable (hX.symm ▸ hE)

/-- The actual unique proper compact-exit ray has the same separated
rational cuts before its exit. This uses absolute continuity of the
full marked ray from the forward seam, retaining its separator. -/
theorem proper_rational_separated (p : Seed) (hp : p.good) {U V : Window} {m : ℂ→ℝ}
    (hU : properData U m) (hV : exitWindow V U) :
    ∀ᵐ x∂exitJoint p m V U,∀ s : ℚ,(s:ℝ)≤x.1.exitTime V→x.1.X s∈Ioo 0 (2*π) := by
  obtain ⟨Ω,mΩ,P,hP,h,hh⟩ := GFFExist.exists_normalizedWPGFF
  letI := mΩ
  letI := hP
  obtain ⟨Q,hQ,F,hF,hJoin,hRed,hLaw,hMarg⟩ := exists_absolute_exit_with_source p hp hV hh.1
  letI := hQ
  let T := Q.prod (Measure.count : Measure ℤ)
  let S := ENNReal.ofReal p.r • T
  let e (x : N21_2.EntranceSample×ℤ) := (absoluteSampler p F x).1
  let r (x : N21_2.EntranceSample×ℤ) := (e x).exitRay V
  have he : Measurable e := measurable_fst.comp (measurable_absoluteSampler p hF)
  have hc (x : N21_2.EntranceSample×ℤ) : e x∈planeCont := liftRay_cont (decodePlane_cont (x.1.1 0).1) _
  have hr : Measurable r := by
    have hm := (measurable_exitRay_version V).comp he
    convert hm using 1
    funext x
    simp [r,planeContinuous,hc x]
  let I (x : N21_2.EntranceSample×ℤ) := (r x,(absoluteSampler p F x).2)
  have hI : Measurable I := hr.prodMk (measurable_snd.comp (measurable_absoluteSampler p hF))
  obtain ⟨G⟩ := exists_exit_seam_setup hV.2.2.1 ⟨0,subset_closure hV.1⟩ hV.2.2.2 (le_rfl : U≤U)
  obtain ⟨J,hJ,hAC,_⟩ := forward_absolute_exit_graph_ac hh hU hV G hLaw hMarg
  have hUnique := local_exit_unique p hp hU hV
  have hJ0 : J=exitJoint p m V U := hUnique.unique hJ (Classical.epsilon_spec hUnique.exists)
  have hRay : (S.map I).map Prod.fst=S.map r := Measure.map_map measurable_fst hI
  have hACr : J.map Prod.fst≪S.map r := hRay ▸ hAC
  have hJoinRay : Q.map (fun x=>(entranceJoin p x).1)=p.rayLaw := by
    change Q.map (Prod.fst∘entranceJoin p)=_
    rw [←Measure.map_map measurable_fst (measurable_entranceJoin p),hJoin]
    exact N24_5.map_fst_entrance hp
  have hSepQ : ∀ᵐ x∂Q,∀ s : ℚ,(entranceJoin p x).1.X s∈Ioo 0 (2*π) :=
    ae_of_ae_map (measurable_fst.comp (measurable_entranceJoin p)).aemeasurable
      (hJoinRay.symm ▸ rayLaw_rational_separated p hp)
  have hGenQ : ∀ᵐ x∂Q,(entranceJoin p x).1.generated :=
    ae_of_ae_map (measurable_fst.comp (measurable_entranceJoin p)).aemeasurable
      (hJoinRay.symm ▸ ((N24_5.planeLaw_rayLaw hp).2.1.mono fun _ hx=>hx.1))
  have hSepT : ∀ᵐ x∂T,∀ s : ℚ,(e x).X s∈Ioo 0 (2*π) :=
    Measure.quasiMeasurePreserving_fst.ae hSepQ
  have hGenT : ∀ᵐ x∂T,(entranceJoin p x.1).1.generated := Measure.quasiMeasurePreserving_fst.ae hGenQ
  have hSepS : ∀ᵐ x∂S,∀ s : ℚ,(s:ℝ)≤(r x).exitTime V→(r x).X s∈Ioo 0 (2*π) := by
    filter_upwards [Measure.smul_absolutelyContinuous.ae_le hSepT,
      Measure.smul_absolutelyContinuous.ae_le hGenT] with x hx hg
    let a := (entranceJoin p x.1).1
    have hhit := generated_has_exit hg hV.1 (hV.2.2.1.isBounded.subset subset_closure)
    obtain ⟨hT,_⟩ := exitRay_stopped_of_hit hV.1 (N20_0.continuous_of_generated hg).2 (hg 0).1 hhit
    intro s hs
    have hs' : (s:ℝ)≤(e x).exitTime V := by
      change (s:ℝ)≤(a.exitRay V).exitTime V at hs
      change (s:ℝ)≤a.exitTime V
      rwa [hT] at hs
    change (e x).X (min ((e x).exitTime V) (s:ℝ))∈Ioo 0 (2*π)
    rw [min_eq_right hs']
    exact hx s
  have hrc (x : N21_2.EntranceSample×ℤ) : r x∈planeCont :=
    ⟨⟨(hc x).1.1.comp (continuous_const.min continuous_id),
      (hc x).1.2.comp (continuous_const.min continuous_id)⟩,(hc x).2.comp (continuous_const.min continuous_id)⟩
  have hR (s : ℚ) : ∀ᵐ a∂S.map r,(s:ℝ)≤(planeContinuous a).exitTime V→a.X s∈Ioo 0 (2*π) := by
    let E := {a : PlaneRay | (s:ℝ)≤(planeContinuous a).exitTime V→a.X s∈Ioo 0 (2*π)}
    have hE : MeasurableSet E := by
      change MeasurableSet ({a : PlaneRay | (s:ℝ)≤(planeContinuous a).exitTime V}ᶜ ∪
        {a : PlaneRay | a.X s∈Ioo 0 (2*π)})
      exact (measurableSet_le measurable_const (measurable_exitTime_version V)).compl.union
        (measurableSet_Ioo.preimage ((measurable_pi_apply (s:ℝ)).comp measurable_planeX))
    apply (ae_map_iff hr.aemeasurable hE).2
    filter_upwards [hSepS] with x hx
    change (s:ℝ)≤(planeContinuous (r x)).exitTime V→(r x).X s∈Ioo 0 (2*π)
    simpa [planeContinuous,hrc x] using hx s
  rw [←hJ0]
  have hAll : ∀ᵐ x∂J,∀ s : ℚ,(s:ℝ)≤(planeContinuous x.1).exitTime V→x.1.X s∈Ioo 0 (2*π) :=
    ae_of_ae_map measurable_fst.aemeasurable (hACr.ae_le (ae_all_iff.2 hR))
  filter_upwards [hAll,exit_continuous hJ] with x hx hc'
  simpa [planeContinuous,hc'] using hx

/-- Separated rational cuts hold throughout one conull maximal sample,
including the actual atClock reader used by every later opening. -/
theorem maximal_rational_separated (p : Seed) (hp : p.good) {U : Window} {m : ℂ→ℝ} (hU : properData U m)
    (hEx : Exhausts U (exhauster U)) {J : Measure (MaxPair U)}
    (hMax : Maximal p U m (exhauster U) J) :
    ∀ᵐ x∂J,∀ s : ℚ,Ray.live U x.1 s→(Ray.atClock U x.1 s).X s∈Ioo 0 (2*π) := by
  have hAll (n : ℕ) : ∀ᵐ x∂J,∀ s : ℚ,(s:ℝ)≤Ray.endTime U x.1 n→(x.1 n).X s∈Ioo 0 (2*π) := by
    have h := proper_rational_separated p hp hU (hEx.1 n).1
    have hLevel := hMax.2.2 n
    rw [←hLevel.2] at h
    exact ae_of_ae_map hLevel.1 h
  filter_upwards [ae_all_iff.2 hAll] with x hx
  intro s hs
  let n := sInf {n | (s:ℝ)≤Ray.endTime U x.1 n}
  have hn : (s:ℝ)≤Ray.endTime U x.1 n := Nat.sInf_mem hs
  change (x.1 n).X (min (s:ℝ) s)∈Ioo 0 (2*π)
  rw [min_self]
  exact hx n s hn

end IGBlueprint.Lib.N25_6
