import IGBlueprint.Lib.N27_1Pieces
import IGBlueprint.Lib.N27_1RefSucc
import IGBlueprint.Lib.N27_1Law
import IGBlueprint.Lib.N27_1Data
import IGBlueprint.Lib.N27_1Fields
import IGBlueprint.Lib.N27_1_ProperStage
import IGBlueprint.Lib.N27_1_StageOrder
import IGBlueprint.Lib.N27_1_ClockLog
import IGBlueprint.Lib.N27_1StopAgree
import IGBlueprint.Lib.N25_1LocalExits
import IGBlueprint.Lib.N22_1MarkovCore
import IGBlueprint.Lib.N22_1AbsoluteExitExistence
import IGBlueprint.Lib.N22_1ExitRead
import IGBlueprint.Lib.N21_2PlaneCode
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N21_2PullRestrict
import Mathlib.Probability.Kernel.CompProdEqIff
import LQGMetric.Field.ExistGFF

/-! One kernel over the whole physical slice of one label, on a proper domain
(Node 27.1, piece 12c, case `d.b.U ≠ ⊤`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025

open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6
open RefLaw RefScale RefSucc
open N4_6FieldCompose N21_2 N22_1

namespace Items
namespace Transfer

/-- The ray of a proper maximal law is regular, almost surely. -/
private theorem proper_regular (h22 : H22) {q : Seed} (hq : q.good) (hq4 : q.q < 4)
    {U : Window} {z : ℂ} {m : ℂ → ℝ} (hU : properData (around U z) m) :
    ∀ᵐ x ∂maximal q (around U z) m, regular U z x.1 := by
  have hE : Exhausts (around U z) (exhauster (around U z)) := exhausts_exhauster h22 hq hU
  have hcons := (maximal_spec h22 hq hU).2.1
  have hlog : ∀ᵐ x ∂maximal q (around U z) m, ∀ n,
      logStage (exhauster (around U z) n) (x.1 n) := by
    rw [ae_all_iff]
    intro n
    have hm := hasLawOn_maximal h22 hq hU n
    have h := ProperStage hq hq4 hU (hE.1 n).1
    rw [← hm.2] at h
    exact ae_of_ae_map hm.1 h
  have hlev : ∀ᵐ x ∂maximal q (around U z) m, ∀ n,
      x.1 n ∈ N20_0.planeCont ∧ (x.1 n).stoppedAt (exhauster (around U z) n) ∧
        (x.1 n).admissibleTo ((x.1 n).exitTime (exhauster (around U z) n)) := by
    refine ae_all_iff.2 fun i => ?_
    have hl := hasLawOn_maximal h22 hq hU i
    have hP := exitJoint_spec h22 hq hU (hE.1 i).1
    have h2 : ∀ᵐ y ∂(maximal q (around U z) m).map (fun x => (x.1 i, x.2)),
        y.1.stoppedAt (exhauster (around U z) i) ∧
        y.1.admissibleTo (y.1.exitTime (exhauster (around U z) i)) := by
      rw [hl.2]
      exact hP.2.1.mono fun y hy => ⟨hy.1, hy.2.1⟩
    filter_upwards [ae_of_ae_map hl.1 h2] with x hx
    exact ⟨N22_1.continuous_stopped_plane hx.1 hx.2, hx.1, hx.2⟩
  filter_upwards [hlev, hcons, hlog] with x hx hc hl
  have hr : ∀ n, x.1 n ∈ N20_0.planeCont ∧ Tendsto (x.1 n).η atBot (𝓝 0) :=
    fun n => ⟨(hx n).1, (hx n).2.2.1.1⟩
  refine ⟨hE, hc, hr, ?_, ?_⟩
  · intro t ht
    have ht' : t ≤ (x.1 (sInf {n | t ≤ Ray.endTime (around U z) x.1 n})).exitTime
        (exhauster (around U z) (sInf {n | t ≤ Ray.endTime (around U z) x.1 n})) :=
      Nat.sInf_mem (s := {n | t ≤ Ray.endTime (around U z) x.1 n}) ht
    change ((x.1 (sInf {n | t ≤ Ray.endTime (around U z) x.1 n})).absolute t).atTip t
    have h := ((hx (sInf {n | t ≤ Ray.endTime (around U z) x.1 n})).2.2.1.2.2.2 t ht').2.1
    unfold PlaneRay.atTip at h ⊢
    rw [StopAgree.trace_absolute le_rfl, StopAgree.inv_absolute le_rfl,
      StopAgree.w_absolute le_rfl, StopAgree.absolute_eta_of_le le_rfl]
    exact h
  · exact ClockLog (fun n => StageOrder hE hc hr n) hE hl

/-- A set integral against an image measure, the map being measurable almost everywhere. -/
private theorem set_map_ae {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {f : Ω → X} (hf : AEMeasurable f P) {A : Set X} (hA : MeasurableSet A)
    {g : X → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x in A, g x ∂P.map f = ∫⁻ ω in f ⁻¹' A, g (f ω) ∂P := by
  rw [Measure.restrict_map_of_aemeasurable hf hA, lintegral_map' hg.aemeasurable hf.restrict]

variable {k : ℝ} {Ω : Type} [MeasurableSpace Ω] {d : Exp Ω} {j : ℕ} {p : d.Plan}

-- 12c, proper domain.
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxSize 1000 in
theorem labelLink_proper (hk : flowing k) (ten : I10) (hv : d.valid k)
    (hp : d.prepared k j p) (hu : d.b.U ≠ ⊤) (l : ℕ) {B O : Window} (hB : exitWindow B O)
    (hO : insideCompactly O (around d.b.U (d.z l))) :
    ∃ K : Kernel (Fld O) PlaneRay, seam k B O K ∧
      ∀ᵐ H ∂d.P.map d.h, linked d.b.U (d.z l) ((p.K H).map (fun v => v l)) B
        (K (moveField O (d.z l) (d.θ * (Seed.flow k 0 0).σ) H)) := by
  have h22 : H22 := fun p U m hp hU => IGBlueprint.n22_1 p U m hp hU
  have hps : (Seed.flow k 0 0).good := flow_good' hk
  have hq4 : (Seed.flow k 0 0).q < 4 := by simpa [Seed.flow] using hk.2
  obtain ⟨Ω', mΩ', P', hP', h', hh'⟩ := LQGMetric.GFFExist.exists_normalizedWPGFF
  obtain ⟨S, hS, hSf⟩ := exists_absolute_exit (Seed.flow k 0 0) hps hB hh'.1
  obtain ⟨K, hKM, -, hProper⟩ := ten hh' hps hB hO.1 hS hSf
  refine ⟨K, ⟨hKM, hProper⟩, ?_⟩
  have := hKM
  have : IsMarkovKernel p.K := hp.1
  -- the sample of the label
  obtain ⟨-, hfits, hPP, -, hsam', -⟩ := hv.1
  have := hPP
  have hsam := hsam' l
  simp only [RaySample, hu, ↓reduceIte] at hsam
  obtain ⟨hzU, -, hLaw⟩ := hsam
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = d.θ * (Seed.flow k 0 0).σ := ⟨_, rfl⟩
  rw [← hc] at hLaw ⊢
  have hU : properData (around d.b.U (d.z l)) (fun w => d.b.m (w + d.z l) + c) :=
    N25_1.properData_around hfits.1 hfits.2.1 hu hzU c
  have hE : Exhausts (around d.b.U (d.z l)) (exhauster (around d.b.U (d.z l))) :=
    exhausts_exhauster h22 hps hU
  have hreg : ∀ᵐ x ∂maximal (Seed.flow k 0 0) (around d.b.U (d.z l))
      (fun w => d.b.m (w + d.z l) + c), regular d.b.U (d.z l) x.1 :=
    proper_regular h22 hps hq4 hU
  have : IsProbabilityMeasure (maximal (Seed.flow k 0 0) (around d.b.U (d.z l))
      (fun w => d.b.m (w + d.z l) + c)) := isProb_maximal h22 hps hU
  -- the chart of the window
  have hVpts : points (around d.b.U (d.z l)) = {w : ℂ | w + d.z l ∈ points d.b.U} := by
    have ho : IsOpen {w : ℂ | w + d.z l ∈ points d.b.U} :=
      d.b.U.isOpen.preimage (continuous_id.add continuous_const)
    unfold around
    rw [if_neg hu]
    exact ho.interior_eq
  have hm1 : MapsTo (fun w : ℂ => w + d.z l) (points (around d.b.U (d.z l))) (points d.b.U) := by
    intro w hw
    rw [hVpts] at hw
    exact hw
  have hm2 : MapsTo (fun w : ℂ => w + -d.z l) (points d.b.U)
      (points (around d.b.U (d.z l))) := by
    intro w hw
    rw [hVpts]
    change w + -d.z l + d.z l ∈ points d.b.U
    rwa [neg_add_cancel_right]
  have hOV : O ≤ around d.b.U (d.z l) := fun w hw => hO.2 (subset_closure hw)
  have hOU : MapsTo (fun w : ℂ => w + d.z l) (points O) (points d.b.U) :=
    fun w hw => hm1 (hOV hw)
  have hMV : Measurable fun H : Fld d.b.U => moveField (around d.b.U (d.z l)) (d.z l) c H :=
    N25_1.measurable_moveField _ _ hm1
  have hMO : Measurable fun H : Fld d.b.U => moveField O (d.z l) c H :=
    N25_1.measurable_moveField _ _ hOU
  obtain ⟨I, hIdef⟩ : ∃ I : Fld (around d.b.U (d.z l)) → Fld d.b.U,
      I = fun T => moveField d.b.U (-d.z l) (-c) T := ⟨_, rfl⟩
  have hIm : Measurable I := hIdef ▸ N25_1.measurable_moveField _ _ hm2
  have hI : ∀ H, I (moveField (around d.b.U (d.z l)) (d.z l) c H) = H := by
    intro H
    rw [hIdef]
    exact N25_1.moveField_inv (d.z l) c hm1 hm2 H
  have hrO : ∀ H : Fld d.b.U,
      restrictField O (moveField (around d.b.U (d.z l)) (d.z l) c H) =
        moveField O (d.z l) c H := by
    intro H
    rw [← N21_2.pullAdd_id_restrict hOV]
    change pullAdd O id (fun _ => 0) (pullAdd (around d.b.U (d.z l)) (fun w => w + d.z l)
      (fun _ => c) H) = pullAdd O (fun w => w + d.z l) (fun _ => c) H
    rw [N4_6FieldCompose.pullAdd_comp (f := fun w => w + d.z l) (g := id)
      (differentiable_id.add_const (d.z l)).differentiableOn
      (fun _ _ _ _ h => add_right_cancel h) hm1 continuousOn_const
      differentiableOn_id (injOn_id _) hOV continuousOn_const]
    simp only [Function.comp_id, add_zero]
  -- the joint law of the field and the rays
  have hhm : AEMeasurable d.h d.P := hp.2.1.1
  have hγm : AEMeasurable d.γ d.P := hp.2.1.2.1
  have : IsProbabilityMeasure (d.P.map d.h) :=
    (Measure.isProbabilityMeasure_map_iff hhm).2 inferInstance
  have hpair : d.P.map (fun ω => (d.h ω, d.γ ω)) = (d.P.map d.h) ⊗ₘ p.K := by
    refine Measure.ext_prod fun {A C} hA hC => ?_
    rw [Measure.compProd_apply_prod hA hC,
      Measure.map_apply_of_aemeasurable (hhm.prodMk hγm) (hA.prod hC),
      set_map_ae hhm hA (p.K.measurable_coe hC)]
    exact hp.2.1.2.2.2.2 A C hA hC
  -- the good rays
  obtain ⟨T, hTs, hTm, hT0⟩ := exists_measurable_superset_of_null (ae_iff.1 hreg)
  have hset : MeasurableSet {q : Fld d.b.U × (ℕ → Ray) |
      (q.2 l, moveField (around d.b.U (d.z l)) (d.z l) c q.1) ∈ T} :=
    (((measurable_pi_apply l).comp measurable_snd).prodMk (hMV.comp measurable_fst)) hTm
  have hgood : ∀ᵐ H ∂d.P.map d.h, ∀ᵐ v ∂p.K H,
      (v l, moveField (around d.b.U (d.z l)) (d.z l) c H) ∉ T := by
    have h1 : ∀ᵐ q ∂(d.P.map d.h) ⊗ₘ p.K,
        (q.2 l, moveField (around d.b.U (d.z l)) (d.z l) c q.1) ∉ T := by
      rw [← hpair]
      refine (ae_map_iff (hhm.prodMk hγm) hset.compl).2 ?_
      have h2 : ∀ᵐ x ∂maximal (Seed.flow k 0 0) (around d.b.U (d.z l))
          (fun w => d.b.m (w + d.z l) + c), x ∉ T := measure_eq_zero_iff_ae_notMem.1 hT0
      rw [← hLaw.2] at h2
      exact ae_of_ae_map hLaw.1 h2
    exact (Measure.ae_compProd_iff hset.compl).1 h1
  -- the exit window
  have hBV : closure (points B) ⊆ points (around d.b.U (d.z l)) :=
    hB.2.2.2.trans (subset_closure.trans hO.2)
  have hBV' : exitWindow B (around d.b.U (d.z l)) := ⟨hB.1, hB.2.1, hB.2.2.1, hBV⟩
  have hmono : Monotone fun i => points (exhauster (around d.b.U (d.z l)) i) :=
    monotone_nat_of_le_succ fun i => subset_closure.trans (hE.1 i).2.2
  have hne : {j | closure (points B) ⊆ points (exhauster (around d.b.U (d.z l)) j)}.Nonempty := by
    have hcov : closure (points B) ⊆ ⋃ i, points (exhauster (around d.b.U (d.z l)) i) := by
      rw [hE.2]; exact hBV
    exact hB.2.2.1.elim_directed_cover _
      (fun i => (exhauster (around d.b.U (d.z l)) i).isOpen) hcov (hmono.directed_le)
  obtain ⟨m, hmdef⟩ : ∃ m, m =
      sInf {j | closure (points B) ⊆ points (exhauster (around d.b.U (d.z l)) j)} := ⟨_, rfl⟩
  have hm : closure (points B) ⊆ points (exhauster (around d.b.U (d.z l)) m) := by
    rw [hmdef]; exact Nat.sInf_mem hne
  -- the exit laws
  have hloc := (h22 (Seed.flow k 0 0) (around d.b.U (d.z l))
    (fun w => d.b.m (w + d.z l) + c) hps hU).1 B hBV'
  have hex := (hloc.2.2 (exhauster (around d.b.U (d.z l)) m) (hE.1 m).1 ⟨hB.2.2.1, hm⟩).1
  have hJm := hasLawOn_maximal h22 hps hU m
  have hex1 : AEMeasurable (exitRestrict (U := around d.b.U (d.z l)) B)
      ((maximal (Seed.flow k 0 0) (around d.b.U (d.z l))
        (fun w => d.b.m (w + d.z l) + c)).map fun x => (x.1 m, x.2)) := by
    rw [hJm.2]; exact hex.1
  have hcomp : AEMeasurable (fun x => exitRestrict (U := around d.b.U (d.z l)) B (x.1 m, x.2))
      (maximal (Seed.flow k 0 0) (around d.b.U (d.z l)) (fun w => d.b.m (w + d.z l) + c)) :=
    hex1.comp_aemeasurable hJm.1
  have hmapB : (maximal (Seed.flow k 0 0) (around d.b.U (d.z l))
        (fun w => d.b.m (w + d.z l) + c)).map
        (fun x => exitRestrict (U := around d.b.U (d.z l)) B (x.1 m, x.2)) =
      exitJoint (Seed.flow k 0 0) (fun w => d.b.m (w + d.z l) + c) B
        (around d.b.U (d.z l)) := by
    rw [← hex.2, ← hJm.2, AEMeasurable.map_map_of_aemeasurable hex1 hJm.1]
    rfl
  -- the version of the exit ray
  obtain ⟨F, hF⟩ : ∃ F : Ray → PlaneRay,
      F = fun v => (N20_0.planeContinuous (v m)).exitRay B := ⟨_, rfl⟩
  have hFm : Measurable F := by
    rw [hF]; exact (measurable_exitRay_version B).comp (measurable_pi_apply m)
  have hFc : ∀ v, F v ∈ N20_0.planeCont := by
    intro v
    have h1 := N20_0.planeContinuous_cont (v m)
    rw [hF]
    exact ⟨⟨h1.1.1.comp (continuous_const.min continuous_id),
      h1.1.2.comp (continuous_const.min continuous_id)⟩,
      h1.2.comp (continuous_const.min continuous_id)⟩
  have hFv : ∀ v : Ray, v m ∈ N20_0.planeCont → F v = (v m).exitRay B := by
    intro v hv
    rw [hF]
    simp only [N20_0.planeContinuous, if_pos hv]
  have hFx : ∀ᵐ x ∂maximal (Seed.flow k 0 0) (around d.b.U (d.z l))
      (fun w => d.b.m (w + d.z l) + c), F x.1 = (x.1 m).exitRay B :=
    hreg.mono fun x hx => hFv x.1 (hx.2.2.1 m).1
  -- the main identity
  have hmain : ∀ A : Set (Fld d.b.U), MeasurableSet A → ∀ C : Set PlaneRay, MeasurableSet C →
      d.P {ω | d.h ω ∈ A ∧ F (d.γ ω l) ∈ C} =
        ∫⁻ H in A, K (moveField O (d.z l) c H) C ∂d.P.map d.h := by
    intro A hA C hC
    have hs : MeasurableSet {y : ExitPair (around d.b.U (d.z l)) | I y.2 ∈ A ∧ y.1 ∈ C} :=
      (measurable_snd (hIm hA)).inter (measurable_fst hC)
    have hs' : MeasurableSet
        {x : Ray × Fld (around d.b.U (d.z l)) | I x.2 ∈ A ∧ F x.1 ∈ C} :=
      (measurable_snd (hIm hA)).inter ((hFm.comp measurable_fst) hC)
    have h1 : d.P {ω | d.h ω ∈ A ∧ F (d.γ ω l) ∈ C} =
        exitJoint (Seed.flow k 0 0) (fun w => d.b.m (w + d.z l) + c) B
          (around d.b.U (d.z l)) {y | I y.2 ∈ A ∧ y.1 ∈ C} := by
      rw [← hmapB, Measure.map_apply_of_aemeasurable hcomp hs]
      have h3 : maximal (Seed.flow k 0 0) (around d.b.U (d.z l))
          (fun w => d.b.m (w + d.z l) + c)
          ((fun x => exitRestrict (U := around d.b.U (d.z l)) B (x.1 m, x.2)) ⁻¹'
            {y | I y.2 ∈ A ∧ y.1 ∈ C}) =
          maximal (Seed.flow k 0 0) (around d.b.U (d.z l))
            (fun w => d.b.m (w + d.z l) + c) {x | I x.2 ∈ A ∧ F x.1 ∈ C} := by
        refine measure_congr (eventuallyEq_set.2 (hFx.mono fun x hx => ?_))
        change (I x.2 ∈ A ∧ (x.1 m).exitRay B ∈ C) ↔ (I x.2 ∈ A ∧ F x.1 ∈ C)
        rw [hx]
      rw [h3, ← hLaw.2, Measure.map_apply_of_aemeasurable hLaw.1 hs']
      congr 1
      ext ω
      change (d.h ω ∈ A ∧ F (d.γ ω l) ∈ C) ↔
        (I (moveField (around d.b.U (d.z l)) (d.z l) c (d.h ω)) ∈ A ∧ F (d.γ ω l) ∈ C)
      rw [hI]
    have hG := hProper (around d.b.U (d.z l)) (fun w => d.b.m (w + d.z l) + c) hU hO
    have h2 := hG.2.2.2.2 (I ⁻¹' A) C (hIm hA) hC
    have hg : Measurable fun T : Fld (around d.b.U (d.z l)) => K (restrictField O T) C :=
      (K.measurable_coe hC).comp (N25_2.measurable_restrictField hOV)
    have hsnd : (exitJoint (Seed.flow k 0 0) (fun w => d.b.m (w + d.z l) + c) B
          (around d.b.U (d.z l))).map Prod.snd =
        (d.P.map d.h).map (fun H => moveField (around d.b.U (d.z l)) (d.z l) c H) := by
      rw [← hmapB, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hcomp]
      change (maximal (Seed.flow k 0 0) (around d.b.U (d.z l))
        (fun w => d.b.m (w + d.z l) + c)).map Prod.snd = _
      rw [← hLaw.2, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hLaw.1,
        AEMeasurable.map_map_of_aemeasurable hMV.aemeasurable hhm]
      rfl
    rw [h1]
    refine h2.trans ?_
    rw [← setLIntegral_map (hIm hA) hg measurable_snd, hsnd,
      setLIntegral_map (hIm hA) hg hMV]
    have h4 : (fun H => moveField (around d.b.U (d.z l)) (d.z l) c H) ⁻¹' (I ⁻¹' A) = A := by
      ext H
      change I (moveField (around d.b.U (d.z l)) (d.z l) c H) ∈ A ↔ H ∈ A
      rw [hI]
    rw [h4]
    exact lintegral_congr fun H => by rw [hrO]
  -- the two kernels on codes
  have henc : Measurable fun v : ℕ → Ray => encodePlane (F (v l)) :=
    measurable_encodePlane.comp (hFm.comp (measurable_pi_apply l))
  obtain ⟨κ1, hκ1⟩ : ∃ κ : Kernel (Fld d.b.U) PlaneCode,
      κ = p.K.map (fun v => encodePlane (F (v l))) := ⟨_, rfl⟩
  obtain ⟨κ2, hκ2⟩ : ∃ κ : Kernel (Fld d.b.U) PlaneCode,
      κ = (K.comap _ hMO).map encodePlane := ⟨_, rfl⟩
  have : IsFiniteKernel κ1 := by rw [hκ1]; infer_instance
  have : IsFiniteKernel κ2 := by rw [hκ2]; infer_instance
  have e1 : ∀ H (C : Set PlaneCode), MeasurableSet C →
      κ1 H C = p.K H ((fun v => encodePlane (F (v l))) ⁻¹' C) := by
    intro H C hC
    rw [hκ1, Kernel.map_apply' _ henc _ hC]
  have e2 : ∀ H (C : Set PlaneCode), MeasurableSet C →
      κ2 H C = K (moveField O (d.z l) c H) (encodePlane ⁻¹' C) := by
    intro H C hC
    rw [hκ2, Kernel.map_apply' _ measurable_encodePlane _ hC, Kernel.comap_apply]
  have hcp : (d.P.map d.h) ⊗ₘ κ1 = (d.P.map d.h) ⊗ₘ κ2 := by
    refine Measure.ext_prod fun {A C} hA hC => ?_
    rw [Measure.compProd_apply_prod hA hC, Measure.compProd_apply_prod hA hC]
    simp only [e1 _ C hC, e2 _ C hC]
    rw [← Measure.compProd_apply_prod hA (henc hC), ← hpair,
      Measure.map_apply_of_aemeasurable (hhm.prodMk hγm) (hA.prod (henc hC))]
    exact hmain A hA _ (measurable_encodePlane hC)
  have hae := Kernel.ae_eq_of_compProd_eq hcp
  have hKc : ∀ᵐ H ∂d.P.map d.h, K (moveField O (d.z l) c H) N20_0.planeContᶜ = 0 := by
    have h1 := hmain univ MeasurableSet.univ _ N20_0.measurableSet_planeCont.compl
    rw [Measure.restrict_univ] at h1
    have h0 : d.P {ω | d.h ω ∈ (univ : Set (Fld d.b.U)) ∧ F (d.γ ω l) ∈ N20_0.planeContᶜ} =
        0 := by
      refine measure_mono_null (fun ω hω => ?_) measure_empty
      exact hω.2 (hFc _)
    rw [h0] at h1
    exact (lintegral_eq_zero_iff
      ((K.measurable_coe N20_0.measurableSet_planeCont.compl).comp hMO)).1 h1.symm
  filter_upwards [hae, hgood, hKc] with H h1 h2 h3
  have hsec : MeasurableSet
      {r : Ray | (r, moveField (around d.b.U (d.z l)) (d.z l) c H) ∉ T} :=
    (measurable_prodMk_right hTm).compl
  have hr : ∀ᵐ r ∂(p.K H).map (fun v => v l), regular d.b.U (d.z l) r :=
    ((ae_map_iff (measurable_pi_apply l).aemeasurable hsec).2 h2).mono
      fun r hr => by_contra fun h => hr (hTs h)
  have hEF : F =ᵐ[(p.K H).map (fun v => v l)] exitRead d.b.U (d.z l) B := by
    refine hr.mono fun r hr => ?_
    change F r = (r (sInf {j | closure (points B) ⊆
      points (exhauster (around d.b.U (d.z l)) j)})).exitRay B
    rw [← hmdef]
    exact hFv r (hr.2.2.1 m).1
  refine ⟨(Measure.isProbabilityMeasure_map_iff (measurable_pi_apply l).aemeasurable).2
    inferInstance, hr, hFm.aemeasurable.congr hEF, ?_⟩
  rw [Measure.map_congr hEF.symm, Measure.map_map hFm (measurable_pi_apply l)]
  have hFl : Measurable fun v : ℕ → Ray => F (v l) := hFm.comp (measurable_pi_apply l)
  have h5 : (p.K H).map (fun v => encodePlane (F (v l))) =
      (K (moveField O (d.z l) c H)).map encodePlane := by
    have h6 := h1
    rw [hκ1, hκ2, Kernel.map_apply _ henc, Kernel.map_apply _ measurable_encodePlane,
      Kernel.comap_apply] at h6
    exact h6
  have h7 := congrArg (fun μ : Measure PlaneCode => μ.map decodePlane) h5
  rw [Measure.map_map measurable_decodePlane henc,
    Measure.map_map measurable_decodePlane measurable_encodePlane] at h7
  have h8 : (decodePlane ∘ fun v : ℕ → Ray => encodePlane (F (v l))) = fun v => F (v l) :=
    funext fun v => decodePlane_encode (hFc _)
  have h9 : (K (moveField O (d.z l) c H)).map (decodePlane ∘ encodePlane) =
      K (moveField O (d.z l) c H) := by
    conv_rhs => rw [← Measure.map_id (μ := K (moveField O (d.z l) c H))]
    refine Measure.map_congr ?_
    have h10 : ∀ᵐ e ∂K (moveField O (d.z l) c H), e ∈ N20_0.planeCont := by
      rw [ae_iff]; exact h3
    exact h10.mono fun e he => decodePlane_encode he
  rw [h8, h9] at h7
  exact h7

end Transfer
end Items

end IGBlueprint.Lib.N27_1.Q025
