import IGBlueprint.Lib.N27_1Pieces
import IGBlueprint.Lib.N25_1EntranceAligned
import IGBlueprint.Lib.N25_1LocalExits
import IGBlueprint.Lib.N22_1AbsoluteExitExistence
import IGBlueprint.Lib.N29_2FieldIndex
import IGBlueprint.Lib.N29_1
import IGBlueprint.Lib.N28_3RestartAlignment
import IGBlueprint.Lib.N21_2NormalizeRestart
import IGBlueprint.Lib.OnGood
import IGBlueprint.Lib.PlaneIndex
import IGBlueprint.Lib.N27_1History
import IGBlueprint.Lib.N27_1Law

/-!
# 27.1, piece 9.06: the plane stopping law dominates the laws of the stages

`J` is the absolute exit law of the unpinned whole-plane sampler. Both dominations reduce to
countably many integer translates, because the sampled entrance lift is aligned with the same
integer for the field and for the ray.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025

open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6
open TipCut
open N22_1 InteractingSLE.GFF
open RefLaw RefScale RefSucc
open InteractingSLE.Chart (pullField)
open N25_2

namespace Items

variable {Ω : Type} [MeasurableSpace Ω] {k : ℝ} {d : Exp Ω}

private theorem exitRay_addIndex (e : PlaneRay) (V : Window) (j : ℤ) :
    (e.addIndex j).exitRay V = (e.exitRay V).addIndex j := by
  cases e
  rfl

private theorem planeContinuous_of_mem {e : PlaneRay} (he : e ∈ N20_0.planeCont) :
    N20_0.planeContinuous e = e := by
  unfold N20_0.planeContinuous
  rw [if_pos he]

/-- Entrance rays are generated and continuous. -/
private theorem ae_entrance_ray (p : Seed) (hp : p.good) :
    ∀ᵐ q ∂entrance p, q.1.generated ∧ q.1 ∈ N20_0.planeCont := by
  have hX : ∀ᵐ q ∂entrance p, Continuous q.1.X :=
    ae_of_ae_map measurable_fst.aemeasurable
      (((N24_5.isEntrance hp).1.1.symm ▸ (N21_3.rayLaw_planeLaw p hp).2.1).mono fun _ h => h.2.1)
  filter_upwards [(N24_5.isEntrance hp).2.2.1, hX] with q hq hXq
  have hgen : q.1.generated := fun t => (hq.2 t).1
  exact ⟨hgen, ⟨N24_5.continuous_U_of_generated hgen, N24_5.continuous_η_of_generated hgen⟩, hXq⟩

/-- A pair of a ray and a field that lifts the entrance law avoids every set which all the integer
lifts of the sampled entrance pairs avoid. -/
private theorem ae_stage_notMem (p : Seed) (hp : p.good) (V : Window)
    (Q : Measure N21_2.EntranceSample) [IsProbabilityMeasure Q]
    (F : N21_2.EntranceSample → PlaneField)
    (hJoin : Q.map (N21_2.entranceJoin p) = entrance p)
    (hRed : ∀ᵐ x ∂Q, reduceField p.r (F x) = reduceField p.r x.2)
    (hAl : ∀ᵐ y ∂Q, ((N21_2.entranceJoin p y).1).aligned p (F y))
    {A : Set (ExitPair ⊤)} (hA : MeasurableSet A)
    (hS : ∀ᵐ y ∂Q, ∀ l : ℤ,
      ((((N21_2.entranceJoin p y).1.addIndex l).exitRay V, shift (F y) ((l : ℝ) * p.r)) : ExitPair ⊤) ∉ A)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (e : Ω → PlaneRay) (H : Ω → PlaneField) (γ : Ω → PlaneRay)
    (hlaw : HasLawOn P (fun x => (e x, reduceField p.r (H x))) (entrance p))
    (hγ : ∀ᵐ x ∂P, ∃ i : ℤ, ((e x).addIndex i).aligned p (H x) ∧
      γ x = ((e x).addIndex i).exitRay V) :
    ∀ᵐ x ∂P, ((γ x, H x) : ExitPair ⊤) ∉ A := by
  have hr : 0 < p.r := N21_2.seed_r_pos hp
  obtain ⟨G, hGm, hGae, hG⟩ := OnGood.exists_good (ae_entrance_ray p hp)
  obtain ⟨Jx, hJxm, hJx⟩ := N29_2.exists_measurable_alignedIndex_on_generated hp
  have hrep : Measurable fun x : WPField p.r => x.rep := N21_2.measurable_rep hr
  let s : G → ℤ := fun q => Jx (⟨q.1.1, (hG q.1 q.2).1⟩, q.1.2.rep)
  have hsm : Measurable s :=
    hJxm.comp (((measurable_fst.comp measurable_subtype_coe).subtype_mk).prodMk
      (hrep.comp (measurable_snd.comp measurable_subtype_coe)))
  let Ψ (j : ℤ) (q : PlanePair p) : ExitPair ⊤ :=
    if h : q ∈ G then
      ((q.1.addIndex (s ⟨q, h⟩ + j)).exitRay V, shift q.2.rep ((j : ℝ) * p.r))
    else (default, 0)
  have hΨm (j : ℤ) : Measurable (Ψ j) := by
    have hadd : Measurable (fun q : G => q.1.1.addIndex (s q + j)) := by
      have heq : (fun q : G => q.1.1.addIndex (s q + j)) =
          fun q : G => liftRay q.1.1 (s q + j) := rfl
      rw [heq]
      exact measurable_liftRay (measurable_fst.comp measurable_subtype_coe)
        (fun q => (hG q.1 q.2).2) (hsm.add measurable_const)
    have hex : Measurable (fun q : G => (q.1.1.addIndex (s q + j)).exitRay V) := by
      have h1 : Measurable
          (fun q : G => (N20_0.planeContinuous (q.1.1.addIndex (s q + j))).exitRay V) :=
        (N22_1.measurable_exitRay_version V).comp hadd
      have heq : (fun q : G => (q.1.1.addIndex (s q + j)).exitRay V) =
          fun q : G => (N20_0.planeContinuous (q.1.1.addIndex (s q + j))).exitRay V :=
        funext fun q => by
          rw [planeContinuous_of_mem (e := q.1.1.addIndex (s q + j))
            (liftRay_cont (hG q.1 q.2).2 _)]
      rw [heq]
      exact h1
    have hsh : Measurable (fun q : G => shift q.1.2.rep ((j : ℝ) * p.r)) :=
      (N21_2.measurable_shift_eval (U := ⊤)).comp (measurable_const.prodMk
        (hrep.comp (measurable_snd.comp measurable_subtype_coe)))
    exact (hex.prodMk hsh).dite measurable_const hGm
  let B : Set (PlanePair p) := G ∩ ⋃ j : ℤ, Ψ j ⁻¹' A
  have hBm : MeasurableSet B := hGm.inter (MeasurableSet.iUnion fun j => hΨm j hA)
  have hGQ : ∀ᵐ y ∂Q, N21_2.entranceJoin p y ∈ G := by
    have h := hGae
    rw [← hJoin] at h
    exact ae_of_ae_map (N21_2.measurable_entranceJoin p).aemeasurable h
  have hQB : ∀ᵐ y ∂Q, N21_2.entranceJoin p y ∉ B := by
    filter_upwards [hGQ, hS, hAl, hRed] with y hyG hy hal hred
    rintro ⟨-, hU⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 hU
    have hgen := (hG _ hyG).1
    have hred' : reduceField p.r (F y) = reduceField p.r (N21_2.entranceJoin p y).2.rep := by
      rw [(N25_2Pin.rep_spec (V := ⊤) Set.univ_nonempty hr (N21_2.entranceJoin p y).2).1]
      exact hred
    obtain ⟨m, hm⟩ := N25_2Pin.reduce_eq_iff.1 hred'
    have hf := (N24_5Ray.atTip_of_generated hgen 0).1
    have hal0 : ((N21_2.entranceJoin p y).1.addIndex 0).aligned p (F y) := by
      rw [N27_1.planeRay_addIndex_zero]
      exact hal
    have halm := N29_1.aligned_add_int hf hal0 m
    rw [zero_add, ← hm] at halm
    have hsm' : s ⟨_, hyG⟩ = m := hJx (⟨(N21_2.entranceJoin p y).1, hgen⟩, _) m halm
    have hj' : (((N21_2.entranceJoin p y).1.addIndex (s ⟨_, hyG⟩ + j)).exitRay V,
        shift (N21_2.entranceJoin p y).2.rep ((j : ℝ) * p.r)) ∈ A := by
      simpa only [Ψ, mem_preimage, dif_pos hyG] using hj
    apply hy (m + j)
    rw [hsm', hm, N25_2Pin.shift_shift] at hj'
    have harg : (m : ℝ) * p.r + (j : ℝ) * p.r = ((m + j : ℤ) : ℝ) * p.r := by
      push_cast
      ring
    rwa [harg] at hj'
  have hEB : ∀ᵐ q ∂entrance p, q ∈ G ∧ q ∉ B := by
    have h2 : ∀ᵐ q ∂entrance p, q ∉ B := by
      rw [← hJoin]
      exact (ae_map_iff (N21_2.measurable_entranceJoin p).aemeasurable
        (show MeasurableSet {q | q ∉ B} from hBm.compl)).2 hQB
    exact hGae.and h2
  have hPB : ∀ᵐ x ∂P, (e x, reduceField p.r (H x)) ∈ G ∧ (e x, reduceField p.r (H x)) ∉ B := by
    rw [← hlaw.2] at hEB
    exact ae_of_ae_map hlaw.1 hEB
  filter_upwards [hPB, hγ] with x hx hi
  obtain ⟨i, hal, hγx⟩ := hi
  intro hmem
  refine hx.2 ⟨hx.1, ?_⟩
  set q : PlanePair p := (e x, reduceField p.r (H x)) with hq
  have hgen := (hG q hx.1).1
  have hred : reduceField p.r (H x) = reduceField p.r q.2.rep :=
    ((N25_2Pin.rep_spec (V := ⊤) Set.univ_nonempty hr q.2).1).symm
  obtain ⟨m, hm⟩ := N25_2Pin.reduce_eq_iff.1 hred
  -- `rep = H x + m r`
  have hf := (N24_5Ray.atTip_of_generated hgen 0).1
  have halm := N29_1.aligned_add_int (e := e x) hf hal m
  rw [← hm] at halm
  have hs : s ⟨q, hx.1⟩ = i + m := hJx (⟨e x, hgen⟩, _) (i + m) halm
  refine mem_iUnion.2 ⟨-m, ?_⟩
  have hfield : shift q.2.rep (((-m : ℤ) : ℝ) * p.r) = H x := by
    have harg : (m : ℝ) * p.r + ((-m : ℤ) : ℝ) * p.r = 0 := by
      push_cast
      ring
    rw [hm, N25_2Pin.shift_shift, harg, N25_2Pin.shift_zero]
  have hidx : s ⟨q, hx.1⟩ + -m = i := by
    rw [hs]
    ring
  show Ψ (-m) q ∈ A
  simp only [Ψ, dif_pos hx.1, hidx, hfield]
  rw [show q.1 = e x from rfl, ← hγx]
  exact hmem

/-- The two dominations and the stopping law, for a plane centre window written as a variable. -/
private theorem planeDominates_window (hk : flowing k) (hd : d.valid k) (hu : d.b.U = ⊤) (n : ℕ)
    (U : Window) (hU : U = ⊤) :
    ∃ J : Measure (PlaneRay × Fld U),
      d.P.map (fun x => (d.γ x 0 n,
        moveField U (d.z 0) (d.θ * (Seed.flow k 0 0).σ) (d.h x))) ≪ J ∧
      J.map Prod.fst ≪ Measure.sum (fun l : ℤ => d.P.map (fun x =>
        (d.γ x 0 n).addIndex (if U = ⊤ then l else 0))) ∧
      ∃ h : U = ⊤, let S : Measure (ExitPair ⊤) := h ▸ J
                   AbsoluteExitLaw (Seed.flow k 0 0) (exhauster ⊤ n) S ∧ unpinned S := by
  subst hU
  set p : Seed := Seed.flow k 0 0 with hpdef
  have hp : p.good := N27_1.flow_good' hk
  have hr : 0 < p.r := N21_2.seed_r_pos hp
  set V : Window := exhauster ⊤ n with hVdef
  have hV : exitWindow V ⊤ := (N29_1.exhauster_top.1 n).1
  obtain ⟨Ω₀, _, P₀, h₀, hP₀, hh₀⟩ := GFFExist.exists_wholePlaneGFF
  have hh_norm : IsNormalizedWPGFF (GermSplit.gsRec h₀) P₀ := GermSplit.isNormalized_gsRec hh₀
  obtain ⟨Q, hQ, F, hF, hJoin, hRed, hMarg, -, hCan, hGiven⟩ :=
    N22_1.exists_absolute_law_with_lift p hp hh_norm.1
  have hAl := N25_1.entrance_aligned_of_absolute_law p hp Q F hF hJoin hRed hGiven
  have hlawJ := N22_1.absolute_exit_from_law p hp hV hh_norm.1 Q F hF hMarg hCan hGiven
  set S : Measure (N21_2.EntranceSample × ℤ) :=
    ENNReal.ofReal p.r • (Q.prod (Measure.count : Measure ℤ)) with hSdef
  set g : N21_2.EntranceSample × ℤ → PlaneRay × PlaneField := fun x =>
    ((absoluteSampler p F x).1.exitRay V, (absoluteSampler p F x).2) with hgdef
  set J : Measure (PlaneRay × PlaneField) := S.map g with hJdef
  have hI : Measurable (absoluteSampler p F) := measurable_absoluteSampler p hF
  have hcont (x : N21_2.EntranceSample × ℤ) : (absoluteSampler p F x).1 ∈ N20_0.planeCont :=
    liftRay_cont (N21_2.decodePlane_cont (x.1.1 0).1) _
  have hg : AEMeasurable g S :=
    (N22_1.aemeasurable_exitRay (measurable_fst.comp hI) (ae_of_all _ hcont) V).prodMk
      (measurable_snd.comp hI).aemeasurable
  have hsample := hd.1.2.2.2.2.1 0
  obtain ⟨-, hγm, hs⟩ := hsample
  simp only [if_pos hu] at hs
  obtain ⟨e, hlaw, hi⟩ := hs
  have hγn : AEMeasurable (fun x => d.γ x 0 n) d.P :=
    (measurable_pi_apply n).comp_aemeasurable hγm
  refine ⟨J, ?_, ?_, rfl, hlawJ.1, Ω₀, inferInstance, P₀, hP₀, _, hh_norm, hlawJ.2⟩
  · refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
    have hf : AEMeasurable (fun x => ((d.γ x 0 n,
        moveField ⊤ (d.z 0) (d.θ * p.σ) (d.h x)) : PlaneRay × PlaneField)) d.P :=
      hγn.prodMk ((N25_1.measurable_moveField _ _ (fun _ _ => by
        rw [hu]
        exact mem_univ _)).comp_aemeasurable (hd.1.2.2.2.1).1)
    rw [Measure.map_apply_of_aemeasurable hf hA]
    have hS0 : ∀ᵐ x ∂S, g x ∉ A := by
      rw [hJdef, Measure.map_apply_of_aemeasurable hg hA] at h0
      exact measure_eq_zero_iff_ae_notMem.1 h0
    have hT : ∀ᵐ x ∂Q.prod (Measure.count : Measure ℤ), g x ∉ A :=
      (Measure.ae_ennreal_smul_measure_iff (ENNReal.ofReal_pos.2 hr).ne').1 hS0
    have hsec : ∀ᵐ y ∂Q, ∀ l : ℤ,
        ((((N21_2.entranceJoin p y).1.addIndex l).exitRay V,
          shift (F y) ((l : ℝ) * p.r)) : ExitPair ⊤) ∉ A := by
      refine (Measure.ae_ae_of_ae_prod hT).mono fun y hy l => ?_
      exact (ae_iff_of_countable.1 hy) l (by simp)
    have h := ae_stage_notMem p hp V Q F hJoin hRed hAl hA hsec e
      (fun x => moveField ⊤ (d.z 0) (d.θ * p.σ) (d.h x)) (fun x => d.γ x 0 n) hlaw
      (hi.mono fun x hx => by
        obtain ⟨i, hal, hγx⟩ := hx
        refine ⟨i, hal, ?_⟩
        show d.γ x 0 n = ((e x).addIndex i).exitRay V
        rw [hγx]
        rfl)
    exact measure_eq_zero_iff_ae_notMem.2 h
  · refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
    simp only [if_true] at h0
    have horb (l : ℤ) : ∀ᵐ x ∂d.P, (d.γ x 0 n).addIndex l ∉ A := by
      have hm : AEMeasurable (fun x => (d.γ x 0 n).addIndex l) d.P :=
        (PlaneTurn.measurable_planeRay_addIndex l).comp_aemeasurable hγn
      rw [Measure.sum_apply _ hA, ENNReal.tsum_eq_zero] at h0
      have h := h0 l
      rw [Measure.map_apply_of_aemeasurable hm hA] at h
      exact measure_eq_zero_iff_ae_notMem.1 h
    let B : Set PlaneRay :=
      ⋃ l : ℤ, (fun a => (N20_0.planeContinuous (a.addIndex l)).exitRay V) ⁻¹' A
    have hBm : MeasurableSet B := MeasurableSet.iUnion fun l =>
      ((N22_1.measurable_exitRay_version V).comp (PlaneTurn.measurable_planeRay_addIndex l)) hA
    have hBm' : MeasurableSet {q : PlanePair p | q.1 ∉ B} := (hBm.preimage measurable_fst).compl
    have hPc : ∀ᵐ x ∂d.P, e x ∈ N20_0.planeCont := by
      have h := ae_entrance_ray p hp
      rw [← hlaw.2] at h
      exact (ae_of_ae_map hlaw.1 h).mono fun x hx => hx.2
    have hPB : ∀ᵐ x ∂d.P, e x ∉ B := by
      filter_upwards [hi, hPc, ae_all_iff.2 horb] with x hx hc ho
      obtain ⟨i, -, hγx⟩ := hx
      intro hmem
      obtain ⟨l, hl⟩ := mem_iUnion.1 hmem
      rw [mem_preimage, planeContinuous_of_mem (e := (e x).addIndex l) (liftRay_cont hc l)] at hl
      apply ho (l - i)
      have hγn' : d.γ x 0 n = ((e x).addIndex i).exitRay V := by
        rw [hγx]
        rfl
      have hidx : ((e x).addIndex i).addIndex (l - i) = (e x).addIndex l := by
        rw [PlaneTurn.addIndex_addIndex]
        congr 1
        ring
      rw [hγn', ← exitRay_addIndex, hidx]
      exact hl
    have hEB : ∀ᵐ q ∂entrance p, q.1 ∉ B := by
      rw [← hlaw.2]
      exact (ae_map_iff hlaw.1 hBm').2 hPB
    have hQB : ∀ᵐ y ∂Q, (N21_2.entranceJoin p y).1 ∉ B := by
      rw [← hJoin] at hEB
      exact ae_of_ae_map (N21_2.measurable_entranceJoin p).aemeasurable hEB
    have hTm : MeasurableSet {x : N21_2.EntranceSample × ℤ |
        (N20_0.planeContinuous (absoluteSampler p F x).1).exitRay V ∉ A} :=
      (((N22_1.measurable_exitRay_version V).comp (measurable_fst.comp hI)) hA).compl
    have hT : ∀ᵐ x ∂Q.prod (Measure.count : Measure ℤ),
        (N20_0.planeContinuous (absoluteSampler p F x).1).exitRay V ∉ A := by
      refine (Measure.ae_prod_iff_ae_ae hTm).2 (hQB.mono fun y hy => ae_of_all _ fun l => ?_)
      intro hmem
      exact hy (mem_iUnion.2 ⟨l, hmem⟩)
    have hS0 : ∀ᵐ x ∂S, g x ∉ Prod.fst ⁻¹' A := by
      refine (Measure.ae_ennreal_smul_measure_iff (ENNReal.ofReal_pos.2 hr).ne').2 ?_
      refine hT.mono fun x hx => ?_
      rwa [planeContinuous_of_mem (hcont x)] at hx
    rw [Measure.map_apply measurable_fst hA, hJdef,
      Measure.map_apply_of_aemeasurable hg (hA.preimage measurable_fst)]
    exact measure_eq_zero_iff_ae_notMem.2 hS0

theorem planeDominates (hk : flowing k) (hd : d.valid k) (hu : d.b.U = ⊤) (n : ℕ) :
    ∃ J : Measure (ExitPair (ctr d)), DominatesStage d k n J ∧
      ∃ h : ctr d = ⊤, let S : Measure (ExitPair ⊤) := h ▸ J
                       AbsoluteExitLaw (Seed.flow k 0 0) (exhauster ⊤ n) S ∧ unpinned S := by
  have hctr : ctr d = ⊤ := by
    unfold ctr
    rw [hu]
    simp [around]
  obtain ⟨J, h1, h2, h3⟩ := planeDominates_window hk hd hu n (ctr d) hctr
  exact ⟨J, ⟨h1, h2⟩, h3⟩

end Items

end IGBlueprint.Lib.N27_1.Q025
