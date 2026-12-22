import IGBlueprint.Lib.N29_7Defs
import IGBlueprint.Lib.N27_5BankStage
import IGBlueprint.Lib.N22_1AnchorSampler
import IGBlueprint.Lib.N22_1MarkedSlices
import IGBlueprint.Lib.N22_1GroundClip
import IGBlueprint.Lib.N29_1C
import IGBlueprint.Lib.N34_3_Center
import IGBlueprint.Lib.N26_1Posterior
import IGBlueprint.Lib.PlaneIndex
import IGBlueprint.Lib.N27_1_CutPlane
import IGBlueprint.Lib.N26_1GeometricRead

/-!
# Node 29.7: the conditional field at finite cuts of the first ray
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open LQGMetric InteractingSLE.GFF

namespace IGBlueprint.Lib.N29_7

open IGBlueprint IGBlueprint.Lib N21_2 N22_1

namespace Cuts

theorem atClock_sequence {e : PlaneRay} (he : N29_1.TipProps e) (j : ℤ) (t : ℝ) :
    Ray.atClock ⊤ (e.addIndex j).sequence t = (e.addIndex j).absolute t := by
  set a := (e.addIndex j).sequence with ha
  set n := sInf {n | t ≤ Ray.endTime ⊤ a n} with hn
  have hne : {n | t ≤ Ray.endTime ⊤ a n}.Nonempty := by
    obtain ⟨m, hm⟩ := N29_1.exists_lt_exitTime he t
    exact ⟨m, by rw [mem_setOf_eq, ha, N29_1.endTime_sequence he]; exact hm.le⟩
  have hmem : t ≤ Ray.endTime ⊤ a n := Nat.sInf_mem hne
  rw [ha, N29_1.endTime_sequence he] at hmem
  show ((e.addIndex j).absolute ((e.addIndex j).exitTime (exhauster ⊤ n))).absolute t = _
  have hT : t ≤ (e.addIndex j).exitTime (exhauster ⊤ n) := hmem
  unfold PlaneRay.absolute
  congr 1
  all_goals
    funext u
    simp only [Function.comp_apply]
    rw [min_eq_right ((min_le_left t u).trans hT)]

theorem index_absolute (a : PlaneRay) {s t : ℝ} (h : s ≤ t) :
    (a.absolute t).index s = a.index s := by
  unfold PlaneRay.index
  simp only [PlaneRay.absolute, Function.comp, min_eq_right h]

/-- The slice of the absolute law on which the lift at `s` is zero. -/
theorem restrict_slice (p : Seed) {s t : ℝ} (hst : s ≤ t) {Q : Measure EntranceSample}
    [IsProbabilityMeasure Q] {F : EntranceSample → PlaneField} (hF : Measurable F) :
    ((Q.prod (Measure.count : Measure ℤ)).map (absoluteSampler p F)).restrict
        (markedObservation (fun _ => t) ⁻¹' {z | anchorIndex s z = 0}) =
      Q.map (anchoredSampler p s 0 F) := by
  set E := markedObservation (fun _ => t) ⁻¹' {z | anchorIndex s z = 0} with hE
  have hEach (j : ℤ) : (Q.map (anchoredSampler p s j F)).restrict E =
      if j = 0 then Q.map (anchoredSampler p s 0 F) else 0 := by
    have hR := measurable_anchoredSampler p s j hF
    have hI : ∀ᵐ z ∂Q.map (anchoredSampler p s j F), z.1.index s = j ∧ z.1 ∈ N20_0.planeCont := by
      let L : Set (PlaneRay × PlaneField) :=
        {z | anchorIndex s (0, z.1) = j ∧ z.1 ∈ N20_0.planeCont}
      have hL : MeasurableSet L := (measurableSet_eq_fun ((measurable_anchorIndex s).comp
        (measurable_const.prodMk measurable_fst)) measurable_const).inter
        (N20_0.measurableSet_planeCont.preimage measurable_fst)
      have hC (x : EntranceSample) : (anchoredSampler p s j F x).1 ∈ N20_0.planeCont :=
        liftRay_cont (N21_2.decodePlane_cont (x.1 0).1) _
      have hL' : ∀ᵐ z ∂Q.map (anchoredSampler p s j F), z ∈ L :=
        (ae_map_iff hR.aemeasurable hL).2 (ae_of_all Q fun x => by
          refine ⟨?_, hC x⟩
          change (N20_0.planeContinuous (anchoredSampler p s j F x).1).index s = j
          rw [N20_0.planeContinuous, if_pos (hC x)]
          exact anchoredSampler_index p s j F x)
      filter_upwards [hL'] with z hz
      refine ⟨?_, hz.2⟩
      have hi := hz.1
      change (N20_0.planeContinuous z.1).index s = j at hi
      rwa [N20_0.planeContinuous, if_pos hz.2] at hi
    have hmem : ∀ᵐ z ∂Q.map (anchoredSampler p s j F), (z ∈ E ↔ j = 0) := by
      filter_upwards [hI] with z hz
      change anchorIndex s (t, z.1.absolute t) = 0 ↔ j = 0
      rw [anchorIndex_absolute hz.2 hst, hz.1]
    by_cases hj : j = 0
    · rw [if_pos hj, Measure.restrict_eq_self_of_ae_mem (hmem.mono fun z hz => hz.2 hj), hj]
    · rw [if_neg hj, Measure.restrict_eq_zero]
      exact measure_eq_zero_iff_ae_notMem.2 (hmem.mono fun z hz h => hj (hz.1 h))
  rw [absolute_eq_anchor_sum p s hF, Measure.restrict_sum_of_countable]
  simp only [hEach]
  refine Measure.ext fun A hA => ?_
  rw [Measure.sum_apply _ hA, tsum_eq_single 0 (fun j hj => by rw [if_neg hj]; rfl), if_pos rfl]

theorem readSigma_pair {Ω H : Type} [MeasurableSpace Ω] [MeasurableSpace H] (P : Measure Ω)
    (c : ℝ) (Y : Ω → H) : readSigma P (fun x => (c, Y x)) = readSigma P Y := by
  have h : observed (fun x => (c, Y x)) = observed Y := by
    unfold observed
    rw [show (Prod.instMeasurableSpace : MeasurableSpace (ℝ × H)) =
        MeasurableSpace.comap Prod.fst inferInstance ⊔ MeasurableSpace.comap Prod.snd inferInstance
        from rfl, MeasurableSpace.comap_sup, MeasurableSpace.comap_comp,
      MeasurableSpace.comap_comp]
    change MeasurableSpace.comap (fun _ => c) _ ⊔ MeasurableSpace.comap Y _ = _
    rw [MeasurableSpace.comap_const, bot_sup_eq]
  unfold readSigma
  rw [h]

end Cuts

open Cuts

variable {Ω : Type} [MeasurableSpace Ω] {p : Seed} {P : Measure Ω}
    {θ : Fin 2 → ℝ} {h : Ω → PlaneField} {γ : Ω → Fin 2 → Ray}

theorem finiteCuts_one {t₀ : ℝ} {g : Ω → Ray} (hp : p.good) (hk : p.q < 4)
    (hg : OneRay p P t₀ h g) : Anchored p P t₀ g h := by
  have : IsProbabilityMeasure P := hg.prob
  have hr : 0 < p.r := N21_2.seed_r_pos hp
  have hS := hg.sample
  simp only [RaySample, Background.plane, ↓reduceIte,
    N34_3.moveField_zero_eq_shift] at hS
  obtain ⟨-, -, e, hlaw, hseq⟩ := hS
  set H : Ω → PlaneField := fun x => shift (h x) (t₀ * p.σ) with hHdef
  change HasLawOn P (fun x => (e x, reduceField p.r (H x))) (entrance p) at hlaw
  change ∀ᵐ x ∂P, ∃ i : ℤ, ((e x).addIndex i).aligned p (H x) ∧
    g x = ((e x).addIndex i).sequence at hseq
  -- the absolute law
  obtain ⟨Ω₀, _, P₀, _, h₀, hh⟩ := LQGMetric.GFFExist.exists_normalizedWPGFF
  obtain ⟨Q, hQ, F, hF, hJoin, hRed, -, -, -, hGiven⟩ :=
    N22_1.exists_absolute_law_with_lift p hp hh.1
  have hA := N25_1.entrance_aligned_of_absolute_law p hp Q F hF hJoin hRed hGiven
  have hent := N24_5.isEntrance hp
  have hgen : ∀ᵐ z ∂entrance p, z.1.generated :=
    hent.2.2.1.mono fun z hz t => (hz.2 t).1
  -- the aligned representative of the sample has the law of the sampled field
  obtain ⟨I, hI, hIspec⟩ := N29_2.exists_measurable_alignedIndex hp
  let r0 := N21_2.anchorLift (N21_2.seed_r_pos hp) N21_2.mass_entrancePlaneAnchor
  have hr0 : Measurable r0 := N21_2.measurable_anchorLift _ _
  let Φ : PlaneRay × WPField p.r → PlaneRay × PlaneField := fun z =>
    (z.1, shift (r0 z.2) (-(I (z.1, r0 z.2) : ℝ) * p.r))
  have hΦ : Measurable Φ := by
    have h0 : Measurable fun z : PlaneRay × WPField p.r => r0 z.2 := hr0.comp measurable_snd
    have hIm : Measurable fun z : PlaneRay × WPField p.r => (I (z.1, r0 z.2) : ℝ) :=
      (measurable_from_top (f := fun n : ℤ => (n:ℝ))).comp
        (hI.comp (measurable_fst.prodMk h0))
    exact measurable_fst.prodMk (N27_5.measurable_shift_pair h0 (hIm.neg.mul_const _))
  have hlift : ∀ (a : PlaneRay) (k : PlaneField), a.generated → ∀ i : ℤ,
      (a.addIndex i).aligned p k → Φ (a, reduceField p.r k) = (a, shift k (-(i:ℝ) * p.r)) := by
    intro a k ha i hi
    obtain ⟨m, hm⟩ : ∃ m : ℤ, r0 (reduceField p.r k) = shift k ((m:ℝ) * p.r) :=
      ⟨_, rfl⟩
    have hf := (N24_5Ray.atTip_of_generated ha 0).1
    have h1 := N29_1.aligned_add_int hf hi m
    have h2 := hIspec a _ ha _ h1
    refine Prod.ext rfl ?_
    change shift (r0 (reduceField p.r k)) (-(I (a, r0 (reduceField p.r k)) : ℝ) * p.r) = _
    rw [hm, h2, N21_2.shift_shift]
    congr 1
    push_cast
    ring
  let φQ : EntranceSample → PlaneRay × PlaneField := fun y => ((entranceJoin p y).1, F y)
  have hφQ : Measurable φQ :=
    (measurable_fst.comp (N21_2.measurable_entranceJoin p)).prodMk hF
  have hQgen : ∀ᵐ y ∂Q, (entranceJoin p y).1.generated :=
    ae_of_ae_map (N21_2.measurable_entranceJoin p).aemeasurable (hJoin.symm ▸ hgen)
  have hQΦ : (fun y => Φ (entranceJoin p y)) =ᵐ[Q] φQ := by
    filter_upwards [hQgen, hA, hRed] with y hy ha hred
    have h0 : ((entranceJoin p y).1.addIndex 0).aligned p (F y) := by
      have he : (entranceJoin p y).1.addIndex 0 = (entranceJoin p y).1 := by
        unfold PlaneRay.addIndex
        simp
      rwa [he]
    have h := hlift _ _ hy 0 h0
    have hz : entranceJoin p y = ((entranceJoin p y).1, reduceField p.r (F y)) :=
      Prod.ext rfl hred.symm
    rw [hz]
    refine h.trans (Prod.ext rfl ?_)
    change shift (F y) (-((0:ℤ):ℝ) * p.r) = F y
    rw [show -((0:ℤ):ℝ) * p.r = 0 by simp, N21_2.shift_zero]
  set ψ := fun x => Φ (e x, reduceField p.r (H x)) with hψdef
  have hψ : AEMeasurable ψ P := hΦ.comp_aemeasurable hlaw.1
  set ψm := hψ.mk ψ with hψmdef
  have hψm : Measurable ψm := hψ.measurable_mk
  have hlawψ : P.map ψm = Q.map φQ := by
    rw [← Measure.map_congr hψ.ae_eq_mk]
    have h1 : P.map ψ = (entrance p).map Φ := by
      rw [← hlaw.2, AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable hlaw.1]
      rfl
    rw [h1, ← hJoin, Measure.map_map hΦ (N21_2.measurable_entranceJoin p)]
    exact Measure.map_congr hQΦ
  have hPgen : ∀ᵐ x ∂P, (e x).generated :=
    ae_of_ae_map hlaw.1 (hlaw.2.symm ▸ hgen)
  have hrel : ∀ᵐ x ∂P, (ψm x).1 = e x ∧
      ∀ i : ℤ, ((e x).addIndex i).aligned p (H x) →
        (ψm x).2 = shift (H x) (-(i:ℝ) * p.r) := by
    filter_upwards [hPgen, hψ.ae_eq_mk] with x hx hm
    have hm' : ψm x = ψ x := hm.symm
    refine ⟨by rw [hm'], fun i hi => ?_⟩
    rw [hm']
    exact congrArg Prod.snd (hlift _ _ hx i hi)
  -- regularity of the sampled ray
  have hsrc : ∀ᵐ a ∂p.rayLaw, N29_1.LogProps a := N29_1.ae_logProps hp hk
  have hlog : ∀ᵐ y ∂entrance p, N29_1.LogProps y.1 :=
    ae_of_ae_map (p := fun a : PlaneRay => N29_1.LogProps a)
      measurable_fst.aemeasurable (by rw [N24_5.map_fst_entrance hp]; exact hsrc)
  have he : ∀ᵐ x ∂P, N29_1.LogProps (e x) := ae_of_ae_map hlaw.1 (hlaw.2.symm ▸ hlog)
  intro s t hst
  dsimp only
  have hst' : (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast hst
  -- the split at the cut, on the slice where the lift at `s` is zero
  have hrec : RecordStop ((ENNReal.ofReal p.r • (Q.prod (Measure.count : Measure ℤ)).map
      (absoluteSampler p F)).map Prod.fst) PlaneRay.absolute (fun _ => (t : ℝ)) :=
    ⟨aemeasurable_const, fun u => ⟨{_ω | (t : ℝ) ≤ u}, MeasurableSet.const ((t : ℝ) ≤ u),
      ae_of_all _ fun _ => Iff.rfl⟩⟩
  obtain ⟨K, hK, M, hM, hG, hGauss, hRep⟩ := hGiven (fun _ => (t : ℝ)) hrec
  letI := hK
  set J := ENNReal.ofReal p.r • (Q.prod (Measure.count : Measure ℤ)).map (absoluteSampler p F)
    with hJdef
  set O : PlaneRay × PlaneField → MarkedHistory := markedObservation (fun _ => (t : ℝ)) with hOdef
  set κ := anchoredSampler p (s : ℝ) 0 F with hκdef
  have hc0 : ENNReal.ofReal p.r ≠ 0 := ENNReal.ofReal_ne_zero_iff.2 hr
  have hA0 : MeasurableSet {z : MarkedHistory | anchorIndex (s : ℝ) z = 0} :=
    (measurable_anchorIndex (s : ℝ)) (measurableSet_singleton 0)
  have hslice : J.restrict (O ⁻¹' {z | anchorIndex (s : ℝ) z = 0}) =
      ENNReal.ofReal p.r • Q.map κ := by
    rw [hJdef, Measure.restrict_smul, restrict_slice p hst' hF]
  have hκJ : (ENNReal.ofReal p.r)⁻¹ • J.restrict (O ⁻¹' {z | anchorIndex (s : ℝ) z = 0}) =
      Q.map κ := by
    rw [hslice, smul_smul, ENNReal.inv_mul_cancel hc0 ENNReal.ofReal_ne_top, one_smul]
  have hGκ : Given (Q.map κ) O Prod.snd K :=
    hκJ ▸ N21_1Pair.given_smul (N21_2.given_restrict_record hG hA0) _
  have hac : Q.map κ ≪ J := by
    rw [← hκJ]
    exact Measure.smul_absolutelyContinuous.trans
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  -- carried to the sample
  let κ' : PlaneRay × PlaneField → PlaneRay × PlaneField := fun z =>
    (z.1.addIndex (-z.1.index (s : ℝ)),
      shift z.2 (((-z.1.index (s : ℝ) : ℤ) : ℝ) * p.r))
  have hκeq : κ = κ' ∘ φQ := by
    funext y
    change (liftRay (entranceJoin p y).1 (0 - (entranceJoin p y).1.index (s : ℝ)),
      shift (F y) (((0 - (entranceJoin p y).1.index (s : ℝ) : ℤ) : ℝ) * p.r)) = _
    rw [zero_sub]
    rfl
  have hκ'm : Measurable κ' := by
    have hi : Measurable fun z : PlaneRay × PlaneField => -z.1.index (s : ℝ) :=
      ((N27_5.measurable_planeIndex (s : ℝ)).comp measurable_fst).neg
    refine (N26_1.measurable_addIndex.comp (measurable_fst.prodMk hi)).prodMk ?_
    exact N27_5.measurable_shift_pair measurable_snd
      (((measurable_from_top (f := fun n : ℤ => (n:ℝ))).comp hi).mul_const _)
  have hmap : Q.map κ = P.map (κ' ∘ ψm) := by
    rw [hκeq, ← Measure.map_map hκ'm hφQ, ← hlawψ, Measure.map_map hκ'm hψm]
  have hRm : Measurable (κ' ∘ ψm) := hκ'm.comp hψm
  set R : Ω → MarkedHistory := fun x => O (κ' (ψm x)) with hRdef
  have hGP : Given P R (fun x => (κ' (ψm x)).2) K := by
    have h1 : Given (P.map (κ' ∘ ψm)) O Prod.snd K := hmap ▸ hGκ
    exact N22_1.given_pull_ae hRm K h1
  have htrans : ∀ {S : PlaneRay × PlaneField → Prop}, (∀ᵐ z ∂J, S z) →
      ∀ᵐ x ∂P, S (κ' (ψm x)) := by
    intro S hS
    have h1 : ∀ᵐ z ∂P.map (κ' ∘ ψm), S z := hmap ▸ hac.ae_le hS
    exact ae_of_ae_map hRm.aemeasurable h1
  -- identification of the first ray at the cut
  have key : ∀ᵐ x ∂P,
      let G := Ray.atClock ⊤ (g x) (t : ℝ)
      (R x).2 = G.addIndex (-(G.index (s : ℝ))) ∧
      (κ' (ψm x)).2 = shift (h x) (t₀ * p.σ + ((-(G.index (s : ℝ)) : ℤ) : ℝ) * p.r) ∧
      G.outside (t : ℝ) = (e x).outside (t : ℝ) ∧
      (κ' (ψm x)).1.outside (t : ℝ) = (e x).outside (t : ℝ) := by
    filter_upwards [hseq, hrel, he] with x hx hr' hex
    obtain ⟨j, hj, hγ⟩ := hx
    intro G
    set a := e x with ha
    have hG : G = (a.addIndex j).absolute (t : ℝ) := by
      change Ray.atClock ⊤ (g x) (t : ℝ) = _
      rw [hγ]
      exact atClock_sequence hex.toTipProps j t
    have hidx : G.index (s : ℝ) = a.index s + j := by
      rw [hG, index_absolute _ hst', N26_1.index_addIndex]
    have hz1 : (κ' (ψm x)).1 = a.addIndex (-a.index (s : ℝ)) := by
      change (ψm x).1.addIndex (-(ψm x).1.index (s : ℝ)) = _
      rw [hr'.1]
    have htr (k : ℤ) : ((a.addIndex k).absolute (t : ℝ)).outside (t : ℝ) =
        a.outside (t : ℝ) := by
      unfold PlaneRay.outside
      rw [trace_absolute, min_self]
      rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · change (κ' (ψm x)).1.absolute (t : ℝ) = _
      rw [hz1, hidx, hG]
      unfold PlaneRay.addIndex PlaneRay.absolute
      congr 1
      funext u
      simp only [Function.comp_apply]
      push_cast
      ring
    · change shift (ψm x).2 (((-(ψm x).1.index (s : ℝ) : ℤ) : ℝ) * p.r) = _
      rw [hr'.2 j hj, hr'.1, hidx, hHdef]
      simp only [N21_2.shift_shift]
      congr 1
      push_cast
      ring
    · rw [hG, htr]
    · rw [hz1]
      rfl
  have hGauss' (φ : PlaneTest) := htrans (hGauss φ)
  have hRep' := htrans hRep
  have hGG := N22_1.greenGiven_of_gaussian_given (P := P) hGP hM
    (A := fun x => (Ray.atClock ⊤ (g x) (t : ℝ)).outside (t : ℝ))
    (fun φ => by
      filter_upwards [hGauss' φ, key] with x hx hk'
      rw [hk'.2.2.1, ← hk'.2.2.2]
      exact hx)
    (fun φ => by
      filter_upwards [key, hPgen] with x hk' hgx
      rw [hk'.2.2.1]
      exact N27_1.Q025.Items.covSelf_nonneg_to (hgx t) φ)
  have hsig : readSigma P R = readSigma P (fun x =>
      (Ray.atClock ⊤ (g x) (t : ℝ)).addIndex
        (-((Ray.atClock ⊤ (g x) (t : ℝ)).index (s : ℝ)))) := by
    change readSigma P (fun x => ((t : ℝ), (R x).2)) = _
    rw [readSigma_pair]
    exact N21_1Pair.disk_readSigma_congr (key.mono fun x hx => hx.1)
  refine ⟨M ∘ R, ?_, ?_⟩
  · rw [hsig] at hGG
    obtain ⟨h1, h2, h3⟩ := hGG
    refine ⟨h1, h2, fun φ => (condExp_congr_ae ?_).trans (h3 φ)⟩
    filter_upwards [key] with x hx
    rw [hx.2.1]
  · filter_upwards [hRep', key, he, hrel] with x hx hk' hex hr'
    obtain ⟨hb, hrep⟩ := hx
    obtain ⟨hmean, -⟩ := banks_absolute (T := (t : ℝ)) (le_refl (t : ℝ)) p
      (e := (κ' (ψm x)).1) (by change Tendsto (ψm x).1.η atBot (𝓝 0); rw [hr'.1]; exact hex.zero)
      (by change ContinuousOn (ψm x).1.η (Iic (t : ℝ)); rw [hr'.1]; exact hex.cont.continuousOn) hb
    rw [hk'.2.2.1, ← hk'.2.2.2, ← hk'.1]
    intro φ hφ
    refine (hrep φ hφ).trans (integral_congr_ae (ae_of_all _ fun z => ?_))
    by_cases hz : z ∈ tsupport φ
    · exact congrArg (· * φ z) (hmean (hφ hz)).symm
    · simp [image_eq_zero_of_notMem_tsupport hz]

theorem finiteCuts (hp : p.good) (hk : p.q < 4) (hg : conicPair p P θ h γ) :
    Anchored p P (θ 0) (fun x => γ x 0) h :=
  finiteCuts_one hp hk (OneRay.of_conicPair hg)

end IGBlueprint.Lib.N29_7
