import IGBlueprint.Lib.N27_1Pieces
import IGBlueprint.Lib.N22_1GivenIntensity
import IGBlueprint.Lib.N30_2AroundBase
import LQGMetric.Field.StandardBorelDist
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.Lemmas

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6
open TipCut
open N22_1 InteractingSLE.GFF
open RefLaw RefScale RefSucc
open InteractingSLE.Chart (pullField)
open N25_2

namespace IGBlueprint.Lib.N27_1.Q025

namespace Items

variable {Ω : Type} [MeasurableSpace Ω] {k : ℝ} {d : Exp Ω} {j : ℕ} {p : d.Plan}

/-- Centring the field at the first label is measurable. -/
theorem measurable_centred_field : Measurable (centred d k) := by
  refine N25_1.measurable_moveField (U := d.b.U) (V := ctr d) (d.z 0) _ ?_
  intro w hw
  by_cases hU : d.b.U = ⊤
  · rw [hU]; trivial
  · change w ∈ points (around d.b.U (d.z 0)) at hw
    rwa [N30_2Around.points_around hU] at hw

/-- A conditional law of observations which are only a.e. measurable identifies the joint
measure when the observation marginal is sigma-finite. -/
theorem given_pair_ae {Ω' X Y : Type} [MeasurableSpace Ω'] [MeasurableSpace X]
    [MeasurableSpace Y] {P : Measure Ω'} {H : Ω' → X} {F : Ω' → Y}
    [SigmaFinite (P.map H)] {K : Kernel X Y} [IsMarkovKernel K] (h : Given P H F K) :
    P.map (fun x => (H x, F x)) = P.map H ⊗ₘ K := by
  have hH : AEMeasurable H P := h.1
  have hF : AEMeasurable F P := h.2.1
  have e : H =ᵐ[P] hH.mk H := hH.ae_eq_mk
  have f : F =ᵐ[P] hF.mk F := hF.ae_eq_mk
  have hm : P.map H = P.map (hH.mk H) := Measure.map_congr e
  haveI : SigmaFinite (P.map (hH.mk H)) := hm ▸ (inferInstance : SigmaFinite (P.map H))
  have h' : Given P (hH.mk H) (hF.mk F) K := by
    refine ⟨hH.measurable_mk.aemeasurable, hF.measurable_mk.aemeasurable,
      hm ▸ h.2.2.1, hm ▸ h.2.2.2.1, ?_⟩
    intro A B hA hB
    have hs : (hH.mk H) ⁻¹' A =ᵐ[P] H ⁻¹' A := by
      filter_upwards [e] with x hx
      change (hH.mk H x ∈ A) = (H x ∈ A)
      rw [hx]
    have h1 : {ω | hH.mk H ω ∈ A ∧ hF.mk F ω ∈ B} =ᵐ[P] {ω | H ω ∈ A ∧ F ω ∈ B} := by
      filter_upwards [e, f] with x hx hy
      change (hH.mk H x ∈ A ∧ hF.mk F x ∈ B) = (H x ∈ A ∧ F x ∈ B)
      rw [hx, hy]
    rw [measure_congr h1, h.2.2.2.2 A B hA hB, Measure.restrict_congr_set hs]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [e] with x hx
    rw [← hx]
  have h2 := N22_1.given_sigmaFinite_pair hH.measurable_mk hF.measurable_mk h'
  rw [← hm] at h2
  rw [← h2]
  refine Measure.map_congr ?_
  filter_upwards [e, f] with x hx hy
  rw [← hx, ← hy]

theorem addIndex_neg_add (e : PlaneRay) (i : ℤ) : (e.addIndex (-i)).addIndex i = e := by
  obtain ⟨U, X, η⟩ := e
  simp only [PlaneRay.addIndex]
  congr 1
  funext s
  push_cast
  ring

/-- On the strict records of one exhaustion step, the conditional field law of the record is
dominated by a law read at the final time of the retained ray. -/
theorem stageSlice (hd : d.valid k) (hp : d.prepared k j p) {n : ℕ}
    {J : Measure (ExitPair (ctr d))} (hs : StageSource d k n J)
    {τ : PlaneRay → ℝ} (ht : exitStop (exhauster (ctr d) n) J τ)
    (he : ∀ᵐ x ∂d.P, τ (d.γ x 0 n) = min (d.T x) (Ray.endTime (ctr d) (d.γ x 0) n))
    {A : Set Rc} {Y : Rc → ℝ × PlaneRay} {B : ℝ × PlaneRay → Rc}
    (ha : MeasurableSet A) (hy : Measurable Y) (hb : Measurable B)
    (hr : ∀ᵐ x ∂d.P, (d.rc x ∈ A ↔ strictAt d n x) ∧
        (d.rc x ∈ A → Y (d.rc x) = restored n (d.rc x) ∧
          B (Y (d.rc x)) = d.rc x))
    (hc : ∀ᵐ r ∂d.P.map d.rc, r ∈ A → Y r = restored n r) :
    ∀ᵐ r ∂d.P.map d.rc, r ∈ A → FieldSlice d k p n r := by
  obtain ⟨hsf, K, hK, hg, hpic⟩ := hs.2 τ ht
  haveI := hsf
  haveI := hK
  haveI : IsProbabilityMeasure d.P := hd.1.2.2.1
  haveI : IsMarkovKernel p.R := hp.2.2.2.2.2.2.2.1
  have hR : Given d.P d.rc d.raw p.R := hp.2.2.2.2.2.2.2.2.1
  have hrc : AEMeasurable d.rc d.P := hR.1
  have hraw : AEMeasurable d.raw d.P := hR.2.1
  have hcm : Measurable (centred d k) := measurable_centred_field
  have hc1 : Measurable (centred d k ∘ Prod.fst : Input d.b → Fld (ctr d)) :=
    hcm.comp measurable_fst
  have hG : AEMeasurable (fun x => centred d k (d.h x)) d.P := hc1.comp_aemeasurable hraw
  have hray : AEMeasurable (fun x => d.γ x 0 n) d.P :=
    ((measurable_pi_apply n).comp measurable_snd).comp_aemeasurable hraw
  set m := d.P.map d.rc with hm
  set η : Kernel Rc (Fld (ctr d)) := p.R.map (centred d k ∘ Prod.fst) with hη
  haveI : IsMarkovKernel η := Kernel.IsMarkovKernel.map _ hc1
  set κ : Kernel (ℝ × PlaneRay) (Fld (ctr d)) :=
    (p.R.comap B hb).map (centred d k ∘ Prod.fst) with hκ
  haveI : IsMarkovKernel κ := Kernel.IsMarkovKernel.map _ hc1
  have hηv : ∀ r, η r = (p.R r).map (centred d k ∘ Prod.fst) := fun r => by
    rw [hη, Kernel.map_apply _ hc1]
  have hκv : ∀ y, κ y = η (B y) := fun y => by
    rw [hηv, hκ, Kernel.map_apply _ hc1, Kernel.comap_apply]
  have hjoint : d.P.map (fun x => (d.rc x, centred d k (d.h x))) = m ⊗ₘ η := by
    have h0 : d.P.map (fun x => (d.rc x, d.raw x)) = m ⊗ₘ p.R := given_pair_ae hR
    have h1 : d.P.map (fun x => (d.rc x, centred d k (d.h x))) =
        (d.P.map (fun x => (d.rc x, d.raw x))).map
          (Prod.map id (centred d k ∘ Prod.fst)) := by
      rw [AEMeasurable.map_map_of_aemeasurable
        (measurable_id.prodMap hc1).aemeasurable (hrc.prodMk hraw)]
      rfl
    rw [h1, h0, hη, Measure.compProd_map hc1]
  have e1 : (m.restrict A) ⊗ₘ η = (m.restrict A) ⊗ₘ (κ.comap Y hy) := by
    refine Measure.ext_prod fun {U C} hU hC => ?_
    rw [Measure.compProd_apply_prod hU hC, Measure.compProd_apply_prod hU hC,
      Measure.restrict_restrict hU, ← lintegral_indicator (hU.inter ha),
      ← lintegral_indicator (hU.inter ha), hm,
      lintegral_map' ((η.measurable_coe hC).indicator (hU.inter ha)).aemeasurable hrc,
      lintegral_map' (((κ.comap Y hy).measurable_coe hC).indicator
        (hU.inter ha)).aemeasurable hrc]
    refine lintegral_congr_ae ?_
    filter_upwards [hr] with x hx
    by_cases h : d.rc x ∈ U ∩ A
    · rw [indicator_of_mem h, indicator_of_mem h, Kernel.comap_apply, hκv, (hx.2 h.2).2]
    · rw [indicator_of_notMem h, indicator_of_notMem h]
  have hae : ∀ᵐ r ∂m.restrict A, η r = κ.comap Y hy r :=
    Kernel.ae_eq_of_compProd_eq e1
  set μ := (m.restrict A).map Y with hμ
  have key : μ ⊗ₘ κ ≪ J.map (fun z => (oldObs τ z, z.2)) := by
    have hμκ : μ ⊗ₘ κ = ((m.restrict A) ⊗ₘ η).map (Prod.map Y id) := by
      rw [e1]
      refine Measure.ext fun s hs => ?_
      rw [Measure.map_apply (hy.prodMap measurable_id) hs, Measure.compProd_apply hs,
        Measure.compProd_apply ((hy.prodMap measurable_id) hs), hμ,
        lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hy]
      rfl
    refine Measure.AbsolutelyContinuous.mk fun t ht' h0 => ?_
    have hF : AEMeasurable (fun z : ExitPair (ctr d) => (oldObs τ z, z.2)) J :=
      hg.1.prodMk measurable_snd.aemeasurable
    have h1 : J ((fun z : ExitPair (ctr d) => (oldObs τ z, z.2)) ⁻¹' t) = 0 :=
      le_antisymm ((Measure.le_map_apply hF t).trans h0.le) zero_le
    have h2 := hs.1.1 h1
    have h3 : d.P {x | (d.γ x 0 n, centred d k (d.h x)) ∈
        (fun z : ExitPair (ctr d) => (oldObs τ z, z.2)) ⁻¹' t} = 0 :=
      le_antisymm ((Measure.le_map_apply (hray.prodMk hG) _).trans h2.le) zero_le
    have hs1 : MeasurableSet (A ×ˢ (univ : Set (Fld (ctr d))) ∩ Prod.map Y id ⁻¹' t) :=
      (ha.prod MeasurableSet.univ).inter ((hy.prodMap measurable_id) ht')
    have h4 : ((m.restrict A) ⊗ₘ η).map (Prod.map Y id) t =
        (m ⊗ₘ η) (A ×ˢ univ ∩ Prod.map Y id ⁻¹' t) := by
      rw [Measure.map_apply (hy.prodMap measurable_id) ht',
        Measure.compProd_apply ((hy.prodMap measurable_id) ht'),
        Measure.compProd_apply hs1, ← lintegral_indicator ha]
      refine lintegral_congr fun r => ?_
      by_cases h : r ∈ A
      · rw [indicator_of_mem h]
        congr 1
        ext g
        simp [h]
      · rw [indicator_of_notMem h]
        have : Prod.mk r ⁻¹' (A ×ˢ (univ : Set (Fld (ctr d))) ∩ Prod.map Y id ⁻¹' t) = ∅ := by
          ext g
          simp [h]
        rw [this, measure_empty]
    rw [hμκ, h4, ← hjoint,
      Measure.map_apply_of_aemeasurable (hrc.prodMk hG) hs1]
    refine le_antisymm (le_trans (measure_mono_ae ?_) h3.le) zero_le
    filter_upwards [he, hr] with x h5 h6 hx
    have hxA : d.rc x ∈ A := hx.1.1
    have hxs : (Y (d.rc x), centred d k (d.h x)) ∈ t := hx.2
    have hst : d.T x < Ray.endTime (ctr d) (d.γ x 0) n := h6.1.1 hxA
    have hτ : τ (d.γ x 0 n) = d.T x := h5.trans (min_eq_left hst.le)
    have hrest : restored n (d.rc x) = (d.T x, (d.γ x 0 n).absolute (d.T x)) := by
      refine Prod.ext rfl ?_
      exact addIndex_neg_add ((d.γ x 0 n).absolute (d.T x)) (d.rc x).2.1
    change (oldObs τ (d.γ x 0 n, centred d k (d.h x)), centred d k (d.h x)) ∈ t
    have : oldObs τ (d.γ x 0 n, centred d k (d.h x)) = Y (d.rc x) := by
      rw [(h6.2 hxA).1, hrest]
      simp [oldObs, hτ]
    rw [this]
    exact hxs
  have hν : J.map (fun z => (oldObs τ z, z.2)) = J.map (oldObs τ) ⊗ₘ K :=
    given_pair_ae hg
  rw [hν] at key
  have hdom : ∀ᵐ y ∂μ, κ y ≪ K y := key.kernel_of_compProd
  have hfst : μ ≪ J.map (oldObs τ) := by
    have h5 := key.map (measurable_fst : Measurable (Prod.fst : (ℝ × PlaneRay) × Fld (ctr d) → _))
    change (μ ⊗ₘ κ).fst ≪ (J.map (oldObs τ) ⊗ₘ K).fst at h5
    rwa [Measure.fst_compProd, Measure.fst_compProd] at h5
  have hboth : ∀ᵐ y ∂μ, Picture k (ctr d) y (K y) ∧ κ y ≪ K y :=
    Filter.Eventually.and (hfst.ae_le hpic) hdom
  have hrec := (ae_restrict_iff' ha).1 (ae_of_ae_map hy.aemeasurable hboth)
  filter_upwards [hrec, (ae_restrict_iff' ha).1 hae, hc] with r h1 h2 h3 hA
  refine ⟨K (Y r), ?_, ?_⟩
  · rw [← h3 hA]
    exact (h1 hA).1
  · rw [← hηv, h2 hA, Kernel.comap_apply]
    exact (h1 hA).2

end Items

end IGBlueprint.Lib.N27_1.Q025
