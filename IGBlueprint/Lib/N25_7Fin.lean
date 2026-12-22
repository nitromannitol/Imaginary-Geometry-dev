import IGBlueprint.Lib.N25_7FinLaw
import IGBlueprint.S21Entrance

/-!
# Node 25.7: the field at infinity after a compact stop

At a record stop the field is `reduceField r (R + M)`, where `M` is the mean read from the record
and `R` is, given the record, a centred Gaussian field with the Green covariance of the exterior of
the trace. So its conditional law is explicit (`given_push`, `cond_char`), and `tail_tendsto` gives
the convergence at infinity.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MeasurableSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N25_7Fin

open LQGMetric N22_1Fin N21_3 N21_3Fin

/-- The difference of two fields, shifted. -/
def dsh (t : PlaneField × PlaneField × ℝ) : PlaneField := shift (t.1 - t.2.1) t.2.2

theorem dsh_apply (t : PlaneField × PlaneField × ℝ) (φ : TestC) :
    dsh t φ = t.1 φ - t.2.1 φ + t.2.2 * mass φ := by
  have : Fact (points (⊤ : Window)).Nonempty := ⟨⟨0, trivial⟩⟩
  exact N21_2Fin.shift_apply _ _ φ

theorem measurable_dsh : Measurable dsh := measurable_distOn_iff.2 fun φ => by
  simp only [dsh_apply]
  have h := LQGMetric.measurable_distOn_apply (U := ⊤) φ
  exact ((h.comp measurable_fst).sub (h.comp (measurable_fst.comp measurable_snd))).add
    ((measurable_snd.comp measurable_snd).mul_const _)

/-- The field modulo `r` read from the record and the centred field. -/
def comb {X : Type} (r : ℝ) (g : X → PlaneField) (y : X × PlaneField) : WPField r :=
  reduceField r (y.2 + g y.1)

theorem measurable_comb {X : Type} [MeasurableSpace X] (r : ℝ) {g : X → PlaneField}
    (hg : Measurable g) : Measurable (comb r g) :=
  (N21_2.measurable_reduce r).comp (measurable_distOn_iff.2 fun φ => by
    have h := LQGMetric.measurable_distOn_apply (U := ⊤) φ
    show Measurable fun y : X × PlaneField => y.2 φ + g y.1 φ
    exact (h.comp measurable_snd).add (h.comp (hg.comp measurable_fst)))

/-- **Node 25.7.** -/
theorem n25_7 (p : Seed) (hp : p.good) (τ : PlaneRay → ℝ)
    (hs : RecordStop p.rayLaw PlaneRay.past τ) :
    Conditional (entrance p) (fun x => x.1.record p.ρ (τ x.1)) Prod.snd
      (fun _ μ => Tendsto (fun R : ℝ =>
        tv (μ.map (fun h => h.part (remote R)))
          ((wpField p.r).map (fun h => h.part (remote R)))) atTop (𝓝 0)) := by
  have hE : IsEntrance p (entrance p) := Classical.epsilon_spec (IGBlueprint.n21_2 p hp).2
  set J := entrance p with hJdef
  have hJ : PlanePrescription p J := hE.2.1
  have hP : IsProbabilityMeasure J := hJ.1
  have hr : 0 < p.r := r_pos hp
  have hτ : RecordStop (J.map Prod.fst) PlaneRay.past τ := by rw [hE.1.1]; exact hs
  obtain ⟨M, n, hd⟩ := exists_stopData hJ hτ
  have hF : AEMeasurable (hist (p := p) τ) J := aem_hist hp hJ hτ
  obtain ⟨g, hg, hMg⟩ := factor_fld (G := M) fun φ => mean_aesm hd.green φ
  let N : PlanePair p → ℤ := fun x => nIdx p.r fun k => dif Prod.snd M (nearTest k) x
  let R : PlanePair p → PlaneField := fun x => dsh (x.2.rep, M x, -(p.r * (N x : ℝ)))
  have hN : AEMeasurable (fun x => ((N x : ℤ) : ℝ)) J :=
    (measurable_from_top.comp (measurable_nIdx p.r)).comp_aemeasurable
      (AEMeasurable.of_eval fun k =>
        aemeasurable_dif hr measurable_snd.aemeasurable hd.green (nearTest k))
  have hR : AEMeasurable R J := measurable_dsh.comp_aemeasurable
    (((N21_2.measurable_rep hr).comp measurable_snd).aemeasurable.prodMk
      (hd.green.1.prodMk (hN.const_mul p.r).neg))
  have hpit := ae_pit hp hJ τ
  have hCG : ∀ φ : TestC, CG J (readSigma J (hist τ)) (fun x => R x φ)
      fun x => greenCov (x.1.outside (τ x.1)) φ φ := fun φ => by
    have h := cg_index (F := hist τ) hr measurable_snd.aemeasurable hd.green hpit φ
    refine h.congr (Eventually.of_forall fun x => ?_) (Eventually.of_forall fun _ => rfl)
    show _ = R x φ
    rw [show R x φ = _ from dsh_apply _ φ]
    show (x.2.rep φ - M x φ) - p.r * (N x : ℝ) * mass φ = _
    ring
  have hchar := cond_char hF hR hpit hCG
  -- the field is read from the record and from `R`
  have hΦ := measurable_comb p.r hg
  have hG : ∀ᵐ x ∂J, x.2 = comb p.r g (hist τ x, R x) := by
    filter_upwards [hMg] with x hx
    have : Fact (points (⊤ : Window)).Nonempty := ⟨⟨0, trivial⟩⟩
    show x.2 = reduceField p.r (R x + g (hist τ x))
    rw [← hx]
    conv_lhs => rw [← N21_2Fin.reduce_rep hr x.2]
    refine N21_2Fin.reduce_eq_iff.2 ⟨-(N x), N21_2Fin.fld_ext fun φ => ?_⟩
    show R x φ + M x φ = _
    rw [N21_2Fin.shift_apply, show R x φ = _ from dsh_apply _ φ]
    show (x.2.rep φ - M x φ) + -(p.r * (N x : ℝ)) * mass φ + M x φ = _
    push_cast
    ring
  have : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
  obtain ⟨hgiv, hKm⟩ := given_push (P := J) hF hR hΦ hG
  refine ⟨_, hgiv, ?_⟩
  have hW : IsProbabilityMeasure (wpField p.r) := (isWPField_wpField hr).1
  obtain ⟨T, hT, hTail⟩ := exists_tail_set hr (wpField p.r)
  have hfin : ∀ z, IsFiniteMeasure ((condDistrib R (hist τ) J z).map fun k => comb p.r g (z, k)) :=
    fun z => inferInstance
  have key : ∀ᵐ z ∂J.map (hist (p := p) τ),
      ((condDistrib R (hist τ) J z).map fun k => comb p.r g (z, k)) ∈ T := by
    refine (ae_map_iff hF (hKm hT)).2 ?_
    filter_upwards [hchar, hd.rep, hMg, hJ.2.2.1] with x h1 h2 h3 h4
    refine (hTail _ (hfin _)).2 ?_
    have hgen : x.1.generated := fun T => (h4.2 T).1
    have hK : IsClosed (x.1.trace (τ x.1)) := (isCompact_trace_of_admissible h4 _).isClosed
    have h5 := h2.2
    rw [h3] at h5
    exact tail_tendsto (κ := condDistrib R (hist τ) J (hist τ x)) (m := g (hist τ x))
      (N21_2Fin.rd hgen (τ x.1)) hK hr h1 h5
  exact key.mono fun z hz => (hTail _ (hfin z)).1 hz

end IGBlueprint.Lib.N25_7Fin
