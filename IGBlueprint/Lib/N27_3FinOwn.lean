import IGBlueprint.Lib.N27_1FinUni
import IGBlueprint.Lib.N27_1FinCond
import IGBlueprint.Lib.N25_6FinInt
import IGBlueprint.Lib.N24_3FinStop
import IGBlueprint.Lib.N29_6Fin
import IGBlueprint.Lib.N22_1Fin
import IGBlueprint.Lib.N28_1FinPolar

/-!
# Node 27.3: the conditional law of one stopped ray given its past

`own_law`: for the exit law of a flow line from a window `V`, stopped at the time `σ` or at the exit,
the disintegration over the past satisfies all interior tests, almost every fibre has the given past,
and at the time `σ` the second mark is off the tip.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_3Fin

open IGBlueprint
open IGBlueprint.Lib.N22_1Fin (StdAe Good Adm)

/-- The time `σ`, or the exit time if this comes first. -/
def capT (V : Window) (σ : ℝ) (e : PlaneRay) : ℝ := min σ (e.exitTime V)

/-- The past up to the capped time. -/
def recT {U : Window} (V : Window) (σ : ℝ) (x : ExitPair U) : ℝ × PlaneRay :=
  (capT V σ x.1, x.1.absolute (capT V σ x.1))

theorem stdAe_rec {Q : Measure (ℝ × PlaneRay)} (h : ∀ᵐ z ∂Q, z.2 ∈ Good) : StdAe Q := by
  have h1 : ∀ᵐ e ∂Q.map Prod.snd, e ∈ Good :=
    (ae_map_iff measurable_snd.aemeasurable N22_1Fin.measurableSet_good).2 h
  obtain ⟨S, _, _, c, d, hc, hd, hdc⟩ := N22_1Fin.stdAe_ray h1
  refine ⟨ℝ × S, inferInstance, inferInstance, fun z => (z.1, c z.2), fun z => (z.1, d z.2),
    measurable_fst.prodMk (hc.comp measurable_snd), measurable_fst.prodMk (hd.comp measurable_snd), ?_⟩
  filter_upwards [ae_of_ae_map measurable_snd.aemeasurable hdc] with z hz
  exact Prod.ext rfl hz

theorem good_flow {k : ℝ} (hk : flowing k) : (Seed.flow k 0 0).good := by
  refine ⟨hk.1, ?_⟩
  show -2 < 2 - k + fullTurn * 0 / lam k
  have := hk.2; have h2 := hk.1
  simp; linarith

/-- **The conditional law of a stopped ray and the field given the past.** -/
theorem own_law {k : ℝ} (hk : flowing k) {U V : Window} {m : ℂ → ℝ} (hU : properData U m)
    (hV : exitWindow V U) (σ : ℝ) :
    let p := Seed.flow k 0 0
    let J := exitJoint p m V U
    IsProbabilityMeasure J ∧ ExitPrescription p m V J ∧ exitStop V J (capT V σ) ∧
    (∀ᵐ x ∂J, Adm p V x.1 ∧ (σ ≤ x.1.exitTime V → x.1.X σ ∈ Ioo 0 (2 * π))) ∧
    AEMeasurable (recT V σ) J ∧
    ∃ K : ℝ × PlaneRay → Measure (ExitPair U), Given J (recT V σ) id K ∧
      ∀ᵐ x ∂J, IsProbabilityMeasure (K (recT V σ x)) ∧
        (∀ᵐ x' ∂K (recT V σ x), recT V σ x' = recT V σ x ∧ Adm p V x'.1) ∧
        ∀ (o : Opening) (N : Nest),
          o.a = (recT V σ x).2.lifted p.ρ (recT V σ x).1 → o.usable N → o.unforced →
          MapsTo (localCoord ((recT V σ x).2.inv (recT V σ x).1) ∘ o.f)
            (closure (points N.outer.inside)) (points V) →
          o.tested N k ((K (recT V σ x)).map (o.fromExit N p (recT V σ x).1)) := by
  intro p J
  have hp : p.good := good_flow hk
  have hQ := N22_1Fin.uniqueExit _ hp _ _ hU V hV
  obtain ⟨hJ, -⟩ := N29_6Fin.exit_ac hp hU hV hQ
  have hprob : IsProbabilityMeasure J := hJ.1.1
  have hadm : ∀ᵐ x ∂J, Adm p V x.1 := N22_1Fin.ae_adm hJ
  have hX : ∀ᵐ x ∂J, σ ≤ x.1.exitTime V → x.1.X σ ∈ Ioo 0 (2 * π) := by
    refine N29_6Fin.transfer hp hU hV hQ (P := fun e => σ ≤ e.exitTime V → e.X σ ∈ Ioo 0 (2 * π)) ?_ ?_
    · intro e he
      have h1 : (N26_1Fin.bare V e).exitTime V = e.exitTime V := N26_1Fin.bare_exit he
      rw [h1]
      refine imp_congr_right fun ht => ?_
      have h2 : (N26_1Fin.bare V e).X σ = e.X σ := by
        show e.X (min (e.exitTime V) σ) = _
        rw [min_eq_right ht]
      rw [h2]
    · exact (N28_1Fin.ae_interior hp.1 hp.2 (N21_2Fin.planeLaw hp) σ).mono fun e he _ => he
  have hstop : exitStop V J (capT V σ) := N24_3Fin.stop_min hadm σ
  have hgood : ∀ᵐ x ∂J, x.1 ∈ Good := hadm.mono fun x h => h.good
  have hm : AEMeasurable (recT (U := U) V σ) J := N22_1Fin.aemeasurable_record hgood hstop.1.1
  refine ⟨hprob, hJ, hstop, hadm.and hX, hm, ?_⟩
  obtain ⟨K, hK, hR⟩ := (N25_6Fin.interiorTests N22_1Fin.n22_1_of hk.1).2 U V _ hU hV _ hp rfl _ hstop
  refine ⟨K, hK, ?_⟩
  have hne : Nonempty (ExitPair U) := nonempty_of_isProbabilityMeasure J
  have hstd : StdAe J := N22_1Fin.stdAe_pair hgood
  obtain ⟨κ, hκ, hg⟩ := N25_6Fin.exists_kernel hstd hm
  have h1 : ∀ᵐ x ∂J, K (recT V σ x) = κ (recT V σ x) := N27_1Fin.given_unique hK hg.given (by
    rw [Measure.map_id]; exact hstd)
  have h2 := N27_1Fin.fibre_record hm hg (stdAe_rec (by
    refine (ae_map_iff hm (measurable_snd N22_1Fin.measurableSet_good)).2 ?_
    filter_upwards [hgood] with x hx
    exact N22_1Fin.good_absolute hx _))
  have h3 := N27_1Fin.fibre_ae hK hadm
  filter_upwards [h1, h2, h3, ae_of_ae_map hm hR] with x a1 a2 a3 a4
  refine ⟨?_, ?_, a4⟩
  · rw [a1]; infer_instance
  · rw [← a1] at a2
    exact a2.and a3

end IGBlueprint.Lib.N27_3Fin
