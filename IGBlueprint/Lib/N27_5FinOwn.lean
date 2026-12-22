import IGBlueprint.Lib.N27_3FinOwn

/-!
# Node 27.5: the conditional law of a stopped ray of an arbitrary good seed

`own_law'`: the statement `N27_3Fin.own_law` for every good seed; the proof is the same.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_5Fin

open IGBlueprint
open IGBlueprint.Lib.N22_1Fin (StdAe Good Adm)
open IGBlueprint.Lib.N27_3Fin (capT recT stdAe_rec)

/-- **The conditional law of a stopped ray and the field given the past.** -/
theorem own_law' {p : Seed} (hp : p.good) {U V : Window} {m : ℂ → ℝ} (hU : properData U m)
    (hV : exitWindow V U) (σ : ℝ) :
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
          o.tested N p.q ((K (recT V σ x)).map (o.fromExit N p (recT V σ x).1)) := by
  intro J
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
  obtain ⟨K, hK, hR⟩ := (N25_6Fin.interiorTests N22_1Fin.n22_1_of hp.1).2 U V _ hU hV _ hp rfl _ hstop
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

end IGBlueprint.Lib.N27_5Fin
