import IGBlueprint.Lib.N27_3K7Own

/-!
# Node 27.5, the heights read from the field: one stopped ray and its fibres

`joint_const`: a quantity which is constant in almost every fibre has this constant as its value almost surely.
`own_stop'`, `ae_new_all'`: the statements `N27_3K7.own_stop` and `N27_3K7.ae_new_all` for every good seed; the
proofs are the same.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_5FinHR

open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N27_3K7
open IGBlueprint.Lib.N22_1Fin (StdAe Good Adm)
open IGBlueprint.Lib.N26_1Fin (bare)

/-! ### Constants of the fibres -/

section Const

variable {Ω Y C : Type} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace C] [StandardBorelSpace C]
  [Nonempty C] {J : Measure Ω} [IsProbabilityMeasure J] {y : Ω → Y} {E : Ω → C} {K : Y → Measure Ω}

/-- **A quantity which is constant in the fibres.** -/
theorem joint_const (hJ : StdAe J) (hy : AEMeasurable y J) (hE : AEMeasurable E J) (hK : Given J y id K)
    (hpr : ∀ᵐ x ∂J, IsProbabilityMeasure (K (y x))) (hrec : ∀ᵐ x ∂J, ∀ᵐ x' ∂K (y x), y x' = y x) :
    ∀ᵐ x ∂J, ∀ c, (∀ᵐ x' ∂K (y x), E x' = c) → E x = c := by
  obtain ⟨g, -, hg⟩ := exists_joint' (Z := Unit) (R := fun _ => ()) (A := fun u => ∃ c, ∀ᵐ x' ∂K u, E x' = c)
    hJ hy aemeasurable_const hE hK (.of_forall fun u ⟨c, hc⟩ => ⟨fun _ => c, measurable_const, hc⟩)
  filter_upwards [hg, N27_1Fin.fibre_ae hK hg, hpr, hrec] with x h1 h2 h3 h4 c hc
  have hA : ∃ c, ∀ᵐ x' ∂K (y x), E x' = c := ⟨c, hc⟩
  have h5 : ∀ᵐ x' ∂K (y x), c = g (y x, ()) := by
    filter_upwards [h2, h4, hc] with x' a1 a2 a3
    rw [← a3, a1 (by rw [a2]; exact hA), a2]
  obtain ⟨x', hx'⟩ := h5.exists
  rw [h1 hA, ← hx']

omit [StandardBorelSpace C] [Nonempty C] in
/-- **A property which holds in the fibres.** -/
theorem joint_ae (hJ : StdAe J) (hy : AEMeasurable y J) {S : Set C} (hS : MeasurableSet S) (hE : AEMeasurable E J)
    (hK : Given J y id K) (hpr : ∀ᵐ x ∂J, IsProbabilityMeasure (K (y x)))
    (hrec : ∀ᵐ x ∂J, ∀ᵐ x' ∂K (y x), y x' = y x) :
    ∀ᵐ x ∂J, (∀ᵐ x' ∂K (y x), E x' ∈ S) → E x ∈ S := by
  classical
  have h := joint_const (E := fun x => S.indicator (fun _ => (1 : ℝ)) (E x)) hJ hy
    (((measurable_const.indicator hS)).comp_aemeasurable hE) hK hpr hrec
  filter_upwards [h] with x hx h1
  by_contra h2
  have h3 := hx 1 (h1.mono fun x' h => indicator_of_mem h _)
  rw [indicator_of_notMem h2] at h3
  exact zero_ne_one h3

end Const

/-! ### Every good seed -/

/-- **Every point before the exit which was not visited before is a new tip.** -/
theorem ae_new_all' {p : Seed} (hp : p.good) (hq : p.q < 4) {U V : Window} {m : ℂ → ℝ} (hU : properData U m)
    (hV : exitWindow V U) : ∀ᵐ x ∂exitJoint p m V U,
      ∀ σ ≤ x.1.exitTime V, (∀ u < σ, x.1.η u ≠ x.1.η σ) → New x.1 σ := by
  refine N29_6Fin.transfer hp hU hV (N22_1Fin.uniqueExit _ hp _ _ hU V hV)
    (P := fun e => ∀ σ ≤ e.exitTime V, (∀ u < σ, e.η u ≠ e.η σ) → New e σ) ?_ ?_
  · intro e hl
    rw [N26_1Fin.bare_exit hl]
    refine forall₂_congr fun σ ht => ?_
    have hU : ∀ u ≤ e.exitTime V, cis ((bare V e).U u) = cis (e.U u) := fun u hu => by
      obtain ⟨n, hn⟩ := N22_1Fin.exists_turn (e.U (e.exitTime V))
      have h1 : (bare V e).U u = e.U u + (-n : ℤ) * (2 * π) := by
        show fracTurn (e.U (e.exitTime V)) + (e.U (min u (e.exitTime V)) - e.U (e.exitTime V)) = _
        rw [min_eq_left hu]
        unfold fullTurn at hn
        push_cast
        linarith
      rw [h1]
      unfold cis
      rw [Complex.exp_eq_exp_iff_exists_int]
      exact ⟨-n, by push_cast; ring⟩
    have hX : ∀ u ≤ e.exitTime V, (bare V e).X u = e.X u := fun u hu => by
      show e.X (min (e.exitTime V) u) = _
      rw [min_eq_right hu]
    have hη : ∀ u ≤ e.exitTime V, (bare V e).η u = e.η u := fun u hu => by
      show e.η (min (e.exitTime V) u) = _
      rw [min_eq_right hu]
    refine imp_congr (forall₂_congr fun u hu => ?_) ?_
    · rw [hη u (hu.le.trans ht), hη σ ht]
    · exact ⟨new_congr (fun u hu => (hη u hu).symm) (fun u hu => (hX u hu).symm) (fun u hu => (hU u hu).symm) ht,
        new_congr hη hX hU ht⟩
  · filter_upwards [N28_1Fin.ae_goodPlane hp hq] with e h1 σ _ h2
    exact new_of_good h1 (N29_6Fin.fresh_X h1 h2)

/-- **The conditional law of a stopped ray and the field given the past.** -/
theorem own_stop' {p : Seed} (hp : p.good) {U V : Window} {m : ℂ → ℝ} (hU : properData U m)
    (hV : exitWindow V U) {T : PlaneRay → ℝ} (hstop : exitStop V (exitJoint p m V U) T) :
    let J := exitJoint p m V U
    IsProbabilityMeasure J ∧ StdAe J ∧ (∀ᵐ x ∂J, Adm p V x.1 ∧ T x.1 ≤ x.1.exitTime V) ∧
    AEMeasurable (fun x : ExitPair U => rcdAt T x.1) J ∧
    ∃ K : ℝ × PlaneRay → Measure (ExitPair U), Given J (fun x : ExitPair U => rcdAt T x.1) id K ∧
      ∀ᵐ x ∂J, IsProbabilityMeasure (K (rcdAt T x.1)) ∧
        (∀ᵐ x' ∂K (rcdAt T x.1), rcdAt T x'.1 = rcdAt T x.1 ∧ Adm p V x'.1 ∧ T x'.1 ≤ x'.1.exitTime V) ∧
        ∀ (o : Opening) (N : Nest),
          o.a = (rcdAt T x.1).2.lifted p.ρ (rcdAt T x.1).1 → o.usable N → o.unforced →
          MapsTo (localCoord ((rcdAt T x.1).2.inv (rcdAt T x.1).1) ∘ o.f)
            (closure (points N.outer.inside)) (points V) →
          o.tested N p.q ((K (rcdAt T x.1)).map (o.fromExit N p (rcdAt T x.1).1)) := by
  intro J
  have hQ := N22_1Fin.uniqueExit _ hp _ _ hU V hV
  obtain ⟨hJ, -⟩ := N29_6Fin.exit_ac hp hU hV hQ
  have hprob : IsProbabilityMeasure J := hJ.1.1
  have hadm : ∀ᵐ x ∂J, Adm p V x.1 ∧ T x.1 ≤ x.1.exitTime V := (N22_1Fin.ae_adm hJ).and hstop.2
  have hgood : ∀ᵐ x ∂J, x.1 ∈ Good := hadm.mono fun x h => h.1.good
  have hm : AEMeasurable (fun x : ExitPair U => rcdAt T x.1) J := N22_1Fin.aemeasurable_record hgood hstop.1.1
  have hne : Nonempty (ExitPair U) := nonempty_of_isProbabilityMeasure J
  have hstd : StdAe J := N22_1Fin.stdAe_pair hgood
  refine ⟨hprob, hstd, hadm, hm, ?_⟩
  obtain ⟨K, hK, hR⟩ := (N25_6Fin.interiorTests N22_1Fin.n22_1_of hp.1).2 U V _ hU hV _ hp rfl _ hstop
  refine ⟨K, hK, ?_⟩
  obtain ⟨κ, hκ, hg⟩ := N25_6Fin.exists_kernel hstd hm
  have h1 : ∀ᵐ x ∂J, K (rcdAt T x.1) = κ (rcdAt T x.1) := N27_1Fin.given_unique hK hg.given (by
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

end IGBlueprint.Lib.N27_5FinHR
