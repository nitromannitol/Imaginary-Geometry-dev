import IGBlueprint.Lib.N26_1FinLattice

/-!
# Node 26.1, part 1: the bank posterior

The conditional law of the label and of the conditional mean given the stopped trace is the law
in `BankLaw` (`bank_posterior`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N26_1Fin

open IGBlueprint IGBlueprint.Lib.N22_1Fin LQGMetric LQGMetric.MarkovHarm LQGMetric.MarkovZB

variable {U V : Window} {p : Seed} {m : ℂ → ℝ} {J : Measure (ExitPair U)}

theorem stdAe_std {S : Type} [MeasurableSpace S] [StandardBorelSpace S] (P : Measure S) : StdAe P :=
  ⟨S, inferInstance, inferInstance, id, id, measurable_id, measurable_id, ae_of_all _ fun _ => rfl⟩

/-- Null sets pass to the image under an a.e. measurable map into a standard space. -/
theorem ae_push {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S] [StandardBorelSpace S]
    {P : Measure Ω} [IsFiniteMeasure P] (hP : StdAe P) {F : Ω → S} (hF : AEMeasurable F P)
    {q : S → Prop} (h : ∀ᵐ x ∂P, q (F x)) : ∀ᵐ s ∂P.map F, q s := by
  rw [Measure.map_congr hF.ae_eq_mk]
  refine ae_map_of_ae' hF.measurable_mk hP (stdAe_std _) ?_
  filter_upwards [h, hF.ae_eq_mk] with x h1 h2
  rwa [← h2]

theorem bank_posterior (hU : properData U m) (hV : exitWindow V U) (hq : 0 < p.q)
    (hJ : ExitPrescription p m V J) (hQ : UniqueExit p U m V)
    (hP : ∀ᵐ x ∂J, x.1.passiveTo (x.1.exitTime V)) {τ : PlaneRay → ℝ}
    (hL : Label V J τ fun e => e.index (τ e)) {g : ℂ → ℝ}
    (hg : plateau (closure (points V)) U g 1) : BankPosterior J τ p.r m g := by
  have hprob := hJ.1.1
  have hUz : ZBAdmissible U := hU.1.2
  have : StandardBorelSpace (Fld U) := LQGMetric.standardBorelSpace_distOn U
  have : Nonempty (Fld U) := ⟨0⟩
  have hstd := stdAe_pair (ae_good hJ)
  obtain ⟨gM, hgM, hMG, hgt⟩ := base hU hV hq hJ hQ hP hL
  set Z : ExitPair U → Curve := fun x => x.1.prefixTo (τ x.1) with hZ
  set N : ExitPair U → ℤ := fun x => x.1.index (τ x.1) with hN
  have hZm : AEMeasurable Z J := aemeasurable_prefix hJ hL
  have hNm : AEMeasurable N J := aemeasurable_label hL
  have hF : AEMeasurable (fun x => (Z x, N x)) J := hZm.prodMk hNm
  set M : ExitPair U → Fld U := fun x => gM (Z x, N x) with hM
  have hMm : AEMeasurable M J := hgM.comp_aemeasurable hF
  have hY : AEMeasurable (fun x => (N x, M x)) J := hNm.prodMk hMm
  refine ⟨M, hMG, condDistrib (fun x => (N x, M x)) Z J, given_condDistrib hZm hY, ?_⟩
  set K := condDistrib (fun x => (N x, M x)) Z J with hK
  -- disintegration of a null set
  have dis : ∀ {q : Curve → ℤ × Fld U → Prop}, (∀ᵐ x ∂J, q (Z x) (N x, M x)) →
      ∀ᵐ z ∂J.map Z, ∀ᵐ y ∂K z, q z y := by
    intro q hq
    have h1 : ∀ᵐ s ∂J.map fun x => (Z x, (N x, M x)), q s.1 s.2 :=
      ae_push hstd (hZm.prodMk hY) hq
    rw [← compProd_map_condDistrib hZm hY] at h1
    exact Measure.ae_ae_of_ae_compProd h1
  -- measurable versions of the weights
  have hw : ∀ n : ℤ, ∃ w : Curve × ℤ → ℝ, Measurable w ∧ ∀ᵐ x ∂J,
      wt U m g (-(n * p.r)) (M x) (Z x).finiteTrace = w (Z x, N x) := fun n => by
    refine inj_factor (P := J) hstd hF (c := id) (d := id) ?_ measurable_id measurable_id
      (ae_of_all _ fun _ => rfl) (E := univ) (ae_of_all _ fun _ => mem_univ _) ?_
    · have hc := cond_dens hU hJ.1 (N21_3.readSigma_le J _)
        (⟨g, zs_plateau hg⟩ : zsSub (U : Set ℂ)) rfl (ae_plate hV hJ hL hg) hMG (-(n * p.r))
      exact (integrable_condExp.congr hc).aestronglyMeasurable.aemeasurable
    · intro x _ y _ hxy
      have e1 : Z x = Z y := congrArg Prod.fst hxy
      have e2 : M x = M y := congrArg gM hxy
      rw [e1, e2]
  choose w hwm hw using hw
  -- the masses
  have hmass : ∀ j n : ℤ, ∀ᵐ z ∂J.map Z, K z {y | y.1 = j + n} =
      K z {y | y.1 = j} * ENNReal.ofReal (w n (z, j)) := by
    intro j n
    have hlab : ∀ i : ℤ, MeasurableSet {y : ℤ × Fld U | y.1 = i} := fun i =>
      measurable_fst (measurableSet_singleton i)
    have hKm : ∀ i : ℤ, Measurable fun z => K z {y | y.1 = i} := fun i => K.measurable_coe (hlab i)
    have hwj : Measurable fun z => ENNReal.ofReal (w n (z, j)) :=
      ((hwm n).comp (measurable_id.prodMk measurable_const)).ennreal_ofReal
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (hKm _) ((hKm _).mul hwj)
      fun A hA _ => ?_
    have hgiv := given_condDistrib hZm hY
    have hset : ∀ i : ℤ, ∀ B, MeasurableSet B →
        ∫⁻ z in B, K z {y | y.1 = i} ∂J.map Z = J {x | Z x ∈ B ∧ N x = i} := by
      intro i B hB
      have h1 := hgiv.2.2.2.2 B _ hB (hlab i)
      rw [show {x | Z x ∈ B ∧ N x = i} = {x | Z x ∈ B ∧ (N x, M x) ∈ {y : ℤ × Fld U | y.1 = i}}
        from rfl, h1, Measure.restrict_map_of_aemeasurable hZm hB, lintegral_map'
        (hKm i).aemeasurable hZm.restrict]
    -- the law of the trace on one label
    have hNj : NullMeasurableSet {x | N x = j} J :=
      hNm.nullMeasurableSet_preimage (measurableSet_singleton j)
    have hν : (J.restrict {x | N x = j}).map Z =
        (J.map Z).withDensity fun z => K z {y | y.1 = j} := by
      refine Measure.ext fun B hB => ?_
      rw [Measure.map_apply_of_aemeasurable hZm.restrict hB, withDensity_apply _ hB, hset j B hB,
        Measure.restrict_apply₀ (hZm.restrict.nullMeasurableSet_preimage hB)]
      rfl
    have hturn := turn_measure hU hV hq hJ hQ hL hg hMG n (S := A ×ˢ {j + n})
      (hA.prod (measurableSet_singleton _))
    have e1 : {x : ExitPair U | (x.1.prefixTo (τ x.1), x.1.index (τ x.1)) ∈ A ×ˢ ({j + n} : Set ℤ)} =
        {x | Z x ∈ A ∧ N x = j + n} := rfl
    have e2 : {x : ExitPair U | (x.1.prefixTo (τ x.1), x.1.index (τ x.1) + n) ∈
        A ×ˢ ({j + n} : Set ℤ)} = Z ⁻¹' A ∩ {x | N x = j} := by
      ext x
      show (Z x ∈ A ∧ N x + n = j + n) ↔ (Z x ∈ A ∧ N x = j)
      rw [add_left_inj]
    rw [e1, e2] at hturn
    rw [hset (j + n) A hA, hturn]
    calc ∫⁻ x in Z ⁻¹' A ∩ {x | N x = j},
          ENNReal.ofReal (wt U m g (-(n * p.r)) (M x) (Z x).finiteTrace) ∂J
        = ∫⁻ x in Z ⁻¹' A ∩ {x | N x = j}, ENNReal.ofReal (w n (Z x, j)) ∂J := by
          have hnull : NullMeasurableSet (Z ⁻¹' A ∩ {x | N x = j}) J :=
            (hZm.nullMeasurableSet_preimage hA).inter hNj
          refine lintegral_congr_ae ((ae_restrict_iff'₀ hnull).2 ?_)
          filter_upwards [hw n] with x h1 h2
          rw [h1, show N x = j from h2.2]
      _ = ∫⁻ x in Z ⁻¹' A, ENNReal.ofReal (w n (Z x, j)) ∂(J.restrict {x | N x = j}) := by
          rw [Measure.restrict_restrict₀ (hZm.restrict.nullMeasurableSet_preimage hA)]
      _ = ∫⁻ z in A, ENNReal.ofReal (w n (z, j)) ∂((J.restrict {x | N x = j}).map Z) := by
          rw [Measure.restrict_map_of_aemeasurable hZm.restrict hA,
            lintegral_map' hwj.aemeasurable hZm.restrict.restrict]
      _ = ∫⁻ z in A, K z {y | y.1 = j} * ENNReal.ofReal (w n (z, j)) ∂J.map Z := by
          rw [hν, setLIntegral_withDensity_eq_setLIntegral_mul _ (hKm j) hwj hA]
          rfl
  -- assemble
  have a1 : ∀ᵐ z ∂J.map Z, ∀ᵐ y ∂K z, y.2 = gM (z, y.1) :=
    dis (q := fun z y => y.2 = gM (z, y.1)) (ae_of_all _ fun _ => rfl)
  have a2 : ∀ᵐ z ∂J.map Z, ∀ n : ℤ, ∀ᵐ y ∂K z, gM (z, y.1 + n) =
      gM (z, y.1) + (n * p.r) • plateU U z.finiteTrace g := ae_all_iff.2 fun n =>
    dis (q := fun z y => gM (z, y.1 + n) =
      gM (z, y.1) + (n * p.r) • plateU U z.finiteTrace g) (hgt g hg n)
  have a3 : ∀ᵐ z ∂J.map Z, ∀ n : ℤ, ∀ᵐ y ∂K z, w n (z, y.1) =
      discreteGaussian p.r (plateB m g (gM (z, y.1))) (capacity U z.finiteTrace) n :=
    ae_all_iff.2 fun n => dis (q := fun z y => w n (z, y.1) =
      discreteGaussian p.r (plateB m g (gM (z, y.1))) (capacity U z.finiteTrace) n) (by
        filter_upwards [hw n] with x hx
        rw [← hx, wt_turn])
  have a4 : ∀ᵐ z ∂J.map Z, plateQ U z.finiteTrace g = capacity U z.finiteTrace :=
    ae_push hstd hZm (q := fun z => plateQ U z.finiteTrace g = capacity U z.finiteTrace) (by
      filter_upwards [ae_plate hV hJ hL hg] with x hx
      exact (capacity_eq hUz hx.1 hx.2).symm)
  have a5 : ∀ᵐ z ∂J.map Z, ∀ j n : ℤ, K z {y | y.1 = j + n} =
      K z {y | y.1 = j} * ENNReal.ofReal (w n (z, j)) :=
    ae_all_iff.2 fun j => ae_all_iff.2 fun n => hmass j n
  filter_upwards [a1, a2, a3, a4, a5] with z b1 b2 b3 b4 b5
  exact bank_of_weights capacity_nonneg b4 (G := fun j => gM (z, j)) (w := fun n j => w n (z, j))
    b1 b2 b5 b3

end IGBlueprint.Lib.N26_1Fin
