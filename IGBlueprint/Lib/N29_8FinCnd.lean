import IGBlueprint.Lib.N29_8FinLens
import IGBlueprint.Lib.N29_8PlaneFib

/-!
# Node 29.8: the conditional law of the second ray and of the field

`conditional_graphs`: the second conclusion of 29.8 from the graph statement in the plane (`PlaneGraphs`) and the
exact statement of node 29.5. The pair of the grounded second ray and the grounded field is disintegrated over the
code of the first ray; in almost every fibre the fields of the lenses are the ones of 29.7 and the crossings are the
path maps of the fields.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N29_8Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_8Plane
open IGBlueprint.Lib.N22_1Fin (rayCode rayDecode RayPath rayDecode_good measurable_rayDecode measurable_rayCode
  rayDecode_rayCode good_absolute StdAe Good measurableSet_good ae_map_of_ae' measurable_absolute)

theorem meas_goodSeq : MeasurableSet {a : Ray | ∀ n, a n ∈ Good} := by
  have : {a : Ray | ∀ n, a n ∈ Good} = ⋂ n, (fun a : Ray => a n) ⁻¹' Good := by ext a; simp
  rw [this]
  exact MeasurableSet.iInter fun n => (measurable_pi_apply n) measurableSet_good

theorem seq_good {e : PlaneRay} (h : e ∈ Good) (n : ℕ) : e.sequence n ∈ Good := by
  obtain ⟨h1, h2, h3⟩ := h
  have hm : ∀ t : ℝ, Continuous (min t) := fun t => continuous_const.min continuous_id
  exact ⟨h1.comp (hm _), h2.comp (hm _), h3.comp (hm _)⟩

/-- **A Borel version of the sequence of stopped copies.** -/
theorem exists_sq {μ : Measure PlaneRay} (h : ∀ᵐ e ∂μ, e ∈ Good) :
    ∃ T : PlaneRay → Ray, Measurable T ∧ (∀ e n, T e n ∈ Good) ∧ ∀ᵐ e ∂μ, T e = e.sequence := by
  classical
  have h1 := N29_2Seq.aemeasurable_sequence h
  refine ⟨fun e => if ∀ n, h1.mk _ e n ∈ Good then h1.mk _ e else fun _ => rayDecode default,
    Measurable.ite (h1.measurable_mk meas_goodSeq) h1.measurable_mk measurable_const, fun e n => ?_, ?_⟩
  · beta_reduce
    split_ifs with h2
    · exact h2 n
    · exact rayDecode_good _
  · filter_upwards [h, h1.ae_eq_mk] with e h2 h3
    rw [← h3]
    exact ite_eq_left (seq_good h2)

variable {T : PlaneRay → Ray}

/-- The grounded second ray and the field of a coded pair. -/
def Ph (T : PlaneRay → Ray) (y : RayPath × PlaneField) : Ray × PlaneField := (T (rayDecode y.1), y.2)

theorem measurable_Ph (hT : Measurable T) : Measurable (Ph T) :=
  (hT.comp (measurable_rayDecode.comp measurable_fst)).prodMk measurable_snd

theorem stdAe_Ph (hT : Measurable T) (hg : ∀ e n, T e n ∈ Good) (μ : Measure (RayPath × PlaneField)) :
    StdAe (μ.map (Ph T)) := by
  refine ⟨N28_2Fin.RayStd × PlaneField, inferInstance, inferInstance, fun x => (N28_2Fin.encR x.1, x.2),
    fun s => (N28_2Fin.decR s.1, s.2), (N28_2Fin.measurable_encR.comp measurable_fst).prodMk measurable_snd,
    (N28_2Fin.measurable_decR.comp measurable_fst).prodMk measurable_snd, ?_⟩
  have h1 : ∀ᵐ x ∂μ.map (Ph T), x ∈ (Prod.fst ⁻¹' {a : Ray | ∀ n, a n ∈ Good} : Set (Ray × PlaneField)) :=
    (ae_map_iff (measurable_Ph hT).aemeasurable (measurable_fst meas_goodSeq)).2 (ae_of_all _ fun y => hg _)
  filter_upwards [h1] with x hx
  exact Prod.ext (N28_2Fin.decR_encR hx) rfl

/-- **The conditional law of the second ray and of the field.** -/
theorem conditional_graphs
    (h29_5 : ∀ {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω)
      (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray),
      p.good → p.q < 4 → conicPair p P θ h γ → θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ) →
      ∀ᵐ x ∂P,
        let a := sheets p (θ 0) (γ x 0)
        let b := sheets p (θ 1) (γ x 1)
        logPartition (a 0) (b 0) (a 1))
    (hPl : PlaneGraphs) {Ω : Type} [MeasurableSpace Ω] {p : Seed} {P : Measure Ω} {θ : Fin 2 → ℝ}
    {h : Ω → PlaneField} {γ : Ω → Fin 2 → Ray}
    (hp : p.good) (hk : p.q < 4) (hg : conicPair p P θ h γ) (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ)) :
    Conditional P (fun x => (γ x 0).ground)
      (fun x => ((γ x 0).companion (γ x 1), (γ x 0).groundField p (h x))) (LensGraphs p (θ 0) (θ 1)) := by
  obtain ⟨e, j, S⟩ := exists_smp hp hk hg
  obtain ⟨R, γ', hRm, hRe, hstd, S'⟩ := exists_std S
  have hPr := S.prob
  have hPr' := S'.prob
  have hnm : Measurable (nu we wj) :=
    N22_1Fin.measurable_addIndexP.comp (((measurable_wj 1).sub (measurable_wj 0)).prodMk (measurable_we 1))
  -- the coded pair
  set Y : Wld → RayPath × (RayPath × PlaneField) := fun ω =>
    (rayCode (we ω 0), (rayCode (nu we wj ω), gr p Prod.fst wj ω)) with hY
  have hYm : Measurable Y := by
    refine (measurable_rayCode.comp (measurable_we 0)).prodMk ((measurable_rayCode.comp ?_).prodMk
      ((measurable_shift_int p.r).comp ((measurable_wj 0).prodMk measurable_fst)))
    exact hnm
  have : Nonempty (RayPath × PlaneField) := ⟨(default, 0)⟩
  have hQp : IsProbabilityMeasure ((P.map R).map Y) :=
    (Measure.isProbabilityMeasure_map_iff hYm.aemeasurable).2 hPr'
  obtain ⟨ν, κ, hνp, hκp, hdis⟩ := exists_disint ((P.map R).map Y)
  have g1 : Given (P.map R) (fun ω => (Y ω).1) (fun ω => (Y ω).2) κ := given_of_disint hYm hdis
  have hν : (P.map R).map (fun ω => (Y ω).1) = ν := by
    have h2 : ((P.map R).map Y).map Prod.fst = (P.map R).map fun ω => (Y ω).1 := Measure.map_map measurable_fst hYm
    rw [← h2, hdis]; exact Measure.fst_compProd ν κ
  -- the first ray and its sequence
  have hray : (P.map R).map (fun ω => we ω 0) = p.rayLaw := by
    rw [← N24_5.Closed.map_fst_entrance hp, ← (S'.law 0).2,
      AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (S'.law 0).1]
    rfl
  obtain ⟨dec, hdm, hdec⟩ := exists_dec hp hk
  have h4 : ∀ᵐ ω ∂P.map R, dec (we ω 0).sequence = we ω 0 := by
    rw [← hray] at hdec; exact ae_of_ae_map (measurable_we 0).aemeasurable hdec
  obtain ⟨T, hT, hTg, hTe⟩ := exists_sq (μ := (P.map R).map (fun ω => we ω 0) + (P.map R).map (nu we wj)) (by
    refine ae_add_measure_iff.2 ⟨(ae_map_iff (measurable_we 0).aemeasurable measurableSet_good).2 ?_,
      (ae_map_iff hnm.aemeasurable measurableSet_good).2 ?_⟩
    · exact S'.nice.mono fun ω h1 => (h1 0).1.full.st.1
    · exact S'.nice.mono fun ω h1 => N26_1Fin.good_addIndex (h1 1).1.full.st.1 _)
  obtain ⟨hT0, hT1⟩ := ae_add_measure_iff.1 hTe
  let Sq : RayPath → Ray := fun c => T (rayDecode c)
  have measurable_Sq : Measurable Sq := hT.comp measurable_rayDecode
  have hPh := measurable_Ph hT
  have hrd : ∀ᵐ ω ∂P.map R, Sq (Y ω).1 = (we ω 0).sequence ∧ Sq (Y ω).2.1 = (nu we wj ω).sequence ∧
      rayCode (dec (Sq (Y ω).1)) = (Y ω).1 := by
    filter_upwards [S'.nice, h4, ae_of_ae_map (measurable_we 0).aemeasurable hT0, ae_of_ae_map hnm.aemeasurable hT1]
      with ω h1 h2 h5 h6
    have a1 : Sq (Y ω).1 = (we ω 0).sequence := by
      show T (rayDecode (rayCode (we ω 0))) = _
      rw [rayDecode_rayCode (h1 0).1.full.st.1, h5]
    refine ⟨a1, ?_, ?_⟩
    · show T (rayDecode (rayCode (nu we wj ω))) = _
      rw [rayDecode_rayCode (show nu we wj ω ∈ Good from N26_1Fin.good_addIndex (h1 1).1.full.st.1 _), h6]
    · rw [a1, h2]
  -- the kernel
  set k' : Ray → Measure (Ray × PlaneField) := fun s => (κ (rayCode (dec s))).map (Ph T) with hk'
  have hk'm : Measurable k' := ((Measure.measurable_map _ hPh).comp κ.measurable).comp
    (measurable_rayCode.comp hdm)
  have hk'p : ∀ s, IsProbabilityMeasure (k' s) := fun s =>
    (Measure.isProbabilityMeasure_map_iff hPh.aemeasurable).2 inferInstance
  have g2 := N73_1Fin.given_map_right (N73_1Fin.given_pull hRm.aemeasurable g1) hPh
  have hrdR := ae_of_ae_map hRm.aemeasurable hrd
  have g3 := N73_1Fin.given_push g2 measurable_Sq (F' := fun x => (γ x 0).ground) (k' := k') ?_ hk'm hk'p ?_
  · refine ⟨k', RMk.given_congr g3 (EventuallyEq.refl _ _) ?_, ?_⟩
    · filter_upwards [S.frozen, hrdR, hRe] with x h1 h2 h3
      show (Sq (Y (R x)).2.1, (Y (R x)).2.2) = _
      rw [h1.2.1, h1.2.2, h2.2.1, hY, h3]; rfl
    -- the fibres
    have hA : (fun x => (γ x 0).ground) =ᵐ[P] (fun ω => Sq (Y ω).1) ∘ R := by
      filter_upwards [S.frozen, hrdR, hRe] with x h1 h2 h3
      show _ = Sq (Y (R x)).1
      rw [h1.1, h2.1, h3]; rfl
    have hSY : Measurable fun ω => Sq (Y ω).1 := measurable_Sq.comp (measurable_fst.comp hYm)
    rw [Measure.map_congr hA, ← Measure.map_map hSY hRm]
    refine ae_map_of_ae' hSY hstd (N27_1Fin.stdAe_nice ((ae_map_iff hSY.aemeasurable meas_goodSeq).2
      (ae_of_all _ fun ω => hTg _))) ?_
    -- the fields
    obtain ⟨K, hK, hKf⟩ := conditional_fields h29_5 hp hk S'.fam hd
    have g4 : Given (P.map R) (fun ω => (γ' ω 0).ground) (fun ω => (Y ω).2.2)
        fun s => (κ (rayCode (dec s))).map Prod.snd := by
      refine N73_1Fin.given_push (N73_1Fin.given_map_right g1 measurable_snd) measurable_Sq ?_
        (((Measure.measurable_map _ measurable_snd).comp κ.measurable).comp (measurable_rayCode.comp hdm))
        (fun s => (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance) ?_
      · filter_upwards [S'.frozen, hrd] with ω h1 h2
        show _ = Sq (Y ω).1
        rw [h1.1, h2.1]
      · filter_upwards [hrd] with ω h2
        show (κ (rayCode (dec (Sq (Y ω).1)))).map _ = _
        rw [h2.2.2]
    have g5 : Given (P.map R) (fun ω => (γ' ω 0).ground) (fun ω => (Y ω).2.2) K :=
      RMk.given_congr hK (EventuallyEq.refl _ _) (S'.frozen.mono fun ω h1 => h1.2.2)
    -- the crossings
    have hgr : ∀ᵐ c ∂ν, ∀ᵐ y ∂κ c, ∀ l : Lens, l.based p (θ 0) (Sq c) → l.scaled →
        l.transit p (θ 1) (Sq y.1) = graphPath p.q (coneWord p ((θ 1 - θ 0) * p.σ)) (l.field p (θ 1) y.2) := by
      have h1 : ∀ᵐ z ∂(P.map R).map Y, ∀ l : Lens, l.based p (θ 0) (Sq z.1) → l.scaled →
          l.transit p (θ 1) (Sq z.2.1) =
            graphPath p.q (coneWord p ((θ 1 - θ 0) * p.σ)) (l.field p (θ 1) z.2.2) := by
        refine ae_map_of_ae' hYm hstd (N24_2Fin.stdAe_std _) ?_
        filter_upwards [hPl p (P.map R) θ Prod.fst γ' hp hk S'.fam hd, S'.frozen, hrd] with ω a1 a2 a3
        rw [a3.1, a3.2.1, ← a2.1, ← a2.2.1]
        show ∀ l : Lens, _ → _ → _ = graphPath _ _ (l.field p (θ 1) (gr p Prod.fst wj ω))
        rw [← a2.2.2]
        exact a1
      rw [hdis] at h1
      exact Measure.ae_ae_of_ae_compProd h1
    rw [← hν] at hgr
    filter_upwards [N27_1Fin.given_unique g5 g4 (N24_2Fin.stdAe_std _), ae_of_ae_map hK.1 hKf, S'.frozen, hrd,
      ae_of_ae_map (measurable_fst.comp hYm).aemeasurable hgr] with ω a1 a2 a3 a4 a5
    have a6 : k' (Sq (Y ω).1) = (κ (Y ω).1).map (Ph T) := by rw [hk']; show (κ _).map _ = _; rw [a4.2.2]
    rw [a6]
    have : IsProbabilityMeasure ((κ (Y ω).1).map (Ph T)) :=
      (Measure.isProbabilityMeasure_map_iff hPh.aemeasurable).2 inferInstance
    refine lensGraphs_of hp ?_ (ae_map_of_ae' hPh (N24_2Fin.stdAe_std _) (stdAe_Ph hT hTg _) a5)
    rw [Measure.map_map measurable_snd hPh]
    show LensFields p (θ 0) (θ 1) (Sq (Y ω).1) ((κ (Y ω).1).map Prod.snd)
    rw [a1, a3.1, ← a4.1, a4.2.2] at a2
    exact a2
  · filter_upwards [S.frozen, hrdR, hRe] with x h1 h2 h3
    show _ = Sq (Y (R x)).1
    rw [h1.1, h2.1, h3]; rfl
  · filter_upwards [hrdR] with x h2
    show (κ (rayCode (dec (Sq (Y (R x)).1)))).map (Ph T) = _
    rw [h2.2.2]; rfl

end IGBlueprint.Lib.N29_8Fin
