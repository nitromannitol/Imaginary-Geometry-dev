import IGBlueprint.Lib.N48_6FinRlv

/-!
# Node 48.6: the relation between the walls, the field and the code is Borel

`exists_seen`: Borel sets of codes which see a point in the gap. `meas_law`: the law of the field in the coordinate of a code is a
Borel condition on the walls and the code. `meas_rv`: the relation `Rv` is Borel.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Real

namespace IGBlueprint.Lib.N48_6Fin

open IGBlueprint IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N29_5Fin (pk continuous_pk)
open IGBlueprint.Lib.N29_8Plane (Hs Cd fld0 measurable_fld0 meas_lt)
open IGBlueprint.Lib.N42_4Fin (Lq Eq2 Rl meas_rl)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable N14_1.sph_borelM

variable {K : ℝ} {p : Seed} {Ω : Type} [MeasurableSpace Ω]

theorem exists_seen : ∃ G : ℕ → Set Cd, Seen G ∧ ∀ n, MeasurableSet (G n) := by
  have h1 : ∀ q : ℚ, Measurable fun c : Cd => c.2.1.1 (q : ℝ) := fun q => (by fun_prop : Continuous fun c : Cd => c.2.1.1 (q : ℝ)).measurable
  have h2 : ∀ q : ℚ, Measurable fun c : Cd => c.2.1.2 (q : ℝ) := fun q => (by fun_prop : Continuous fun c : Cd => c.2.1.2 (q : ℝ)).measurable
  choose A hA hA' using fun n : ℕ => N29_1.exists_measurableSet_mem_upSet' (f := fun c : Cd => (c.2.1.1 : ℝ → ℂ)) h1
    (measurable_const (a := denseSeq ℂ n))
  choose B hB hB' using fun n : ℕ => N29_1.exists_measurableSet_mem_downSet (f := fun c : Cd => (c.2.1.2 : ℝ → ℂ)) h2
    (measurable_const (a := denseSeq ℂ n))
  exact ⟨fun n => A n ∩ B n, fun n c a1 a2 => and_congr (hA' n c a1) (hB' n c a2), fun n => (hA n).inter (hB n)⟩

/-- **The law of the field in a coordinate.** -/
theorem meas_law (κ : Kernel Walls PlaneField) [IsMarkovKernel κ] {a : Ω → Walls} {b : Ω → Cd} (ha : Measurable a) (hb : Measurable b)
    (m : Measure HField) : MeasurableSet {z | (κ (a z)).map (fun g => fld0 p 0 (g, b z)) = m} := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hψ := measurableEmbedding_embeddingReal HField
  set ψ := embeddingReal HField with hψd
  have hz : ∀ z, Measurable fun g => fld0 p 0 (g, b z) := fun z => (measurable_fld0 p 0).comp (measurable_id.prodMk measurable_const)
  have e : {z | (κ (a z)).map (fun g => fld0 p 0 (g, b z)) = m} =
      ⋂ (s : ℚ) (t : ℚ), {z | κ (a z) {g | ψ (fld0 p 0 (g, b z)) ∈ Ioo (s:ℝ) t} = m (ψ ⁻¹' Ioo (s:ℝ) t)} := by
    ext z
    simp only [mem_iInter, mem_ofPred_eq]
    constructor
    · rintro rfl s t
      rw [Measure.map_apply (hz z) (hψ.measurable measurableSet_Ioo)]; rfl
    · intro h
      have h1 : ((κ (a z)).map (fun g => fld0 p 0 (g, b z))).map ψ = m.map ψ := by
        refine Real.measure_ext_Ioo_rat fun s t => ?_
        rw [Measure.map_apply hψ.measurable measurableSet_Ioo, Measure.map_apply hψ.measurable measurableSet_Ioo,
          Measure.map_apply (hz z) (hψ.measurable measurableSet_Ioo)]
        exact h s t
      rw [← hψ.comap_map ((κ (a z)).map (fun g => fld0 p 0 (g, b z))), h1, hψ.comap_map]
  rw [e]
  refine .iInter fun s => .iInter fun t => ?_
  have h2 : MeasurableSet {q : Ω × PlaneField | ψ (fld0 p 0 (q.2, b q.1)) ∈ Ioo (s:ℝ) t} :=
    (hψ.measurable.comp ((measurable_fld0 p 0).comp (measurable_snd.prodMk (hb.comp measurable_fst)))) measurableSet_Ioo
  exact Kernel.measurable_kernel_prodMk_left (κ := κ.comap a ha) h2 (measurableSet_singleton _)

theorem meas_runs : Measurable fun q : Curve × ℝ => q.1.run q.2 :=
  (measurable_uncurry_of_continuous_of_measurable (u := fun (t : ℝ) (c : Curve) => c.run t) (fun c => N17_2Window.continuous_run c)
    fun t => N1_1.measurable_run t).comp measurable_swap

/-- The limits at the boundary are a Borel condition. -/
theorem meas_lm {F : Ω → C(Hs, ℂ)} {b v : Ω → Sph} (hF : Measurable F) (hb : Measurable b) (hv : Measurable v) :
    MeasurableSet {z | Lm (F z) (b z) (v z)} := by
  unfold Lm
  refine measurableSet_setOfPred.2 (.forall fun N => .exists fun m => .forall fun i => .imp ?_ ?_)
  · exact meas_lt (measurable_const.dist hb) measurable_const
  · refine meas_lt (Measurable.dist ?_ hv) measurable_const
    exact OnePoint.continuous_coe.measurable.comp (continuous_pk.measurable.comp
      ((by fun_prop : Continuous fun F : C(Hs, ℂ) => F (denseSeq Hs i)).measurable.comp hF))

/-- **The relation is Borel.** -/
theorem meas_rv (hK : 0 < K) {G : ℕ → Set Cd} (hG : ∀ n, MeasurableSet (G n)) (κ : Kernel Walls PlaneField) [IsMarkovKernel κ] {W : Ω → Walls} {q : Ω → Lq}
    {h : Ω → PlaneField} (hW : Measurable W) (hq : Measurable q) (hh : Measurable h) (y : ℝ) (n j : ℕ) (k : ℤ) :
    MeasurableSet {z : Ω × ((Cd × Eq2) × Sph) | Rv K p G y n j k (q z.1) (κ (W z.1)) (h z.1) z.2.1.1 z.2.1.2 z.2.2} := by
  have hc : Measurable fun z : Ω × ((Cd × Eq2) × Sph) => z.2.1.1 := measurable_fst.comp (measurable_fst.comp measurable_snd)
  have he : Measurable fun z : Ω × ((Cd × Eq2) × Sph) => z.2.1.2 := measurable_snd.comp (measurable_fst.comp measurable_snd)
  have hv : Measurable fun z : Ω × ((Cd × Eq2) × Sph) => z.2.2 := measurable_snd.comp measurable_snd
  have hx : Measurable fun z : Ω × ((Cd × Eq2) × Sph) => z.1 := measurable_fst
  have e0 : Measurable fun z : Ω × ((Cd × Eq2) × Sph) => z.2.1.2.1.1 := (measurable_fst.comp measurable_fst).comp he
  have e1 : Measurable fun z : Ω × ((Cd × Eq2) × Sph) => z.2.1.2.1.2 := (measurable_snd.comp measurable_fst).comp he
  have h1 : MeasurableSet {z : Ω × ((Cd × Eq2) × Sph) | Rl n j k (q z.1) z.2.1.1 z.2.1.2} :=
    measurableSet_setOfPred.2 ((meas_rl n j k).comp ((hq.comp hx).prodMk (hc.prodMk he)))
  have h2 : MeasurableSet {z : Ω × ((Cd × Eq2) × Sph) | z.2.1.1 ∈ G n} := hc (hG n)
  have h3 := meas_law (p := p) κ (hW.comp hx) hc (gapHeights p.q).law
  have h4 : MeasurableSet {z : Ω × ((Cd × Eq2) × Sph) | y ∈ Ioo z.2.1.2.1.1 z.2.1.2.1.2} :=
    (measurableSet_lt e0 measurable_const).inter (measurableSet_lt measurable_const e1)
  have hw : (criticalPair K).ordered := N3_2.ordered_adj _ _
  have h5 : Measurable fun z : Ω × ((Cd × Eq2) × Sph) =>
      exchange ((graphPath K (criticalPair K) (sgn K (fld0 p 0 (h z.1, z.2.1.1)))).run ((z.2.1.2.1.2 - y) / (z.2.1.2.1.2 - z.2.1.2.1.1))) := by
    refine N17_2Rev.continuous_exchange.measurable.comp (meas_runs.comp (Measurable.prodMk ?_ ?_))
    · exact (N15_6.fieldGraph_graphPath hK hw).1.comp ((meas_sgn K).comp ((measurable_fld0 p 0).comp ((hh.comp hx).prodMk hc)))
    · exact (e1.sub_const y).div (e1.sub e0)
  have h6 := meas_lm ((by fun_prop : Continuous fun c : Cd => c.1.1).measurable.comp hc) h5 hv
  refine (h1.inter (h2.inter (h3.inter (h4.inter h6)))).congr ?_
  ext z
  exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩, fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩⟩

end IGBlueprint.Lib.N48_6Fin
