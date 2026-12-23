import IGBlueprint.Lib.N55_1FinBck
import IGBlueprint.Lib.N55_1FinHrm
import IGBlueprint.Lib.N55_1FinVw

/-!
# Node 55.1: a point covered by several sheets is visited once on each of them

`miss_gap`: given the walls, the chord of a lens has no double point in a given null set. `miss_ae`: so almost surely no lens has a double
point at a contact of the walls with the walls of the next sheets. `missStep`: the step 5.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N55_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N48_4Fin (Str sgn meas_sgn crd shape_shf occ_shf real_mem)
open IGBlueprint.Lib.N40_4Fin (walls sector_shift)
open IGBlueprint.Lib.N36_2Fin (dl dk scaled_dl)
open IGBlueprint.Lib.N38_1Fin (Vis Many countStep isClosed_vis)
open IGBlueprint.Lib.N29_8Plane (Hs)

attribute [-instance] curveTopology

variable {K : ℝ} {p : Seed} {a c : Passage} {l : Lens}

/-- **A null set of the real line has no double point of the chord of a gap.** -/
theorem miss_gap (hK : 4 < K) {N : Set ℝ} (hN : volume N = 0) :
    ∀ᵐ f ∂(gapHeights (dual K)).law, ∀ y ∈ N, (graphPath K (criticalPair K) (sgn K f)).visits (realPt y) ≤ 1 := by
  have hK0 : 0 < K := by linarith
  have hw : (criticalPair K).ordered := N3_2.ordered_adj _ _
  have h1 : ∀ᵐ g ∂(criticalPair K).field K, ∀ y ∈ N, (graphPath K (criticalPair K) g).visits (realPt y) ≤ 1 := by
    have h2 : ∀ᵐ b ∂chordal K (criticalPair K), ∀ y ∈ N, b.visits (realPt y) ≤ 1 := nullStep K N hK hN
    rw [show chordal K (criticalPair K) = (paired K (criticalPair K)).map Prod.fst from (N15_6.paired_fst hK0 hw).symm] at h2
    have hF := N15_6.fieldGraph_graphPath hK0 hw
    have h5 : (paired K (criticalPair K)).map Prod.fst = ((criticalPair K).field K).map (graphPath K (criticalPair K)) := by
      rw [← N4_1.paired_snd' hK0 hw, Measure.map_map hF.1 measurable_snd]
      exact Measure.map_congr (hF.2.mono fun x h => h.symm)
    rw [h5] at h2
    exact ae_of_ae_map hF.1.aemeasurable h2
  rw [← N53_5Fin.law_big hK] at h1
  exact ae_of_ae_map (meas_sgn K).aemeasurable h1

/-- The point above `x` at height `1 / (n + 1)`. -/
def up (x : ℝ) (n : ℕ) : Hs := ⟨(x : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I, by
  show 0 < ((x : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I).im
  rw [Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, Complex.I_im, mul_one, zero_add]; positivity⟩

theorem up_lim (x : ℝ) : Tendsto (fun n => pt (up x n : ℂ)) atTop (𝓝 (realPt x)) := by
  refine (OnePoint.continuous_coe.tendsto _).comp ?_
  have h1 : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 ((0:ℝ):ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp tendsto_one_div_add_atTop_nhds_zero_nat
  have h2 := (h1.mul_const Complex.I).const_add (x : ℂ)
  simpa [up] using h2

/-- **The boundary value of a lens at `x`.** -/
theorem bdry (hv : l.valid) {x : ℝ} {z : ℂ} : Tendsto (fun n => l.liftMap (up x n)) atTop (𝓝 z) → l.chart (realPt x) = packed z := by
  intro h
  have h1 : Tendsto (fun n => l.chart (pt (up x n : ℂ))) atTop (𝓝 (l.chart (realPt x))) := by
    refine (hv.2.2.1 _ (real_mem x)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨up_lim x, .of_forall fun n => subset_closure ⟨_, (up x n).2, rfl⟩⟩)
  have h2 : Tendsto (fun n => packed (l.liftMap (up x n))) atTop (𝓝 (packed z)) :=
    ((OnePoint.continuous_coe.comp N29_5Fin.continuous_pk).tendsto z).comp h
  refine tendsto_nhds_unique (h1.congr fun n => ?_) h2
  obtain ⟨w, -, e⟩ := hv.2.1 (show pt (up x n : ℂ) ∈ half from ⟨_, (up x n).2, rfl⟩)
  show l.chart (pt (up x n : ℂ)) = packed (unpack (l.chart (pt (up x n : ℂ))))
  rw [← e, unpack_packed]

theorem bdry' (hv : l.valid) {x : ℝ} {z : ℂ} (h : l.chart (realPt x) = packed z) : Tendsto (fun n => l.liftMap (up x n)) atTop (𝓝 z) := by
  have h1 : Tendsto (fun n => Gl (l.chart (pt (up x n : ℂ)))) atTop (𝓝 (pt z)) := by
    have h2 := (hv.2.2.1 _ (real_mem x)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨up_lim x, .of_forall fun n => subset_closure ⟨_, (up x n).2, rfl⟩⟩)
    rw [h] at h2
    have h3 := (Gl_cont.tendsto _).comp h2
    rwa [Gl_packed] at h3
  refine (OnePoint.isOpenEmbedding_coe.isEmbedding.tendsto_nhds_iff).2 (h1.congr fun n => ?_)
  obtain ⟨w, -, e⟩ := hv.2.1 (show pt (up x n : ℂ) ∈ half from ⟨_, (up x n).2, rfl⟩)
  show Gl (l.chart (pt (up x n : ℂ))) = pt (unpack (l.chart (pt (up x n : ℂ))))
  rw [← e, unpack_packed, Gl_packed]

/-- The bad set: a double point of the chord at a contact of two sheets. -/
def Bad (K : ℝ) : Set ((C(Hs, ℂ) × (C(ℝ, ℂ) × C(ℝ, ℂ))) × HField × (ℝ × (ℝ × ℝ))) :=
  {q | q.2.2.1 ≠ 0 ∧ (Tendsto (fun n => q.1.1 (up q.2.2.1 n)) atTop (𝓝 (q.1.2.2 q.2.2.2.1)) ∧ q.1.2.2 q.2.2.2.1 = deck 1 (q.1.2.1 q.2.2.2.2) ∨
    Tendsto (fun n => q.1.1 (up q.2.2.1 n)) atTop (𝓝 (q.1.2.1 q.2.2.2.2)) ∧ deck (-1) (q.1.2.2 q.2.2.2.1) = q.1.2.1 q.2.2.2.2) ∧
    ∃ n : ℕ, Vis (graphPath K (criticalPair K) (sgn K q.2.1)) (1 / ((n : ℝ) + 1)) 2 (realPt (-q.2.2.1⁻¹))}

theorem meas_bad (hK : 0 < K) : MeasurableSet (Bad K) := by
  have m1 : Measurable fun q : (C(Hs, ℂ) × (C(ℝ, ℂ) × C(ℝ, ℂ))) × HField × (ℝ × (ℝ × ℝ)) => q.2.2.1 := by fun_prop
  have hup : ∀ n, Continuous fun x : ℝ => up x n := fun n => Continuous.subtype_mk (by fun_prop) _
  have ev : ∀ {A : Type} [TopologicalSpace A] [LocallyCompactPair A ℂ], Continuous fun q : C(A, ℂ) × A => q.1 q.2 := by
    intro A _ _; fun_prop
  have m2 : ∀ n, Measurable fun q : (C(Hs, ℂ) × (C(ℝ, ℂ) × C(ℝ, ℂ))) × HField × (ℝ × (ℝ × ℝ)) => q.1.1 (up q.2.2.1 n) := fun n => by
    have h1 : Continuous fun q : C(Hs, ℂ) × Hs => q.1 q.2 := by fun_prop
    exact h1.measurable.comp ((measurable_fst.comp measurable_fst).prodMk ((hup n).measurable.comp m1))
  have h2 : Continuous fun q : C(ℝ, ℂ) × ℝ => q.1 q.2 := by fun_prop
  have m3 : Measurable fun q : (C(Hs, ℂ) × (C(ℝ, ℂ) × C(ℝ, ℂ))) × HField × (ℝ × (ℝ × ℝ)) => q.1.2.2 q.2.2.2.1 :=
    h2.measurable.comp ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk (by fun_prop))
  have m4 : Measurable fun q : (C(Hs, ℂ) × (C(ℝ, ℂ) × C(ℝ, ℂ))) × HField × (ℝ × (ℝ × ℝ)) => q.1.2.1 q.2.2.2.2 :=
    h2.measurable.comp ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk (by fun_prop))
  have hd := fun m : ℤ => (N48_4Fin.deck_cont m).measurable
  have hg : Measurable fun f : HField => graphPath K (criticalPair K) (sgn K f) :=
    (N15_6.fieldGraph_graphPath hK (N3_2.ordered_adj _ _)).1.comp (meas_sgn K)
  have m5 : Measurable fun q : (C(Hs, ℂ) × (C(ℝ, ℂ) × C(ℝ, ℂ))) × HField × (ℝ × (ℝ × ℝ)) =>
      (graphPath K (criticalPair K) (sgn K q.2.1), realPt (-q.2.2.1⁻¹)) :=
    (hg.comp (measurable_fst.comp measurable_snd)).prodMk (N8_1Fin.continuous_realPt.measurable.comp m1.inv.neg)
  refine (m1 (measurableSet_singleton 0).compl).inter (MeasurableSet.inter (.union ?_ ?_) ?_)
  · exact (measurableSet_tendsto_fun m2 m3).inter (measurableSet_eq_fun m3 ((hd 1).comp m4))
  · exact (measurableSet_tendsto_fun m2 m4).inter (measurableSet_eq_fun ((hd (-1)).comp m3) m4)
  · have e : {q : (C(Hs, ℂ) × (C(ℝ, ℂ) × C(ℝ, ℂ))) × HField × (ℝ × (ℝ × ℝ)) |
        ∃ n : ℕ, Vis (graphPath K (criticalPair K) (sgn K q.2.1)) (1 / ((n : ℝ) + 1)) 2 (realPt (-q.2.2.1⁻¹))} =
        ⋃ n : ℕ, (fun q : (C(Hs, ℂ) × (C(ℝ, ℂ) × C(ℝ, ℂ))) × HField × (ℝ × (ℝ × ℝ)) =>
          (graphPath K (criticalPair K) (sgn K q.2.1), realPt (-q.2.2.1⁻¹))) ⁻¹' {x | Vis x.1 (1 / ((n : ℝ) + 1)) 2 x.2} := by
      ext q; simp only [mem_iUnion, mem_preimage, mem_ofPred_eq]
    show MeasurableSet {q : (C(Hs, ℂ) × (C(ℝ, ℂ) × C(ℝ, ℂ))) × HField × (ℝ × (ℝ × ℝ)) |
        ∃ n : ℕ, Vis (graphPath K (criticalPair K) (sgn K q.2.1)) (1 / ((n : ℝ) + 1)) 2 (realPt (-q.2.2.1⁻¹))}
    rw [e]
    exact MeasurableSet.iUnion fun n => m5 (isClosed_vis _ 2).measurableSet

/-- **No lens has a double point at a contact of two sheets**, in the regular section. -/
theorem miss_reg (hp : p.sector K) (hr : period p.q / 2 < p.r) : ∀ᵐ x ∂wpField p.r, ∀ l : Lens, l.occupied p (walls p x) → l.scaled →
    ∀ x' : ℝ, x' ≠ 0 → ∀ z ∈ Q1 (wallLines p (walls p x)).1 (wallLines p (walls p x)).2 ∪ Q2 (wallLines p (walls p x)).1 (wallLines p (walls p x)).2,
      l.chart (realPt x') = packed z → (crd K p (sectorField p x) l).visits (realPt (-x'⁻¹)) ≤ 1 := by
  have hK : 4 < K := hp.1
  obtain ⟨J, hJ, hR⟩ := N40_4Fin.fieldStep K p hp
  have h1 := code_back hp hJ (meas_bad (K := K) (by linarith)) (by
    filter_upwards [hR, N42_4Fin.ae_walls hp (q := fun d => (wallLines p d).2.harmonicNull (Q1 (wallLines p d).1 (wallLines p d).2) ∧
      (wallLines p d).1.harmonicNull (Q2 (wallLines p d).1 (wallLines p d).2)) (hn_ae hp hr)] with d hd ⟨n1, n2⟩ l hl hs
    obtain ⟨h2, h3⟩ := hd.2 l hl
    have h4 := miss_gap hK (bad_null hl.1 n1 n2)
    rw [← hp.2.1, ← h3] at h4
    filter_upwards [ae_of_ae_map h2 h4] with y hy q w hq ⟨b1, b2, n, b3⟩
    have hv := hl.1.1
    have key : ∃ z ∈ Q1 (wallLines p d).1 (wallLines p d).2 ∪ Q2 (wallLines p d).1 (wallLines p d).2, l.chart (realPt w.1) = packed z := by
      simp only [hq.lift, hq.low, hq.upp] at b2
      rcases b2 with ⟨b4, b5⟩ | ⟨b4, b5⟩
      · exact ⟨_, .inl ⟨⟨_, rfl⟩, ⟨w.2.2, b5.symm⟩⟩, bdry hv b4⟩
      · exact ⟨_, .inr ⟨⟨w.2.1, b5⟩, ⟨_, rfl⟩⟩, bdry hv b4⟩
    have h5 := hy _ ⟨w.1, b1, rfl, key⟩
    exact absurd ((N38_1Fin.visits_of_many ⟨_, by positivity, b3⟩).trans h5) (by norm_num))
  filter_upwards [h1, N53_5Fin.two_ae hp, N42_4Fin.ae_gd hp |> ae_of_ae_map (N42_4Fin.aem_walls hp)] with x a1 ⟨_, a2⟩ a3 l hl hs x' hx z hz e
  by_contra hn
  have hv := hl.1.1
  have hL := a3.lift hl
  have hch := a2.chd l hl hs
  obtain ⟨n, hb⟩ := N38_1Fin.many_scale ((countStep _ (by
    show (crd K p (sectorField p x) l).run 0 ≠ (crd K p (sectorField p x) l).run 1
    rw [hch.st, hch.fn]; exact OnePoint.coe_ne_infty _) 2 _).2 (two_le_iff.1 (not_le.1 hn)))
  have hlift := bdry' hv e
  let F : C(Hs, ℂ) := ⟨fun z => l.liftMap z, continuousOn_iff_continuous_domRestrict.1 (N34_5FinDsk.lift_conf hv).1.continuousOn⟩
  have hq : Rel p l (walls p x) (F, ⟨_, a3.two.lo.cont⟩, ⟨_, a3.two.up.cont⟩) := ⟨fun _ => rfl, rfl, rfl⟩
  rcases hz with ⟨⟨s, e1⟩, t, e2⟩ | ⟨⟨s, e1⟩, t, e2⟩
  · exact a1 l hl hs _ (x', s, t) hq ⟨hx, .inl ⟨by show Tendsto _ _ (𝓝 (_)); rw [← e1] at hlift; exact hlift, e1.trans e2.symm⟩, n, hb⟩
  · exact a1 l hl hs _ (x', s, t) hq ⟨hx, .inr ⟨by show Tendsto _ _ (𝓝 (_)); rw [← e2] at hlift; exact hlift, e1.trans e2.symm⟩, n, hb⟩

end IGBlueprint.Lib.N55_1Fin
