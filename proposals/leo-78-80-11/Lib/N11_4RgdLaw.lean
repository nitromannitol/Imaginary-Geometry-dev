import IGBlueprint.Lib.N11_4RgdFam
import IGBlueprint.Lib.N11_4RdrKer

/-! # Node 11.4: Borel families of chords, the law and the region

`lawStep`: the law of a Borel family of chords is a finite kernel. `runStep`: the curves which run in the region are an analytic set of pairs. The second
one: a path runs in the region if for each compact piece of time its points at rational times lie in the picture of ONE compact part of the half plane. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Rgd
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.StrongMarkov
open IGBlueprint.Lib.N8_1Fin (bk fill_bk bk_congr imgB measurable_imgB)

attribute [-instance] curveTopology
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- **The law of a Borel family is a kernel.** -/
theorem lawStep : LawStep := by
  intro k hk Q _ _ V g F
  obtain ⟨v, mv, hv⟩ := F.word
  obtain ⟨f, mf, hf⟩ := F.chart
  have hs := N7_3Base.sampler_sampleStage
  let K : Kernel Q Curve := ⟨fun q => N7_4.chordalCode k hk.1 (v q), (N7_4.measurable_chordalCode hk.1 hs).comp mv⟩
  have : IsMarkovKernel K := ⟨fun q => N7_4.isProbabilityMeasure_chordalCode hk.1 hs (v q)⟩
  let im : Q × Curve → Curve := fun x => imgB (bk fun p => f (x.1, p), x.2)
  have mb : Measurable fun q => bk fun p => f (q, p) := meas_bk fun p _ => mf.comp (measurable_id.prodMk measurable_const)
  have mim : Measurable im := measurable_imgB.comp ((mb.comp measurable_fst).prodMk measurable_snd)
  refine ⟨(Kernel.id ×ₖ K).map im, inferInstance, fun q hq => ?_⟩
  have hg := F.good q hq
  have ek : K q = chordal k (g q).w := by
    show N7_4.chordalCode k hk.1 (v q) = _
    rw [← hv q hq]; exact N7_4.chordalCode_eq hk hs hg.1
  rw [Kernel.map_apply _ mim, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod, Measure.map_map mim measurable_prodMk_left, ek]
  refine Measure.map_congr ?_
  filter_upwards [N11_3Fin.ae_trace_half hk hg.1] with c h
  show c.map (g q).f = imgB (bk fun p => f (q, p), c)
  have e : (bk fun p => f (q, p)) = bk (g q).f := (bk_congr (hf q hq)).symm
  rw [e]
  unfold imgB
  dsimp only
  rw [ite_eq_left h]
  exact (N17_2Chart.map_congr h (fill_bk hg.2.1.2)).symm

/-! ### Curves in the region -/

/-- The compact parts of the half plane. -/
def part (j : ℕ) : Set Sph := {z | 1 / ((j:ℝ) + 1) ≤ Metric.infDist z halfᶜ}

theorem part_closed (j : ℕ) : IsClosed (part j) := isClosed_le continuous_const (Metric.continuous_infDist_pt _)

theorem part_sub (j : ℕ) : part j ⊆ half := fun z hz => by
  by_contra h
  have h1 : Metric.infDist z halfᶜ = 0 := Metric.infDist_zero_of_mem h
  have h2 : 1 / ((j:ℝ) + 1) ≤ 0 := h1 ▸ hz
  exact absurd h2 (not_le.2 (by positivity))

theorem part_mono {i j : ℕ} (h : i ≤ j) : part i ⊆ part j := fun z hz => by
  refine le_trans ?_ (show 1 / ((i:ℝ) + 1) ≤ _ from hz)
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ h)

/-- A compact set in the picture of the half plane lies in the picture of one part. -/
theorem part_of {d : ChordData} (hd : d.good) {K : Set Sph} (hK : IsCompact K) (h : K ⊆ d.region) : ∃ j, K ⊆ d.f '' part j := by
  let O : ℕ → Set Sph := fun j => {z | 1 / ((j:ℝ) + 1) < Metric.infDist z halfᶜ}
  have hO : ∀ j, IsOpen (O j) := fun j => isOpen_lt continuous_const (Metric.continuous_infDist_pt _)
  have hOp : ∀ j, O j ⊆ part j := fun j z hz => (show 1 / ((j:ℝ) + 1) < Metric.infDist z halfᶜ from hz).le
  have hcl : IsClosed (halfᶜ : Set Sph) := N1_2.isRegion_half.1.isClosed_compl
  have hne : (halfᶜ : Set Sph).Nonempty := ⟨pole, by rintro ⟨z, -, hz⟩; exact OnePoint.coe_ne_infty z hz⟩
  obtain ⟨j, hj⟩ := hK.elim_directed_cover (fun j => d.f '' O j)
    (fun j => isOpen_image_uniform hd.2.1 hd.2.2 ((hOp j).trans (part_sub j)) (hO j)) (fun x hx => by
      obtain ⟨z, hz, rfl⟩ := h hx
      have h1 : 0 < Metric.infDist z halfᶜ := (hcl.notMem_iff_infDist_pos hne).1 fun h => h hz
      obtain ⟨j, hj⟩ := exists_nat_one_div_lt h1
      exact mem_iUnion.2 ⟨j, z, hj, rfl⟩)
    (directed_of_isDirected_le fun i j hij => image_mono fun z hz => by
      refine lt_of_le_of_lt ?_ (show 1 / ((i:ℝ) + 1) < _ from hz)
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hij))
  exact ⟨j, hj.trans (image_mono (hOp j))⟩

/-- The compact pieces of the open time interval. -/
def tms (n : ℕ) : Set ℝ := Icc (1 / ((n:ℝ) + 3)) (1 - 1 / ((n:ℝ) + 3))

theorem tms_lt (n : ℕ) : 1 / ((n:ℝ) + 3) < 1 - 1 / ((n:ℝ) + 3) := by
  have : 1 / ((n:ℝ) + 3) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
  linarith

theorem tms_sub (n : ℕ) : tms n ⊆ Ioo 0 1 := fun t ht => by
  have : 0 < 1 / ((n:ℝ) + 3) := by positivity
  exact ⟨this.trans_le ht.1, ht.2.trans_lt (by linarith)⟩

theorem tms_ex {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : ∃ n, t ∈ tms n := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min ht.1 (sub_pos.2 ht.2))
  have h : 1 / ((n:ℝ) + 3) ≤ 1 / ((n:ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by linarith)
  have h1 := (h.trans_lt hn).trans_le (min_le_left _ _)
  have h2 := (h.trans_lt hn).trans_le (min_le_right _ _)
  exact ⟨n, h1.le, by linarith⟩

theorem run_iff {d : ChordData} (hd : d.good) (m : Curve) : m.openTrace ⊆ d.region ↔
    ∀ n, ∃ j, ∀ r : ℚ, (r:ℝ) ∈ tms n → ∃ z ∈ part j, d.f z = m.run r := by
  constructor
  · intro h n
    obtain ⟨j, hj⟩ := part_of hd (isCompact_Icc.image (N17_2Window.continuous_run m) : IsCompact (m.run '' tms n))
      ((image_mono (tms_sub n)).trans h)
    exact ⟨j, fun r hr => hj ⟨r, hr, rfl⟩⟩
  · rintro h _ ⟨t, ht, rfl⟩
    obtain ⟨n, hn⟩ := tms_ex ht
    obtain ⟨j, hj⟩ := h n
    have hc : IsClosed (d.f '' part j) := ((part_closed j).isCompact.image_of_continuousOn
      (hd.2.1.2.mono ((part_sub j).trans subset_closure))).isClosed
    have ht' : t ∈ closure (Ioo (1 / ((n:ℝ) + 3)) (1 - 1 / ((n:ℝ) + 3)) ∩ range ((↑) : ℚ → ℝ)) := by
      have h2 := closure_mono (Rat.denseRange_cast.open_subset_closure_inter (isOpen_Ioo (a := 1 / ((n:ℝ) + 3)) (b := 1 - 1 / ((n:ℝ) + 3))))
      rw [closure_closure, closure_Ioo (tms_lt n).ne] at h2
      exact h2 hn
    have : m.run t ∈ d.f '' part j := by
      refine hc.closure_subset ((image_closure_subset_closure_image (N17_2Window.continuous_run m)).trans (closure_mono ?_) ⟨t, ht', rfl⟩)
      rintro _ ⟨_, ⟨hr, r, rfl⟩, rfl⟩
      exact hj r (Ioo_subset_Icc_self hr)
    exact image_mono (part_sub j) this

/-- **The curves in the region are an analytic set of pairs.** -/
theorem runStep : RunStep := by
  intro Q _ _ V g F
  obtain ⟨f, mf, hf⟩ := F.chart
  let P := (Q × Curve) × ((ℕ → ℕ) × (ℕ → ℚ → Sph))
  let M : Set P := ⋂ n : ℕ, ⋂ r : ℚ, ⋂ _ : (r:ℝ) ∈ tms n, {x | x.2.2 n r ∈ part (x.2.1 n)} ∩ {x | f (x.1.1, x.2.2 n r) = x.1.2.run r}
  have mz : ∀ n r, Measurable fun x : P => x.2.2 n r := fun n r =>
    (measurable_pi_apply r).comp ((measurable_pi_apply n).comp measurable_snd.snd)
  have mM : MeasurableSet M := by
    refine MeasurableSet.iInter fun n => MeasurableSet.iInter fun r => MeasurableSet.iInter fun _ => ?_
    have mj : Measurable fun x : P => 1 / ((x.2.1 n : ℝ) + 1) :=
      (measurable_from_top (f := fun i : ℕ => 1 / ((i:ℝ) + 1))).comp ((measurable_pi_apply n).comp measurable_snd.fst)
    have mr : Measurable fun c : Curve => c.run r := fun S hS => measurableSet_run_mem _ hS
    exact (measurableSet_le mj ((Metric.continuous_infDist_pt _).measurable.comp (mz n r))).inter
      (measurableSet_eq_fun (mf.comp (measurable_fst.fst.prodMk (mz n r))) (mr.comp measurable_fst.snd))
  have key : {x : Q × Curve | x.1 ∈ V ∧ x.2.openTrace ⊆ (g x.1).region} = {x | x.1 ∈ V} ∩ {x | ∃ y, (x, y) ∈ M} := by
    ext ⟨q, m⟩
    refine and_congr_right fun hq => ?_
    have hq : q ∈ V := hq
    show m.openTrace ⊆ (g q).region ↔ _
    rw [run_iff (F.good q hq)]
    constructor
    · intro h
      choose j hj using h
      choose! z hz using hj
      refine ⟨(j, z), mem_iInter.2 fun n => mem_iInter.2 fun r => mem_iInter.2 fun hr => ⟨(hz n r hr).1, ?_⟩⟩
      exact (hf q hq (subset_closure (part_sub _ (hz n r hr).1))).symm.trans (hz n r hr).2
    · rintro ⟨⟨j, z⟩, h⟩ n
      refine ⟨j n, fun r hr => ?_⟩
      obtain ⟨h1, h2⟩ := mem_iInter.1 (mem_iInter.1 (mem_iInter.1 h n) r) hr
      exact ⟨z n r, h1, (hf q hq (subset_closure (part_sub _ h1))).trans h2⟩
  rw [key]
  exact (F.ana.preimage measurable_fst).inter mM.ana.proj

end IGBlueprint.Lib.N11_4Rgd
