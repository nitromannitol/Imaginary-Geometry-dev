import IGBlueprint.Lib.N46_2FinSiC
import IGBlueprint.Lib.N51_1FinTreLim

/-!
# Node 46.2: the record is measurable

`meas_hull`: the area of the closed set of a family of labels. `meas_path`: the path in area. `meas_keep`, `meas_outer`: the pairs and
the field outside. `sgt_good`: the sight of a field with the relations `Con` is good.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real ENNReal Classical

namespace IGBlueprint.Lib.N46_2Fin

open IGBlueprint IGBlueprint.Lib

theorem pre_hull (z : SeedList) (β : ℕ → Prop) : pt ⁻¹' hull z β = closure (z '' {j | β j}) := by
  unfold hull
  rw [show (fun j => pt (z j)) '' {j | β j} = pt '' (z '' {j | β j}) by rw [image_image]]
  exact (OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image _).symm

section Meas
variable {X : Type} [MeasurableSpace X]

theorem meas_hull (z : SeedList) {β : X → ℕ → Prop} (hβ : ∀ j, MeasurableSet {x | β x j}) :
    Measurable fun x => sphericalArea (hull z (β x)) := by
  have hS : MeasurableSet {q : X × ℂ | q.2 ∈ closure (z '' {j | β q.1 j})} := by
    have e : {q : X × ℂ | q.2 ∈ closure (z '' {j | β q.1 j})} =
        ⋂ m : ℕ, ⋃ j : ℕ, {q | β q.1 j} ∩ {q | dist q.2 (z j) < 1 / ((m : ℝ) + 1)} := by
      ext q
      simp only [mem_iInter, mem_iUnion]
      show q.2 ∈ closure _ ↔ _
      rw [Metric.mem_closure_iff]
      refine ⟨fun h m => ?_, fun h ε hε => ?_⟩
      · obtain ⟨_, ⟨j, hj, rfl⟩, h1⟩ := h (1 / ((m : ℝ) + 1)) (by positivity)
        exact ⟨j, hj, h1⟩
      · obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
        obtain ⟨j, hj, h1⟩ := h m
        exact ⟨z j, ⟨j, hj, rfl⟩, lt_trans h1 hm⟩
    rw [e]
    exact MeasurableSet.iInter fun m => MeasurableSet.iUnion fun j => (measurable_fst (hβ j)).inter
      (measurableSet_lt (measurable_snd.dist measurable_const) measurable_const)
  have hf : Measurable fun w : ℂ => 4/(1+‖w‖^2)^2 := by fun_prop
  have h1 : Measurable ({q : X × ℂ | q.2 ∈ closure (z '' {j | β q.1 j})}.indicator fun q => 4/(1+‖q.2‖^2)^2) :=
    (hf.comp measurable_snd).indicator hS
  have h2 : StronglyMeasurable fun x => ∫ w, ({q : X × ℂ | q.2 ∈ closure (z '' {j | β q.1 j})}.indicator fun q => 4/(1+‖q.2‖^2)^2) (x, w) :=
    h1.stronglyMeasurable.integral_prod_right'
  convert h2.measurable using 1
  funext x
  unfold sphericalArea
  rw [pre_hull, ← integral_indicator isClosed_closure.measurableSet]
  rfl

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

theorem meas_path (z : SeedList) {β : X → ℕ → Prop} (hβ : ∀ j, MeasurableSet {x | β x j}) {a : X → ℕ → ℝ} (ha : ∀ j, Measurable fun x => a x j)
    (i : ℕ) : Measurable fun x => areaPath z (β x) (a x) i := by
  refine measurable_pi_iff.2 fun t => ?_
  have h : PolishSpace Sph := inferInstance
  have hlim : Measurable fun x => limUnder atTop fun n : ℕ => pt (z (sInf {j | β x j ∧ |a x j - t| < 1/((n : ℝ)+1)})) := by
    refine (StronglyMeasurable.limUnder (l := atTop) fun n => ?_).measurable
    have h1 : Measurable fun x => sInf {j | β x j ∧ |a x j - t| < 1/((n : ℝ)+1)} :=
      meas_first fun j => (hβ j).inter (measurableSet_lt (((ha j).sub_const t).abs) measurable_const)
    exact ((measurable_from_top (f := fun j : ℕ => pt (z j))).comp h1).stronglyMeasurable
  unfold areaPath
  by_cases ht : t ≤ 0
  · simp only [ht, ite_true]; exact measurable_const
  · simp only [ht, ite_false]
    exact Measurable.ite (measurableSet_le (ha i) measurable_const) measurable_const hlim

end Meas

variable {p : Seed} {z : SeedList} {R : Rdr} {X : Type} [MeasurableSpace X]

theorem meas_area (i : ℕ) : Measurable fun y => area z R y i := meas_hull z (R.meas_pr i)

/-- The index of the pin, from the section. -/
def idx (r : ℝ) (U : Window) (h : PlaneField) : ℤ := pinInt r (pinIx (out U)) h

theorem meas_idx (r : ℝ) : Measurable fun q : Window × PlaneField => idx r q.1 q.2 := by
  have h : ∀ i, Measurable fun h : PlaneField => pinInt r i h := fun i =>
    ((LQGMetric.measurable_distOn_apply (pinTest i)).div_const r).floor.neg
  have h1 : Measurable fun q : ℕ × PlaneField => pinInt r q.1 q.2 := measurable_from_prod_countable_right h
  exact h1.comp (((measurable_pinIx.comp measurable_out).comp measurable_fst).prodMk measurable_snd)

theorem meas_ifsome {A : Type} [MeasurableSpace A] {q : X → Prop} (hq : MeasurableSet {x | q x}) {f : X → A}
    (hf : Measurable f) : Measurable fun x => (if q x then some (f x) else none : Option A) :=
  Measurable.ite hq (N21_3.measurable_some_comp hf) measurable_const

theorem meas_su_at (j : ℕ) {κ : X → ℤ} (hκ : Measurable κ) {y : X → Fam} (hy : Measurable y) : Measurable fun x => R.su j (κ x) (y x) := by
  have h : Measurable fun q : ℤ × Fam => R.su j q.1 q.2 := measurable_from_prod_countable_right (R.meas_su j)
  exact h.comp (hκ.prodMk hy)

def keepAt (R : Rdr) (r : ℝ) (i : ℕ) (q : Fam × PlaneField) (j : ℕ) : Option RegularPair :=
  if R.pr i q.1 j then some (R.su j (idx r (R.dom j q.1) q.2) q.1) else none

theorem meas_idx_at (r : ℝ) (j : ℕ) : Measurable fun q : Fam × PlaneField => idx r (R.dom j q.1) q.2 := by
  have h1 : Measurable fun q : Fam × PlaneField => R.dom j q.1 := (R.meas_dom j).comp measurable_fst
  have h2 : Measurable fun q : Fam × PlaneField => (R.dom j q.1, q.2) := h1.prodMk measurable_snd
  have h3 := (meas_idx r).comp h2
  exact h3

theorem meas_prs (i j : ℕ) : MeasurableSet {q : Fam × PlaneField | R.pr i q.1 j} := measurable_fst (R.meas_pr i j)

theorem meas_keepAt (r : ℝ) (i j : ℕ) : Measurable fun q => keepAt R r i q j :=
  meas_ifsome (meas_prs i j) (meas_su_at j (meas_idx_at r j) measurable_fst)

theorem meas_keep (r : ℝ) (i : ℕ) : Measurable (keepAt R r i) := measurable_pi_iff.2 (meas_keepAt r i)

theorem meas_outer {r : ℝ} : Measurable fun q : Window × PlaneField => (⟨out q.1, restrictField (out q.1) (pinnedOf r q)⟩ : Patch) := by
  refine N2_3.measurable_patch_iff.2 ⟨measurable_out.comp measurable_fst, fun φ => ?_⟩
  have e : (fun q : Window × PlaneField => (⟨out q.1, restrictField (out q.1) (pinnedOf r q)⟩ : Patch).read φ) =
      fun q => if tsupport φ ⊆ points (out q.1) then pinnedOf r q φ else 0 := by
    funext q
    show (if tsupport φ ⊆ points (out q.1) then restrictField (out q.1) (pinnedOf r q) (asTest (out q.1) φ) else 0) = _
    by_cases h : tsupport φ ⊆ points (out q.1)
    · rw [ite_eq_left h, ite_eq_left h, res_apply]
      congr 1
      let φ' : Test (out q.1) := ⟨φ, φ.contDiff, φ.hasCompactSupport, h⟩
      have h1 := Classical.epsilon_spec (p := fun χ : Test (out q.1) => ∀ w, χ w = φ w) ⟨φ', fun _ => rfl⟩
      exact N26_1Fin.test_ext fun w => (up_apply _ w).trans (h1 w)
    · rw [ite_eq_right h, ite_eq_right h]
  rw [e]
  exact Measurable.ite ((measurable_out.comp measurable_fst) (N2_3.measurableSet_subset_window φ.hasCompactSupport.isCompact))
    ((N25_2.measurable_eval φ).comp measurable_pinnedOf) measurable_const

/-- **The sight is good.** -/
theorem sgt_good (hp : p.good) (hq : p.q < 4) (hC : ∀ᵐ g ∂wpField p.r, R.Con (fam p z g) (pos p z g)) : (sgt p z R).Good := by
  have hr := N21_2.seed_r_pos hp
  have hy := aem_fam z hp hq
  have hE : ∀ i, NullMeasurableSet ((sgt p z R).E i) (wpField p.r) := fun i => hy.nullMeasurableSet_preimage (R.meas_ev i)
  refine ⟨hE, fun i => ⟨?_, fun q => R.read i ((q.2.2.1 i).getD default), ?_, ?_⟩, fun i => ?_, sgt_inv hp hq hC⟩
  · let Φ : Fam × PlaneField → Rec := fun q => (area z R q.1 i, areaPath z (R.pr i q.1) (area z R q.1) i,
      keepAt R p.r i q,
      ⟨out (R.dom i q.1), restrictField (out (R.dom i q.1)) (pinnedOf p.r (R.dom i q.1, q.2))⟩)
    have hΦ : Measurable Φ := ((meas_area i).comp measurable_fst).prodMk (((meas_path z (fun j => R.meas_pr i j) meas_area i).comp measurable_fst).prodMk
      ((meas_keep p.r i).prodMk (meas_outer.comp (((R.meas_dom i).comp measurable_fst).prodMk measurable_snd))))
    have h1 : AEMeasurable (fun g : WPField p.r => Φ (fam p z g, g.rep)) ((sgt p z R).law i) :=
      hΦ.comp_aemeasurable ((hy.prodMk (N21_2Fin.measurable_rep hr).aemeasurable).restrict)
    refine h1.congr ((ae_restrict_iff'₀ (hE i)).2 ?_)
    filter_upwards [hC] with g h3 hi
    have hix : ∀ j, fam p z g ∈ R.ev j → idx p.r (R.dom j (fam p z g)) g.rep = exteriorIndex g (out (R.dom j (fam p z g))) := fun j hj =>
      (index_eq hr (h3.site j hj) g).symm
    show (_, _, _, _) = (_, _, _, _)
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
    · funext j
      show keepAt R p.r i (fam p z g, g.rep) j = keep R g (fam p z g) i j
      unfold keep keepAt
      by_cases hj : R.pr i (fam p z g) j
      · rw [ite_eq_left hj, ite_eq_left hj]
        rw [hix j hj.1]
      · rw [ite_eq_right hj, ite_eq_right hj]
    · show (⟨_, _⟩ : Patch) = outer g (out (R.dom i (fam p z g)))
      unfold outer
      congr 1
      have h5 := pinned_eq hr (h3.site i hi) g
      show restrictField _ (pinnedAt p.r (pinIx (out (R.dom i (fam p z g)))) g.rep) = _
      rw [← h5]; rfl
  · exact (R.mr i).comp ((measurable_get _).comp ((measurable_pi_apply i).comp (measurable_fst.comp (measurable_snd.comp measurable_snd))))
  · refine (ae_restrict_iff'₀ (hE i)).2 ?_
    filter_upwards [hC] with g h3 hi
    show R.read i ((keep R g (fam p z g) i i).getD default) = R.dom i (fam p z g)
    unfold keep
    rw [ite_eq_left (h3.self i hi)]
    exact h3.rd i _ hi
  · exact (ae_restrict_iff'₀ (hE i)).2 (hC.mono fun g h3 hi => h3.site i hi)

end IGBlueprint.Lib.N46_2Fin
