import IGBlueprint.Lib.N27_3FinOwn
import IGBlueprint.Lib.N27_3FinRec
import IGBlueprint.Lib.N27_3FinMeas
import IGBlueprint.Lib.N28_2FinMove
import IGBlueprint.Lib.N14_1LocalField

/-!
# Node 27.3: reading a field through countably many tests

`Bq F`: finite unions of rational balls. `gen U i`: tests with support in such unions. `rd U W u`: the
values of a field `u` on `W` at the generating tests supported in `W`; these values determine the field
(`rd_lim`). `readF U D K h`: the same values for a field on `U`, read on `D \ K`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_3Fin

open IGBlueprint LQGMetric
open IGBlueprint.Lib.N22_1Fin (StdAe Good Adm)

/-- Finite sets of rational balls. -/
abbrev Rat3 := Finset (ℚ × ℚ × ℚ)

/-- A rational ball. -/
def rb (c : ℚ × ℚ × ℚ) : Set ℂ := ball (⟨(c.1 : ℝ), (c.2.1 : ℝ)⟩ : ℂ) (c.2.2 : ℝ)

/-- A finite union of rational balls. -/
def Bq (F : Rat3) : Window := ⟨⋃ c ∈ F, rb c, isOpen_biUnion fun _ _ => isOpen_ball⟩

theorem mem_Bq {F : Rat3} {z : ℂ} : z ∈ points (Bq F) ↔ ∃ c ∈ F, z ∈ rb c := by
  show z ∈ (⋃ c ∈ F, rb c) ↔ _
  simp

theorem exists_rb {O : Set ℂ} (hO : IsOpen O) {z : ℂ} (hz : z ∈ O) :
    ∃ c : ℚ × ℚ × ℚ, z ∈ rb c ∧ closure (rb c) ⊆ O := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hO z hz
  obtain ⟨a, ha⟩ := exists_rat_near z.re (show (0 : ℝ) < ε / 8 by positivity)
  obtain ⟨b, hb'⟩ := exists_rat_near z.im (show (0 : ℝ) < ε / 8 by positivity)
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show ε / 4 < ε / 2 by linarith)
  have hd : dist z (⟨(a : ℝ), (b : ℝ)⟩ : ℂ) < ε / 4 := by
    rw [dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    simp only [Complex.sub_re, Complex.sub_im]
    linarith
  refine ⟨(a, b, r), mem_ball.2 (hd.trans hr1), ?_⟩
  refine closure_ball_subset_closedBall.trans fun w hw => hb (mem_ball.2 ?_)
  have h1 : dist w (⟨(a : ℝ), (b : ℝ)⟩ : ℂ) ≤ r := hw
  calc dist w z ≤ _ := dist_triangle_right w z (⟨(a : ℝ), (b : ℝ)⟩ : ℂ)
    _ < ε := by linarith

/-- Rational open sets between a compact set and an open set. -/
theorem exists_Bq {K O : Set ℂ} (hK : IsCompact K) (hO : IsOpen O) (h : K ⊆ O) :
    ∃ F : Rat3, K ⊆ points (Bq F) ∧ closure (points (Bq F)) ⊆ O := by
  classical
  choose! c hc using fun z (hz : z ∈ K) => exists_rb hO (h hz)
  obtain ⟨t, ht, hcov⟩ := hK.elim_nhds_subcover (fun z => rb (c z)) fun z hz =>
    isOpen_ball.mem_nhds (hc z hz).1
  refine ⟨t.image c, fun z hz => ?_, ?_⟩
  · obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 (hcov hz)
    exact mem_Bq.2 ⟨c x, Finset.mem_image_of_mem c hx, hzx⟩
  · have e : points (Bq (t.image c)) = ⋃ x ∈ t, rb (c x) := by
      ext z; simp [mem_Bq]
    rw [e, Finset.closure_biUnion]
    exact iUnion₂_subset fun x hx => (hc x (ht x hx)).2

/-- The index set of the generating tests. -/
abbrev Ix := Rat3 × ℕ × ℕ

/-- The generating tests. -/
def gen (U : Window) (i : Ix) : Test U := N2_3R.incl (Bq i.1) U (distGen (Bq i.1) i.2)

/-- The values of a field at the generating tests supported in its window. -/
def rd (U W : Window) (u : Fld W) (i : Ix) : ℝ :=
  open Classical in if tsupport (gen U i : ℂ → ℝ) ⊆ points W then u (asTest W (gen U i : ℂ → ℝ)) else 0

/-- The values of a field at the generating tests supported in `D \ K`. -/
def readF (U : Window) (D K : Set ℂ) (h : Fld U) (i : Ix) : ℝ :=
  open Classical in if tsupport (gen U i : ℂ → ℝ) ⊆ D \ K then h (gen U i) else 0

theorem incl_apply {V U : Window} (hVU : V ≤ U) (φ : Test V) (z : ℂ) : N2_3R.incl V U φ z = φ z := by
  simp [N2_3R.incl, TestFunction.monoCLM_apply, hVU]

theorem asTest_of {U W : Window} (φ : Test U) (h : tsupport (φ : ℂ → ℝ) ⊆ points W) (z : ℂ) :
    asTest W (φ : ℂ → ℝ) z = φ z := by
  have hex : ∃ ψ : Test W, ∀ z, ψ z = φ z :=
    ⟨⟨φ, φ.contDiff, φ.hasCompactSupport, h⟩, fun _ => rfl⟩
  exact Classical.epsilon_spec hex z

theorem readF_eq {U W : Window} (hW : W ≤ U) {D K : Set ℂ} (hD : points W = D \ K) (h : Fld U) :
    readF U D K h = rd U W (restrictField W h) := by
  funext i
  unfold readF rd
  rw [hD]
  split_ifs with h1
  · rw [N2_3R.restrictField_apply hW]
    congr 1
    ext z
    have h2 : tsupport (asTest W (gen U i : ℂ → ℝ) : ℂ → ℝ) ⊆ points U :=
      (asTest W (gen U i : ℂ → ℝ)).tsupport_subset.trans hW
    rw [asTest_of _ h2, asTest_of _ (by rw [hD]; exact h1)]
  · rfl

/-- **The values at the generating tests determine the field.** -/
theorem rd_lim {U W : Window} (hW : W ≤ U) (φ : Test W) :
    ∃ s : ℕ → Ix, ∀ u : Fld W, Tendsto (fun n => rd U W u (s n)) atTop (𝓝 (u φ)) := by
  obtain ⟨F, h1, h2⟩ := exists_Bq φ.hasCompactSupport.isCompact W.isOpen φ.tsupport_subset
  have hFW : Bq F ≤ W := fun z hz => h2 (subset_closure hz)
  obtain ⟨j, hj⟩ := N27_1Fin.exists_seq_test (U := Bq F) ⟨φ, φ.contDiff, φ.hasCompactSupport, h1⟩
  refine ⟨fun n => (F, j n), fun u => ?_⟩
  have e1 : ∀ ψ : Test (Bq F), rd U W u = rd U W u := fun _ => rfl
  have h3 := (u.continuous.comp (N2_3R.incl (Bq F) W).continuous).tendsto _ |>.comp hj
  have e2 : N2_3R.incl (Bq F) W ⟨φ, φ.contDiff, φ.hasCompactSupport, h1⟩ = φ := by
    ext z; rw [incl_apply hFW]; rfl
  simp only [Function.comp_def, e2] at h3
  refine h3.congr fun n => ?_
  have h4 : ∀ z, gen U (F, j n) z = distGen (Bq F) (j n) z := fun z => incl_apply (hFW.trans hW) _ z
  have h5 : (gen U (F, j n) : ℂ → ℝ) = distGen (Bq F) (j n) := funext h4
  have h6 : tsupport (gen U (F, j n) : ℂ → ℝ) ⊆ points W := by
    rw [h5]; exact (distGen (Bq F) (j n)).tsupport_subset.trans hFW
  show _ = rd U W u (F, j n)
  unfold rd
  rw [ite_eq_left h6]
  congr 1
  ext z
  rw [asTest_of _ h6, h4, incl_apply hFW]

theorem rd_inj {U W : Window} (hW : W ≤ U) {u u' : Fld W} (h : rd U W u = rd U W u') : u = u' := by
  refine N25_2.fld_ext fun φ => ?_
  obtain ⟨s, hs⟩ := rd_lim hW φ
  exact tendsto_nhds_unique (hs u) (by rw [h]; exact hs u')

theorem measurable_rd (U W : Window) : Measurable (rd U W) := by
  refine Measurable.of_eval fun i => ?_
  unfold rd
  by_cases h : tsupport (gen U i : ℂ → ℝ) ⊆ points W
  · simp only [h, ite_true]; exact N25_2.measurable_eval _
  · simp only [h, ite_false]; exact measurable_const

/-- The values depend measurably on the hole and the field. -/
theorem measurable_readF {X : Type} [MeasurableSpace X] {U : Window} {D : Set ℂ} {K : X → Set ℂ} {h : X → Fld U}
    (hh : Measurable h) (hK : ∀ C : Set ℂ, IsCompact C → MeasurableSet {x | Disjoint C (K x)}) :
    Measurable fun x => readF U D (K x) (h x) := by
  classical
  refine Measurable.of_eval fun i => ?_
  unfold readF
  have e : {x | tsupport (gen U i : ℂ → ℝ) ⊆ D \ K x} =
      {_x | tsupport (gen U i : ℂ → ℝ) ⊆ D} ∩ {x | Disjoint (tsupport (gen U i : ℂ → ℝ)) (K x)} := by
    ext x; exact subset_sdiff
  refine Measurable.ite ?_ (N25_2.measurable_fld_iff.1 hh _) measurable_const
  rw [e]
  exact (MeasurableSet.const _).inter (hK _ (gen U i).hasCompactSupport.isCompact)

theorem pullAdd_self {U W : Window} (hW : W ≤ U) (h : Fld U) :
    pullAdd W (fun z => z) (fun _ => 0) h = restrictField W h := by
  have h0 : ∀ w ∈ points W, w + 0 ∈ points U := fun w hw => by rw [add_zero]; exact hW hw
  have e : pullAdd W (fun z => z) (fun _ => 0) h = moveField W 0 0 h :=
    N14_1.pullAdd_congrOn (fun z _ => (add_zero z).symm) (fun _ _ => rfl) h
  rw [e]
  refine N25_2.fld_ext fun φ => ?_
  rw [N28_2Fin.moveField_apply h0, zero_mul, add_zero, N2_3R.restrictField_apply hW, N2_3R.asTest_eq hW]
  congr 1
  ext z
  rw [N28_2Fin.bk_apply, sub_zero, incl_apply hW]

/-- **Undoing a chart.** The restriction to a window inside the image of a chart is read from the field in
the chart. -/
theorem pull_back {U V W : Window} (hW : W ≤ U) {f fi : ℂ → ℂ} {g : ℂ → ℝ}
    (hf : DifferentiableOn ℂ f (points V)) (hfi : InjOn f (points V)) (hfm : MapsTo f (points V) (points U))
    (hg : ContinuousOn g (points V)) (hi : DifferentiableOn ℂ fi (points W))
    (hm : MapsTo fi (points W) (points V)) (he : ∀ z ∈ points W, f (fi z) = z) (h : Fld U) :
    pullAdd W fi (fun z => -g (fi z)) (pullAdd V f g h) = restrictField W h := by
  have hii : InjOn fi (points W) := fun z hz w hw hh => by rw [← he z hz, ← he w hw, hh]
  have hb : ContinuousOn (fun z => -g (fi z)) (points W) := (hg.comp hi.continuousOn hm).neg
  rw [N4_6FieldCompose.pullAdd_comp hf hfi hfm hg hi hii hm hb h]
  have h1 := N14_1.pullAdd_congrOn (V := W) (f := f ∘ fi) (g := fun z => z) (a := fun z => g (fi z) + -g (fi z))
    (b := fun _ => 0) (fun z hz => he z hz) (fun z _ => add_neg_cancel _) h
  rw [h1, pullAdd_self hW]

end IGBlueprint.Lib.N27_3Fin
