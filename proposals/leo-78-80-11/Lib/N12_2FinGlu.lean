import IGBlueprint.Lib.N12_2FinLocDefs

/-!
# Node 12.2: paths from the present and the future

`walks_ver`: a measurable version of the walks of all rows. `glue`: the paths from the past, the output and the future.
`fine_ae`: almost surely all paths are simple. `meas_pickV`: the copy read in a window is measurable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N12_2Fin

open IGBlueprint IGBlueprint.Lib

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel
attribute [-instance] curveTopology

variable {k : ℝ} {p : Profile}

/-- The walks of a row, up to null sets. -/
def Ver (k : ℝ) (p : Profile) (P : Measure Chain) (φ : StripRow → Walks) : Prop :=
  Measurable φ ∧ ∀ᵐ X ∂P, ∀ j : ℤ, (X j).walks p k = φ (X j)

theorem walks_ver (hk : ordinary k) (hp : p.valid) {P : Measure Chain} (hP : StripChain p k P) : ∃ φ, Ver k p P φ := by
  have hPp := hP.1
  obtain ⟨F, hFm, hF⟩ := N13_4Fin.exists_fresh hk hp
  have mo := (measurable_old 0).aemeasurable (μ := P)
  have h2 : IsProbabilityMeasure (P.map fun X => X.old 0) := (Measure.isProbabilityMeasure_map_iff mo).2 hPp
  have h4 := N13_4Fin.walks_aem hk hp hF ((ae_map_iff mo N9_4Fin.measurableSet_middle).2 (hP.2 0).2.1)
  rw [← row_law hP hF 0] at h4
  refine ⟨h4.mk _, h4.measurable_mk, ae_all_iff.2 fun j => ?_⟩
  have ms : Measurable fun X : Chain => X.shift j := measurable_pi_iff.2 fun i => measurable_pi_apply _
  have e : P.map (fun X : Chain => X j) = P.map (fun X => X 0) := by
    conv_rhs => rw [← (hP.2 j).1, Measure.map_map (measurable_pi_apply _) ms]
    congr 1
    funext X
    show X j = X (0 + j)
    rw [zero_add]
  have h5 : (fun r : StripRow => r.walks p k) =ᵐ[P.map fun X : Chain => X j] h4.mk _ := e.symm ▸ h4.ae_eq_mk
  exact ae_of_ae_map (measurable_pi_apply j).aemeasurable h5

/-- The paths from the past, the output and the future. -/
def glue (φ : StripRow → Walks) (a : Pst × Output) (f : ℕ → Output) : Tr
  | Int.ofNat 0 => (a.1.1, a.2.1)
  | Int.ofNat 1 => (a.2.2, (f 0).1)
  | Int.ofNat (n + 2) => ((f n).2, (f (n + 1)).1)
  | Int.negSucc n => ((a.1.2 n).1, φ (a.1.2 n))

theorem glue_eq {φ : StripRow → Walks} {X : Chain} (h : ∀ j : ℤ, (X j).walks p k = φ (X j)) :
    glue φ (now k p X) (fut k p X) = trk k p X := by
  funext j
  match j with
  | Int.ofNat 0 => rfl
  | Int.ofNat 1 => 
    show (X.old 1, (X (((0 : ℕ) : ℤ) + 1)).walks p k) = (X.old 1, (X 1).walks p k)
    norm_num
  | Int.ofNat (n + 2) =>
    show (X.old ((n : ℤ) + 2), (X (((n + 1 : ℕ) : ℤ) + 1)).walks p k) = (X.old (((n + 2 : ℕ) : ℤ)), (X ((n + 2 : ℕ) : ℤ)).walks p k)
    push_cast
    rw [show (n : ℤ) + 1 + 1 = n + 2 by ring]
  | Int.negSucc n =>
    show ((X (0 - 1 - (n : ℤ))).1, φ (X (0 - 1 - (n : ℤ)))) = ((X (Int.negSucc n)).1, (X (Int.negSucc n)).walks p k)
    rw [h, show (0 : ℤ) - 1 - n = Int.negSucc n by rw [Int.negSucc_eq]; ring]

theorem meas_glue {φ : StripRow → Walks} (h : Measurable φ) : Measurable fun q : (Pst × Output) × (ℕ → Output) => glue φ q.1 q.2 := by
  refine measurable_pi_iff.2 fun j => ?_
  have m1 : ∀ n : ℕ, Measurable fun q : (Pst × Output) × (ℕ → Output) => q.2 n := fun n => (measurable_pi_apply n).comp measurable_snd
  match j with
  | Int.ofNat 0 => exact (measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk (measurable_fst.comp (measurable_snd.comp measurable_fst))
  | Int.ofNat 1 => exact (measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk (measurable_fst.comp (m1 0))
  | Int.ofNat (n + 2) => exact (measurable_snd.comp (m1 n)).prodMk (measurable_fst.comp (m1 (n + 1)))
  | Int.negSucc n =>
    have m2 : Measurable fun q : (Pst × Output) × (ℕ → Output) => q.1.1.2 n :=
      (measurable_pi_apply n).comp (measurable_snd.comp (measurable_fst.comp measurable_fst))
    exact (measurable_fst.comp m2).prodMk (h.comp m2)

theorem trk_aem (hk : ordinary k) (hp : p.valid) {P : Measure Chain} (hP : StripChain p k P) : AEMeasurable (trk k p) P :=
  .of_eval fun j => (measurable_old j).aemeasurable.prodMk (walks_row hk hp hP j)

theorem now_aem (hk : ordinary k) (hp : p.valid) {P : Measure Chain} (hP : StripChain p k P) : AEMeasurable (now k p) P :=
  (measurable_past 0).aemeasurable.prodMk ((walks_row hk hp hP 0).prodMk (measurable_old 1).aemeasurable)

theorem fut_aem (hk : ordinary k) (hp : p.valid) {P : Measure Chain} (hP : StripChain p k P) : AEMeasurable (fut k p) P :=
  .of_eval fun n => (walks_row hk hp hP _).prodMk (measurable_old _).aemeasurable

theorem meas_fineO : MeasurableSet {z : Output | FineO z} :=
  (measurable_fst N12_1Fin.measurableSet_sw).inter (measurable_snd N9_4Fin.measurableSet_middle)

theorem meas_fine : MeasurableSet {c : Tr | Fine c} := by
  have e : {c : Tr | Fine c} = ⋂ j : ℤ, {c | FineO ((c j).2, (c j).1)} := by ext c; simp [Fine]
  rw [e]
  refine .iInter fun j => ?_
  have m : Measurable fun c : Tr => ((c j).2, (c j).1) := (measurable_snd.comp (measurable_pi_apply j)).prodMk (measurable_fst.comp (measurable_pi_apply j))
  exact m meas_fineO

theorem fine_back {c : Tr} (h : Fine c) : Fine c.back := fun j => ⟨(h (-j)).1, (h (1 - j)).2⟩

theorem row_back (c : Tr) : c.back.row = c.row.swap := rfl

theorem meas_back : Measurable Tr.back := measurable_pi_iff.2 fun j =>
  (measurable_fst.comp (measurable_pi_apply (1 - j))).prodMk (measurable_snd.comp (measurable_pi_apply (-j)))

theorem meas_row : Measurable Tr.row := (measurable_fst.comp (measurable_pi_apply 0)).prodMk
  ((measurable_snd.comp (measurable_pi_apply 0)).prodMk (measurable_fst.comp (measurable_pi_apply 1)))

/-- **All paths are simple.** -/
theorem fine_ae (hk : ordinary k) (hp : p.valid) (hw : p.one = none) {P : Measure Chain} (hP : StripChain p k P) : ∀ᵐ X ∂P, Fine (trk k p X) := by
  refine ae_all_iff.2 fun j => ?_
  obtain ⟨κ, hκ, h1, h2⟩ := wlk_ker hk hp hw hP j
  have h3 := (h2.ae_iff (N := {q : Pst × Walks | q.2 ∈ N12_1Fin.SW'}) (measurable_snd N12_1Fin.measurableSet_sw)).2 (by
    filter_upwards [h1, (hP.2 j).2.1] with X a b
    show ∀ᵐ c ∂κ (X.old j), c ∈ N12_1Fin.SW'
    rw [a, N9_4Fin.K_eq hw]
    exact (N12_1Fin.wk_good hk hp b).mono fun W h => N12_1Fin.sw_good h.1)
  filter_upwards [h3, (hP.2 j).2.1] with X a b using ⟨a, b⟩

theorem meas_levV (S : Sys k p) (D : ℝ) (m : ℕ) (j : ℤ) : Measurable fun c : Tr => S.levV D m c j := by
  have := finite_end
  refine measurable_pi_iff.2 fun e => ((measurable_pi_apply j).comp measurable_cut).comp ?_
  obtain ⟨n, a, hv⟩ := S.tests
  have hm := (hv e).2.2.2.2.2.2.1
  have mv : ∀ i : ℤ, Measurable fun c : Tr => c.vis i := fun i =>
    (measurable_fst.comp (measurable_pi_apply i)).prodMk ((N9_4Fin.measurable_shields.comp (measurable_snd.comp (measurable_pi_apply i))).prodMk
      (measurable_fst.comp (measurable_pi_apply (i + 1))))
  refine measurable_pi_iff.2 fun z => ?_
  unfold BadMask.limitTo
  by_cases hz : |z.1 - j| ≤ (m : ℤ) ∧ z.2 ≤ m
  · simp only [hz, ite_true, and_self]
    refine measurable_to_bool ?_
    have e1 : (fun c : Tr => (S.T e).visibleMask e S.L D c.vis z) ⁻¹' {true} =
        {c | (c.vis (z.1 - 1)).localView (e.sign * (D + z.2 * S.L)) (S.T e).view ∉ (S.T e).accept} ∪
        {c | (c.vis z.1).localView (e.sign * (D + z.2 * S.L)) (S.T e).view ∉ (S.T e).accept} := by
      ext c
      simp [BandTests.visibleMask]
    rw [e1]
    exact (((N10_10Fin.measurable_view _ _).comp (mv _)) hm).compl.union (((N10_10Fin.measurable_view _ _).comp (mv _)) hm).compl
  · simp only [ite_eq_right hz]; exact measurable_const

theorem meas_pickV (S : Sys k p) [Nonempty (Copy S.A)] (D : ℝ) (m : ℕ) : Measurable (S.pickV D m) :=
  (meas_pickAt S D).comp (((meas_levV S D m 0).prodMk (meas_levV S D m 1)).prodMk meas_row)

end IGBlueprint.Lib.N12_2Fin
