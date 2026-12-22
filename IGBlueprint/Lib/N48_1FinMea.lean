import IGBlueprint.Lib.N48_1FinLens
import IGBlueprint.Lib.N32_3FinKeKer
import IGBlueprint.Lib.N5_3FinRecon

/-!
# Node 48.1: measurability

`ground_aem`: the ground index of a sample of rays. `recode`: the code of a lens on another sheet. `patchUp`: a field on a window plus a
constant. Both are measurable in the integer and the code together.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N48_1Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N30_2Meas (idxv measurable_idxv index_eq_idxv)
open IGBlueprint.Lib.N36_2Fin (dH dk dk_pt tw_neg)

/-! ### The ground index -/

theorem ground_aem {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {S : Ω → Ray} (hS : AEMeasurable S P)
    (hn : ∀ᵐ x ∂P, ∃ (B : PlaneRay) (N : ℤ), Nice B ∧ S x = (B.addIndex N).sequence) : AEMeasurable (fun x => (S x).groundIndex) P := by
  have hm : ∀ n : ℕ, AEMeasurable (fun x => -idxv ((S x n).U 0)) P := fun n => by
    have h0 : Measurable fun r : Ray => r n := measurable_pi_apply n
    have h1 : AEMeasurable (fun x => S x n) P := h0.comp_aemeasurable hS
    exact (measurable_of_countable (fun j : ℤ => -j)).comp_aemeasurable
      (measurable_idxv.comp_aemeasurable ((N30_2Rec.measurable_rayU 0).comp_aemeasurable h1))
  refine aemeasurable_of_tendsto_metrizable_ae atTop hm ?_
  filter_upwards [hn] with x ⟨B, N, h2, h3⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h2.exit_tendsto.eventually_ge_atTop 0] with n hn
  have h4 : (S x n).U 0 = (B.addIndex N).U 0 := by
    rw [h3, N32_3Fin.seq_U, min_eq_right hn]
  rw [h4, h3, N29_7Fin.groundIndex_sequence h2, ← index_eq_idxv, N26_1Fin.index_addIndex, N29_7Fin.index_zero h2.full.can.1, zero_add]

/-! ### The code of a lens on another sheet -/

/-- The translate of a window of the log plane. -/
def dw (n : ℤ) (V : Window) : Window := ⟨deck n '' points V, (dH n).isOpenMap _ V.isOpen⟩

theorem deck_neg (n : ℤ) (z : ℂ) : deck (-n) (deck n z) = z := by unfold deck; push_cast; ring

theorem deck_neg' (n : ℤ) (z : ℂ) : deck n (deck (-n) z) = z := by unfold deck; push_cast; ring

theorem dw_neg (n : ℤ) (V : Window) : dw n (dw (-n) V) = V := by
  refine TopologicalSpace.Opens.ext ?_
  show deck n '' (deck (-n) '' points V) = points V
  rw [image_image]
  simp only [deck_neg', image_id']

theorem dk_neg (n : ℤ) (x : Sph) : dk n (dk (-n) x) = x := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe w =>
    show dk n (dk (-n) (pt w)) = pt w
    have h := tw_neg (-(fullTurn * n)) w
    rw [neg_neg] at h
    rw [dk_pt, dk_pt, show fullTurn * ((-n : ℤ) : ℝ) = -(fullTurn * n) by push_cast; ring, h]

theorem meas_dw (n : ℤ) : Measurable (dw n) := by
  refine measurable_generateFrom ?_
  rintro _ ⟨U, hU, rfl⟩
  refine MeasurableSpace.measurableSet_generateFrom ⟨deck (-n) '' U, (dH (-n)).isOpenMap _ hU, ?_⟩
  ext V
  constructor
  · rintro ⟨z, hz, hn⟩
    refine ⟨deck (-n) z, mem_image_of_mem _ hz, fun h => hn ⟨_, h, deck_neg' n z⟩⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, hn⟩
    refine ⟨z, hz, ?_⟩
    rintro ⟨y, hy, rfl⟩
    exact hn (by rw [deck_neg]; exact hy)

/-- The code of the lens on the sheet `n`. -/
def recode (a : ℤ × (Window × SphereMap × ℝ)) : Window × SphereMap × ℝ :=
  (dw a.1 a.2.1, fun x => if x ∈ closure half then dk a.1 (a.2.2.1 x) else pole, a.2.2.2)

theorem meas_recode : Measurable recode := by
  refine measurable_from_prod_countable_right fun n => ?_
  have hbs : BorelSpace Sph := PathMeasurable.sph_borel
  refine ((meas_dw n).comp measurable_fst).prodMk ((measurable_pi_iff.2 fun x => ?_).prodMk (measurable_snd.comp measurable_snd))
  by_cases hx : x ∈ closure half
  · simp only [hx, ite_true]
    exact (dk n).continuous.measurable.comp ((measurable_pi_apply x).comp (measurable_fst.comp measurable_snd))
  · simp only [hx, ite_false]
    exact measurable_const

/-! ### A field on a window plus a constant -/

/-- The field on the window plus the constant `c a.1`. -/
def patchUp (c : ℤ → ℝ) (a : ℤ × Patch) : Patch := ⟨a.2.dom, shift a.2.h (c a.1)⟩

theorem meas_patchUp (c : ℤ → ℝ) : Measurable (patchUp c) := by
  refine measurable_from_prod_countable_right fun n => ?_
  refine measurable_comap_iff.2 (N4_7Inv.measurable_dom.prodMk (measurable_pi_iff.2 fun φ => ?_))
  have hS : MeasurableSet {p : Patch | tsupport φ ⊆ points p.dom} :=
    N4_7Inv.measurable_dom (N4_7Inv.measurableSet_compact_sub φ.hasCompactSupport.isCompact)
  have e : (fun p : Patch => (patchUp c (n, p)).read φ) =
      fun p => if tsupport φ ⊆ points p.dom then p.read φ + c n * mass φ else 0 := by
    funext p
    by_cases h : tsupport φ ⊆ points p.dom
    · rw [ite_eq_left h]
      show (if tsupport φ ⊆ points p.dom then (shift p.h (c n)) (asTest p.dom φ) else 0) =
        (if tsupport φ ⊆ points p.dom then p.h (asTest p.dom φ) else 0) + _
      rw [ite_eq_left h, ite_eq_left h, N25_2Pin.shift_apply]
      congr 2
      exact integral_congr_ae (ae_of_all _ fun z => N27_3Fin.asTest_of φ h z)
    · rw [ite_eq_right h]; exact ite_eq_right h
  show Measurable fun p : Patch => (patchUp c (n, p)).read φ
  rw [e]
  exact Measurable.ite hS ((N4_7Inv.measurable_read φ).add_const _) measurable_const

end IGBlueprint.Lib.N48_1Fin
