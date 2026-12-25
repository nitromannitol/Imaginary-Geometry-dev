import MoT.S03F2I
import MoT.S03F2E

/-!
# F2, part J: the splitting in the half-plane, and for all pinned fields
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open LQGMetric (IsZeroBoundaryGFF restrictTo)
open scoped NNReal ENNReal Real Classical

namespace MoT.S03F2

open MoT.S03F1

theorem hWin_star {z : ℂ} (hz : z ∈ hWin) : 0 < z.im := hz

/-- the even test is supported in the support and its reflection -/
theorem even_supp {φ : HTest} {z : ℂ} (hz : z ∈ tsupport (evenTest (⊤ : Window) φ)) :
    z ∈ tsupport φ ∨ star z ∈ tsupport φ := by
  have hc : IsClosed (tsupport φ ∪ star ⁻¹' tsupport φ) :=
    (isClosed_tsupport φ).union ((isClosed_tsupport φ).preimage continuous_star)
  refine closure_minimal (fun w hw => ?_) hc hz
  by_contra h
  rw [mem_union, not_or] at h
  refine hw ?_
  rw [evenTest_apply, image_eq_zero_of_notMem_tsupport h.1, image_eq_zero_of_notMem_tsupport h.2]
  simp

/-- even part, restricted to the cell -/
def cf (C : Cell) (T : PlaneField) : Fld C.dom := restrictField C.dom (evenFld hWin T : HField)

/-- even part on `ℍ` -/
def ef (T : PlaneField) : HField := evenFld hWin T

theorem measurable_ef : Measurable ef := measurable_evenFld top_star le_top

theorem measurable_cf {C : Cell} (hC : C.Fits hWin) : Measurable (cf C) :=
  (Lib.N2_3R.measurable_restrictField (dom_le_half hC)).comp measurable_ef

theorem indep_even {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {ι : Type} (C : ι → Cell)
    (hC : ∀ i, (C i).Fits hWin) {Y : ι → Ω → PlaneField} (hi : iIndepFun Y μ) :
    iIndepFun (fun i ω => cf (C i) (Y i ω)) μ :=
  iIndepFun.comp hi (fun i => cf (C i)) fun i => measurable_cf (hC i)

theorem indep_even' {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {ι : Type} (C : ι → Cell)
    (hC : ∀ i, (C i).Fits hWin) {Y : ι → Ω → PlaneField} {S : Ω → PlaneField}
    (hR : IndepFun (fun ω i => Y i ω) S μ) :
    IndepFun (fun ω i => cf (C i) (Y i ω)) (fun ω => ef (S ω)) μ := by
  have h1 : Measurable fun (y : ι → PlaneField) i => cf (C i) (y i) :=
    measurable_pi_iff.2 fun i => (measurable_cf (hC i)).comp (measurable_pi_apply i)
  exact IndepFun.comp hR h1 measurable_ef

/-- the splitting of the even part, on the space of the plane field -/
theorem split_even {τ : Measure ℂ} (hτ : IsPin ⊤ τ) {μ : Measure PlaneField}
    (hG : IsGauss ⊤ (pinKer kerC τ) μ id) {ι : Type} [Fintype ι] (C : ι → Cell)
    (hC : ∀ i, (C i).Fits hWin) (hd : Pairwise fun i j => Disjoint (points (C i).dom) (points (C j).dom))
    (h0 : ∀ i, τ ((C i).dbl : Set ℂ) = 0) :
    ∃ (Z : ∀ i, PlaneField → Fld (C i).dom) (R : PlaneField → HField),
      Splits μ (evenFld hWin : PlaneField → HField) C Z R := by
  have := hG.prob
  have hdd : Pairwise fun i j => Disjoint ((C i).dbl : Set ℂ) ((C j).dbl) := fun i j hij =>
    dbl_disjoint (hC i) (hC j) (hd hij)
  obtain ⟨Y, hY, hi, hR⟩ := exists_parts hτ measurable_id hG (V := fun i => (C i).dbl)
    (fun i => dbl_bdd _) h0 hdd
  have k1 := indep_even C hC hi
  have k2 := indep_even' C hC hR
  have hRm : Measurable fun ω : PlaneField => id ω - ∑ i, Y i ω :=
    Lib.N2_3R.measurable_fld_iff.2 fun φ => by
      simp only [rest_apply]
      exact (measurable_eval φ).sub
        (Finset.measurable_sum _ fun i _ => (measurable_eval φ).comp (hY i).meas)
  have hread := fun i => read_even hτ measurable_id hG (fun z hz => dbl_star hz) (dbl_bdd (C i)) (hY i)
  choose Φ hΦ hΦY using hread
  refine ⟨fun i ω => cf (C i) (Y i ω), fun ω => ef (id ω - ∑ i, Y i ω), fun i => loc_cell (hC i) (hY i), k1, k2,
    measurable_ef.comp hRm,
    fun i => Eventually.of_forall fun ω => ?_, fun i => ?_, Eventually.of_forall fun ω φ hφ => ?_,
    fun i => ⟨fun H => restrictField (C i).dom (Φ i H),
      (Lib.N2_3R.measurable_restrictField (dom_le_half (hC i))).comp (hΦ i), ?_⟩,
    ⟨fun H => H - ∑ i, Φ i H, ?_, ?_⟩⟩
  · refine DFunLike.ext _ _ fun φ => ?_
    change restrictField (C i).dom (evenFld hWin ω) φ =
      restrictField (C i).dom (evenFld hWin (Y i ω)) φ +
        restrictField (C i).dom (evenFld hWin (id ω - ∑ j, Y j ω)) φ
    rw [cell_eval (hC i), cell_eval (hC i), cell_eval (hC i),
      parts_inside hdd hY i ω (dT_supp φ)]
    change _ = _ + (ω _ - Y i ω _)
    ring
  · filter_upwards [(hY i).harm] with ω ⟨g, hg, hgφ⟩
    refine harm_cell hg (hC i) fun φ => ?_
    rw [parts_inside hdd hY i ω (φ := LQGMetric.GM.testIncl _ ⊤ φ)
      (by rw [LQGMetric.GM.coe_testIncl le_top]; exact φ.tsupport_subset)]
    exact hgφ φ
  · change _ = (evenFld hWin (id ω - ∑ i, Y i ω) : HField) φ
    rw [even_eval, even_eval, rest_apply, Finset.sum_eq_zero fun i _ => ?_, sub_zero]
    · rfl
    refine (hY i).off ω _ (Set.disjoint_left.2 fun z hz hz' => ?_)
    have key : ∀ w ∈ tsupport φ, w ∈ closure ((C i).dbl : Set ℂ) → False := fun w hw hw' =>
      Set.disjoint_left.1 (hφ i) hw (closure_dbl (hC i) (φ.tsupport_subset hw) hw')
    rcases even_supp hz with h | h
    · exact key z h hz'
    · refine key _ h ?_
      have h1 : MapsTo (star : ℂ → ℂ) ((C i).dbl : Set ℂ) ((C i).dbl) := fun w hw => dbl_star hw
      exact h1.closure continuous_star hz'
  · filter_upwards [hΦY i] with ω hω
    exact congrArg (restrictField (C i).dom) hω
  · refine Lib.N2_3R.measurable_fld_iff.2 fun φ => ?_
    have e : (fun H : HField => (H - ∑ i, Φ i H) φ) = fun H => H φ - ∑ i, Φ i H φ :=
      funext fun H => by
        change H φ - (∑ i, Φ i H) φ = _
        rw [sum_apply]
    rw [e]
    exact (measurable_eval φ).sub
      (Finset.measurable_sum _ fun i _ => (measurable_eval φ).comp (hΦ i))
  · filter_upwards [ae_all_iff.2 hΦY] with ω hω
    refine DFunLike.ext _ _ fun φ => ?_
    change (evenFld hWin (id ω - ∑ i, Y i ω) : HField) φ = (evenFld hWin ω : HField) φ - (∑ i, Φ i (evenFld hWin ω)) φ
    rw [sum_apply, even_eval, rest_apply, even_eval]
    refine congrArg₂ _ rfl (Finset.sum_congr rfl fun i _ => ?_)
    rw [← even_eval, hω i]; rfl

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {U : Window} {K : ℂ → ℂ → ℝ}

theorem split_aux (hM : Flat U K) {σ : Measure ℂ} (hσ : IsPin U σ) {h : Ω → Fld U}
    (hh : IsGauss U (pinKer K σ) P h) {ι : Type} [Finite ι] (C : ι → Cell) (hC : ∀ i, (C i).Fits U)
    (hd : Pairwise fun i j => Disjoint (points (C i).dom) (points (C j).dom))
    (h0 : ∀ i, σ (points (C i).full) = 0) :
    ∃ (Z : ∀ i, Ω → Fld (C i).dom) (R : Ω → Fld U), Splits P h C Z R := by
  obtain ⟨_⟩ := nonempty_fintype ι
  have := hh.prob
  cases hM with
  | plane =>
    obtain ⟨Z, R, H⟩ := split_plane hσ (isGauss_id.2 ((isGauss_iff_law hh.meas).1 hh)) C hC hd h0
    exact H.lift hh.meas
  | half =>
    have hτ := symPin_pin hσ
    have hG : IsGauss ⊤ (pinKer kerC (symPin σ)) (gaussField ⊤ (pinKer kerC (symPin σ))) id :=
      isGauss_id.2 (isGaussField_pin_aux .plane hτ)
    obtain ⟨Z, R, H⟩ := split_even hτ hG C hC hd fun i => dbl_null hσ (hC i) (h0 i)
    have hE := hG.even top_star (V := hWin) le_top (ker_pin hτ) (pinKer_sym_star hσ)
    rw [pinKer_sym hσ] at hE
    have := hG.prob
    have : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn _
    obtain ⟨Φ, Ψ, H'⟩ := H.law (measurable_evenFld top_star le_top)
    have e : P.map h = (gaussField ⊤ (pinKer kerC (symPin σ))).map (evenFld hWin) :=
      hh.map_eq.trans hE.map_eq.symm
    rw [← e] at H'
    exact H'.lift hh.meas

end MoT.S03F2
