import IGBlueprint.Lib.PrintedP8aItem4b
import IGBlueprint.Lib.PrintedP8aCond
import IGBlueprint.Lib.PrintedP8aLineEnds
import IGBlueprint.Lib.N25_5BankProbe
import LQGMetric.Field.MarkovAsmA
import LQGMetric.Field.HarmLocA
import QuantumZipper.Proofs.GFF.K3.HalfDiscTV

/-!
# The record which determines the union mean off two flow lines

A measurable set of records `(the two lines, a field)` which contains the lines with the union mean and whose fields
agree off the lines: the field is harmonic there, grows at most logarithmically, and has near each line the boundary
values of the mean given that line.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open InteractingSLE InteractingSLE.LocalSets
open SupercriticalConformalCovariance (IsConformalBijection)
open QuantumZipper renaming H → uhp
open scoped NNReal ENNReal Real Classical Laplacian

namespace IGBlueprint.PrintedIV

open IGBlueprint.PrintedIV.Record
open IGBlueprint.Lib.N25_5BankProbe (meanTest tsupport_meanTest integral_meanTest)
open LQGMetric.MarkovAsm (lapV)

/-- The bump test function on a rational disc, or `0` if the disc leaves the half plane. -/
def bumpTest (i : Disc) : HTest :=
  if h : closedBall (ctr i) (rad i) ⊆ points hWin then meanTest (ctr i) (rad_pos i) h else 0

theorem tsupport_bumpTest (i : Disc) : tsupport (bumpTest i) ⊆ closedBall (ctr i) (rad i) := by
  unfold bumpTest
  split_ifs with h
  · exact tsupport_meanTest _ _ _
  · have : tsupport ((0 : HTest) : ℂ → ℝ) = ∅ := by
      rw [tsupport_eq_empty_iff]
      rfl
    rw [this]
    exact empty_subset _

theorem integral_bumpTest {D : Set ℂ} (hDo : IsOpen D) (hDH : D ⊆ uhp) {v : ℂ → ℝ}
    (hv : InnerProductSpace.HarmonicOnNhd v D) (i : Disc) (hi : closedBall (ctr i) (rad i) ⊆ D) :
    ∫ z, v z * bumpTest i z = v (ctr i) := by
  have hH : closedBall (ctr i) (rad i) ⊆ points hWin := hi.trans hDH
  have hV : closedBall (ctr i) (rad i) ⊆ points (⟨D, hDo⟩ : Window) := hi
  have e : (⇑(bumpTest i) : ℂ → ℝ) = ⇑(meanTest (V := ⟨D, hDo⟩) (ctr i) (rad_pos i) hV) := by
    rw [bumpTest, dif_pos hH]
    rfl
  rw [e]
  exact integral_meanTest (V := ⟨D, hDo⟩) hv (ctr i) (rad_pos i) hV

/-- A field which is harmonic on an open set vanishes on the Laplacians of the tests there. -/
theorem apply_lapV_eq_zero {D : Set ℂ} (hDo : IsOpen D) (c : HField) (v : ℂ → ℝ)
    (hv : InnerProductSpace.HarmonicOnNhd v D) (hrep : ∀ φ : HTest, tsupport φ ⊆ D → c φ = ∫ z, v z * φ z)
    (ψ : HTest) (hψ : tsupport ψ ⊆ D) : c (lapV hWin ψ) = 0 := by
  have hsupp : tsupport (lapV hWin ψ) ⊆ tsupport ψ := by
    refine closure_minimal (fun x hx => ?_) (isClosed_tsupport _)
    by_contra h
    apply hx
    rw [LQGMetric.MarkovAsm.lapV_apply, QuantumZipper.K3.laplacian_eq_zero_of_notMem_tsupport h, mul_zero]
  rw [hrep _ (hsupp.trans hψ)]
  have e : (fun z => v z * lapV hWin ψ z) = fun z => -(2 * Real.pi)⁻¹ * (v z * Δ (⇑ψ) z) := by
    funext z
    rw [LQGMetric.MarkovAsm.lapV_apply]
    ring
  rw [e, integral_const_mul, LQGMetric.HarmLoc.integral_mul_laplacian_of_harmonic hDo hv
    (ψ.contDiff.of_le (by simp)) ψ.hasCompactSupport hψ, mul_zero]

/-- The inclusion of the test functions of a smaller window. -/
def monoH (W : Window) : LQGMetric.TestOn W →L[ℝ] HTest :=
  TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := W) (Ω₂ := hWin)

theorem coe_monoH (W : Window) (hW : W ≤ hWin) (φ : LQGMetric.TestOn W) : ⇑(monoH W φ) = ⇑φ := by
  simp [monoH, TestFunction.monoCLM_apply, hW]

/-- **Weyl's lemma** for a field on the half plane, on an open subset. -/
theorem exists_harmonic_of_lapV {D : Set ℂ} (hDo : IsOpen D) (hDH : D ⊆ uhp) (d : HField)
    (hd : ∀ φ : HTest, tsupport φ ⊆ D → d (lapV hWin φ) = 0) :
    ∃ w : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd w D ∧
      ∀ φ : HTest, tsupport φ ⊆ D → d φ = ∫ z, w z * φ z := by
  set W : Window := ⟨D, hDo⟩ with hW
  have hWH : W ≤ hWin := hDH
  have hT : ∀ f : LQGMetric.MarkovZB.zsSub (W : Set ℂ),
      (d.comp (monoH W)) (LQGMetric.MarkovHarm.cmTestOn f) = 0 := by
    intro f
    rw [← LQGMetric.MarkovAsm.toZs_ofZs f, LQGMetric.MarkovAsm.cmTestOn_toZs]
    set ψ := LQGMetric.MarkovAsm.ofZs f
    have e : monoH W (lapV W ψ) = lapV hWin (monoH W ψ) := by
      ext x
      rw [coe_monoH W hWH, LQGMetric.MarkovAsm.lapV_apply, LQGMetric.MarkovAsm.lapV_apply, coe_monoH W hWH]
    show d (monoH W (lapV W ψ)) = 0
    rw [e]
    refine hd _ ?_
    rw [coe_monoH W hWH]
    exact ψ.tsupport_subset
  obtain ⟨w, hw, h⟩ := LQGMetric.MarkovWeyl3.exists_harmonic_of_laplacian_eq_zero (d.comp (monoH W)) hT
  refine ⟨w, hw, fun φ hφ => ?_⟩
  let φW : LQGMetric.TestOn W := ⟨φ, φ.contDiff, φ.hasCompactSupport, hφ⟩
  have e : monoH W φW = φ := by
    ext x
    rw [coe_monoH W hWH]
    rfl
  calc d φ = d (monoH W φW) := by rw [e]
    _ = ∫ z, w z * φW z := h φW
    _ = ∫ z, w z * φ z := rfl

/-- The logarithmic growth bound. -/
def growth (D : Set ℂ) (z : ℂ) : ℝ := 1 + Real.log (1 + ‖z‖) + Real.log (1 + (infDist z Dᶜ)⁻¹)

theorem growth_nonneg (D : Set ℂ) (z : ℂ) : 0 ≤ growth D z := by
  refine add_nonneg (add_nonneg zero_le_one (Real.log_nonneg ?_)) (Real.log_nonneg ?_)
  · linarith [norm_nonneg z]
  · linarith [inv_nonneg.2 (infDist_nonneg : 0 ≤ infDist z Dᶜ)]

theorem zero_notMem_uhp : (0 : ℂ) ∉ uhp := fun h => by
  have : (0 : ℝ) < (0 : ℂ).im := h
  simp at this

theorem isOpen_off_two {A B : Set ℂ} (hA : IsOpen (uhp \ A)) (hB : IsOpen (uhp \ B)) : IsOpen (uhp \ (A ∪ B)) := by
  rw [show uhp \ (A ∪ B) = (uhp \ A) ∩ (uhp \ B) by
    ext z; simp only [Set.mem_sdiff, mem_union, mem_inter_iff, not_or]; tauto]
  exact hA.inter hB

/-- The countably many conditions on a record. -/
structure Rec (A B : Set ℂ) (c : HField) {J : Type} (L : J → Set ℂ) (ψ : J → HTest) (uA uB : Disc → ℝ) : Prop where
  lap : ∀ j, Disjoint (L j) (A ∪ B) → c (lapV hWin (ψ j)) = 0
  grow : ∃ K : ℕ, ∀ i, DiscIn A B i → |c (bumpTest i)| ≤ K * growth (uhp \ (A ∪ B)) (ctr i)
  left : Vanish A B fun i => c (bumpTest i) - uA i
  right : Vanish B A fun i => c (bumpTest i) - uB i

section Measurable

variable {α : Type*} [MeasurableSpace α] {A B : α → Set ℂ}
  (hA : Measurable[_, hittingSigma] A) (hB : Measurable[_, hittingSigma] B)

include hA hB

theorem measurable_infDist_off (z : ℂ) : Measurable fun a => infDist z (uhp \ (A a ∪ B a))ᶜ := by
  have hH : IsOpen uhp := QuantumZipper.isOpen_H
  refine measurable_of_Iio fun t => ?_
  have hne : ∀ a, ((uhp \ (A a ∪ B a))ᶜ).Nonempty := fun a => ⟨0, fun h => zero_notMem_uhp h.1⟩
  have e : (fun a => infDist z (uhp \ (A a ∪ B a))ᶜ) ⁻¹' Iio t = {_a | ∃ y, y ∉ uhp ∧ dist z y < t} ∪
      ({a | Meets (A a) (ball z t ∩ uhp)} ∪ {a | Meets (B a) (ball z t ∩ uhp)}) := by
    ext a
    rw [mem_preimage, mem_Iio, infDist_lt_iff (hne a)]
    constructor
    · rintro ⟨y, hy, hd⟩
      by_cases hyH : y ∈ uhp
      · have : y ∈ A a ∪ B a := by_contra fun h => hy ⟨hyH, h⟩
        rcases this with h | h
        · exact Or.inr (Or.inl ⟨y, h, mem_ball'.2 hd, hyH⟩)
        · exact Or.inr (Or.inr ⟨y, h, mem_ball'.2 hd, hyH⟩)
      · exact Or.inl ⟨y, hyH, hd⟩
    · rintro (⟨y, hy, hd⟩ | ⟨y, h, hb, -⟩ | ⟨y, h, hb, -⟩)
      · exact ⟨y, fun h => hy h.1, hd⟩
      · exact ⟨y, fun h' => h'.2 (Or.inl h), mem_ball'.1 hb⟩
      · exact ⟨y, fun h' => h'.2 (Or.inr h), mem_ball'.1 hb⟩
  rw [e]
  exact (MeasurableSet.const _).union ((measurableSet_meets hA (isOpen_ball.inter hH) inter_subset_right).union
    (measurableSet_meets hB (isOpen_ball.inter hH) inter_subset_right))

theorem measurableSet_rec (hAH : ∀ a, A a ⊆ uhp) (hBH : ∀ a, B a ⊆ uhp) (hAo : ∀ a, IsOpen (uhp \ A a))
    (hBo : ∀ a, IsOpen (uhp \ B a)) {J : Type} [Countable J] (L : J → Set ℂ) (hLc : ∀ j, IsCompact (L j))
    (hLH : ∀ j, L j ⊆ uhp) (ψ : J → HTest) (c : α → HField) (hc : ∀ φ : HTest, Measurable fun a => c a φ)
    (uA uB : α → Disc → ℝ) (huA : ∀ i, Measurable fun a => uA a i) (huB : ∀ i, Measurable fun a => uB a i) :
    MeasurableSet {a | Rec (A a) (B a) (c a) L ψ (uA a) (uB a)} := by
  have hdis : ∀ j, MeasurableSet {a | Disjoint (L j) (A a ∪ B a)} := by
    intro j
    have e : {a | Disjoint (L j) (A a ∪ B a)} = (fun a => A a ∪ B a) ⁻¹' {S | Disjoint (L j) (relClosureH S)} := by
      ext a
      show _ ↔ Disjoint (L j) (relClosureH (A a ∪ B a))
      rw [relClosureH_eq (union_subset (hAH a) (hBH a)) (isOpen_off_two (hAo a) (hBo a))]
      rfl
    rw [e]
    exact (measurable_union_hitting hA hB) (measurableSet_disjoint_relClosureH (hLc j) (hLH j))
  have hg : ∀ i : Disc, Measurable fun a => growth (uhp \ (A a ∪ B a)) (ctr i) := fun i =>
    measurable_const.add (Real.measurable_log.comp
      (measurable_const.add (measurable_infDist_off hA hB (ctr i)).inv))
  have e : {a | Rec (A a) (B a) (c a) L ψ (uA a) (uB a)} =
      (⋂ j, {a | Disjoint (L j) (A a ∪ B a)}ᶜ ∪ {a | c a (lapV hWin (ψ j)) = 0}) ∩
      (⋃ K : ℕ, ⋂ i, {a | DiscIn (A a) (B a) i}ᶜ ∪
        {a | |c a (bumpTest i)| ≤ K * growth (uhp \ (A a ∪ B a)) (ctr i)}) ∩
      {a | Vanish (A a) (B a) fun i => c a (bumpTest i) - uA a i} ∩
      {a | Vanish (B a) (A a) fun i => c a (bumpTest i) - uB a i} := by
    ext a
    simp only [mem_inter_iff, mem_iInter, mem_union, mem_compl_iff, mem_iUnion, mem_setOf_eq,
      ← imp_iff_not_or]
    exact ⟨fun h => ⟨⟨⟨h.lap, h.grow⟩, h.left⟩, h.right⟩, fun h => ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩⟩
  rw [e]
  refine (((MeasurableSet.iInter fun j => ?_).inter (MeasurableSet.iUnion fun K =>
    MeasurableSet.iInter fun i => ?_)).inter ?_).inter ?_
  · exact (hdis j).compl.union (hc _ (measurableSet_singleton 0))
  · exact (measurableSet_discIn hA hB i).compl.union
      (measurableSet_le (hc (bumpTest i)).abs (measurable_const.mul (hg i)))
  · exact measurableSet_vanish hA hB _ fun i => (hc (bumpTest i)).sub (huA i)
  · exact measurableSet_vanish hB hA _ fun i => (hc (bumpTest i)).sub (huB i)

end Measurable

/-- The means of the field satisfy the conditions. -/
theorem rec_of_means {A B : Set ℂ} (hAo : IsOpen (uhp \ A)) (hBo : IsOpen (uhp \ B)) (hAH : A ⊆ uhp)
    (hBH : B ⊆ uhp) {J : Type} (L : J → Set ℂ) (ψ : J → HTest) (hψL : ∀ j, tsupport (ψ j) ⊆ L j)
    (hLH : ∀ j, L j ⊆ uhp) (c : HField) (v : ℂ → ℝ) (hv : InnerProductSpace.HarmonicOnNhd v (uhp \ (A ∪ B)))
    (hrep : ∀ φ : HTest, tsupport φ ⊆ uhp \ (A ∪ B) → c φ = ∫ z, v z * φ z)
    (hgr : ∃ K : ℝ, ∀ z ∈ uhp \ (A ∪ B),
      |v z| ≤ K * (1 + Real.log (1 + ‖z‖) + Real.log (1 + 1 / infDist z (uhp \ (A ∪ B))ᶜ)))
    (uA : Disc → ℝ) (vA : ℂ → ℝ) (huA : ∀ i, closedBall (ctr i) (rad i) ⊆ uhp \ (A ∪ B) → uA i = vA (ctr i))
    (hzA : ∀ z₀ ∈ uhp \ (A ∪ B),
      BoundaryZero A B (connectedComponentIn (uhp \ (A ∪ B)) z₀) (fun z => v z - vA z))
    (uB : Disc → ℝ) (vB : ℂ → ℝ) (huB : ∀ i, closedBall (ctr i) (rad i) ⊆ uhp \ (A ∪ B) → uB i = vB (ctr i))
    (hzB : ∀ z₀ ∈ uhp \ (A ∪ B),
      BoundaryZero B A (connectedComponentIn (uhp \ (A ∪ B)) z₀) (fun z => v z - vB z)) :
    Rec A B c L ψ uA uB := by
  have hDo : IsOpen (uhp \ (A ∪ B)) := isOpen_off_two hAo hBo
  have hDH : uhp \ (A ∪ B) ⊆ uhp := sdiff_subset
  have hint : ∀ i, closedBall (ctr i) (rad i) ⊆ uhp \ (A ∪ B) → c (bumpTest i) = v (ctr i) := fun i hi => by
    rw [hrep _ ((tsupport_bumpTest i).trans hi), integral_bumpTest hDo hDH hv i hi]
  refine ⟨fun j hdis => ?_, ?_, ?_, ?_⟩
  · exact apply_lapV_eq_zero hDo c v hv hrep (ψ j) fun x hx =>
      ⟨hLH j (hψL j hx), fun h => disjoint_left.1 hdis (hψL j hx) h⟩
  · obtain ⟨K, hK⟩ := hgr
    refine ⟨⌈K⌉₊, fun i hi => ?_⟩
    have hiD := (discIn_iff hDo i).1 hi
    rw [hint i hiD]
    refine (hK (ctr i) (hiD (mem_closedBall_self (rad_pos i).le))).trans ?_
    rw [one_div]
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil K) (growth_nonneg _ _)
  · refine vanish_of_boundaryZero hAo hBo hAH hBH (fun z => v z - vA z) _ (fun i hi => ?_) hzA
    rw [hint i hi, huA i hi]
  · refine vanish_of_boundaryZero hBo hAo hBH hAH (fun z => v z - vB z) _ (fun i hi => ?_) (fun z₀ hz₀ => ?_)
    · rw [union_comm] at hi
      rw [hint i hi, huB i hi]
    · rw [union_comm] at hz₀ ⊢
      exact hzB z₀ hz₀

/-- The boundary points of every component off the two sets are of the kind which the uniqueness argument needs. -/
def AllEnds (A B : Set ℂ) : Prop :=
  ∀ z₀ ∈ uhp \ (A ∪ B), ∃ f : ℂ → ℂ, IsConformalBijection f (ball 0 1) (connectedComponentIn (uhp \ (A ∪ B)) z₀) ∧
    ∃ E : Set ℂ, E.Finite ∧ ∀ q ∈ sphere (0 : ℂ) 1, q ∉ E → ∃ p : ℂ, Tendsto f (𝓝[ball 0 1] q) (𝓝 p) ∧
      ((p ∈ B ∪ {z : ℂ | z.im = 0} ∧
          ∃ r > 0, A ∩ closure (connectedComponentIn (uhp \ (A ∪ B)) z₀) ∩ ball p r ⊆ B) ∨
        (p ∈ A ∪ {z : ℂ | z.im = 0} ∧
          ∃ r > 0, B ∩ closure (connectedComponentIn (uhp \ (A ∪ B)) z₀) ∩ ball p r ⊆ A))

/-- Two records over the same sets agree off the sets. -/
theorem record_unique {A B : Set ℂ} (hAo : IsOpen (uhp \ A)) (hBo : IsOpen (uhp \ B)) (hAH : A ⊆ uhp)
    (hBH : B ⊆ uhp) (hends : AllEnds A B) {J : Type} (L : J → Set ℂ) (ψ : J → HTest) (uA uB : Disc → ℝ)
    (c c' : HField) (hc : Rec A B c L ψ uA uB) (hc' : Rec A B c' L ψ uA uB)
    (hlap : ∀ φ : HTest, Disjoint (tsupport φ) (A ∪ B) → c (lapV hWin φ) = c' (lapV hWin φ)) :
    ∀ φ : HTest, Disjoint (tsupport φ) (A ∪ B) → c φ = c' φ := by
  set D := uhp \ (A ∪ B) with hD
  have hDo : IsOpen D := isOpen_off_two hAo hBo
  have hDH : D ⊆ uhp := sdiff_subset
  have h0 : (0 : ℂ) ∈ Dᶜ := fun h => zero_notMem_uhp h.1
  have hsub : ∀ φ : HTest, tsupport φ ⊆ D → Disjoint (tsupport φ) (A ∪ B) := fun φ h =>
    disjoint_left.2 fun x hx hab => (h hx).2 hab
  have edd : ∀ φ : HTest, (c - c') φ = c φ - c' φ := fun _ => rfl
  obtain ⟨w, hw, hrep⟩ := exists_harmonic_of_lapV hDo hDH (c - c') (fun φ h => by
    rw [edd, hlap φ (hsub φ h), sub_self])
  have hval : ∀ i, closedBall (ctr i) (rad i) ⊆ D → w (ctr i) = c (bumpTest i) - c' (bumpTest i) := by
    intro i hi
    have h1 := hrep (bumpTest i) ((tsupport_bumpTest i).trans hi)
    rw [integral_bumpTest hDo hDH hw i hi, edd] at h1
    exact h1.symm
  have hpos : ∀ z ∈ D, 0 < infDist z Dᶜ := fun z hz =>
    (hDo.isClosed_compl.notMem_iff_infDist_pos ⟨0, h0⟩).1 (fun h => h hz)
  have hwc : ContinuousOn w D := fun z hz => (hw z hz).1.continuousAt.continuousWithinAt
  have hGc : ContinuousOn (growth D) D := by
    refine (continuousOn_const.add ?_).add ?_
    · exact (continuousOn_const.add continuous_norm.continuousOn).log fun z _ =>
        (by positivity : (0 : ℝ) < 1 + ‖z‖).ne'
    · refine (continuousOn_const.add ((continuous_infDist_pt _).continuousOn.inv₀ fun z hz =>
        (hpos z hz).ne')).log fun z hz => ?_
      have := hpos z hz
      exact (by positivity : (0 : ℝ) < 1 + (infDist z Dᶜ)⁻¹).ne'
  obtain ⟨K, hK⟩ := hc.grow
  obtain ⟨K', hK'⟩ := hc'.grow
  have hgrowth : ∀ z ∈ D, |w z| ≤ ((K : ℝ) + K') * growth D z := by
    intro z hz
    by_contra hlt
    rw [not_le] at hlt
    have h1 : ∀ᶠ y in 𝓝 z, ((K : ℝ) + K') * growth D y < |w y| :=
      (continuousAt_const.mul (hGc.continuousAt (hDo.mem_nhds hz))).eventually_lt
        (hwc.continuousAt (hDo.mem_nhds hz)).abs hlt
    obtain ⟨W, hW, hWo, hzW⟩ := _root_.mem_nhds_iff.1 (Filter.inter_mem h1 (hDo.mem_nhds hz))
    obtain ⟨i, -, hi⟩ := exists_disc hWo hzW
    have hiD : closedBall (ctr i) (rad i) ⊆ D := fun y hy => (hW (hi hy)).2
    have h2 : ((K : ℝ) + K') * growth D (ctr i) < |w (ctr i)| := (hW (hi (mem_closedBall_self (rad_pos i).le))).1
    have h3 := hK i ((discIn_iff hDo i).2 hiD)
    have h4 := hK' i ((discIn_iff hDo i).2 hiD)
    have h5 := abs_sub (c (bumpTest i)) (c' (bumpTest i))
    rw [← hval i hiD] at h5
    rw [add_mul] at h2
    linarith
  have hvA : ∀ (e : Disc → ℝ) (i : Disc), closedBall (ctr i) (rad i) ⊆ D →
      |w (ctr i)| ≤ |c (bumpTest i) - e i| + |c' (bumpTest i) - e i| := by
    intro e i hi
    rw [hval i hi]
    have := abs_sub (c (bumpTest i) - e i) (c' (bumpTest i) - e i)
    rwa [sub_sub_sub_cancel_right] at this
  have hBZ : ∀ z₀ ∈ D, BoundaryZero A B (connectedComponentIn D z₀) w := fun z₀ hz₀ =>
    boundaryZero_of_vanish hAo hBo hAH w hwc _ _ (hvA uA) hc.left hc'.left hz₀
  have hBZ' : ∀ z₀ ∈ D, BoundaryZero B A (connectedComponentIn D z₀) w := by
    intro z₀ hz₀
    have e : uhp \ (B ∪ A) = D := by rw [union_comm]
    have := boundaryZero_of_vanish hBo hAo hBH w (by rw [e]; exact hwc) _ _
      (fun i hi => hvA uB i (by rwa [e] at hi)) hc.right hc'.right (z₀ := z₀) (by rw [e]; exact hz₀)
    rwa [e] at this
  have hzero : ∀ z₀ ∈ D, w z₀ = 0 := by
    intro z₀ hz₀
    obtain ⟨f, hf, E, hE, h⟩ := hends z₀ hz₀
    have hVD : connectedComponentIn D z₀ ⊆ D := connectedComponentIn_subset _ _
    have hVo : IsOpen (connectedComponentIn D z₀) := hDo.connectedComponentIn
    refine harmonic_zero_of_ends A B (connectedComponentIn D z₀) hVo hVD f hf E hE h w
      (fun x hx => hw x (hVD hx)) ((K : ℝ) + K') (fun z hz => ?_) (hBZ z₀ hz₀) (hBZ' z₀ hz₀)
      (mem_connectedComponentIn hz₀)
    refine (hgrowth z (hVD hz)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hVc : ((connectedComponentIn D z₀)ᶜ).Nonempty := ⟨0, fun h' => h0 (hVD h')⟩
    have h1 : 0 < infDist z (connectedComponentIn D z₀)ᶜ :=
      (hVo.isClosed_compl.notMem_iff_infDist_pos hVc).1 (fun h' => h' hz)
    have h2 : infDist z (connectedComponentIn D z₀)ᶜ ≤ infDist z Dᶜ :=
      infDist_le_infDist_of_subset (compl_subset_compl.2 hVD) ⟨0, h0⟩
    exact add_le_add le_rfl (Real.log_le_log (add_pos_of_pos_of_nonneg one_pos (inv_nonneg.2 infDist_nonneg))
      (add_le_add le_rfl (inv_anti₀ h1 h2)))
  intro φ hφ
  have hφD : tsupport φ ⊆ D := fun x hx => ⟨φ.tsupport_subset hx, fun h => disjoint_left.1 hφ hx h⟩
  have h1 := hrep φ hφD
  have h2 : ∫ z, w z * φ z = 0 := by
    refine integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ tsupport φ
    · have := hzero z (hφD hz)
      simp [this]
    · simp [image_eq_zero_of_notMem_tsupport hz]
  rw [h2, edd] at h1
  exact sub_eq_zero.1 h1

/-- The conformal map from the disc onto a component of the complement of a set which is joined to the lower half
plane. -/
theorem riemann_map_off {A : Set ℂ} (hAo : IsOpen (uhp \ A)) (hpc : IsPreconnected (lowerUnion A)) {z₀ : ℂ}
    (hz₀ : z₀ ∈ uhp \ A) :
    ∃ f : ℂ → ℂ, IsConformalBijection f (ball 0 1) (connectedComponentIn (uhp \ A) z₀) := by
  have hunb : ∀ w ∈ lowerUnion A, ¬ Bornology.IsBounded (connectedComponentIn (lowerUnion A) w) := by
    intro w hw hbd
    have h1 : {w : ℂ | w.im ≤ 0} ⊆ connectedComponentIn (lowerUnion A) w :=
      (show {w : ℂ | w.im ≤ 0} ⊆ lowerUnion A from subset_union_right).trans
        (hpc.subset_connectedComponentIn hw Subset.rfl)
    obtain ⟨C, hC⟩ := (hbd.subset h1).exists_norm_le
    have h2 := hC ((|C| + 1 : ℝ) : ℂ) (by show (((|C| + 1 : ℝ)) : ℂ).im ≤ 0; rw [Complex.ofReal_im])
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h2
    linarith [le_abs_self C]
  have hsc := isSimplyConnected_connectedComponentIn_compl hAo hunb hz₀
  have hCo := hAo.connectedComponentIn (x := z₀)
  have hCc := isConnected_connectedComponentIn_iff.2 hz₀
  have hCne : connectedComponentIn (uhp \ A) z₀ ≠ univ := by
    intro hu
    exact zero_notMem_uhp (connectedComponentIn_subset _ _ (show (0 : ℂ) ∈ connectedComponentIn (uhp \ A) z₀ by
      rw [hu]; trivial)).1
  obtain ⟨f, hf, -, -⟩ := InteractingSLE.exists_isConformalBijection_ball_onto hCo hCc hsc hCne
    (mem_connectedComponentIn hz₀)
  exact ⟨f, hf⟩

/-- Off finitely many points of the circle, the map onto a component off one set ends on the set or on the line. -/
def SideEnds (A : Set ℂ) : Prop :=
  ∀ z₀ ∈ uhp \ A, ∀ f : ℂ → ℂ, IsConformalBijection f (ball 0 1) (connectedComponentIn (uhp \ A) z₀) →
    ∃ E : Set ℂ, E.Finite ∧ ∀ q ∈ sphere (0 : ℂ) 1, q ∉ E →
      ∃ p : ℂ, Tendsto f (𝓝[ball 0 1] q) (𝓝 p) ∧ p ∈ A ∪ {z : ℂ | z.im = 0}

/-- A component off `A` which is a component off both sets has the ends of the second kind. -/
theorem side_case {A B : Set ℂ} (hBo : IsOpen (uhp \ B)) (hBH : B ⊆ uhp) (hA : SideEnds A) {z₀ : ℂ}
    (hz₀ : z₀ ∈ uhp \ (A ∪ B))
    (he : connectedComponentIn (uhp \ (A ∪ B)) z₀ = connectedComponentIn (uhp \ A) z₀)
    (f : ℂ → ℂ) (hf : IsConformalBijection f (ball 0 1) (connectedComponentIn (uhp \ (A ∪ B)) z₀))
    (hAo : IsOpen (uhp \ A)) :
    ∃ E : Set ℂ, E.Finite ∧ ∀ q ∈ sphere (0 : ℂ) 1, q ∉ E → ∃ p : ℂ, Tendsto f (𝓝[ball 0 1] q) (𝓝 p) ∧
      p ∈ A ∪ {z : ℂ | z.im = 0} ∧
        ∃ r > 0, B ∩ closure (connectedComponentIn (uhp \ (A ∪ B)) z₀) ∩ ball p r ⊆ A := by
  have hz₀A : z₀ ∈ uhp \ A := ⟨hz₀.1, fun h => hz₀.2 (Or.inl h)⟩
  have hcl : B ∩ closure (connectedComponentIn (uhp \ (A ∪ B)) z₀) ⊆ A := by
    rintro b ⟨hbB, hbV⟩
    by_contra hbA
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hAo b ⟨hBH hbB, hbA⟩
    obtain ⟨y, hyV, hy⟩ := Metric.mem_closure_iff.1 hbV ε hε
    rw [he] at hyV
    have hyb : y ∈ ball b ε := mem_ball'.2 hy
    have h1 : ball b ε ⊆ connectedComponentIn (uhp \ A) z₀ := by
      rw [connectedComponentIn_eq hyV]
      exact (convex_ball b ε).isPreconnected.subset_connectedComponentIn hyb hball
    have h2 : b ∈ connectedComponentIn (uhp \ (A ∪ B)) z₀ := he ▸ h1 (mem_ball_self hε)
    exact (connectedComponentIn_subset _ _ h2).2 (Or.inr hbB)
  obtain ⟨E, hE, h⟩ := hA z₀ hz₀A f (he ▸ hf)
  refine ⟨E, hE, fun q hq hqE => ?_⟩
  obtain ⟨p, hp, hpA⟩ := h q hq hqE
  exact ⟨p, hp, hpA, 1, one_pos, fun x hx => hcl hx.1⟩

theorem allEnds_of {A B : Set ℂ} (hAo : IsOpen (uhp \ A)) (hBo : IsOpen (uhp \ B)) (hAH : A ⊆ uhp)
    (hBH : B ⊆ uhp) (hpA : IsPreconnected (lowerUnion A)) (hpB : IsPreconnected (lowerUnion B))
    (hends : EndsBetween A B) (hA : SideEnds A) (hB : SideEnds B) : AllEnds A B := by
  intro z₀ hz₀
  have hz₀A : z₀ ∈ uhp \ A := ⟨hz₀.1, fun h => hz₀.2 (Or.inl h)⟩
  have hz₀B : z₀ ∈ uhp \ B := ⟨hz₀.1, fun h => hz₀.2 (Or.inr h)⟩
  by_cases h1 : connectedComponentIn (uhp \ (A ∪ B)) z₀ = connectedComponentIn (uhp \ A) z₀
  · obtain ⟨f, hf⟩ := riemann_map_off hAo hpA hz₀A
    have hf' : IsConformalBijection f (ball 0 1) (connectedComponentIn (uhp \ (A ∪ B)) z₀) := h1.symm ▸ hf
    obtain ⟨E, hE, h⟩ := side_case hBo hBH hA hz₀ h1 f hf' hAo
    refine ⟨f, hf', E, hE, fun q hq hqE => ?_⟩
    obtain ⟨p, hp, h2⟩ := h q hq hqE
    exact ⟨p, hp, Or.inr h2⟩
  by_cases h2 : connectedComponentIn (uhp \ (A ∪ B)) z₀ = connectedComponentIn (uhp \ B) z₀
  · obtain ⟨f, hf⟩ := riemann_map_off hBo hpB hz₀B
    have hf' : IsConformalBijection f (ball 0 1) (connectedComponentIn (uhp \ (A ∪ B)) z₀) := h2.symm ▸ hf
    have e : uhp \ (B ∪ A) = uhp \ (A ∪ B) := by rw [union_comm]
    have h := side_case hAo hAH hB (z₀ := z₀) (by rw [e]; exact hz₀) (by rw [e]; exact h2) f
      (by rw [e]; exact hf') hBo
    rw [e] at h
    obtain ⟨E, hE, h⟩ := h
    refine ⟨f, hf', E, hE, fun q hq hqE => ?_⟩
    obtain ⟨p, hp, h3⟩ := h q hq hqE
    exact ⟨p, hp, Or.inl h3⟩
  exact hends z₀ hz₀ h1 h2

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

theorem line_side_ends (P : Measure Ω) [IsProbabilityMeasure P]
    (k x θ : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (X : Ω → Curve) (hX : BoundaryLine k b x θ P h X) :
    ∀ᵐ ω ∂P, SideEnds ((X ω).finiteTrace ∩ uhp) := by
  obtain ⟨-, η, ζ, hfl, hXe⟩ := hX
  have htr := IGBlueprint.Lib.N5_2.ae_transient hk.1 (IGBlueprint.Lib.N5_2.word_ordered b k x θ) hfl
  have hs := InteractingSLE.Theorem14.SB.IsFlowLine.ae_seed_continuousOn hfl
  filter_upwards [IGBlueprint.PrintedIV.P8a.ae_line P k x θ hk.1 hk.2 b hb h hh η ζ hfl, htr, hs, hXe]
    with ω hl htr hs hXe z₀ hz₀ f hf
  have eX : (X ω).finiteTrace ∩ uhp = IGBlueprint.PrintedIV.P8a.trace (η ω) (ζ ω) ∩ uhp := by
    rw [hXe, IGBlueprint.Lib.N5_2.finiteTrace_completed (show IGBlueprint.Lib.N5_2.Regular (η ω) (ζ ω) from
      ⟨hs.2, htr⟩)]
    rfl
  have eD : uhp \ ((X ω).finiteTrace ∩ uhp) = uhp \ IGBlueprint.PrintedIV.P8a.trace (η ω) (ζ ω) := by
    rw [eX, sdiff_inter_self_eq_sdiff]
  rw [eD] at hz₀ hf
  obtain ⟨E, hE, h2⟩ := IGBlueprint.PrintedIV.line_ends hl hz₀ hf
  refine ⟨E, hE, fun q hq hqE => ?_⟩
  obtain ⟨p, hp, h3⟩ := h2 q hq hqE
  refine ⟨p, hp, ?_⟩
  have hp0 : 0 ≤ p.im := by
    haveI : (𝓝[ball (0 : ℂ) 1] q).NeBot := mem_closure_iff_nhdsWithin_neBot.1
      (by rw [closure_ball _ one_ne_zero]; exact sphere_subset_closedBall hq)
    refine ge_of_tendsto ((Complex.continuous_im.tendsto p).comp hp) (eventually_mem_nhdsWithin.mono fun w hw => ?_)
    exact le_of_lt (show (0 : ℝ) < (f w).im from (connectedComponentIn_subset _ _ (hf.2.mapsTo hw)).1)
  rcases h3 with h3 | h3
  · rcases hp0.eq_or_lt with h0 | h0
    · exact Or.inr h0.symm
    · rw [eX]
      exact Or.inl ⟨h3, h0⟩
  · exact Or.inr h3

/-- The trace of a line, in the half plane, is a measurable function of the line. -/
theorem measurable_one_trace : Measurable[_, hittingSigma] fun c : Curve => c.finiteTrace ∩ uhp := by
  have h2 : Measurable[hittingSigma, hittingSigma] fun S : Set ℂ => S ∩ uhp := by
    refine @measurable_generateFrom (Set ℂ) (Set ℂ) hittingSigma _ _ ?_
    rintro _ ⟨U, hU, hUH, rfl⟩
    have e : (fun S : Set ℂ => S ∩ uhp) ⁻¹' {A | (A ∩ U).Nonempty} = {A | (A ∩ U).Nonempty} := by
      ext S
      show ((S ∩ uhp) ∩ U).Nonempty ↔ (S ∩ U).Nonempty
      rw [inter_assoc, inter_eq_right.2 hUH]
    rw [e]
    exact MeasurableSpace.measurableSet_generateFrom ⟨U, hU, hUH, rfl⟩
  exact h2.comp IGBlueprint.Lib.N4_5M.measurable_finiteTrace

theorem isOpen_off_trace (c : Curve) : IsOpen (uhp \ (c.finiteTrace ∩ uhp)) := by
  rw [sdiff_inter_self_eq_sdiff]
  exact QuantumZipper.isOpen_H.sdiff (IGBlueprint.Lib.ChartChoice.isClosed_finiteTrace c)

/-- There is a measurable set of records `(the two lines, a field)` which contains the lines with the union mean, and
on which the lines determine the field on the tests which miss them. -/
theorem union_record (P : Measure Ω) [IsProbabilityMeasure P]
    (k x y θ φ : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (X Y : Ω → Curve) (hX : BoundaryLine k b x θ P h X) (hY : BoundaryLine k b y φ P h Y)
    (F : ℂ → ℝ) (hF : InteractingSLE.IsBoundedHarmonicExtension b.value b.changes F)
    (h₀ : Ω → HField) (hh₀ : LQGMetric.IsZeroBoundaryGFF upperHalfPlaneOpens h₀ P)
    (hsplit : ∀ ω (ψ : HTest), h ω ψ = h₀ ω ψ + ∫ z, F z * ψ z)
    (AX AY : Ω → Set ℂ)
    (hAX : Measurable[mΩ, hittingSigma] AX) (hAY : Measurable[mΩ, hittingSigma] AY)
    (hAXX : ∀ᵐ ω ∂P, AX ω = (X ω).finiteTrace ∩ QuantumZipper.H)
    (hAYY : ∀ᵐ ω ∂P, AY ω = (Y ω).finiteTrace ∩ QuantumZipper.H)
    (hends : ∀ᵐ ω ∂P, EndsBetween (AX ω) (AY ω))
    (g : Ω → HField) (hg : IsLocalSetMean (fun ω => AX ω ∪ AY ω) h₀ P g) :
    ∃ S : Set ((Curve × Curve) × HField), MeasurableSet S ∧ (∀ᵐ ω ∂P, ((X ω, Y ω), g ω) ∈ S) ∧
      ∀ᵐ ω ∂P, ∀ c c' : HField, ((X ω, Y ω), c) ∈ S → ((X ω, Y ω), c') ∈ S →
        ∀ ψ : HTest, Disjoint (tsupport ψ) (AX ω ∪ AY ω) → c ψ = c' ψ := by
  obtain ⟨J, hJ, L, ψ, hLc, hLH, hψL, hsep⟩ := exists_countable_tests
  haveI := hJ
  have lx := line_local P k x θ hk b hb h hh X hX F hF h₀ hh₀ hsplit AX hAX hAXX
  have ly := line_local P k y φ hk b hb h hh Y hY F hF h₀ hh₀ hsplit AY hAY hAYY
  obtain ⟨gX, hgX⟩ := InteractingSLE.LocalSets.IsLocalSet.exists_isLocalSetMean hh₀ hAX lx.1
  obtain ⟨gY, hgY⟩ := InteractingSLE.LocalSets.IsLocalSet.exists_isLocalSetMean hh₀ hAY ly.1
  have hx : ∀ i : Disc, ∃ Ψ : Curve → ℝ, Measurable Ψ ∧
      ∀ᵐ ω ∂P, Disjoint (tsupport (bumpTest i)) (AX ω) → gX ω (bumpTest i) = Ψ (X ω) := fun i =>
    line_off_readable P k x θ hk b hb h hh X hX F hF h₀ hh₀ hsplit AX hAX hAXX gX hgX (bumpTest i)
  have hy : ∀ i : Disc, ∃ Ψ : Curve → ℝ, Measurable Ψ ∧
      ∀ᵐ ω ∂P, Disjoint (tsupport (bumpTest i)) (AY ω) → gY ω (bumpTest i) = Ψ (Y ω) := fun i =>
    line_off_readable P k y φ hk b hb h hh Y hY F hF h₀ hh₀ hsplit AY hAY hAYY gY hgY (bumpTest i)
  choose Ψx hΨxm hΨx using hx
  choose Ψy hΨym hΨy using hy
  set S : Set ((Curve × Curve) × HField) := {q | Rec (q.1.1.finiteTrace ∩ uhp) (q.1.2.finiteTrace ∩ uhp) q.2 L ψ
    (fun i => Ψx i q.1.1) (fun i => Ψy i q.1.2)} with hSdef
  have hSm : MeasurableSet S :=
    measurableSet_rec (A := fun q : (Curve × Curve) × HField => q.1.1.finiteTrace ∩ uhp)
      (B := fun q : (Curve × Curve) × HField => q.1.2.finiteTrace ∩ uhp)
      (measurable_one_trace.comp (measurable_fst.comp measurable_fst))
      (measurable_one_trace.comp (measurable_snd.comp measurable_fst))
      (fun _ => inter_subset_right) (fun _ => inter_subset_right)
      (fun q => isOpen_off_trace q.1.1) (fun q => isOpen_off_trace q.1.2) L hLc hLH ψ (fun q => q.2)
      (fun φ' => (LQGMetric.measurable_distOn_apply φ').comp measurable_snd)
      (fun q i => Ψx i q.1.1) (fun q i => Ψy i q.1.2)
      (fun i => (hΨxm i).comp (measurable_fst.comp measurable_fst))
      (fun i => (hΨym i).comp (measurable_snd.comp measurable_fst))
  -- the union is a local set, and its mean grows at most logarithmically
  have hA : Measurable[mΩ, hittingSigma] fun ω => AX ω ∪ AY ω := measurable_union_hitting hAX hAY
  have hci : LQGMetric.CondIndepEv (MeasurableSpace.comap h₀ inferInstance)
      (MeasurableSpace.comap AX hittingSigma) (MeasurableSpace.comap AY hittingSigma) P :=
    InteractingSLE.Sec6.condIndepEv_of_le_aeSigma hh₀.measurable.comap_le hAY.comap_le
      (fun a ha => lx.2.1 a ha)
  have havU := InteractingSLE.LocalSets.IsLocalSet.isAvoidanceLocal_union hh₀.measurable hAX hAY hci lx.1 ly.1
  have hAcU : ∀ᵐ ω ∂P, AX ω ∪ AY ω ⊆ uhp ∧ IsOpen (uhp \ (AX ω ∪ AY ω)) := by
    filter_upwards [lx.1.2.1, ly.1.2.1] with ω h1 h2
    exact ⟨union_subset h1.1 h2.1, isOpen_off_two h1.2 h2.2⟩
  have hlocU : IsLocalSet (fun ω => AX ω ∪ AY ω) h₀ P := ((isLocalSet_tfae hh₀ hA hAcU).out 1 4).1 havU
  have hg' : IsLocalSetMean (fun ω => AY ω ∪ AX ω) h₀ P g := by
    have e : (fun ω => AY ω ∪ AX ω) = fun ω => AX ω ∪ AY ω := funext fun ω => union_comm _ _
    rw [e]
    exact hg
  refine ⟨S, hSm, ?_, ?_⟩
  · filter_upwards [hAXX, hAYY, hAcU, lx.1.2.1, ly.1.2.1, hg.2.1, hgX.2.1, hgY.2.1,
      InteractingSLE.Sec6.ae_abs_le_log_global_of_isLocalSetMean hh₀ hA hlocU hg, ae_all_iff.2 hΨx,
      ae_all_iff.2 hΨy, union_boundaryZero P k x y θ φ hk b hb h hh X Y hX hY F hF h₀ hh₀ hsplit AX AY
        hAX hAY hAXX hAYY g gX hg hgX,
      union_boundaryZero P k y x φ θ hk b hb h hh Y X hY hX F hF h₀ hh₀ hsplit AY AX
        hAY hAX hAYY hAXX g gY hg' hgY]
      with ω h1 h2 hU oX oY ⟨v, hv, hvr⟩ ⟨vX, hvX, hvXr⟩ ⟨vY, hvY, hvYr⟩ ⟨K, hK⟩ hPx hPy hbx hby
    show Rec ((X ω).finiteTrace ∩ uhp) ((Y ω).finiteTrace ∩ uhp) (g ω) L ψ (fun i => Ψx i (X ω))
      (fun i => Ψy i (Y ω))
    rw [← h1, ← h2]
    have hDo : IsOpen (uhp \ (AX ω ∪ AY ω)) := hU.2
    have hDX : uhp \ (AX ω ∪ AY ω) ⊆ uhp \ AX ω := sdiff_subset_sdiff_right subset_union_left
    have hDY : uhp \ (AX ω ∪ AY ω) ⊆ uhp \ AY ω := sdiff_subset_sdiff_right subset_union_right
    refine rec_of_means oX.2 oY.2 oX.1 oY.1 L ψ hψL hLH (g ω) v hv hvr ⟨K, hK v hv hvr⟩
      (fun i => Ψx i (X ω)) vX (fun i hi => ?_) (fun z₀ hz₀ => hbx v vX hv hvr hvX hvXr z₀ hz₀)
      (fun i => Ψy i (Y ω)) vY (fun i hi => ?_) (fun z₀ hz₀ => ?_)
    · have hs := (tsupport_bumpTest i).trans hi
      show Ψx i (X ω) = vX (ctr i)
      rw [← hPx i (disjoint_left.2 fun w hw hw' => (hs hw).2 (Or.inl hw')), hvXr _ (hs.trans hDX),
        integral_bumpTest hDo sdiff_subset (fun w hw => hvX w (hDX hw)) i hi]
    · have hs := (tsupport_bumpTest i).trans hi
      show Ψy i (Y ω) = vY (ctr i)
      rw [← hPy i (disjoint_left.2 fun w hw hw' => (hs hw).2 (Or.inr hw')), hvYr _ (hs.trans hDY),
        integral_bumpTest hDo sdiff_subset (fun w hw => hvY w (hDY hw)) i hi]
    · have e : uhp \ (AY ω ∪ AX ω) = uhp \ (AX ω ∪ AY ω) := by rw [union_comm]
      have h3 := hby v vY (by rw [e]; exact hv) (by rw [e]; exact hvr) hvY hvYr z₀ (by rw [e]; exact hz₀)
      rwa [e] at h3
  · filter_upwards [hAXX, hAYY, hends, lx.1.2.1, ly.1.2.1, lx.2.2.1, ly.2.2.1,
      line_side_ends P k x θ hk b hb h hh X hX, line_side_ends P k y φ hk b hb h hh Y hY]
      with ω h1 h2 he oX oY pX pY sX sY c c' hc hc' ψ' hψ'
    change Rec ((X ω).finiteTrace ∩ uhp) ((Y ω).finiteTrace ∩ uhp) c L ψ (fun i => Ψx i (X ω))
      (fun i => Ψy i (Y ω)) at hc
    change Rec ((X ω).finiteTrace ∩ uhp) ((Y ω).finiteTrace ∩ uhp) c' L ψ (fun i => Ψx i (X ω))
      (fun i => Ψy i (Y ω)) at hc'
    rw [← h1, ← h2] at hc hc'
    rw [← h1] at sX
    rw [← h2] at sY
    have hDo : IsOpen (uhp \ (AX ω ∪ AY ω)) := isOpen_off_two oX.2 oY.2
    have hlap : ∀ φ' : HTest, Disjoint (tsupport φ') (AX ω ∪ AY ω) → c (lapV hWin φ') = c' (lapV hWin φ') :=
      hsep (AX ω ∪ AY ω) hDo (c.comp (lapV hWin)) (c'.comp (lapV hWin)) fun j hj => by
        show c (lapV hWin (ψ j)) = c' (lapV hWin (ψ j))
        rw [hc.lap j hj, hc'.lap j hj]
    exact record_unique oX.2 oY.2 oX.1 oY.1 (allEnds_of oX.2 oY.2 oX.1 oY.1 pX pY he sX sY) L ψ _ _ c c'
      hc hc' hlap ψ' hψ'

/-- The set of the two traces is a measurable function of the two lines. -/
theorem measurable_two_traces :
    Measurable[_, hittingSigma] fun c : Curve × Curve =>
      (c.1.finiteTrace ∪ c.2.finiteTrace) ∩ QuantumZipper.H := by
  have h1 : Measurable[_, hittingSigma] fun c : Curve × Curve => c.1.finiteTrace ∪ c.2.finiteTrace := by
    exact measurable_union_hitting (IGBlueprint.Lib.N4_5M.measurable_finiteTrace.comp measurable_fst)
      (IGBlueprint.Lib.N4_5M.measurable_finiteTrace.comp measurable_snd)
  have h2 : Measurable[hittingSigma, hittingSigma] fun S : Set ℂ => S ∩ QuantumZipper.H := by
    refine @measurable_generateFrom (Set ℂ) (Set ℂ) hittingSigma _ _ ?_
    rintro _ ⟨U, hU, hUH, rfl⟩
    have e : (fun S : Set ℂ => S ∩ QuantumZipper.H) ⁻¹' {A | (A ∩ U).Nonempty}
        = {A | (A ∩ U).Nonempty} := by
      ext S
      show ((S ∩ QuantumZipper.H) ∩ U).Nonempty ↔ (S ∩ U).Nonempty
      rw [inter_assoc, inter_eq_right.2 hUH]
    rw [e]
    exact MeasurableSpace.measurableSet_generateFrom ⟨U, hU, hUH, rfl⟩
  exact h2.comp h1

/-- The tests off the lines, for two lines ordered or with an angle gap below `π`.

Only `union_mean_of_lines` uses this; no step towards `PairCondLaw` does.  The proof rests, through
`ends_between_lines`, on the open statement `lines_miss_end_point`. -/
theorem union_off_readable_narrow (P : Measure Ω) [IsProbabilityMeasure P]
    (k x y θ φ : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (X Y : Ω → Curve) (hX : BoundaryLine k b x θ P h X) (hY : BoundaryLine k b y φ P h Y)
    (hgap : (y < x → θ < φ + Real.pi) ∧ (x < y → φ < θ + Real.pi))
    (F : ℂ → ℝ) (hF : InteractingSLE.IsBoundedHarmonicExtension b.value b.changes F)
    (h₀ : Ω → HField) (hh₀ : LQGMetric.IsZeroBoundaryGFF upperHalfPlaneOpens h₀ P)
    (hsplit : ∀ ω (ψ : HTest), h ω ψ = h₀ ω ψ + ∫ z, F z * ψ z)
    (AX AY : Ω → Set ℂ)
    (hAX : Measurable[mΩ, hittingSigma] AX) (hAY : Measurable[mΩ, hittingSigma] AY)
    (hAXX : ∀ᵐ ω ∂P, AX ω = (X ω).finiteTrace ∩ QuantumZipper.H)
    (hAYY : ∀ᵐ ω ∂P, AY ω = (Y ω).finiteTrace ∩ QuantumZipper.H)
    (g : Ω → HField) (hg : IsLocalSetMean (fun ω => AX ω ∪ AY ω) h₀ P g)
    (ψ : HTest) :
    ∃ Ψ : Curve × Curve → ℝ, Measurable Ψ ∧
      ∀ᵐ ω ∂P, Disjoint (tsupport ψ) (AX ω ∪ AY ω) → g ω ψ = Ψ (X ω, Y ω) := by
  have hA : Measurable[mΩ, hittingSigma] fun ω => AX ω ∪ AY ω := measurable_union_hitting hAX hAY
  have hends : ∀ᵐ ω ∂P, EndsBetween (AX ω) (AY ω) := by
    filter_upwards [hAXX, hAYY, ends_between_lines P k x y θ φ hk b hb h hh X Y hX hY hgap] with ω h1 h2 h3
    rw [h1, h2]
    exact h3
  obtain ⟨S, hS, hmem, huniq⟩ :=
    union_record P k x y θ φ hk b hb h hh X Y hX hY F hF h₀ hh₀ hsplit AX AY hAX hAY hAXX hAYY hends g hg
  -- the lines which the test misses
  set G : Set (Curve × Curve) :=
    {c | Disjoint (tsupport ψ) ((c.1.finiteTrace ∪ c.2.finiteTrace) ∩ QuantumZipper.H)} with hG
  have hGm : MeasurableSet G := by
    have e : G = (fun c : Curve × Curve => (c.1.finiteTrace ∪ c.2.finiteTrace) ∩ QuantumZipper.H) ⁻¹'
        {T | Disjoint (tsupport ψ) (relClosureH T)} := by
      ext c
      have ho : IsOpen (QuantumZipper.H \ ((c.1.finiteTrace ∪ c.2.finiteTrace) ∩ QuantumZipper.H)) := by
        rw [sdiff_inter_self_eq_sdiff]
        exact QuantumZipper.isOpen_H.sdiff ((IGBlueprint.Lib.ChartChoice.isClosed_finiteTrace c.1).union
          (IGBlueprint.Lib.ChartChoice.isClosed_finiteTrace c.2))
      show Disjoint (tsupport ψ) ((c.1.finiteTrace ∪ c.2.finiteTrace) ∩ QuantumZipper.H) ↔
        Disjoint (tsupport ψ) (relClosureH ((c.1.finiteTrace ∪ c.2.finiteTrace) ∩ QuantumZipper.H))
      rw [relClosureH_eq inter_subset_right ho]
    rw [e]
    exact measurable_two_traces (measurableSet_disjoint_relClosureH ψ.hasCompactSupport ψ.tsupport_subset)
  have hZ : AEMeasurable (fun ω => (X ω, Y ω)) P := hX.1.prodMk hY.1
  have hGX : ∀ᵐ ω ∂P, ((X ω, Y ω) ∈ G ↔ Disjoint (tsupport ψ) (AX ω ∪ AY ω)) := by
    filter_upwards [hAXX, hAYY] with ω h1 h2
    rw [h1, h2, ← union_inter_distrib_right]
    rfl
  set Fψ : (Curve × Curve) × HField → ℝ :=
    (Prod.fst ⁻¹' G).indicator (fun q : (Curve × Curve) × HField => q.2 ψ) with hFψ
  have hFm : Measurable Fψ :=
    ((LQGMetric.measurable_distOn_apply ψ).comp measurable_snd).indicator (measurable_fst hGm)
  have hgm : AEMeasurable g P := (hg.1.mono (germSigma_le hA hh₀.measurable) le_rfl).aemeasurable
  have hon : ∀ (z : Curve × Curve) (c : HField), z ∈ G → Fψ (z, c) = c ψ := fun z c hz =>
    indicator_of_mem (show (z, c) ∈ Prod.fst ⁻¹' G from hz) _
  have hoff : ∀ (z : Curve × Curve) (c : HField), z ∉ G → Fψ (z, c) = 0 := fun z c hz =>
    indicator_of_notMem (show (z, c) ∉ Prod.fst ⁻¹' G from hz) _
  have hu : ∀ᵐ ω ∂P, ∀ c c' : HField, ((X ω, Y ω), c) ∈ S → ((X ω, Y ω), c') ∈ S →
      Fψ ((X ω, Y ω), c) = Fψ ((X ω, Y ω), c') := by
    filter_upwards [huniq, hGX] with ω h1 h2 c c' hc hc'
    by_cases hg' : (X ω, Y ω) ∈ G
    · rw [hon _ c hg', hon _ c' hg']
      exact h1 c c' hc hc' ψ (h2.1 hg')
    · rw [hoff _ c hg', hoff _ c' hg']
  obtain ⟨Ψ, hΨ, he⟩ := comp_of_section_value P (fun ω => (X ω, Y ω)) g hZ hgm S hS Fψ hFm hmem hu
  refine ⟨Ψ, hΨ, ?_⟩
  filter_upwards [he, hGX] with ω h1 h2 h3
  exact (hon _ (g ω) (h2.2 h3)).symm.trans h1

end IGBlueprint.PrintedIV
