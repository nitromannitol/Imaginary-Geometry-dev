import IGBlueprint.Lib.N16_1FinBank
import IGBlueprint.Lib.N16_1FinHit

/-!
# Node 16.1: the first visit of a point of the filled axis

* `left_mono`, `left_inv`: the chart of the future is increasing from the negative axis onto `(-∞,-x)`, and no
  other point is sent there;
* `reword_first`: at the first visit of `-x` the word is `(b)` at `0⁻`, `(a)` at `ell > 0`;
* `ae_miss_right`: a right weight `≥ K/2-2` keeps the path off the positive axis; then every positive point is
  alive.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N16_1Fin

open IGBlueprint IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.LiftedFuture
open InteractingSLE InteractingSLE.MartChar.RealFlow
open QuantumZipper (Hbar fwdMapInv fwdHull)

variable {a : Stage} {t : ℝ≥0} {x : ℝ}

/-- A first visit of `-x`. -/
structure First (a : Stage) (t : ℝ≥0) (x : ℝ) : Prop where
  good : a ∈ GoodSt
  pos : 0 < t
  hx : 0 < x
  at_ : a.η t = ((-x : ℝ) : ℂ)
  first : ∀ s < t, a.η s ≠ ((-x : ℝ) : ℂ)

/-- The coordinate of `-y`. -/
def lco (a : Stage) (t : ℝ≥0) (y : ℝ) : ℝ := -gImg (-a.toDrive.realDriver) y t - a.toDrive.realDriver t

theorem First.img (h : First a t x) (z : ℝ) :
    rightImg (-a.toDrive.realDriver) z t = -a.toDrive.realDriver t ↔ z ≤ x := by
  obtain ⟨ha, ht, hx, hxt, hfirst⟩ := h
  have hW := realDriver_cont ha.2.2.1.1
  have hW0 := realDriver_zero' ha.2.2.2
  have ht' : (0 : ℝ) < t := NNReal.coe_pos.2 ht
  have hη := good_traceLT ha (t + 1)
  have e0 : a.η (t : ℝ).toNNReal = ((-x : ℝ) : ℂ) := by rw [Real.toNNReal_coe]; exact hxt
  have hf : ∀ u ∈ Ico (0 : ℝ) t, a.η u.toNNReal ≠ ((-x : ℝ) : ℂ) := fun u hu =>
    hfirst _ (by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hu.1]; exact hu.2)
  have hη' := Theorem14.SB.Vo.isLoewnerTraceLT_reflect hη
  exact Theorem14.SB.Vr.rightImg_eq_iff_at_first_visit_pt hW.neg (by simp [hW0]) hη'
    ht' (by linarith) hx (by
      show LP.reflectC (a.η (t : ℝ).toNNReal) = _
      rw [e0]; apply Complex.ext <;> simp [LP.reflectC]) (fun r hr he => hf r hr (by
      have hh1 := congrArg Complex.re he
      have hh2 := congrArg Complex.im he
      simp [LP.reflectC] at hh1 hh2
      refine Complex.ext ?_ ?_
      · simp; linarith
      · simpa using hh2)) z

theorem First.alive (h : First a t x) {y : ℝ} (hy : x < y) : Alive (-a.toDrive.realDriver) y t := by
  have hW := (realDriver_cont h.good.2.2.1.1).neg
  have ht0 := NNReal.coe_nonneg t
  have h1 : rightImg (-a.toDrive.realDriver) x t < rightImg (-a.toDrive.realDriver) y t := by
    rw [(h.img x).2 le_rfl]
    refine lt_of_le_of_ne ?_ fun e => absurd ((h.img y).1 e.symm) (not_le.2 hy)
    have := rightImg_mono_index hW ht0 hy.le
    rwa [(h.img x).2 le_rfl] at this
  obtain ⟨y₁, -, hal, hlt⟩ := exists_lt_of_rightImg_lt hW ht0 h1
  refine hal.of_le hW ?_ ht0
  by_contra hn
  exact absurd (rightImg_le_gImg hW ht0 (not_le.1 hn) hal) (not_le.2 hlt)

theorem First.lco_neg (h : First a t x) {y : ℝ} (hy : x < y) : lco a t y < 0 := by
  have hW := (realDriver_cont h.good.2.2.1.1).neg
  have ht0 := NNReal.coe_nonneg t
  obtain ⟨z, hz, hzy⟩ := exists_between hy
  have h1 := (h.img z).not.2 (not_le.2 hz)
  have h2 := rightImg_mono_index hW ht0 hz.le
  rw [(h.img x).2 le_rfl] at h2
  have h3 := rightImg_le_gImg hW ht0 hzy (h.alive hy)
  have h4 := lt_of_le_of_ne h2 (Ne.symm h1)
  unfold lco
  have h5 : (-a.toDrive.realDriver) (t : ℝ) = -a.toDrive.realDriver t := rfl
  linarith

theorem First.bext_lco (h : First a t x) {y : ℝ} (hy : x < y) :
    bext a t (lco a t y) = ((-y : ℝ) : ℂ) := by
  obtain ⟨ha, ht, hx, hxt, hfirst⟩ := h
  have hW := realDriver_cont ha.2.2.1.1
  have ht' : (0 : ℝ) < t := NNReal.coe_pos.2 ht
  obtain ⟨-, hacc⟩ := N4_6ForwardBank.left_record_access hW (realDriver_zero' ha.2.2.2)
    (good_traceLT ha (t + 1)) ht' (by linarith) (neg_neg_of_pos hx)
    (show a.η (t : ℝ).toNNReal = ((-x : ℝ) : ℂ) by rw [Real.toNNReal_coe]; exact hxt)
    fun u hu => hfirst _ (by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hu.1]; exact hu.2)
  have h1 := (hacc (-y) (neg_lt_neg hy)).2
  rw [neg_neg, rightImg_eq_gImg hW.neg ht'.le ((⟨ha, ht, hx, hxt, hfirst⟩ : First a t x).alive hy)] at h1
  exact h1

theorem First.exists_lco (h : First a t x) {v : ℝ} (hv : v < 0) : ∃ y > x, lco a t y = v := by
  have hW := (realDriver_cont h.good.2.2.1.1).neg
  obtain ⟨y, hy, -, hyg⟩ := attain hW (NNReal.coe_nonneg t)
    (show rightImg (-a.toDrive.realDriver) x t < -a.toDrive.realDriver t - v by
      rw [(h.img x).2 le_rfl]; linarith)
  exact ⟨y, hy, by unfold lco; rw [hyg]; ring⟩

theorem First.lco_anti (h : First a t x) {y y' : ℝ} (hy : x < y) (hyy : y < y') : lco a t y' < lco a t y := by
  have hW := (realDriver_cont h.good.2.2.1.1).neg
  have ht0 := NNReal.coe_nonneg t
  have h1 := (cflow_lt_and_sub_le hW (h.alive hy) hyy ht0 ⟨ht0, le_rfl⟩).1
  unfold lco gImg
  linarith

/-- The chart is increasing on the negative axis. -/
theorem First.left_mono (h : First a t x) {v v' : ℝ} (hv : v < v') (hv' : v' < 0) :
    ∃ y y' : ℝ, x < y' ∧ y' < y ∧ segChart (a.segment t) (realPt v) = realPt (-y) ∧
      segChart (a.segment t) (realPt v') = realPt (-y') := by
  obtain ⟨y, hy, rfl⟩ := h.exists_lco (hv.trans hv')
  obtain ⟨y', hy', rfl⟩ := h.exists_lco hv'
  refine ⟨y, y', hy', ?_, ?_, ?_⟩
  · by_contra hn
    rcases (not_lt.1 hn).lt_or_eq with h1 | h1
    · exact absurd (h.lco_anti hy h1) (not_lt.2 hv.le)
    · rw [h1] at hv; exact lt_irrefl _ hv
  · rw [seg_real h.good h.pos, h.bext_lco hy]; rfl
  · rw [seg_real h.good h.pos, h.bext_lco hy']; rfl

/-- Only the negative axis is sent to `(-∞,-x)`. -/
theorem First.left_inv (h : First a t x) {w : Sph} (hw : w ∈ closure half) {y : ℝ} (hy : x < y)
    (he : segChart (a.segment t) w = realPt (-y)) : ∃ v < 0, w = realPt v := by
  have ha := h.good
  have hW := realDriver_cont ha.2.2.1.1
  rcases N5_2Fin.closure_half_cases' hw with h1 | rfl | ⟨v, rfl⟩
  · obtain ⟨U, hU, hc⟩ := segChart_chord ha h.pos
    obtain ⟨z, -, rfl⟩ := hU
    have h2 := (connectedComponentIn_subset _ _ (hc.1.1.2.2.1.mapsTo h1)).1
    rw [he] at h2
    exact absurd h2 (N7_3Fin.realPt_not_half _)
  · obtain ⟨U, -, hc⟩ := segChart_chord ha h.pos
    rw [hc.2.2] at he
    exact absurd he.symm (OnePoint.coe_ne_infty _)
  · refine ⟨v, ?_, rfl⟩
    rw [seg_real ha h.pos] at he
    obtain ⟨u', hu'⟩ : ∃ u, QuantumZipper.IsForwardSol a.toDrive.realDriver ((-y : ℝ) : ℂ) t u := by
      refine (InteractingSLE.exists_isForwardSol_neg_iff (W := a.toDrive.realDriver) (x := -y)).1 ?_
      rw [neg_neg]
      exact ⟨_, WangWu.isForwardSol_of_alive hW.neg (h.alive hy)⟩
    rcases Sec5.Prop49Exit.coord_of_extendFrom_alive hW (realDriver_zero' ha.2.2.2) (good_trace ha)
      (NNReal.coe_nonneg t) (OnePoint.coe_injective he) hu' with ⟨h1, -, -⟩ | ⟨-, h2⟩
    · linarith [h.hx]
    · exact h2

theorem First.ell_pos (h : First a t x) : 0 < ell a t := by
  have hW := realDriver_cont h.good.2.2.1.1
  have ht : (0 : ℝ) < t := NNReal.coe_pos.2 h.pos
  have h4 := rightImg_add_rightImg_neg_ge hW 0 0 ht.le
  have hs : 0 < 4 * Real.sqrt t := by positivity
  have h1 := (h.img 0).2 h.hx.le
  unfold ell
  have h5 : (fun s => -a.toDrive.realDriver s) = -a.toDrive.realDriver := rfl
  rw [h5, h1] at h4
  linarith

/-- **The word at the first visit.** -/
theorem First.reword (h : First a t x) {b c : ℝ} (hf : N6_4Fin.Fine (Word.adjacent b c) a) :
    a.reword (Word.adjacent b c) t = ⟨[(0, b)], [(ell a t, c)]⟩ := by
  have hWt : a.toDrive.realDriver t = a.W t := by
    show a.W ((t : ℝ).toNNReal) = _
    rw [Real.toNNReal_coe]
  have hl : ∀ i, a.toDrive.left (Word.adjacent b c) i t - a.W t = 0 := fun i => by
    rw [hf.left i t]
    have h1 : -(Word.adjacent b c).xL i = 0 := by
      have hi := Fin.fin_one_eq_zero i
      subst hi
      show -(0 : ℝ) = 0
      exact neg_zero
    rw [h1, show (fun s => -a.toDrive.realDriver s) = -a.toDrive.realDriver from rfl,
      (h.img 0).2 h.hx.le, hWt]
    ring
  have hr : ∀ i, a.toDrive.right (Word.adjacent b c) i t - a.W t = ell a t := fun i => by
    rw [hf.right i t]
    have h1 : (Word.adjacent b c).xR i = 0 := by
      have hi := Fin.fin_one_eq_zero i
      subst hi
      rfl
    rw [h1, ell, hWt]
  unfold Stage.reword
  congr 1
  · refine (congrArg List.ofFn (funext fun i => ?_ : _ = fun _ : Fin 1 => ((0 : ℝ), b))).trans (by simp)
    rw [hl i]
    have hi := Fin.fin_one_eq_zero i
    subst hi
    rfl
  · refine (congrArg List.ofFn (funext fun i => ?_ : _ = fun _ : Fin 1 => (ell a t, c))).trans (by simp)
    rw [hr i]
    have hi := Fin.fin_one_eq_zero i
    subst hi
    rfl

/-! ### The other axis -/

theorem ae_miss_right {K b a : ℝ} (hK : 0 < K) (hb : -2 < b) (ha : avoid K ≤ a) (ha2 : -2 < a) :
    ∀ᵐ c ∂adjLaw K b a, Miss c := by
  set w := Word.adjacent b a with hwdef
  have hw : w.ordered := N3_2.ordered_adj b a
  obtain ⟨e, X, hR', -, -⟩ : IsStageLaw K w (stageLaw K w) :=
    Classical.epsilon_spec (StageLaw.exists_isStageLaw hK hw)
  have hch := N6_3.chordal_eq_raw hK hw hR'
  have hlife := N6_3.life_eq_top_of_legal (N7_1.legal_adj hb ha2) hR'
  obtain ⟨hXm, ⟨F, B, hEv⟩, hae⟩ := hR'
  have : IsProbabilityMeasure e.law := hEv.1
  have hη : ∀ᵐ ω ∂e.law, IsGeneratingTrace (fun t => (X ω).W t) (X ω).life
      (X ω).η := hae.mono fun ω hω => hω.2.1
  let k0 : Fin w.right.length := ⟨0, Nat.one_pos⟩
  have hx0 : ∀ j, w.xR j = 0 := fun j => by
    have hi := Fin.fin_one_eq_zero j
    subst hi
    rfl
  have hS : K / 2 - 2 ≤ ∑ i ∈ Finset.univ.filter (fun i => w.xR i ≤ w.xR k0), w.ρR i := by
    refine le_trans ha (le_of_eq (Eq.symm ?_))
    have hn1 : w.right.length = 1 := rfl
    exact N15_2Fill.sum_one hn1 w.ρR a (N15_2Fill.rhoR_adj b a) _
      ⟨k0, Finset.mem_filter.2 ⟨Finset.mem_univ _, le_rfl⟩⟩
  have hgb : ∀ᵐ ω ∂e.law, ∀ n : ℕ, ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ (X ω).life → ∀ y ∈ Ioo (w.xR k0) ((n : ℝ) + 1),
      (X ω).η t ≠ (y : ℂ) := ae_all_iff.2 fun n =>
    Sec5.GB7aAbove4.gb7aEvol_right_any (η := fun ω => (X ω).η) (k := k0) (a' := (n : ℝ) + 1) hK hw hEv.2 hη
      (fun j hj => absurd hj (by rw [hx0, hx0]; exact lt_irrefl _)) hS
  show ∀ᵐ c ∂chordal K w, Miss c
  rw [hch]
  refine (ae_map_iff (PathMeasurable.measurable_path'.comp hXm).aemeasurable measurableSet_miss).2 ?_
  filter_upwards [hgb, hae, hlife, hEv.2.2.2.2.2] with ω h1 h2 h3 h4
  have hn : Nice (X ω) := ⟨h2.2, h3, h2.1.1, h4.1⟩
  intro y hy hyt
  have hyt' : realPt y ∈ (X ω).path.trace := by rw [hn.path_eq]; exact hyt
  rcases hn.mem_trace.1 hyt' with h5 | ⟨t, ht⟩
  · exact OnePoint.coe_ne_infty _ h5
  · obtain ⟨n, hny⟩ := exists_nat_ge y
    exact h1 n t (by rw [h3]; exact le_top) y ⟨by rw [hx0]; exact hy, by linarith⟩ (OnePoint.coe_injective ht)

/-- **Off the positive axis every positive point is alive.** -/
theorem alive_of_miss (ha : a ∈ GoodSt) (h : Miss a.path) (t : ℝ≥0) :
    ∀ y > 0, Alive a.toDrive.realDriver y t := by
  intro y hy
  have hn := nice_of_goodSt ha
  by_contra hal
  have hsw : ¬ ∃ v, QuantumZipper.IsForwardSol a.toDrive.realDriver (y : ℂ) t v := by
    rintro ⟨v, hv⟩
    exact hal (N2_6.alive_of_isForwardSol (NNReal.coe_nonneg t)
      (by rw [realDriver_zero' ha.2.2.2]; exact hy) hv)
  obtain ⟨s, -, r, hr, hsr⟩ := CfNoReturn.exists_visit_of_isSwallowedBy hn.trace hn.2.2.1 hn.2.2.2 hy hsw
  exact h r (hy.trans_le hr) (hn.mem_trace.2 (Or.inr ⟨s, by rw [hsr]; rfl⟩))

end IGBlueprint.Lib.N16_1Fin
