import IGBlueprint.Lib.PrintedR4AEndSize

/-!
# The stopping times of the end limit

The first time at which the size exceeds a level, cut at the announcing time. They increase to the
lifetime, and up to them the stopped processes are bounded.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open QuantumZipper (fwdMap)
open scoped Classical NNReal ENNReal

namespace IGBlueprint.PrintedIV.EndMart

open InteractingSLE IGBlueprint.PrintedIV.DriveLaw

variable {nL nR : ℕ} {a α β : ℝ} {z : ℂ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ}
  {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 𝓖 : Filtration ℝ≥0 mΩ} {B W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ}
  {VR : Fin nR → ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {G H : Set Ω} {T : ℕ → Ω → ℝ≥0∞}

/-- The level of the `n`-th time. -/
def lev (xL : Fin nL → ℝ) (xR : Fin nR → ℝ) (z : ℂ) (n : ℕ) : ℝ :=
  n + (∑ i, |xx xL xR i|) + (z.im)⁻¹ + 1

/-- The `n`-th stopping time. -/
def sig (H : Set Ω) (T : ℕ → Ω → ℝ≥0∞) (z : ℂ) (B W : ℝ≥0 → Ω → ℝ)
    (VL : Fin nL → ℝ≥0 → Ω → ℝ) (VR : Fin nR → ℝ≥0 → Ω → ℝ) (xL : Fin nL → ℝ) (xR : Fin nR → ℝ)
    (n : ℕ) (ω : Ω) : ℝ≥0 :=
  sInf ({s | lev xL xR z n < size H T z B W VL VR n s ω} ∪ Ici (tau H T n ω))

theorem sig_le_tau (n : ℕ) (ω : Ω) : sig H T z B W VL VR xL xR n ω ≤ tau H T n ω :=
  csInf_le (OrderBot.bddBelow _) (Or.inr self_mem_Ici)

theorem sig_le (n : ℕ) (ω : Ω) : sig H T z B W VL VR xL xR n ω ≤ n :=
  (sig_le_tau n ω).trans (tau_le n ω)

theorem jj_nonneg (n : ℕ) (i : Fin nL ⊕ Fin nR) (s : ℝ≥0) (ω : Ω) :
    0 ≤ jj H T W VL VR n i s ω :=
  intervalIntegral.integral_nonneg (NNReal.coe_nonneg _) fun _ _ => abs_nonneg _

section Paths

variable (S : Setup a α β z xL xR ρL ρR P 𝓕 B W VL VR ζ G) (h : Times 𝓖 G ζ H T)
include S h

theorem B_zero {ω : Ω} (hω : ω ∈ H) : B 0 ω = 0 := by
  have h0 : ((0 : ℝ≥0) : ℝ≥0∞) < ζ ω := by simpa using zeta_pos S (h.sub hω)
  have he := S.eqn ω (h.sub hω) 0 h0
  have hW : W 0 ω = 0 := (S.path ω (h.sub hω)).1
  simp only [NNReal.coe_zero, intervalIntegral.integral_same, Finset.sum_const_zero, mul_zero,
    add_zero] at he
  rw [hW] at he
  exact (mul_eq_zero.1 he.symm).resolve_left (Real.sqrt_pos.2 S.ha).ne'

theorem size_zero (n : ℕ) {ω : Ω} (hω : ω ∈ H) :
    size H T z B W VL VR n 0 ω = (∑ i, |xx xL xR i|) + (z.im)⁻¹ := by
  have hm : min (0 : ℝ≥0) (tau H T n ω) = 0 := min_eq_left zero_le
  have hW : W 0 ω = 0 := (S.path ω (h.sub hω)).1
  have hv : ∀ i, vv VL VR i 0 ω = xx xL xR i := by
    obtain ⟨-, hL, hR, -⟩ := S.path ω (h.sub hω)
    rintro (i | i)
    · exact hL i
    · exact hR i
  have hx : xiS H T z W n 0 ω = z := by
    simp only [xiS, stp, if_pos hω, hm, flow_zero S (h.sub hω)]
  have hw : wS H T W n 0 ω = 0 := by simp only [wS, stp, if_pos hω, hm, hW]
  have hb : bS H T B n 0 ω = 0 := by simp only [bS, hm, B_zero S h hω]
  have hvs : ∀ i, vS H T VL VR n i 0 ω = xx xL xR i := fun i => by
    simp only [vS, stp, if_pos hω, hm, hv]
  have hj : ∀ i, jj H T W VL VR n i 0 ω = 0 := fun i => by
    simp only [jj, NNReal.coe_zero, intervalIntegral.integral_same]
  unfold size
  simp only [hm, hw, hb, hvs, hj, hx, NNReal.coe_zero, abs_zero, add_zero, zero_add,
    Finset.sum_const_zero]

theorem size_zero_le (n : ℕ) {ω : Ω} (hω : ω ∈ H) :
    size H T z B W VL VR n 0 ω ≤ lev xL xR z n := by
  rw [size_zero S h n hω, lev]
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

/-- Up to the stopping time the size is below the level. -/
theorem size_le (n : ℕ) {ω : Ω} (hω : ω ∈ H) {s : ℝ≥0}
    (hs : s ≤ sig H T z B W VL VR xL xR n ω) :
    size H T z B W VL VR n s ω ≤ lev xL xR z n := by
  set c := sig H T z B W VL VR xL xR n ω with hc
  have hlt : ∀ r < c, size H T z B W VL VR n r ω ≤ lev xL xR z n := fun r hr => by
    have := notMem_of_lt_csInf hr (OrderBot.bddBelow _)
    exact not_lt.1 fun h' => this (Or.inl h')
  rcases lt_or_eq_of_le hs with hs' | hs'
  · exact hlt s hs'
  rcases eq_zero_or_pos c with h0 | h0
  · rw [hs', h0]
    exact size_zero_le S h n hω
  have hcl : closure (Iio c) ⊆ {r | size H T z B W VL VR n r ω ≤ lev xL xR z n} :=
    closure_minimal hlt (isClosed_le (cont_size S h n ω) continuous_const)
  have hmem : s ∈ closure (Iio c) := by
    rw [closure_Iio' (a := c) ⟨0, h0⟩]
    exact hs
  exact hcl hmem

theorem exists_sig_ge {ω : Ω} (hω : ω ∈ H) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < ζ ω) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, t ≤ sig H T z B W VL VR xL xR n ω := by
  obtain ⟨m, hm⟩ := h.ex ω hω t ht
  obtain ⟨k, hk⟩ := exists_nat_ge t
  have htau : ∀ n ≥ max m k, t ≤ tau H T n ω := fun n hn => by
    refine ENNReal.coe_le_coe.1 ?_
    rw [coe_tau hω]
    refine le_min (hm.le.trans (h.mono ω (le_trans (le_max_left _ _) hn))) ?_
    exact_mod_cast hk.trans (Nat.cast_le.2 (le_trans (le_max_right _ _) hn))
  set n₁ := max m k with hn₁
  have hsame : ∀ n ≥ n₁, ∀ s ≤ t,
      size H T z B W VL VR n s ω = size H T z B W VL VR n₁ s ω := by
    intro n hn s hs
    have e : ∀ r ≤ t, min r (tau H T n ω) = min r (tau H T n₁ ω) := fun r hr => by
      rw [min_eq_left (hr.trans (htau n hn)), min_eq_left (hr.trans (htau n₁ le_rfl))]
    have hj : ∀ i, jj H T W VL VR n i (min s (tau H T n ω)) ω
        = jj H T W VL VR n₁ i (min s (tau H T n₁ ω)) ω := by
      intro i
      rw [← e s hs]
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le (NNReal.coe_nonneg _)] at hr
      have hr' : r.toNNReal ≤ t :=
        (Real.toNNReal_le_iff_le_coe.2 hr.2).trans ((min_le_left _ _).trans hs)
      simp only [wS, vS, stp, if_pos hω, e _ hr']
    unfold size
    rw [Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => hj i]
    simp only [wS, vS, xiS, stp, bS, if_pos hω, e s hs]
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).bddAbove_image
    (cont_size S h n₁ ω).continuousOn
  obtain ⟨N, hN⟩ := exists_nat_ge C
  refine ⟨max n₁ N, fun n hn => ?_⟩
  have hn1 : n₁ ≤ n := le_trans (le_max_left _ _) hn
  refine le_csInf ⟨tau H T n ω, Or.inr self_mem_Ici⟩ fun r hr => ?_
  rcases hr with hr | hr
  · by_contra hcon
    have hrt : r ≤ t := (not_le.1 hcon).le
    have h1 : size H T z B W VL VR n r ω ≤ C := by
      rw [hsame n hn1 r hrt]
      exact hC (mem_image_of_mem _ ⟨zero_le, hrt⟩)
    have h2 : C ≤ lev xL xR z n := by
      have h3 : (N : ℝ) ≤ n := Nat.cast_le.2 (le_trans (le_max_right _ _) hn)
      have h4 : (0 : ℝ) ≤ ∑ i, |xx xL xR i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have h5 : 0 ≤ (z.im)⁻¹ := inv_nonneg.2 S.hz.le
      unfold lev
      linarith
    exact absurd hr (not_lt.2 (h1.trans h2))
  · exact (htau n hn1).trans hr

theorem sig_mono (ω : Ω) : Monotone fun n => sig H T z B W VL VR xL xR n ω := by
  refine monotone_nat_of_le_succ fun n => ?_
  refine le_csInf ⟨tau H T (n + 1) ω, Or.inr self_mem_Ici⟩ fun r hr => ?_
  have htm : tau H T n ω ≤ tau H T (n + 1) ω := tau_mono h ω (Nat.le_succ n)
  by_cases hr' : tau H T n ω ≤ r
  · exact csInf_le (OrderBot.bddBelow _) (Or.inr hr')
  have hlt : r < tau H T n ω := not_le.1 hr'
  have hω : ω ∈ H := by
    by_contra hω
    rw [tau, if_neg hω] at hlt
    exact not_lt_zero hlt
  rcases hr with hr | hr
  swap
  · exact absurd (htm.trans hr) hr'
  refine csInf_le (OrderBot.bddBelow _) (Or.inl ?_)
  have e : ∀ q ≤ r, min q (tau H T (n + 1) ω) = min q (tau H T n ω) := fun q hq => by
    rw [min_eq_left (hq.trans (hlt.le.trans htm)), min_eq_left (hq.trans hlt.le)]
  have hsize : size H T z B W VL VR (n + 1) r ω = size H T z B W VL VR n r ω := by
    have hj : ∀ i, jj H T W VL VR (n + 1) i (min r (tau H T (n + 1) ω)) ω
        = jj H T W VL VR n i (min r (tau H T n ω)) ω := by
      intro i
      rw [e r le_rfl]
      refine intervalIntegral.integral_congr fun q hq => ?_
      rw [uIcc_of_le (NNReal.coe_nonneg _)] at hq
      have hq' : q.toNNReal ≤ r :=
        (Real.toNNReal_le_iff_le_coe.2 hq.2).trans (min_le_left _ _)
      simp only [wS, vS, stp, if_pos hω, e _ hq']
    unfold size
    rw [Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => hj i]
    simp only [wS, vS, xiS, stp, bS, if_pos hω, e r le_rfl]
  have hlev : lev xL xR z n ≤ lev xL xR z (n + 1) := by
    unfold lev
    push_cast
    linarith
  show lev xL xR z n < size H T z B W VL VR n r ω
  rw [← hsize]
  exact lt_of_le_of_lt hlev hr

end Paths

theorem isStoppingTime_sig [𝓖.IsRightContinuous]
    (S : Setup a α β z xL xR ρL ρR P 𝓕 B W VL VR ζ G) (h : Times 𝓖 G ζ H T) (hle : 𝓕 ≤ 𝓖)
    (n : ℕ) :
    IsStoppingTime 𝓖 fun ω => (sig H T z B W VL VR xL xR n ω : WithTop ℝ≥0) := by
  refine isStoppingTime_of_measurableSet_lt_of_isRightContinuous fun t => ?_
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have e : {ω | (sig H T z B W VL VR xL xR n ω : WithTop ℝ≥0) < (t : WithTop ℝ≥0)}
      = (⋃ q ∈ D, ⋃ _ : q < t, {ω | tau H T n ω ≤ q})
        ∪ ⋃ q ∈ D, ⋃ _ : q < t, {ω | lev xL xR z n < size H T z B W VL VR n q ω} := by
    ext ω
    simp only [mem_setOf_eq, WithTop.coe_lt_coe, mem_union, mem_iUnion, exists_prop]
    constructor
    · intro hlt
      obtain ⟨r, hr, hrt⟩ := exists_lt_of_csInf_lt
        (s := {s | lev xL xR z n < size H T z B W VL VR n s ω} ∪ Ici (tau H T n ω))
        ⟨tau H T n ω, Or.inr self_mem_Ici⟩ hlt
      rcases hr with hr | hr
      · right
        obtain ⟨q, hqD, hq⟩ := hDd.exists_mem_open
          ((isOpen_lt continuous_const (cont_size S h n ω)).inter (isOpen_Iio (a := t)))
          ⟨r, hr, hrt⟩
        exact ⟨q, hqD, hq.2, hq.1⟩
      · left
        have hτ : tau H T n ω < t := lt_of_le_of_lt hr hrt
        obtain ⟨c, hc1, hc2⟩ := exists_between hτ
        obtain ⟨q, hqD, hq⟩ := hDd.exists_mem_open (isOpen_Ioo (a := tau H T n ω) (b := t))
          ⟨c, hc1, hc2⟩
        exact ⟨q, hqD, hq.2, hq.1.le⟩
    · rintro (⟨q, -, hqt, hq⟩ | ⟨q, -, hqt, hq⟩)
      · exact lt_of_le_of_lt ((sig_le_tau n ω).trans hq) hqt
      · exact lt_of_le_of_lt (csInf_le (OrderBot.bddBelow _) (Or.inl hq)) hqt
  rw [e]
  refine MeasurableSet.union ?_ ?_
  · refine MeasurableSet.biUnion hDc fun q _ => MeasurableSet.iUnion fun hq => ?_
    exact 𝓖.mono hq.le _ (measurableSet_tau_le h n q)
  · refine MeasurableSet.biUnion hDc fun q _ => MeasurableSet.iUnion fun hq => ?_
    exact 𝓖.mono hq.le _ (measurableSet_lt measurable_const (meas_size S h hle n q))

end IGBlueprint.PrintedIV.EndMart
