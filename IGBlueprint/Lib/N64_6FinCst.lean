import IGBlueprint.Lib.N64_6FinUnq
import IGBlueprint.Lib.N63_7FinCmp
import IGBlueprint.Lib.N49_5FinPrI
import IGBlueprint.Lib.N62_5FinLeg
import IGBlueprint.Lib.N57_2FinGen
import IGBlueprint.Lib.N14_1Pair
import IGBlueprint.Lib.N21_2FinPull
import IGBlueprint.Lib.N25_2Pin

/-!
# Node 64.6: the fields of a code, and the cells of the root word

`Cfl_eq`: the field of a normalized code is the field of the cell up to a constant. `no_shift`: a law of fields is not invariant under a constant.
`root_empty`: for the root word a cell has no original interval: the value there is less than `lam` in absolute value.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real ENNReal

namespace IGBlueprint.Lib.N64_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2FinLaw

variable {K : ℝ} {n : ℕ} {c : Cod} {Z : BankPair} {C : Chamber} {u : ℂ} {w : Word} {d : RoundCell}

theorem signedIn_shift (k e : ℝ) (h : HField) : signedIn k (shift h e) = shift (signedIn k h) (-e) := by
  have h1 : -(shift h e) = shift (-h) (-e) := DFunLike.ext _ _ fun φ => by
    show -(shift h e φ) = _
    rw [N21_2.shift_apply_window, N21_2.shift_apply_window]
    show -(h φ + _) = -(h φ) + _
    ring
  unfold signedIn
  rw [h1]
  have h2 := N21_2.pullAdd_shift_window (U := hWin) (V := hWin) (f := fun z => -z⁻¹) (b := fun z => chi k * (π-2*z.arg)) ?_ ?_ ?_ ?_ (-h) (-e)
  · exact h2
  · exact fun z hz => (differentiableAt_inv (N57_2Fin.H_ne hz)).neg.differentiableWithinAt
  · exact fun a _ b _ e => inv_injective (neg_injective e)
  · exact fun z hz => N57_2Fin.neg_inv_mem hz
  · exact continuousOn_const.mul (continuousOn_const.sub (continuousOn_const.mul N57_2Fin.arg_contH))

/-- **The field of a normalized code.** -/
theorem Cfl_eq (hs : ∀ s, (Z s).Simple) (hd : ∀ C ∈ Z.disks, C.U ⊆ half) (hj : InjOn (coverDisk u) Z.occupied) (hu : u ∈ H)
    (hc : ChtRel (Z .left) (Z .right) n c) (hn : Nrm n c) (hv : d.coverValid K w u Z c.cham) :
    ∀ j : ℤ, (∀ z ∈ H, c.ar z = d.arg z + j * fullTurn) → ∀ g, Cfl K u c g = shift (d.coverField K u g) (chi (dual K) * (j * fullTurn)) := by
  intro j h3 g
  obtain ⟨h1, h2, -⟩ := code_same hs hd hc hn hv
  have ok := okc_of hs hj hu hc
  have hG := cht_geom hc
  have hdi : DifferentiableOn ℂ (localCoord d.f) H := hc.hol.congr fun z hz => (h2 (subset_closure hz)).symm
  have hin : InjOn (localCoord d.f) H := fun z hz x hx e =>
    hG.ginj (subset_closure hz) (subset_closure hx) ((h2 (subset_closure hz)).trans (e.trans (h2 (subset_closure hx)).symm))
  have hA := N57_2Fin.proj_arg hdi hin hv.2.2.1.1 u
  set a : ℂ → ℝ := fun z => c.ar z + coverArgument (c.f z) with ha
  have hac : ContinuousOn (fun z => -chi (dual K) * a z + chi (dual K) * (j * fullTurn)) H :=
    (continuousOn_const.mul ((c.ar_cont).add ((N59_2Fin.lift_cover hu).1.comp hc.hol.continuousOn hc.up))).add continuousOn_const
  have e1 : d.coverField K u g = signedIn (dual K) (pullAdd hWin (cvo u ∘ c.f) (fun z => -chi (dual K) * a z + chi (dual K) * (j * fullTurn))
      (centeredOut (dual K) g)) := by
    show signedIn (dual K) (pullAdd hWin _ _ _) = _
    congr 1
    refine N14_1.pullAdd_congrOn (fun z hz => ?_) (fun z hz => ?_) _
    · show value (coverOut u (d.f (pt z))) = value (coverOut u (pt (c.f z)))
      rw [← h1 (pt_cl (subset_closure hz)), hc.val z (subset_closure hz)]
    · show -chi (dual K) * (d.projected u).arg z = _
      rw [hA z hz, ← h2 (subset_closure hz)]
      show _ = -chi (dual K) * (c.ar z + coverArgument (c.f z)) + _
      rw [h3 z hz]; ring
  have e2 : Cfl K u c g = signedIn (dual K) (shift (pullAdd hWin (cvo u ∘ c.f) (fun z => -chi (dual K) * a z + chi (dual K) * (j * fullTurn))
      (centeredOut (dual K) g)) (-(chi (dual K) * (j * fullTurn)))) := by
    show signedIn (dual K) (pullAdd hWin _ _ _) = _
    congr 1
    have h4 := N21_2Fin.pullAdd_shift (V := hWin) (U := hWin) ((cvo_diff hu).comp ok.hol ok.up) ok.inj ((cvo_mem hu).comp ok.up) hac 0
      (chi (dual K) * (j * fullTurn)) (g' := fun z => -chi (dual K) * a z) (fun z _ => by simp) (centeredOut (dual K) g)
    rw [N21_2.shift_zero_window, zero_sub] at h4
    exact h4
  rw [e2, signedIn_shift, neg_neg, ← e1]

/-- **No constant leaves a law invariant.** -/
theorem no_shift {ν : Measure HField} [IsProbabilityMeasure ν] {e : ℝ} (h : ν.map (fun g => shift g e) = ν) : e = 0 := by
  have key : ∀ e : ℝ, 0 < e → ν.map (fun g => shift g e) = ν → False := fun e he h => by
    obtain ⟨φ, hφ⟩ := N25_2Pin.exists_mass_one (V := hWin) ⟨Complex.I, show (0:ℝ) < Complex.I.im by simp⟩
    have hm : Measurable fun g : HField => g φ := LQGMetric.measurable_distOn_apply φ
    have h1 : ∀ x : ℝ, ν {g | g φ ≤ x} = ν {g | g φ ≤ x - e} := fun x => by
      have h0 : MeasurableSet {g : HField | g φ ≤ x} := hm measurableSet_Iic
      conv_lhs => rw [← h]
      rw [Measure.map_apply (N14_1.measurable_shift_c e) h0]
      congr 1; ext g
      show shift g e φ ≤ x ↔ g φ ≤ x - e
      rw [N21_2.shift_apply_window, hφ, mul_one, le_sub_iff_add_le]
    have h2 : ∀ x : ℝ, ∀ m : ℕ, ν {g | g φ ≤ x} = ν {g | g φ ≤ x - m * e} := fun x m => by
      induction m with
      | zero => simp
      | succ m ih => rw [ih, h1]; push_cast; rw [show x - (m + 1) * e = x - m * e - e by ring]
    have h3 : ∀ x : ℝ, ν {g | g φ ≤ x} = 0 := fun x => by
      have h4 : Tendsto (fun m : ℕ => ν {g | g φ ≤ x - m * e}) atTop (𝓝 (ν (⋂ m : ℕ, {g | g φ ≤ x - m * e}))) := by
        refine tendsto_measure_iInter_atTop (fun m => (hm measurableSet_Iic).nullMeasurableSet) (fun a b hab g hg => ?_) ⟨0, measure_ne_top _ _⟩
        have : (a:ℝ) * e ≤ b * e := mul_le_mul_of_nonneg_right (by exact_mod_cast hab) he.le
        have h0 : g φ ≤ x - b * e := hg
        show g φ ≤ x - a * e
        linarith
      have h5 : (⋂ m : ℕ, {g : HField | g φ ≤ x - m * e}) = ∅ := by
        ext g
        simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, not_le]
        obtain ⟨m, hm⟩ := exists_nat_gt ((x - g φ) / e)
        exact ⟨m, by have := (div_lt_iff₀ he).1 hm; linarith⟩
      rw [h5, measure_empty] at h4
      exact tendsto_nhds_unique (tendsto_const_nhds.congr (h2 x)) h4
    have h6 : (⋃ m : ℕ, {g : HField | g φ ≤ m}) = univ := eq_univ_of_forall fun g => mem_iUnion.2 (exists_nat_ge (g φ))
    have h7 : ν univ = 0 := by rw [← h6]; exact measure_iUnion_null fun m => h3 m
    rw [measure_univ] at h7
    exact one_ne_zero h7
  rcases lt_trichotomy e 0 with h1 | h1 | h1
  · refine absurd (key (-e) (by linarith) ?_) id
    conv_lhs => rw [← h]
    rw [Measure.map_map (N14_1.measurable_shift_c _) (N14_1.measurable_shift_c _)]
    convert Measure.map_id using 2
    funext g
    show shift (shift g e) (-e) = g
    rw [N21_2.shift_shift_window, add_neg_cancel, N21_2.shift_zero_window]
  · exact h1
  · exact absurd (key e h1 h) id

/-- **A cell of the root word has no original interval.** -/
theorem root_empty (hK : narrow K) (s : Side) (h : d.inherits K (s.rootWord K) u)
    (hc : ∀ p, {x : ℝ | d.chart u (realPt x) = p}.Countable) : d.genuine u = ∅ := by
  have hK0 : 0 < K := by linarith [hK.1]
  by_contra hne
  obtain ⟨x₀, hx₀⟩ := nonempty_iff_ne_empty.2 hne
  obtain ⟨hv, hl, hcr, -, hin, -, -⟩ := h
  have ho : IsOpen (d.genuine u) := isOpen_interior
  have hB : ({x : ℝ | d.chart u (realPt x) = pole} ∪ {x : ℝ | d.chart u (realPt x) = realPt 0} ∪ (d.b.changes : Set ℝ) ∪ {0}).Countable :=
    (((hc _).union (hc _)).union (Finset.countable_toSet _)).union (countable_singleton _)
  obtain ⟨x, hxj, hx⟩ : ∃ x ∈ d.genuine u, x ∉ ({x : ℝ | d.chart u (realPt x) = pole} ∪ {x : ℝ | d.chart u (realPt x) = realPt 0} ∪
      (d.b.changes : Set ℝ) ∪ {0}) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 ho x₀ hx₀
    have h1 : (ball x₀ ε).Countable := hB.mono fun x hx => hcon x (hb hx)
    have h2 := h1.measure_zero MeasureTheory.volume
    rw [Real.volume_ball] at h2
    have := ENNReal.ofReal_eq_zero.1 h2
    linarith
  simp only [mem_union, not_or] at hx
  obtain ⟨⟨⟨x1, x2⟩, x3⟩, x4⟩ := hx
  have hx0 : x ≠ 0 := x4
  obtain ⟨y, hy⟩ := N57_2Fin.front_half (interior_subset (s := {x : ℝ | d.chart u (realPt x) ∈ frontier half}) hxj) x1
  have hy0 : y ≠ 0 := fun h => x2 (by rw [h] at hy; exact hy)
  have e1 := (hin x hxj y hy).2 x3
  rw [N63_7Fin.outer_value hK s hy0] at e1
  obtain ⟨t, ht⟩ : ∃ s : Side, x ∈ s.ray := by
    rcases lt_or_gt_of_ne hx0 with h | h
    · exact ⟨.left, show 0 < (-1:ℝ) * x by linarith⟩
    · exact ⟨.right, show 0 < (1:ℝ) * x by linarith⟩
  have h3 := (N49_5Fin.value_bd hK0 hv hl hcr ht x3).2
  have h2 : π * chi (dual K) = (crit K + 2) * lam K := N17_1Fin.chi_crit hK0
  have hlam : 0 < lam K := N17_1Fin.lam_pos hK0
  have h4 := N62_5Fin.period_dual hK
  rw [e1, h2] at h3
  have hK1 := hK.1
  have hK2 := hK.2
  have k1 : 0 < (K - 4) * lam K := mul_pos (by linarith) hlam
  have k2 : 0 < (8 - K) * lam K := mul_pos (by linarith) hlam
  unfold crit at h3
  cases s <;> cases t <;> simp only [Side.sign, Side.rootHeight, Side.select, h4, reduceCtorEq, ite_true, ite_false] at h3 <;> nlinarith

end IGBlueprint.Lib.N64_6Fin
