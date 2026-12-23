import IGBlueprint.Lib.N47_2FinSliRun
import IGBlueprint.Lib.N47_2FinSli
import IGBlueprint.Lib.N33_1FinBd
import IGBlueprint.Lib.N8_1FinSb
import IGBlueprint.Lib.N8_2FinHgt
import IGBlueprint.Lib.N42_1FinMRoot

/-!
# Node 47.2, the word of the counterflow at the tip

`ret_eq`: the data of the text seen from infinity are the returned data of the first paper. `inner_legal`: if the walks with the angles
`π/2` and `-π/2` are permitted, the word of the counterflow is legal. `measurable_inner`: this word is a measurable function of the word
and of the angle at the tip.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N47_2Fin.Wal

open IGBlueprint IGBlueprint.Lib
open InteractingSLE.PiecewiseConstantBoundaryData (jumpSet leftLim rightLim)
open InteractingSLE.Sec7.StripSysField (returnData returnExcept liftBoundary)

variable {K : ℝ}

theorem ret_eq (K : ℝ) (b : Steps) : b.exchangeBanks (π * chi (dual K)) = N19_1Cor.retS K b := by
  unfold Steps.exchangeBanks N19_1Cor.retS
  congr 1
  funext x
  show -b.value (-x⁻¹) + (if x < 0 then -(π * chi (dual K)) else π * chi (dual K)) =
    -b.value (-x⁻¹) + π * chi (dual K) + chi (dual K) * (if x < 0 then -(2 * Real.pi) else 0)
  split_ifs <;> ring

theorem inner_eq (K : ℝ) (b : Steps) : b.innerWord K = (N19_1Cor.retS K b).word K 0 0 := by
  unfold Steps.innerWord
  rw [ret_eq]

theorem inner_ordered (b : Steps) : (b.innerWord K).ordered := N5_2.word_ordered _ _ _ _

/-- **The word of the counterflow is legal.** -/
theorem inner_legal (hK : 4 < K) {b : Steps} (hb : b.valid) (ha : b.permits (dual K) tipPlan) : (b.innerWord K).legal := by
  have hK0 : 0 < K := by linarith
  have hk := dual_flowing hK
  obtain ⟨c1, c2, c3⟩ := consts hK
  have ho := inner_ordered (K := K) b
  obtain ⟨S, hS, hh⟩ := N33_1FinBd.word_heights hK0 (N19_1Cor.retS_valid (K := K) hb)
  rw [← inner_eq] at hh
  refine ⟨ho, fun s r hr => ?_⟩
  have hfin : ((fun z : ℝ => s.sign * z) ⁻¹' (S ∪ (b.innerWord K).marks ∪ (fun y : ℝ => -y⁻¹) ⁻¹' b.changes)).Finite := by
    refine ((hS.union ?_).union ?_).preimage fun a _ b _ e => mul_left_cancel₀ (N7_3Fin.sign_ne s) e
    · rw [← N7_1H.coe_marksF]; exact Finset.finite_toSet _
    · refine (Finset.finite_toSet _).preimage fun a _ c _ e => ?_
      exact inv_injective (neg_injective e)
  obtain ⟨z, h1, h2, h3⟩ := ((N7_3Fin.cum_right_cont ho s r).and ((N8_2Fin.ne_of_finite hfin r).and self_mem_nhdsWithin)).exists
  have hz : 0 < z := hr.trans_lt h3
  have hray : s.sign * z ∈ s.ray := by
    show 0 < s.sign * (s.sign * z)
    rw [← mul_assoc, N7_3Fin.sign_sq, one_mul]; exact hz
  have hn1 : s.sign * z ∉ S := fun h => h2 (Or.inl (Or.inl h))
  have hn2 : s.sign * z ∉ (b.innerWord K).marks := fun h => h2 (Or.inl (Or.inr h))
  have hn3 : -(s.sign * z)⁻¹ ∉ b.changes := fun h => h2 (Or.inr h)
  have e1 := N42_1Fin.heights_cum (k := K) ho hray hn2
  have hab : |s.sign * z| = z := by cases s <;> simp [Side.sign, abs_of_pos hz]
  rw [hab, h1, hh _ hn1, ← ret_eq] at e1
  change -b.value (-(s.sign * z)⁻¹) + (if s.sign * z < 0 then -(π * chi (dual K)) else π * chi (dual K)) = _ at e1
  have hx : 0 < s.opp.sign * -(s.sign * z)⁻¹ := by
    cases s <;> simp [Side.sign, Side.opp, hz]
  have hp := ha (foreverTurn (Side.θ s.opp) s.opp) (by cases s <;> simp [tipPlan, Side.opp]) s.opp _ hx hn3
  change avoid (dual K) - 2 < -1 + s.opp.sign * (b.value (-(s.sign * z)⁻¹) + (-s.opp.sign * π / 2) * chi (dual K)) / lam (dual K) at hp
  rw [← sub_lt_iff_lt_add', lt_div_iff₀ c3] at hp
  have hif : (if s.sign * z < 0 then -(π * chi (dual K)) else π * chi (dual K)) = s.sign * (π * chi (dual K)) := by
    cases s
    · exact (ite_eq_left (show (-1 : ℝ) * z < 0 by linarith)).trans (by show _ = (-1 : ℝ) * _; ring)
    · exact (ite_eq_right (show ¬ (1 : ℝ) * z < 0 by linarith)).trans (by show _ = (1 : ℝ) * _; ring)
  rw [hif] at e1
  set B := b.value (-(s.sign * z)⁻¹)
  set X := (b.innerWord K).cum s r
  have hv : lam K * (1 + X) = -s.sign * B + π * chi (dual K) := by
    cases s <;> simp only [Side.sign] at e1 ⊢ <;> linarith
  have hw : -(lam K) < lam K * (1 + X) := by
    rw [hv, c1, c2]
    unfold avoid at hp
    cases s <;> simp only [Side.sign, Side.opp] at hp ⊢ <;> nlinarith
  have hl : 0 < lam K := N40_2Rep.lam_pos hK0
  by_contra hcon
  rw [not_lt] at hcon
  nlinarith

/-! ### Measurability -/

theorem lims {b : Steps} (hb : b.valid) {y : ℝ} (hy : y ∉ b.changes) : leftLim b.value y = rightLim b.value y := by
  obtain ⟨z, h1, h2⟩ := ((N5_2Fin.eventually_limL hb y).and (nhdsWithin_le_nhds (hb y hy))).exists
  obtain ⟨z', h1', h2'⟩ := ((N5_2Fin.eventually_limR hb y).and (nhdsWithin_le_nhds (hb y hy))).exists
  exact (h1.2.symm.trans h2).trans (h1'.2.symm.trans h2').symm

/-- The word of the heights of a word of step data is this word. -/
theorem fw_word (hK : 0 < K) {b : Steps} (hb : b.valid) : (b.word K 0 0).atNewRoot K 0 = b.word K 0 0 := by
  obtain ⟨S, hS, hh⟩ := N33_1FinBd.word_heights hK hb
  have hh' : ∀ y ∉ hS.toFinset, (b.word K 0 0).heights K y = b.value y := fun y hy => hh y (by simpa using hy)
  have hL := InteractingSLE.Restart.leftLim_congr hh'
  have hR := InteractingSLE.Restart.rightLim_congr hh'
  have hJ : jumpSet ((b.word K 0 0).heights K) (b.word K 0 0).breaks = jumpSet b.value b.changes := by
    ext y
    unfold jumpSet
    simp only [Finset.mem_filter]
    rw [hL, hR]
    refine ⟨fun h => ⟨?_, h.2⟩, fun h => ⟨?_, h.2⟩⟩
    · by_contra hn
      exact h.2 (lims hb hn)
    · by_contra hn
      have h2 := h.2
      rw [← hL, ← hR] at h2
      exact h2 (lims (N7_3Fin.breaks_valid (b.word K 0 0) K) hn)
  have hm : N8_1Fin.jmark K ((b.word K 0 0).heights K) 0 = N8_1Fin.jmark K b.value 0 := by
    funext y; unfold N8_1Fin.jmark; rw [hL, hR]
  have e1 : ((b.word K 0 0).atNewRoot K 0).left = (b.word K 0 0).left := by
    unfold Word.atNewRoot
    rw [N8_1Fin.word_left, hJ, hL, hm]
    exact (N8_1Fin.word_left _ _ _).symm
  have e2 : ((b.word K 0 0).atNewRoot K 0).right = (b.word K 0 0).right := by
    unfold Word.atNewRoot
    rw [N8_1Fin.word_right, hJ, hR, hm]
    exact (N8_1Fin.word_right _ _ _).symm
  exact Eq.trans (Eq.trans rfl (congrArg₂ Word.mk e1 e2)) rfl

/-- The words of step data. -/
def norms (K : ℝ) : Set Word := {v | v.ordered ∧ v.atNewRoot K 0 = v}

theorem measurableSet_norms : MeasurableSet (norms K) :=
  (N42_1Fin.measurableSet_ordered measurable_id).inter (measurableSet_eq_fun (N42_1Fin.measurable_atNewRoot measurable_id K measurable_const)
    measurable_id)

/-- The right limits of the heights at the rational points. -/
def reads (K : ℝ) (v : Word) : ℚ → ℝ := fun q => rightLim (v.heights K) q

theorem measurable_reads : Measurable (reads K) :=
  measurable_pi_iff.2 fun _ => N42_1Fin.measurable_rightLim measurable_id K measurable_const

theorem reads_inj (hK : 0 < K) {v w : Word} (hv : v ∈ norms K) (hw : w ∈ norms K) (h : reads K v = reads K w) : v = w := by
  have hS : ((v.breaks ∪ w.breaks : Finset ℝ) : Set ℝ).Finite := Finset.finite_toSet _
  have h1 : ∀ y ∉ ((v.breaks ∪ w.breaks : Finset ℝ) : Set ℝ), v.heights K y = w.heights K y := by
    intro y hy
    rw [Finset.mem_coe, Finset.mem_union, not_or] at hy
    have e1 := (N7_3Fin.breaks_valid v K y hy.1).and (N7_3Fin.breaks_valid w K y hy.2)
    obtain ⟨U, hU, hUo, hyU⟩ := eventually_nhds_iff.1 e1
    obtain ⟨q, hq⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open hUo ⟨y, hyU⟩
    have e2 : ∀ {u : Word}, (∀ z ∈ U, u.heights K z = u.heights K y) → reads K u q = u.heights K y := by
      intro u hu
      obtain ⟨z, h2, h3⟩ := ((N5_2Fin.eventually_limR (N7_3Fin.breaks_valid u K) (q : ℝ)).and
        (nhdsWithin_le_nhds (hUo.mem_nhds hq))).exists
      exact h2.2.symm.trans (hu z h3)
    rw [← e2 fun z hz => (hU z hz).1, ← e2 fun z hz => (hU z hz).2, h]
  have hc := N8_4Fin.cum_of_heights hK hv.1 hw.1 hS h1
  have he := N14_1.heights_eq_of_cum (k := K) hv.1 hw.1 hc
  rw [← hv.2, ← hw.2]
  unfold Word.atNewRoot
  rw [N8_2Fin.breaks_eq, N8_2Fin.breaks_eq, N14_1.word_congr_jumps (N14_1.jumpSet_eq hK he), he]

/-- **A family of words of step data is measurable if the right limits of the data are measurable.** -/
theorem measurable_words (hK : 0 < K) {X : Type} [MeasurableSpace X] {b : X → Steps} (hb : ∀ x, (b x).valid)
    (hm : ∀ q : ℚ, Measurable fun x => rightLim (b x).value q) : Measurable fun x => (b x).word K 0 0 := by
  have hs : ∀ x, (b x).word K 0 0 ∈ norms K := fun x => ⟨N5_2.word_ordered _ _ _ _, fw_word hK (hb x)⟩
  have := (measurableSet_norms (K := K)).standardBorel
  have hE : MeasurableEmbedding (fun v : norms K => reads K v) :=
    (measurable_reads.comp measurable_subtype_coe).measurableEmbedding fun v w h => Subtype.ext (reads_inj hK v.2 w.2 h)
  have h1 : Measurable fun x => (⟨(b x).word K 0 0, hs x⟩ : norms K) := by
    refine hE.measurable_comp_iff.1 (measurable_pi_iff.2 fun q => ?_)
    obtain h2 : (fun x => rightLim ((b x).word K 0 0 |>.heights K) q) = fun x => rightLim (b x).value q := by
      funext x
      obtain ⟨S, hS, hh⟩ := N33_1FinBd.word_heights hK (hb x)
      exact congrFun (InteractingSLE.Restart.rightLim_congr (J := hS.toFinset) fun y hy => hh y (by simpa using hy)) _
    show Measurable fun x => rightLim ((b x).word K 0 0 |>.heights K) q
    rw [h2]
    exact hm q
  exact measurable_subtype_coe.comp h1

/-- **The word of the counterflow at the tip is a measurable function of the word and the angle at the tip.** -/
theorem measurable_inner (hK : 4 < K) : Measurable fun p : Word × ℝ => (tipSteps (dual K) p.1 p.2).innerWord K := by
  have hK0 : 0 < K := by linarith
  simp only [inner_eq]
  have hv : ∀ p : Word × ℝ, (N19_1Cor.retS K (tipSteps (dual K) p.1 p.2)).valid := fun p => N19_1Cor.retS_valid (tipSteps_valid _ _)
  refine measurable_words hK0 hv fun q => ?_
  have hval : ∀ y : ℝ, Measurable fun p : Word × ℝ => (N19_1Cor.retS K (tipSteps (dual K) p.1 p.2)).value y := fun y => by
    show Measurable fun p : Word × ℝ => -(p.1.heights (dual K) (-y⁻¹) + -p.2 * chi (dual K)) + π * chi (dual K) +
      chi (dual K) * liftBoundary y
    exact (((N42_1Fin.measurable_heights measurable_fst _ measurable_const).add (measurable_snd.neg.mul_const _)).neg.add_const _).add_const _
  refine measurable_of_tendsto_metrizable (f := fun (n : ℕ) (p : Word × ℝ) =>
    (N19_1Cor.retS K (tipSteps (dual K) p.1 p.2)).value ((q : ℝ) + 1 / ((n : ℝ) + 1))) (fun n => hval _)
    (tendsto_pi_nhds.2 fun p => ?_)
  have h1 := N5_2Fin.eventually_limR (hv p) (q : ℝ)
  have h2 : Tendsto (fun n : ℕ => (q : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝[>] (q : ℝ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (q : ℝ)
    · show (q : ℝ) < q + 1 / ((n : ℝ) + 1)
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  exact tendsto_const_nhds.congr' ((h2.eventually h1).mono fun n hn => hn.2.symm)

end IGBlueprint.Lib.N47_2Fin.Wal
