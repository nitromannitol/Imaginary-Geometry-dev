import IGBlueprint.Lib.N19_1CorFill
import IGBlueprint.Lib.N17_1FinWord
import IGBlueprint.Lib.ExtMillerWuAd

/-!
# Node 19.1, corrected: the field whose counterflow is a given chord

`outS K w`: the step data whose returned word is `w` up to passive marks. `pastS K w x`: these data seen from `1/x`,
the data of the past of the chord up to its visit of `-x`; its values are read off the cumulatives of `w`
(`past_near`, `past_far`), and its returned word is legal for a filling word (`past_legal`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N19_1Cor

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.FlowLineLaw IGBlueprint.Lib.N17_1Fin
open InteractingSLE InteractingSLE.Sec7.StripSysField
open QuantumZipper (chiC)

variable {K : ℝ} {w : Word}

theorem heights_right (hw : w.ordered) {z : ℝ} (hz : 0 ≤ z) :
    w.heights K z = sleLambda K * (1 + w.cum .right z) := by
  rw [N7_1H.heights_eq, ite_eq_right (not_lt.2 hz), N14_1.cum_list']
  show sleLambda K * _ = _
  congr 2
  show _ = (w.right.map _).sum
  congr 1
  refine List.map_congr_left fun m hm => if_congr ?_ rfl rfl
  rw [abs_of_nonneg (N14_1.right_nonneg hw hm)]

theorem heights_left (hw : w.ordered) {z : ℝ} (hz : z < 0) (hm : z ∉ w.marks) :
    w.heights K z = -(sleLambda K * (1 + w.cum .left (-z))) := by
  rw [N7_1H.heights_eq, ite_eq_left hz, N14_1.cum_list', neg_mul]
  show -(sleLambda K * _) = _
  congr 3
  show _ = (w.left.map _).sum
  congr 1
  refine List.map_congr_left fun m hm' => if_congr ?_ rfl rfl
  rw [abs_of_nonpos (N14_1.left_nonpos hw hm'), neg_le_neg_iff]
  refine ⟨le_of_lt, fun h => lt_of_le_of_ne h fun h => hm ?_⟩
  rw [N7_1H.mem_marks]
  exact Or.inr (Or.inl ⟨m, hm', h.symm⟩)

/-- The data whose counterflow is the chord of `w`. -/
def outS (K : ℝ) (w : Word) : Steps :=
  ⟨returnData (-(Real.pi * chiC (dual K))) (-chiC (dual K)) (w.heights K), returnExcept (N7_1H.marksF w)⟩

theorem outS_valid : (outS K w).valid := isPiecewiseConstant_returnData _ _ (N7_1H.stepsOf_valid K w)

theorem outS_pos {z : ℝ} (hz : 0 < z) : (outS K w).value z = -w.heights K (-z⁻¹) - Real.pi * chiC (dual K) := by
  show returnData _ _ _ z = _
  simp only [returnData, liftBoundary, not_lt.2 hz.le, ite_false]
  ring

theorem outS_neg {z : ℝ} (hz : z < 0) : (outS K w).value z = -w.heights K (-z⁻¹) + Real.pi * chiC (dual K) := by
  show returnData _ _ _ z = _
  simp only [returnData, liftBoundary, hz, ite_true]
  ring

/-- The returned data are the heights. -/
theorem ret_outS {y : ℝ} (hy : y ≠ 0) :
    returnData (Real.pi * chiC (dual K)) (chiC (dual K)) (outS K w).value y = w.heights K y := by
  have e : -(-y⁻¹)⁻¹ = y := by rw [inv_neg, inv_inv, neg_neg]
  rcases lt_or_gt_of_ne hy with h | h
  · rw [ret_neg h, outS_pos (neg_pos.2 (inv_lt_zero.2 h)), e]; ring
  · rw [ret_pos h, outS_neg (neg_lt_zero.2 (inv_pos.2 h)), e]; ring

/-- The returned data of step data. -/
def retS (K : ℝ) (b : Steps) : Steps :=
  ⟨returnData (Real.pi * chiC (dual K)) (chiC (dual K)) b.value, returnExcept b.changes⟩

theorem retS_valid {b : Steps} (hb : b.valid) : (retS K b).valid := isPiecewiseConstant_returnData _ _ hb

/-- **Reading a cumulative off the data.** -/
theorem cum_of_value (hK : 0 < K) {b : Steps} (hb : b.valid) {s : Side} {r c : ℝ} (hr : 0 ≤ r)
    (h : ∀ᶠ z in 𝓝[>] r, z ∉ (b.changes.image fun y => s.sign * y) →
      b.value (s.sign * z) = s.sign * (sleLambda K * (1 + c))) :
    (b.word K 0 0).cum s r = c := by
  have h1 := N5_2Fin.cum_out hK hb 0 0 s hr
  have h2 : N5_2Fin.outL b.value s (s.sign * r + 0) = s.sign * (sleLambda K * (1 + c)) := by
    have h3 := h.and (ExtMillerWu.finset_out (b.changes.image fun y => s.sign * y) r
      (nhdsWithin_mono (s := Ioi r) (t := {r}ᶜ) r fun y hy => ne_of_gt hy))
    cases s
    · refine N5_2Fin.limL_eq ?_
      have h4 : Tendsto (fun z : ℝ => -z) (𝓝[<] (Side.left.sign * r + 0)) (𝓝[>] r) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have : Tendsto (fun z : ℝ => -z) (𝓝 (Side.left.sign * r + 0)) (𝓝 (-(Side.left.sign * r + 0))) :=
            continuous_neg.tendsto _
          rw [show -(Side.left.sign * r + 0) = r by simp [Side.sign]] at this
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with z hz
          have : z < -1 * r + 0 := hz
          show r < -z
          linarith
      filter_upwards [h4.eventually h3] with z hz
      have := hz.1 hz.2
      rwa [show Side.left.sign * -z = z by simp [Side.sign]] at this
    · refine N5_2Fin.limR_eq ?_
      rw [show Side.right.sign * r + 0 = r by simp [Side.sign]]
      filter_upwards [h3] with z hz
      have := hz.1 hz.2
      rwa [show Side.right.sign * z = z by simp [Side.sign]] at this
  rw [h2, zero_mul, add_zero, mul_assoc] at h1
  have hs : s.sign ≠ 0 := by cases s <;> simp [Side.sign]
  have h5 := mul_left_cancel₀ (lam_pos hK).ne' (mul_left_cancel₀ hs h1)
  linarith

theorem sign_image {J : Finset ℝ} {s : Side} {z : ℝ} (h : z ∉ J.image fun y => s.sign * y) : s.sign * z ∉ J :=
  fun h' => h (Finset.mem_image.2 ⟨_, h', by cases s <;> simp [Side.sign]⟩)

/-- The word of the counterflow of `outS`. -/
def outW (K : ℝ) (w : Word) : Word := (retS K (outS K w)).word K 0 0

theorem outW_cum (hK : 0 < K) (hw : w.ordered) (s : Side) {r : ℝ} (hr : 0 ≤ r) :
    (outW K w).cum s r = w.cum s r := by
  obtain ⟨-, h2, -⟩ := N7_1N.norm_word hK hw
  rw [← h2]
  refine cum_of_value hK (retS_valid outS_valid) hr ?_
  have h3 := N5_2Fin.cum_out hK (N7_1H.stepsOf_valid K w) 0 0 s hr
  rw [zero_mul, add_zero, mul_assoc] at h3
  have h6 : ∀ z, r < z → (retS K (outS K w)).value (s.sign * z) = w.heights K (s.sign * z) := fun z hz =>
    ret_outS (mul_ne_zero (by cases s <;> simp [Side.sign]) (by linarith))
  cases s
  · have h4 : Tendsto (fun z : ℝ => Side.left.sign * z) (𝓝[>] r) (𝓝[<] (Side.left.sign * r + 0)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · rw [add_zero]
        exact ((continuous_const.mul continuous_id).tendsto r).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with z hz
        have : r < z := hz
        show -1 * z < -1 * r + 0
        linarith
    filter_upwards [h4.eventually (N5_2Fin.eventually_limL (N7_1H.stepsOf_valid K w) _), self_mem_nhdsWithin]
      with z h5 h7 _
    rw [h6 z h7]; exact h5.2.trans h3.symm
  · have e : Side.right.sign * r + 0 = r := by simp [Side.sign]
    have h5 := N5_2Fin.eventually_limR (N7_1H.stepsOf_valid K w) r
    rw [e] at h3
    filter_upwards [h5, self_mem_nhdsWithin] with z h5 h7 _
    rw [h6 z h7]
    refine Eq.trans ?_ h3.symm
    rw [show Side.right.sign * z = z by simp [Side.sign]]
    exact h5.2

theorem outW_facts (hK : 0 < K) (hw : w.ordered) :
    (outW K w).ordered ∧ chordal K (outW K w) = chordal K w := by
  have h4 : (outW K w).ordered := N5_2.word_ordered _ _ _ _
  exact ⟨h4, N14_1.chordal_eq_of_cum hK h4 hw fun s r hr => outW_cum hK hw s hr⟩

/-- The data seen from `1/x`. -/
def pastS (K : ℝ) (w : Word) (x : ℝ) : Steps :=
  ⟨fun y => (outS K w).value (y + x⁻¹), (outS K w).changes.image (· - x⁻¹)⟩

variable {x : ℝ}

theorem mem_pastS {y : ℝ} : y ∈ (pastS K w x).changes ↔ y + x⁻¹ ∈ (outS K w).changes := by
  constructor
  · intro h
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h
    simpa using hz
  · exact fun h => Finset.mem_image.2 ⟨_, h, add_sub_cancel_right _ _⟩

theorem pastS_valid : (pastS K w x).valid := by
  intro y hy
  have h2 := outS_valid (K := K) (w := w) _ (fun h => hy (mem_pastS.2 h))
  have h3 : Tendsto (fun z : ℝ => z + x⁻¹) (𝓝 y) (𝓝 (y + x⁻¹)) := (continuous_id.add continuous_const).tendsto y
  exact h3.eventually h2

theorem mark_of_past {y : ℝ} (hy : y ∉ (pastS K w x).changes) : y + x⁻¹ ≠ 0 ∧ -(y + x⁻¹)⁻¹ ∉ w.marks := by
  rw [mem_pastS] at hy
  refine ⟨ne_zero_of_notMem_returnExcept hy, fun h => hy ?_⟩
  rw [← N7_1H.coe_marksF] at h
  exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨_, h, by rw [inv_neg, inv_inv, neg_neg]⟩)

/-- The data beyond `-1/x`: the left cumulatives. -/
theorem past_near (hK : 0 < K) (hw : w.ordered) {y : ℝ} (h : -x⁻¹ < y) (hy : y ∉ (pastS K w x).changes) :
    (pastS K w x).value y = sleLambda K * (w.cum .left (y + x⁻¹)⁻¹ - crit K - 1) := by
  have h0 : 0 < y + x⁻¹ := by linarith
  show (outS K w).value _ = _
  rw [outS_pos h0, heights_left hw (neg_lt_zero.2 (inv_pos.2 h0)) (mark_of_past hy).2, chi_crit hK, neg_neg]
  ring

/-- The data before `-1/x`: the right cumulatives. -/
theorem past_far (hK : 0 < K) (hw : w.ordered) {y : ℝ} (h : y < -x⁻¹) :
    (pastS K w x).value y = sleLambda K * (crit K + 1 - w.cum .right (-(y + x⁻¹)⁻¹)) := by
  have h0 : y + x⁻¹ < 0 := by linarith
  show (outS K w).value _ = _
  rw [outS_neg h0, heights_right hw (neg_nonneg.2 (inv_lt_zero.2 h0).le), chi_crit hK]
  ring

/-- The word of the past. -/
def pastW (K : ℝ) (w : Word) (x : ℝ) : Word := (retS K (pastS K w x)).word K 0 0

theorem notMem_ret {S : Finset ℝ} {y : ℝ} (hy : y ∉ returnExcept S) : -y⁻¹ ∉ S := fun h =>
  hy (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨_, h, by rw [inv_neg, inv_inv, neg_neg]⟩))

/-- **The word of the past is legal.** -/
theorem past_legal (hK : 4 < K) (hx : 0 < x) (hw : w.filling K) : (pastW K w x).legal := by
  have hK0 : 0 < K := by linarith
  have hl := lam_pos hK0
  have hc : -2 < crit K := by unfold crit; linarith
  have hx' := inv_pos.2 hx
  have key : ∀ y, y ∉ (pastS K w x).changes → -x⁻¹ < y →
      -(sleLambda K * (crit K + 3)) < (pastS K w x).value y := by
    intro y hy h
    rw [past_near hK0 hw.1.1 h hy]
    have := hw.1.2 .left (y + x⁻¹)⁻¹ (inv_nonneg.2 (by linarith))
    nlinarith
  refine ExtMillerWu.legal_of_heights hK0 (retS_valid pastS_valid) (fun y hy hyJ => ?_)
    fun y hy hyJ => ?_
  · show -sleLambda K < returnData _ _ (pastS K w x).value y + 0 * chi K
    rw [ret_pos hy, zero_mul, add_zero, chi_crit hK0]
    have hyJ' := notMem_ret hyJ
    have hne : -y⁻¹ ≠ -x⁻¹ := fun h => (mark_of_past hyJ').1 (by rw [h, neg_add_cancel])
    rcases lt_or_gt_of_ne hne with h | h
    · rw [past_far hK0 hw.1.1 h]
      have := hw.1.2 .right (-(-y⁻¹ + x⁻¹)⁻¹) (neg_nonneg.2 (inv_nonpos.2 (by linarith)))
      nlinarith
    · rw [past_near hK0 hw.1.1 h hyJ']
      have := hw.2 .left (-y⁻¹ + x⁻¹)⁻¹ (inv_nonneg.2 (by linarith))
      nlinarith
  · show returnData _ _ (pastS K w x).value y + 0 * chi K < sleLambda K
    rw [ret_neg hy, zero_mul, add_zero, chi_crit hK0]
    have := key _ (notMem_ret hyJ) (by linarith [inv_lt_zero.2 hy])
    nlinarith

end IGBlueprint.Lib.N19_1Cor
