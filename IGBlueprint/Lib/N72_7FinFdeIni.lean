import IGBlueprint.Lib.N72_7FinFdeTip
import IGBlueprint.Lib.N49_3FinStr
import IGBlueprint.Lib.N43_2FinChd
import IGBlueprint.Lib.N33_1FinBd
import IGBlueprint.Lib.N56_9FinTarget
import IGBlueprint.Lib.N42_1FinWorks

/-!
# Node 72.7: `InitStep`

**`initStep : InitStep`**: the data `dat k m b F` seen from `m` are the heights of the retargeted word, with more points in the list of the changes. At the points `x < -m`
the data `b` are read beyond `m`, where they are known, so each angle below `θ + π` is permitted there. The first states are linked by the target map itself.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Fot.Tu.Fde

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Fin (realPt_inj realPt_zero)

variable {k θ m : ℝ} {b : Steps}

/-- The data seen from `m`: the heights of the retargeted word. `F` are more points at which nothing is claimed. -/
def dat (k m : ℝ) (b : Steps) (F : Finset ℝ) : Steps :=
  ⟨((b.word k 0 0).retarget k m).heights k, N7_1H.marksF ((b.word k 0 0).retarget k m) ∪ F⟩

theorem dat_valid (F : Finset ℝ) : (dat k m b F).valid := fun y hy =>
  N7_1H.stepsOf_valid k ((b.word k 0 0).retarget k m) y fun h => hy (Finset.mem_union_left _ h)

theorem dat_law (hk : 0 < k) (hb : b.valid) (hm : 0 < m) (F : Finset ℝ) : b.law.map (targetField k m) = (dat k m b F).law := by
  rw [← N42_1Fin.field_word hk hb, N49_3Fin.target_law hk (N5_2.word_ordered b k 0 0) hm.ne', ← N43_2Fin.law_stepsOf]
  exact N47_2Fin.law_congr (N7_1H.stepsOf_valid k _) (dat_valid F) finite_empty fun _ _ => rfl

/-- The values, off a finite set which contains `-m` and the images of the changes. -/
theorem dat_value (hk : 0 < k) (hb : b.valid) (hm : 0 < m) : ∃ F : Finset ℝ, ∀ x ∉ F, m + 1 * x ≠ 0 ∧ mr m 1 x ∉ b.changes ∧
    ((b.word k 0 0).retarget k m).heights k x = b.value (mr m 1 x) + if m + 1 * x < 0 then 2 * π * chi k else 0 := by
  obtain ⟨S₁, h1, k1⟩ := N33_1FinBd.heights_retarget (N5_2.word_ordered b k 0 0) hk hm.ne' fun h => absurd h (not_lt.2 hm.le)
  obtain ⟨S₂, h2, k2⟩ := N33_1FinBd.word_heights hk hb
  have h3 := h1.union (fin_mr hm one_pos (h2.union b.changes.finite_toSet))
  refine ⟨h3.toFinset, fun x hx => ?_⟩
  rw [Finite.mem_toFinset] at hx
  have h4 : mr m 1 x ∉ S₂ ∪ (b.changes : Set ℝ) := fun h => hx (Or.inr (Or.inr h))
  refine ⟨ne_pt one_pos fun h => hx (Or.inr (Or.inl h)), fun h => h4 (Or.inr h), ?_⟩
  rw [k1 x fun h => hx (Or.inl h), ← k2 _ fun h => h4 (Or.inl h)]
  unfold N33_1FinBd.turnAt mr
  rw [ite_eq_right (not_lt.2 hm.le), sub_zero, one_mul, add_comm x m]
  split_ifs <;> ring

/-- Beyond `m` the value is known. -/
theorem far_value (hk : 0 < k) (hF : Far k θ m b) {y : ℝ} (hy : m ≤ y) : b.value y = lam k * (k - 3) - θ * chi k := by
  have h1 := (hF y hy).2
  have hl : lam k ≠ 0 := (N7_3Fin.lam_pos hk).ne'
  unfold Steps.reading at h1
  simp only [Side.sign] at h1
  field_simp at h1
  linarith

theorem dat_per (hk : flowing k) (hF : Far k θ m b) (hm : 0 < m) {F : Finset ℝ} (h : ∀ x ∉ F, m + 1 * x ≠ 0 ∧ mr m 1 x ∉ b.changes ∧
    ((b.word k 0 0).retarget k m).heights k x = b.value (mr m 1 x) + if m + 1 * x < 0 then 2 * π * chi k else 0) {φ : ℝ} (hφ : φ < θ + π) (hP : Per k φ b) :
    Per k φ (dat k m b F) := by
  intro s x hx hn
  obtain ⟨h1, h2, h3⟩ := h x fun h' => hn (Finset.mem_union_right _ h')
  show avoid k - 2 < -1 + s.sign * (((b.word k 0 0).retarget k m).heights k x + φ * chi k) / lam k
  rw [h3]
  have hl : 0 < lam k := N7_3Fin.lam_pos hk.1
  rcases lt_or_gt_of_ne h1 with h4 | h4
  · have h5 := far_value hk.1 hF (mr_gt hm one_pos h4).le
    have hs : s.sign = -1 := by
      cases s with
      | left => rfl
      | right => have h6 : 0 < (1 : ℝ) * x := hx; linarith
    have h7 := chi_lam hk.1
    have h8 : 0 < chi k := by
      have h9 : 0 < 2 * π * chi k := h7 ▸ mul_pos hl (by linarith [hk.2])
      exact pos_of_mul_pos_right h9 (by positivity)
    rw [h5, ite_eq_left h4, hs, h7]
    have h10 : (φ - θ) * chi k < lam k * (2 - k / 2) := by
      have : (φ - θ) * chi k < π * chi k := mul_lt_mul_of_pos_right (by linarith) h8
      linarith
    have h11 : (φ - θ) * chi k / lam k < 2 - k / 2 := by rw [div_lt_iff₀ hl]; linarith
    have h12 : (-1 : ℝ) + -1 * (lam k * (k - 3) - θ * chi k + lam k * (4 - k) + φ * chi k) / lam k = -2 - (φ - θ) * chi k / lam k := by field_simp; ring
    rw [h12]; unfold avoid; linarith
  · rw [ite_eq_right (not_lt.2 h4.le), add_zero]
    exact hP s _ ((mr_ray hm one_pos h4).2 hx) h2

/-! ### The first states -/

theorem mv_one (m : ℝ) (z : Sph) : mv m 1 z = targetMap m z := by
  show targetMap m (dilation 1 z) = _
  congr 1
  induction z using OnePoint.rec with
  | infty => rfl
  | coe u => show pt (((1 : ℝ) : ℂ) * u) = pt u; rw [Complex.ofReal_one, one_mul]

theorem tf_one (m k : ℝ) (h : HField) : tf m 1 k h = targetField k m h := by
  unfold tf targetField
  simp only [Complex.ofReal_one, one_mul]

theorem const_map {f : SphereMap} {p : Sph} : (Curve.const p).map f = Curve.const (f p) := 
  N47_2Fin.map_ofFun continuousOn_const ((continuousOn_singleton f p).mono (by rintro _ ⟨_, _, rfl⟩; rfl))

theorem initStep : InitStep := by
  intro k θ m b hk hb hm hF
  obtain ⟨F, hval⟩ := dat_value hk.1 hb hm
  refine ⟨dat k m b F, dat_valid F, dat_law hk.1 hb hm F, fun φ hφ hP => dat_per hk hF hm hval hφ hP, fun h U V => ?_⟩
  have hA : N7_4Fin.Aeq (fun x => (dat k m b F).value (x + 0)) fun x => b.value (mr m 1 x + 0) + if m + 1 * x < 0 then 2 * π * chi k else 0 :=
    ⟨F, F.finite_toSet, fun x hx => by simp only [add_zero]; exact (hval x hx).2.2⟩
  have hN : ∀ z, m ≤ z → Cl b.value (z + 0) := fun z hz => by
    rw [add_zero]
    exact ⟨b.value z, (hb z (hF z hz).1).filter_mono nhdsWithin_le_nhds⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := words_link hk.1 hb (dat_valid F) hm one_pos hA hN
  refine ⟨hm, one_pos, rfl, rfl, rfl, fun z _ => ?_, ?_, h1, h2, h3, h4, h5, ?_, ?_⟩
  · show targetMap m (translate ((0 : ℝ) : ℂ) z) = translate ((0 : ℝ) : ℂ) (mv m 1 z)
    rw [N42_1Fin.translate_zero, mv_one]; rfl
  · show (Curve.const (realPt 0)).map (targetMap m) = Curve.const (realPt 0)
    rw [const_map]
    refine congrArg Curve.const ((ite_eq_right fun h0 => hm.ne' ?_).trans (congrArg pt ?_))
    · have h7 : ((0 : ℝ) : ℂ) = -(m : ℂ) := h0
      have h8 : (0 : ℝ) = -m := by exact_mod_cast h7
      linarith
    · simp
  · obtain ⟨S, hS, h6⟩ := word_aeq hk.1 hb 0
    refine ⟨S, hS, fun y hy hmy => ?_⟩
    show (b.word k 0 0).heights k y = lam k * (k - 3) - (θ - 0) * chi k
    rw [h6 y hy, sub_zero]; beta_reduce; rw [add_zero]; exact far_value hk.1 hF hmy.le
  · show pullAdd hWin (fun z => z + ((0 : ℝ) : ℂ)) (fun _ => 0) (targetField k m h) = tf m 1 k (pullAdd hWin (fun z => z + ((0 : ℝ) : ℂ)) (fun _ => 0) h)
    rw [N42_1Fin.pullAdd_zero, N42_1Fin.pullAdd_zero, tf_one]

end IGBlueprint.Lib.N72_7Fin.Fot.Tu.Fde
