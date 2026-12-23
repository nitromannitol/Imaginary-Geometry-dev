import IGBlueprint.Lib.N8_2FinCov
import IGBlueprint.Lib.N8_2FinExt
import IGBlueprint.Lib.N8_2FinAx
import IGBlueprint.Lib.N8_1FinTip

/-!
# Node 8.2: the remaining wall after a last piece from a remote mark

`wall_one`: a wall whose values are those of `P`, moved by `T`, up to `r₁` and zero beyond, is `P`, moved,
with one more step at `r₁`. `flip_one`: the flipped walls. `one_data`: the values of the remaining wall
after a last piece from the remote mark `Y`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Classical

namespace IGBlueprint.Lib.N8_2Fin

open IGBlueprint
open IGBlueprint.Lib.N8_1Fin
open IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N17_2Chart (aff)

/-! ### Walls -/

theorem val_ext {u v : Wall} {S : Set ℝ} (hS : S.Finite) (h : ∀ r, 0 < r → r ∉ S → u.val r = v.val r)
    {r : ℝ} (hr : 0 ≤ r) : u.val r = v.val r := by
  obtain ⟨z, h1, h2, h3, h4⟩ := ((val_right u r).and ((val_right v r).and
    (((N8_4Fin.off_finite hS r).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin))).exists
  have h5 : r < z := h4
  rw [← h1, ← h2, h z (hr.trans_lt h5) (h3 h5.ne')]

theorem val_append (b : ℝ) (l : Marks) (r₁ d r : ℝ) : (⟨b, l ++ [(r₁, d)]⟩ : Wall).val r =
    (⟨b, l⟩ : Wall).val r + if r₁ ≤ r then d else 0 := by
  rw [val_eq, val_eq]
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero]
  ring

theorem val_top {P : Wall} {r : ℝ} (h : ∀ m ∈ P.steps, m.1 ≤ r) : P.val r = P.top := by
  rw [val_eq, top_eq]
  congr 2
  exact List.map_congr_left fun m hm => ite_eq_left (h m hm)

theorem wall_one {P Q : Wall} (hP : P.valid) (hP0 : ∀ i, P.diff i ≠ 0) (hQ : Q.valid)
    (hQ0 : ∀ i, Q.diff i ≠ 0) {T : ℝ ≃o ℝ} (h0 : T 0 = 0) {r₁ : ℝ} (hr1 : 0 < r₁)
    (hst : ∀ m ∈ P.steps, T m.1 < r₁) (ht : P.top ≠ 0) {S : Set ℝ} (hS : S.Finite)
    (h1 : ∀ r, 0 < r → r ∉ S → T r < r₁ → Q.val (T r) = P.val r)
    (h2 : ∀ r, r₁ < r → r ∉ S → Q.val r = 0) :
    Q = ⟨P.bottom, mvM T P.steps ++ [(r₁, -P.top)]⟩ := by
  have hm := (valid_iff _).1 (mvU_valid h0 hP)
  have hmd := (diff_iff _).1 (mvU_diff (T := T) hP0)
  have hlt : ∀ m ∈ mvM T P.steps, m.1 < r₁ := fun m hm => by
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hm
    exact hst n hn
  refine wall_ext hQ ((valid_iff _).2 ⟨List.pairwise_append.2 ⟨hm.1, List.pairwise_singleton _ _,
    fun a ha b hb => ?_⟩, fun m hm' => ?_⟩) hQ0 ((diff_iff _).2 fun m hm' => ?_)
    fun r hr => val_ext (S := (T '' S ∪ S) ∪ {r₁}) (((hS.image _).union hS).union (finite_singleton _))
      (fun r hr hrS => ?_) hr
  · rw [List.mem_singleton.1 hb]
    exact hlt a ha
  · rcases List.mem_append.1 hm' with h | h
    · exact hm.2 m h
    · rw [List.mem_singleton.1 h]; exact hr1
  · rcases List.mem_append.1 hm' with h | h
    · exact hmd m h
    · rw [List.mem_singleton.1 h]; exact neg_ne_zero.2 ht
  · simp only [mem_union, mem_singleton_iff, not_or] at hrS
    obtain ⟨⟨h3, h4⟩, h5⟩ := hrS
    rw [val_append]
    have e : (⟨P.bottom, mvM T P.steps⟩ : Wall) = mvU T P := rfl
    rcases lt_or_gt_of_ne h5 with h6 | h6
    · obtain ⟨q, rfl⟩ := T.surjective r
      rw [ite_eq_right (not_le.2 h6), e, mvU_val, add_zero]
      exact h1 q (T.lt_iff_lt.1 (by rwa [h0])) (fun h => h3 ⟨q, h, rfl⟩) h6
    · rw [ite_eq_left h6.le, h2 r h6 h4, val_top (P := ⟨P.bottom, mvM T P.steps⟩)
        fun m hm => ((hlt m hm).trans h6).le]
      have : (⟨P.bottom, mvM T P.steps⟩ : Wall).top = P.top := by
        rw [top_eq, top_eq]
        simp only [mvM, List.map_map, Function.comp_def]
      rw [this]
      ring

/-- The marks of the flipped wall. -/
theorem exists_mk (l : Marks) : ∃ (m : ℕ) (d y : Fin m → ℝ), l = mk d y ∧
    ∀ f : ℝ → ℝ, (l.map fun a => (f a.1, a.2)) = mk d fun i => f (y i) := by
  refine ⟨l.length, fun i => (l.get i).2, fun i => (l.get i).1, ?_, fun f => ?_⟩
  · unfold mk
    exact (List.ofFn_get l).symm
  · unfold mk
    conv_lhs => rw [← List.ofFn_get l]
    rw [List.map_ofFn]
    rfl

/-- **The flipped walls.** -/
theorem flip_one {P : Wall} (hP : P.valid) (hP0 : ∀ i, P.diff i ≠ 0) {w₀ : ℝ} (ht : P.top = -w₀) :
    ∃ (m : ℕ) (d y : Fin m → ℝ), (∀ i, d i ≠ 0) ∧ (∀ i, 0 < y i) ∧ StrictMono y ∧
      (∀ i, ∃ n ∈ P.steps, y i = (n.1)⁻¹) ∧ P.flip = ⟨w₀, mk d y⟩ ∧
      ∀ (T : ℝ ≃o ℝ) (r₁ : ℝ), (⟨P.bottom, mvM T P.steps ++ [(r₁, w₀)]⟩ : Wall).valid →
        (⟨P.bottom, mvM T P.steps ++ [(r₁, w₀)]⟩ : Wall).flip = ax w₀ r₁⁻¹ d fun i => (T (y i)⁻¹)⁻¹ := by
  obtain ⟨m, d, z, h1, h2⟩ := exists_mk P.steps.reverse
  have hv := (valid_iff P).1 hP
  have hmem : ∀ i, (z i, d i) ∈ P.steps := fun i => List.mem_reverse.1 (by rw [h1]; exact mem_mk.2 ⟨i, rfl⟩)
  have hz : ∀ i, 0 < z i := fun i => hv.2 _ (hmem i)
  have hzm : ∀ i j, i < j → z j < z i := by
    have h3 : (mk d z).Pairwise fun a b => b.1 < a.1 := by rw [← h1]; exact List.pairwise_reverse.2 hv.1
    unfold mk at h3
    rw [List.pairwise_ofFn] at h3
    exact fun i j hij => h3 hij
  refine ⟨m, d, fun i => (z i)⁻¹, fun i => (diff_iff P).1 hP0 _ (hmem i), fun i => inv_pos.2 (hz i),
    fun i j hij => inv_strictAnti₀ (hz j) (hzm i j hij), fun i => ⟨_, hmem i, rfl⟩, ?_, fun T r₁ hT => ?_⟩
  · rw [flip_eq hP, ht, neg_neg, h2 fun x => x⁻¹]
  · rw [flip_eq hT]
    have e1 : (⟨P.bottom, mvM T P.steps ++ [(r₁, w₀)]⟩ : Wall).top = 0 := by
      rw [top_eq] at ht ⊢
      simp only [List.map_append, List.sum_append, mvM, List.map_map, Function.comp_def, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      linarith
    rw [e1, neg_zero]
    unfold ax
    congr 1
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append, List.map_cons]
    congr 1
    have h3 : ((mvM T P.steps).reverse.map fun x => ((x.1)⁻¹, x.2)) =
        P.steps.reverse.map fun a => ((T a.1)⁻¹, a.2) := by
      simp only [mvM, ← List.map_reverse, List.map_map, Function.comp_def]
    rw [h3, h2 fun x => (T x)⁻¹]
    simp only [inv_inv]

end IGBlueprint.Lib.N8_2Fin
