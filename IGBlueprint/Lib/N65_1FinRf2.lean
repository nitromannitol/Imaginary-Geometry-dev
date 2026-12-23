import IGBlueprint.Lib.N65_1FinRef
import IGBlueprint.Lib.N65_1FinKo2
import IGBlueprint.Lib.N24_1FinWord

/-!
# Node 65.1: the reference field with two rays

`tr ρ w`: the marks of `w` at a distance below `ρ`. `ref_two`: if the cumulative of `w` on the side `σ` is `0` before `ρ₁`, then on every window which
avoids the rays beyond `ρ₁` (side `σ`) and `ρ₂` (other side) the field of `w` agrees with a field of the word `flat σ (tr ρ₂ w)`, up to an equivalent
change of law. This word is legal if the cumulative on the other side is above `-2` before `ρ₂` (`cutw_flat`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical

namespace IGBlueprint.Lib.N65_1Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE

/-- The marks at a distance below `ρ`. -/
def tr (ρ : ℝ) (w : Word) : Word := ⟨w.left.filter fun m => decide (|m.1| < ρ), w.right.filter fun m => decide (|m.1| < ρ)⟩

/-- The reference word. -/
def cutw (σ : Side) (ρ : ℝ) (w : Word) : Word := flat σ (tr ρ w)

variable {σ : Side} {w : Word} {ρ : ℝ}

theorem tr_side (s : Side) : (tr ρ w).atSide s = (w.atSide s).filter fun m => decide (|m.1| < ρ) := by cases s <;> rfl

theorem tr_ordered (hw : w.ordered) : (tr ρ w).ordered := by
  obtain ⟨h1, h2, h3, h4⟩ := hw
  have a1 : w.left.Pairwise fun p q : ℝ × ℝ => q.1 ≤ p.1 := List.pairwise_iff_get.2 fun i j hij => h1 hij.le
  have a3 : w.right.Pairwise fun p q : ℝ × ℝ => p.1 ≤ q.1 := List.pairwise_iff_get.2 fun i j hij => h3 hij.le
  refine ⟨fun i j hij => ?_, fun i => ?_, fun i j hij => ?_, fun i => ?_⟩
  · rcases hij.lt_or_eq with h | h
    · exact List.pairwise_iff_get.1 (a1.filter fun m : ℝ × ℝ => decide (|m.1| < ρ)) i j h
    · rw [h]
  · obtain ⟨j, hj⟩ := List.mem_iff_get.1 (List.mem_of_mem_filter (List.get_mem (tr ρ w).left i))
    show ((tr ρ w).left.get i).1 ≤ 0
    rw [← hj]; exact h2 j
  · rcases hij.lt_or_eq with h | h
    · exact List.pairwise_iff_get.1 (a3.filter fun m : ℝ × ℝ => decide (|m.1| < ρ)) i j h
    · rw [h]
  · obtain ⟨j, hj⟩ := List.mem_iff_get.1 (List.mem_of_mem_filter (List.get_mem (tr ρ w).right i))
    show 0 ≤ ((tr ρ w).right.get i).1
    rw [← hj]; exact h4 j

theorem tr_cum {s : Side} {r : ℝ} (hr : r < ρ) : (tr ρ w).cum s r = w.cum s r := by
  rw [N14_1.cum_list', N14_1.cum_list', tr_side, N24_1Fin.sum_filter]
  refine congrArg List.sum (List.map_congr_left fun m _ => ?_)
  by_cases h : |m.1| ≤ r
  · rw [ite_eq_left (h.trans_lt hr)]
  · rw [ite_eq_right h, ite_self]

/-- A cumulative of the shorter word is a cumulative of the word. -/
theorem tr_cum_exists (hρ : 0 < ρ) (s : Side) (r : ℝ) (hr : 0 ≤ r) : ∃ r' ∈ Ico 0 ρ, (tr ρ w).cum s r = w.cum s r' := by
  rcases lt_or_ge r ρ with h | h
  · exact ⟨r, ⟨hr, h⟩, tr_cum h⟩
  · have hfin : {x : ℝ | ∃ m ∈ (tr ρ w).atSide s, |m.1| = x}.Finite := by
      refine ((((tr ρ w).atSide s).map fun m => |m.1|).toFinset.finite_toSet).subset ?_
      rintro x ⟨m, hm, rfl⟩
      simp only [List.coe_toFinset, List.mem_map, mem_ofPred_eq]
      exact ⟨m, hm, rfl⟩
    have h1 : ∀ᶠ r' in 𝓝[<] ρ, ∀ x ∈ {x : ℝ | ∃ m ∈ (tr ρ w).atSide s, |m.1| = x}, x ≤ r' := by
      refine (Filter.eventually_all_finite hfin).2 ?_
      rintro x ⟨m, hm, rfl⟩
      rw [tr_side] at hm
      have h2 : |m.1| < ρ := by simpa using (List.mem_filter.1 hm).2
      filter_upwards [Ioo_mem_nhdsLT h2] with y hy using hy.1.le
    obtain ⟨r', h2, h3⟩ := (h1.and (Ioo_mem_nhdsLT hρ)).exists
    refine ⟨r', ⟨h3.1.le, h3.2⟩, ?_⟩
    rw [← tr_cum h3.2, N14_1.cum_list', N14_1.cum_list']
    refine congrArg List.sum (List.map_congr_left fun m hm => ?_)
    have h4 := h2 _ ⟨m, hm, rfl⟩
    rw [ite_eq_left (h4.trans (h3.2.le.trans h)), ite_eq_left h4]

theorem tr_heights (hw : w.ordered) {k x : ℝ} (hx : |x| < ρ) : w.heights k x = (tr ρ w).heights k x := by
  rw [N7_1H.heights_eq, N7_1H.heights_eq]
  have hx' := abs_lt.1 hx
  by_cases h : x < 0
  · rw [ite_eq_left h, ite_eq_left h]
    show _ = _ * (1 + ((w.left.filter _).map _).sum)
    rw [N24_1Fin.sum_filter]
    congr 3
    refine List.map_congr_left fun m hm => ?_
    have h0 := N14_1.left_nonpos hw hm
    by_cases h1 : x < m.1
    · rw [ite_eq_left h1, ite_eq_left (by rw [abs_of_nonpos h0]; linarith)]
    · rw [ite_eq_right h1, ite_self]
  · rw [ite_eq_right h, ite_eq_right h]
    show _ = _ * (1 + ((w.right.filter _).map _).sum)
    rw [N24_1Fin.sum_filter]
    congr 3
    refine List.map_congr_left fun m hm => ?_
    have h0 := N14_1.right_nonneg hw hm
    by_cases h1 : m.1 ≤ x
    · rw [ite_eq_left h1, ite_eq_left (by rw [abs_of_nonneg h0]; linarith)]
    · rw [ite_eq_right h1, ite_self]

/-- **The reference word is legal.** -/
theorem cutw_flat (hw : w.ordered) (hρ : 0 < ρ) (h : ∀ r ∈ Ico 0 ρ, -2 < w.cum σ.opp r) : Flat σ (cutw σ ρ w) :=
  flat_flat (tr_ordered hw) fun r hr => by
    obtain ⟨r', h1, h2⟩ := tr_cum_exists (w := w) hρ σ.opp r hr
    rw [h2]; exact h r' h1

theorem cutw_heights (hw : w.ordered) {ρ₁ ρ₂ : ℝ} (h12 : ρ₁ ≤ ρ₂) (h0 : ∀ r ∈ Ico 0 ρ₁, w.cum σ r = 0) {k x : ℝ} (hx : σ.sign*x < ρ₁)
    (hx' : -ρ₂ < σ.sign*x) : w.heights k x = (cutw σ ρ₂ w).heights k x := by
  rw [tr_heights (ρ := ρ₂) hw (by
    have h3 : |σ.sign*x| = |x| := by cases σ <;> simp [Side.sign]
    rw [← h3, abs_lt]; exact ⟨hx', hx.trans_le h12⟩)]
  exact flat_heights (tr_ordered hw) (fun r hr => by rw [tr_cum (hr.2.trans_le h12)]; exact h0 r hr) hx

/-! ### The windows -/

theorem exists_rays' (σ : Side) {ρ₁ ρ₂ : ℝ} (h1 : 0 < ρ₁) (h2 : 0 < ρ₂) :
    ∃ q : ℝ × ℝ, 0 < q.1 ∧ |q.2| < 2 ∧ ∀ z : ℂ, z ∈ bad q.1 q.2 ↔ z.im = 0 ∧ (σ.sign*z.re ≤ -ρ₂ ∨ ρ₁ ≤ σ.sign*z.re) := by
  cases σ
  · obtain ⟨A, β, a1, a2, a3⟩ := exists_rays (x := -ρ₁) (y := ρ₂) (by linarith) h2
    refine ⟨(A, β), a1, a2, fun z => (a3 z).trans (and_congr_right fun _ => ?_)⟩
    simp only [Side.sign]
    constructor
    · rintro (h | h)
      · right; linarith
      · left; linarith
    · rintro (h | h)
      · right; linarith
      · left; linarith
  · obtain ⟨A, β, a1, a2, a3⟩ := exists_rays (x := -ρ₂) (y := ρ₁) (by linarith) h1
    refine ⟨(A, β), a1, a2, fun z => (a3 z).trans (and_congr_right fun _ => ?_)⟩
    simp only [Side.sign, one_mul]

/-- The numbers of the window chart. -/
def rays (σ : Side) (ρ₁ ρ₂ : ℝ) : ℝ × ℝ := if h : 0 < ρ₁ ∧ 0 < ρ₂ then (exists_rays' σ h.1 h.2).choose else (1, 0)

theorem rays_spec (σ : Side) {ρ₁ ρ₂ : ℝ} (h1 : 0 < ρ₁) (h2 : 0 < ρ₂) : 0 < (rays σ ρ₁ ρ₂).1 ∧ |(rays σ ρ₁ ρ₂).2| < 2 ∧
    ∀ z : ℂ, z ∈ bad (rays σ ρ₁ ρ₂).1 (rays σ ρ₁ ρ₂).2 ↔ z.im = 0 ∧ (σ.sign*z.re ≤ -ρ₂ ∨ ρ₁ ≤ σ.sign*z.re) := by
  have e : rays σ ρ₁ ρ₂ = (exists_rays' σ h1 h2).choose := by unfold rays; rw [dite_eq_left ⟨h1, h2⟩]
  rw [e]; exact (exists_rays' σ h1 h2).choose_spec

/-- The window `n` between the rays, and its chart. -/
def Vr (σ : Side) (ρ₁ ρ₂ : ℝ) (n : ℕ) : Set ℂ := Vb (rays σ ρ₁ ρ₂).1 (rays σ ρ₁ ρ₂).2 n
def Lr (σ : Side) (ρ₁ ρ₂ : ℝ) (n : ℕ) : ℂ → ℂ := Lb (rays σ ρ₁ ρ₂).1 (rays σ ρ₁ ρ₂).2 n

/-- **The reference field.** -/
theorem ref_two {k ρ₁ ρ₂ : ℝ} (hk : flowing k) (hw : w.ordered) (h1 : 0 < ρ₁) (h12 : ρ₁ ≤ ρ₂) (h0 : ∀ r ∈ Ico 0 ρ₁, w.cum σ r = 0) (n : ℕ)
    {G : HField → Prop} (hG : ∀ᵐ h ∂(cutw σ ρ₂ w).field k, G h) : ∀ᵐ h ∂w.field k, ∃ h', Agr (Vr σ ρ₁ ρ₂ n) h h' ∧ G h' := by
  have hP : IsProbabilityMeasure (w.field k) := N7_1F.isProb_word k w
  obtain ⟨a1, a2, a3⟩ := rays_spec σ h1 (h1.trans_le h12)
  obtain ⟨hc1, hc2⟩ := Vb_closure a1 a2 n
  have hV := Vb_open a1 a2 n
  obtain ⟨Q, T, hQ, -, h2, h3, h4, -⟩ := N27_4Fin.exists_world hk.1 hk.2 (b := w.heights k) (bR := (cutw σ ρ₂ w).heights k) (J := N7_1H.marksF w)
    (Ĵ := N7_1H.marksF (cutw σ ρ₂ w)) (N7_1H.stepsOf_valid k w) (N7_1H.stepsOf_valid k (cutw σ ρ₂ w)) (O := {x : ℝ | σ.sign*x < ρ₁ ∧ -ρ₂ < σ.sign*x})
    ((isOpen_lt (continuous_const.mul continuous_id) continuous_const).inter (isOpen_lt continuous_const (continuous_const.mul continuous_id)))
    (y₀ := 0) ⟨by simpa using h1, by simpa using h1.trans_le h12⟩ (fun x hx => cutw_heights hw h12 h0 hx.1 hx.2) hV
    (hc1.isBounded.subset subset_closure) (fun z hz hz0 => by
      have h := hc2 z hz
      rw [a3] at h
      push Not at h
      exact ⟨(h hz0).2, (h hz0).1⟩) (Q₀ := w.field k) (H₀ := id) (by rw [N7_1H.coe_marksF]; exact N7_1F.gff_word k w)
  have h5 : Q.map (fun h : HField => h + T) = (cutw σ ρ₂ w).field k := by
    have h6 := N37_3.mean_spec k (cutw σ ρ₂ w)
    have h7 : ContinuousOn ((cutw σ ρ₂ w).mean k) (points hWin) := fun z hz => (h6.1 z hz).1.continuousAt.continuousWithinAt
    exact N9_5Fin.gff_eq N7_1F.hWin_adm (h7.locallyIntegrableOn hWin.isOpen.measurableSet) ⟨hQ, h4.1, h4.2 _ (by rw [N7_1H.coe_marksF]; exact h6)⟩
  rw [← h5] at hG
  filter_upwards [h2.ae_le (ae_of_ae_map h4.1.aemeasurable hG)] with h hh
  exact ⟨h + T, agr_of_zero hV h3 h, hh⟩

end IGBlueprint.Lib.N65_1Fin
