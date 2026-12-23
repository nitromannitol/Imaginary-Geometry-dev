import IGBlueprint.Lib.N7_4FinG
import IGBlueprint.Lib.N8_2FinHgt

/-!
# Node 7.4: the word of a step function, read from a point

`wdOf k b x`: the word of the line launched at `x` in a field with the heights `b`. It depends on `b`
only off finite sets (`wdOf_congr`), and `wdOf_dil` compares two heights which differ by a dilation.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin
open InteractingSLE (PiecewiseConstantBoundaryData.jumpSet)
open IGBlueprint.Lib.N17_2Chart (aff)

/-- Step functions. -/
def Stp (b : ℝ → ℝ) : Prop := ∃ J : Finset ℝ, (⟨b, J⟩ : Steps).valid

/-- The word of the line launched at `x` in a field with the heights `b`. -/
def wdOf (k : ℝ) (b : ℝ → ℝ) (x : ℝ) : Word :=
  (⟨b, if h : Stp b then h.choose else ∅⟩ : Steps).word k x 0

/-- Equality off a finite set. -/
def Aeq (b b' : ℝ → ℝ) : Prop := ∃ S : Set ℝ, S.Finite ∧ ∀ y ∉ S, b y = b' y

theorem Aeq.refl (b : ℝ → ℝ) : Aeq b b := ⟨∅, finite_empty, fun _ _ => rfl⟩

theorem Aeq.symm {b b' : ℝ → ℝ} (h : Aeq b b') : Aeq b' b := by
  obtain ⟨S, hS, h⟩ := h
  exact ⟨S, hS, fun y hy => (h y hy).symm⟩

theorem Aeq.trans {b b' b'' : ℝ → ℝ} (h : Aeq b b') (h' : Aeq b' b'') : Aeq b b'' := by
  obtain ⟨S, hS, h⟩ := h
  obtain ⟨S', hS', h'⟩ := h'
  exact ⟨S ∪ S', hS.union hS', fun y hy => (h y fun hm => hy (.inl hm)).trans (h' y fun hm => hy (.inr hm))⟩

theorem Aeq.add {b b' : ℝ → ℝ} (h : Aeq b b') (c : ℝ) : Aeq (fun y => b y + c) fun y => b' y + c := by
  obtain ⟨S, hS, h⟩ := h
  exact ⟨S, hS, fun y hy => by show b y + c = _; rw [h y hy]⟩

theorem finite_affine {a : ℝ} (ha : a ≠ 0) (c : ℝ) {S : Set ℝ} (hS : S.Finite) :
    ((fun y : ℝ => a * y + c) ⁻¹' S).Finite :=
  hS.preimage fun y _ z _ h => by
    have : a * y = a * z := by simpa using h
    exact mul_left_cancel₀ ha this

theorem Aeq.comp {b b' : ℝ → ℝ} (h : Aeq b b') {a : ℝ} (ha : a ≠ 0) (c : ℝ) :
    Aeq (fun y => b (a * y + c)) fun y => b' (a * y + c) := by
  obtain ⟨S, hS, h⟩ := h
  exact ⟨_, finite_affine ha c hS, fun y hy => h _ hy⟩

theorem jumps_eq {b b' : ℝ → ℝ} {J J' : Finset ℝ} (h : (⟨b, J⟩ : Steps).valid)
    (h' : (⟨b', J'⟩ : Steps).valid) (he : Aeq b b') :
    (∀ y, limL b y = limL b' y ∧ limR b y = limR b' y) ∧
      PiecewiseConstantBoundaryData.jumpSet b J = PiecewiseConstantBoundaryData.jumpSet b' J' := by
  obtain ⟨S, hS, he⟩ := he
  have h1 : ∀ y, limL b y = limL b' y ∧ limR b y = limR b' y := fun y => by
    refine ⟨limL_eq ?_, limR_eq ?_⟩
    · filter_upwards [eventually_limL h' y, N8_2Fin.ne_of_finite' hS y] with z hz hzS
      rw [he z hzS, hz.2]
    · filter_upwards [eventually_limR h' y, N8_2Fin.ne_of_finite hS y] with z hz hzS
      rw [he z hzS, hz.2]
  refine ⟨h1, ?_⟩
  ext y
  simp only [PiecewiseConstantBoundaryData.jumpSet, Finset.mem_filter]
  have key : ∀ {f : ℝ → ℝ} {I : Finset ℝ}, (⟨f, I⟩ : Steps).valid → limL f y ≠ limR f y → y ∈ I :=
    fun hf hj => by
      by_contra hc
      obtain ⟨h2, h3⟩ := lim_eq_of_notMem hf hc
      exact hj (h2.trans h3.symm)
  constructor
  · rintro ⟨-, hj⟩
    have hj' : limL b' y ≠ limR b' y := by rw [← (h1 y).1, ← (h1 y).2]; exact hj
    exact ⟨key h' hj', hj'⟩
  · rintro ⟨-, hj⟩
    have hj' : limL b y ≠ limR b y := by rw [(h1 y).1, (h1 y).2]; exact hj
    exact ⟨key h hj', hj'⟩

/-- **The word depends on the heights off finite sets only.** -/
theorem word_aeq {b b' : ℝ → ℝ} {J J' : Finset ℝ} (h : (⟨b, J⟩ : Steps).valid)
    (h' : (⟨b', J'⟩ : Steps).valid) (he : Aeq b b') (k x θ : ℝ) :
    (⟨b, J⟩ : Steps).word k x θ = (⟨b', J'⟩ : Steps).word k x θ := by
  obtain ⟨h1, h2⟩ := jumps_eq h h' he
  have h3 : (InteractingSLE.PiecewiseConstantBoundaryData.leftLim b : ℝ → ℝ) =
      InteractingSLE.PiecewiseConstantBoundaryData.leftLim b' := funext fun y => (h1 y).1
  have h4 : (InteractingSLE.PiecewiseConstantBoundaryData.rightLim b : ℝ → ℝ) =
      InteractingSLE.PiecewiseConstantBoundaryData.rightLim b' := funext fun y => (h1 y).2
  rw [N14_1.word_eq_wordOf, N14_1.word_eq_wordOf, h2]
  unfold N14_1.wordOf
  rw [h3, h4]

theorem choose_valid {b : ℝ → ℝ} (h : Stp b) :
    (⟨b, if h : Stp b then h.choose else ∅⟩ : Steps).valid := by
  rw [dite_eq_left h]
  exact h.choose_spec

theorem wdOf_eq {b : Steps} (h : b.valid) (k x : ℝ) : b.word k x 0 = wdOf k b.value x :=
  word_aeq h (choose_valid ⟨b.changes, h⟩) (Aeq.refl _) k x 0

theorem wdOf_congr {b b' : ℝ → ℝ} (h : Stp b) (h' : Stp b') (he : Aeq b b') (k x : ℝ) :
    wdOf k b x = wdOf k b' x := word_aeq (choose_valid h) (choose_valid h') he k x 0

theorem wdOf_ordered (k : ℝ) (b : ℝ → ℝ) (x : ℝ) : (wdOf k b x).ordered := N5_2.word_ordered _ _ _ _

theorem wdOf_heights {k : ℝ} (hk : 0 < k) {b : ℝ → ℝ} (h : Stp b) (x : ℝ) :
    Aeq ((wdOf k b x).heights k) fun y => b (y + x) := by
  refine ⟨insert 0 ((fun y => y - x) '' ((if h : Stp b then h.choose else ∅ : Finset ℝ) : Set ℝ)),
    ((Finset.finite_toSet _).image _).insert 0, fun y hy => ?_⟩
  rw [mem_insert_iff, not_or] at hy
  unfold wdOf
  rw [heights_value hk (choose_valid h) x 0 hy.1 fun hm => hy.2 ⟨y + x, hm, by ring⟩, zero_mul, add_zero]

/-- Step functions composed with affine maps. -/
theorem Stp.comp {b : ℝ → ℝ} (h : Stp b) {a : ℝ} (ha : a ≠ 0) (c : ℝ) :
    Stp fun y => b (a * y + c) := by
  obtain ⟨J, hJ⟩ := h
  refine ⟨(finite_affine ha c J.finite_toSet).toFinset, fun y hy => ?_⟩
  have h1 : a * y + c ∉ J := fun hm => hy (by simpa using hm)
  exact (Continuous.tendsto (by fun_prop : Continuous fun y : ℝ => a * y + c) y).eventually (hJ _ h1)

theorem Stp.add {b : ℝ → ℝ} (h : Stp b) (c : ℝ) : Stp fun y => b y + c := by
  obtain ⟨J, hJ⟩ := h
  exact ⟨J, up_valid (b := ⟨b, J⟩) hJ c⟩

theorem stp_heights (k : ℝ) (w : Word) : Stp (w.heights k) := ⟨w.breaks, base_valid k w⟩

/-- Ordered words with the same heights have the same chords. -/
theorem same_of_heights {k : ℝ} (hk : 0 < k) {w v : Word} (hw : w.ordered) (hv : v.ordered)
    (h : Aeq (w.heights k) (v.heights k)) : chordal k w = chordal k v ∧ (w.ready ↔ v.ready) ∧
      (∀ s r, 0 ≤ r → w.cum s r = v.cum s r) ∧ w.heights k = v.heights k := by
  obtain ⟨S, hS, h⟩ := h
  have hc : ∀ s r, 0 ≤ r → w.cum s r = v.cum s r := fun s r hr =>
    N8_2Fin.cum_of_heights hk hw hv hS h s hr
  refine ⟨N14_1.chordal_eq_of_cum hk hw hv hc, ?_, hc, N14_1.heights_eq_of_cum hw hv hc⟩
  constructor
  · intro hr
    exact ready_of_cum hv fun s => by rw [← hc s 0 le_rfl]; exact N8_1Fin.cum_of_ready hr s
  · intro hr
    exact ready_of_cum hw fun s => by rw [hc s 0 le_rfl]; exact N8_1Fin.cum_of_ready hr s

/-- The word read again is the word read from the second point. -/
theorem wdOf_again {k : ℝ} (hk : 0 < k) {b : ℝ → ℝ} (h : Stp b) (x c y : ℝ) :
    Aeq ((wdOf k (fun z => (wdOf k b x).heights k z + c) y).heights k)
      ((wdOf k (fun z => b z + c) (x + y)).heights k) := by
  have h1 := ((wdOf_heights hk h x).add c).comp one_ne_zero y
  refine (wdOf_heights hk ((stp_heights k _).add c) y).trans (Aeq.trans ?_
    (wdOf_heights hk (h.add c) (x + y)).symm)
  obtain ⟨S, hS, h1⟩ := h1
  refine ⟨S, hS, fun z hz => ?_⟩
  have h2 := h1 z hz
  simp only [one_mul] at h2
  show (wdOf k b x).heights k (z + y) + c = b (z + (x + y)) + c
  rw [h2]
  congr 2
  ring

/-- Heights of a dilated word. -/
theorem heights_wdil {k a : ℝ} (ha : 0 < a) (w : Word) (y : ℝ) :
    (N61_1.wdil a w).heights k y = w.heights k (a⁻¹ * y) := by
  rw [N7_1H.heights_eq, N7_1H.heights_eq]
  have h1 : (y < 0) = (a⁻¹ * y < 0) := propext
    ⟨fun h => mul_neg_of_pos_of_neg (inv_pos.2 ha) h, fun h => by
      by_contra hc
      exact absurd (mul_nonneg (inv_pos.2 ha).le (not_lt.1 hc)) (not_le.2 h)⟩
  have h2 : ∀ m : ℝ, (y < a * m) = (a⁻¹ * y < m) := fun m => propext (by
    rw [inv_mul_lt_iff₀ ha])
  have h3 : ∀ m : ℝ, (a * m ≤ y) = (m ≤ a⁻¹ * y) := fun m => propext (by
    rw [le_inv_mul_iff₀ ha])
  simp only [N61_1.wdil, List.map_map, Function.comp_def, h1, h2, h3]

/-- **Heights that differ by a dilation.** -/
theorem wdOf_dil {k : ℝ} (hk : 0 < k) {b b' : ℝ → ℝ} (h : Stp b) (h' : Stp b') {a c x x' : ℝ}
    (ha : 0 < a) (he : Aeq b' fun y => b (a * y + c)) (hx : a * x' + c = x) :
    chordal k (wdOf k b x) = (chordal k (wdOf k b' x')).map (fun A => A.map (dilation a)) ∧
      ((wdOf k b x).ready ↔ (wdOf k b' x').ready) := by
  have hai := inv_pos.2 ha
  have ho := wdOf_ordered k b' x'
  have h1 : Aeq ((wdOf k b x).heights k) ((N61_1.wdil a (wdOf k b' x')).heights k) := by
    refine (wdOf_heights hk h x).trans (Aeq.symm ?_)
    have h2 := (wdOf_heights hk h' x').comp hai.ne' 0
    have h3 := he.comp hai.ne' x'
    obtain ⟨S, hS, h2⟩ := h2
    obtain ⟨S', hS', h3⟩ := h3
    refine ⟨S ∪ S', hS.union hS', fun y hy => ?_⟩
    rw [mem_union, not_or] at hy
    have e2 := h2 y hy.1
    have e3 := h3 y hy.2
    simp only [add_zero] at e2
    beta_reduce at e3 ⊢
    rw [heights_wdil ha, e2, e3, ← hx]
    congr 1
    field_simp
    ring
  obtain ⟨h4, h5, -⟩ := same_of_heights hk (wdOf_ordered k b x) (N61_1.ordered_wdil ha ho) h1
  refine ⟨h4.trans (N61_1.chordal_wdil' hk ho ha), h5.trans ⟨fun h6 => ?_, N8_1Fin.ready_wdil ha⟩⟩
  have h7 := N8_1Fin.ready_wdil hai h6
  have h8 : N61_1.wdil a⁻¹ (N61_1.wdil a (wdOf k b' x')) = wdOf k b' x' := by
    refine N8_1Fin.word_ext fun s => ?_
    rw [N61_1.atSide_wdil, N61_1.atSide_wdil, List.map_map]
    conv_rhs => rw [← List.map_id ((wdOf k b' x').atSide s)]
    refine List.map_congr_left fun p _ => ?_
    show (a⁻¹ * (a * p.1), p.2) = p
    rw [inv_mul_cancel_left₀ ha.ne']
  rwa [h8] at h7

/-- The normal form of a word. -/
theorem can_eq (k : ℝ) (w : Word) : can k w = wdOf k (w.heights k) 0 := wdOf_eq (base_valid k w) k 0

theorem can_facts {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    chordal k (can k w) = chordal k w ∧ ((can k w).ready ↔ w.ready) ∧
      (can k w).heights k = w.heights k ∧ can k (can k w) = can k w := by
  have h1 : Aeq ((can k w).heights k) (w.heights k) := by
    rw [can_eq]
    refine (wdOf_heights hk (stp_heights k w) 0).trans ⟨∅, finite_empty, fun y _ => ?_⟩
    show w.heights k (y + 0) = _
    rw [add_zero]
  obtain ⟨h2, h3, -, h4⟩ := same_of_heights hk (N5_2.word_ordered _ _ _ _) hw h1
  exact ⟨h2, h3, h4, by rw [can_eq k (can k w), show (can k w).heights k = _ from h4, ← can_eq]⟩

end IGBlueprint.Lib.N7_4Fin
