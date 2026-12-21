import IGBlueprint.Lib.N5_2Y
import IGBlueprint.Lib.N5_2F
import InteractingSLE.Spec.Supplement.G12Statement
import InteractingSLE.Spec.Sec5.Aux22ChartE

set_option autoImplicit false
noncomputable section
open Set Filter Finset
open scoped Real Classical

namespace IGBlueprint.Lib.N5_2
open IGBlueprint InteractingSLE InteractingSLE.PiecewiseConstantBoundaryData

/-- The right cumulative of the translated word reads the outward
right limit of the actual boundary height, including at the seed. -/
theorem right_cum_height {k : ℝ} (hk : 0<k) {b : Steps} (hb : b.valid)
    (x θ : ℝ) {r : ℝ} (hr : 0≤r) :
    (b.word k x θ).cum .right r =
      Sec4.cumWeightRight k (rightLim b.value (x+r)+θ*QuantumZipper.chiC k) := by
  rw [cum_right_word]
  have hw := word_ordered b k x θ
  simp_rw [abs_of_nonneg (flowLineXR_nonneg hw _)]
  rw [←Finset.sum_filter]
  rcases hr.eq_or_lt with h0|h0
  · subst r
    simp only [add_zero]
    have hf (i : Fin (flowLineNR b.value b.changes x)) : 0≤flowLineXR b.value b.changes x i :=
      flowLineXR_nonneg hw i
    have he : (univ.filter fun i : Fin (flowLineNR b.value b.changes x) => flowLineXR b.value b.changes x i≤0) =
        univ.filter (fun i => flowLineXR b.value b.changes x i=0) := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      exact ⟨fun h=>le_antisymm h (hf i),fun h=>h.le⟩
    rw [he]
    unfold flowLineXR flowLineRhoR flowLineNR
    exact Supp9.sum_filter_cons_eq_zero
      (fun i : Fin (((jumpSet b.value b.changes).filter (x<·)).card)=>
        ((jumpSet b.value b.changes).filter (x<·)).orderEmbOfFin rfl i-x)
      (fun i=> (sub_pos.2 (Finset.mem_filter.1 (((jumpSet b.value b.changes).filter (x<·)).orderEmbOfFin_mem rfl i)).2).ne') _ _
  · simpa only [add_sub_cancel_left] using Supp7.sum_filter_flowLineXR_le hk hb θ (show x<x+r by linarith)

/-- The left cumulative reads the outward left limit, including the
incident force at the starting point. -/
theorem left_cum_height {k : ℝ} (hk : 0<k) {b : Steps} (hb : b.valid)
    (x θ : ℝ) {r : ℝ} (hr : 0≤r) :
    (b.word k x θ).cum .left r =
      Sec4.cumWeightLeft k (leftLim b.value (x-r)+θ*QuantumZipper.chiC k) := by
  rw [cum_left_word]
  have hw := word_ordered b k x θ
  simp_rw [abs_of_nonpos (flowLineXL_nonpos hw _),neg_le]
  rw [←Finset.sum_filter]
  rcases hr.eq_or_lt with h0|h0
  · subst r
    simp only [sub_zero,neg_zero]
    have hf (i : Fin (flowLineNL b.value b.changes x)) : flowLineXL b.value b.changes x i≤0 :=
      flowLineXL_nonpos hw i
    have he : (univ.filter fun i : Fin (flowLineNL b.value b.changes x) => 0≤flowLineXL b.value b.changes x i) =
        univ.filter (fun i => flowLineXL b.value b.changes x i=0) := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      exact ⟨fun h=>le_antisymm (hf i) h,fun h=>h.ge⟩
    rw [he]
    unfold flowLineXL flowLineRhoL flowLineNL
    exact Supp9.sum_filter_cons_eq_zero
      (fun i : Fin (((jumpSet b.value b.changes).filter (·<x)).card)=>
        ((jumpSet b.value b.changes).filter (·<x)).orderEmbOfFin rfl (Fin.rev i)-x)
      (fun i=> (sub_neg.2 (Finset.mem_filter.1 (((jumpSet b.value b.changes).filter (·<x)).orderEmbOfFin_mem rfl (Fin.rev i))).2).ne) _ _
  · simpa only [sub_sub_cancel_left] using Supp7.sum_filter_flowLineXL_ge hk hb θ (show x-r<x by linarith)

/-- The marked sites of a boundary-flow word are the seed and all
genuine jumps of its boundary data in the translated coordinate. -/
theorem marks_flowWord (b : Steps) (k x θ y : ℝ) :
    y∈(b.word k x θ).marks ↔ y=0 ∨ y+x∈jumpSet b.value b.changes := by
  unfold Word.marks InteractingSLE.forceJumpSet
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_union,Set.mem_range,word_xL,word_xR]
  constructor
  · rintro (h|⟨i,hi⟩|⟨i,hi⟩)
    · exact Or.inl h
    · unfold flowLineXL flowLineNL at hi
      refine Fin.cases ?_ (fun j=>?_) (Fin.cast (word_left_length b k x θ) i) hi
      · intro h; exact Or.inl h.symm
      · intro h
        simp only [Fin.cons_succ] at h
        right
        rw [←h,sub_add_cancel]
        exact (Finset.mem_filter.1 (((jumpSet b.value b.changes).filter (·<x)).orderEmbOfFin_mem rfl (Fin.rev j))).1
    · unfold flowLineXR flowLineNR at hi
      refine Fin.cases ?_ (fun j=>?_) (Fin.cast (word_right_length b k x θ) i) hi
      · intro h; exact Or.inl h.symm
      · intro h
        simp only [Fin.cons_succ] at h
        right
        rw [←h,sub_add_cancel]
        exact (Finset.mem_filter.1 (((jumpSet b.value b.changes).filter (x<·)).orderEmbOfFin_mem rfl j)).1
  · rintro (rfl|hy)
    · exact Or.inl rfl
    · rcases lt_trichotomy y 0 with hy0|rfl|hy0
      · have hmem : y+x∈(jumpSet b.value b.changes).filter (·<x) :=
          Finset.mem_filter.2 ⟨hy,by linarith⟩
        let S := (jumpSet b.value b.changes).filter (·<x)
        obtain ⟨j,hj⟩ : y+x∈Set.range (S.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hmem
        right; left
        let i : Fin (flowLineNL b.value b.changes x) := Fin.succ (Fin.rev j)
        refine ⟨Fin.cast (word_left_length b k x θ).symm i,?_⟩
        rw [Fin.cast_cast]
        change (S.orderEmbOfFin rfl (Fin.rev (Fin.rev j)))-x=y
        rw [Fin.rev_rev,hj]
        ring
      · exact Or.inl rfl
      · have hmem : y+x∈(jumpSet b.value b.changes).filter (x<·) :=
          Finset.mem_filter.2 ⟨hy,by linarith⟩
        let S := (jumpSet b.value b.changes).filter (x<·)
        obtain ⟨j,hj⟩ : y+x∈Set.range (S.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hmem
        right; right
        let i : Fin (flowLineNR b.value b.changes x) := Fin.succ j
        refine ⟨Fin.cast (word_right_length b k x θ).symm i,?_⟩
        rw [Fin.cast_cast]
        change S.orderEmbOfFin rfl j-x=y
        rw [hj]
        ring

/-- Away from the seed and genuine marks the flow word has the
translated boundary height. -/
theorem heights_flowWord {k : ℝ} (hk : 0<k) {b : Steps} (hb : b.valid)
    (x θ y : ℝ) (hy0 : y≠0) (hyJ : y+x∉b.changes) :
    (b.word k x θ).heights k y=b.value (y+x)+θ*QuantumZipper.chiC k := by
  unfold Word.heights
  rw [←Exist.forceBoundaryData_flowLine_seed hk hb x θ hy0 hyJ]
  rw [word_ρL,word_ρR,word_xL,word_xR]
  unfold forceBoundaryData
  by_cases hy : y<0
  · simp only [hy,if_pos,Finset.sum_filter]
    rw [←Equiv.sum_comp (finCongr (word_left_length b k x θ)) (fun i=>if y<flowLineXL b.value b.changes x i then flowLineRhoL k b.value b.changes x θ i else 0)]
    rfl
  · simp only [hy,if_neg,Finset.sum_filter]
    rw [←Equiv.sum_comp (finCongr (word_right_length b k x θ)) (fun i=>if flowLineXR b.value b.changes x i≤y then flowLineRhoR k b.value b.changes x θ i else 0)]
    rfl

end IGBlueprint.Lib.N5_2


/-! The strict original-ray condition of boundary plans controls all
cumulatives of the initial word, including the sided limits at the seed
and at marked vertices. -/

set_option autoImplicit false
noncomputable section

open Set InteractingSLE InteractingSLE.PiecewiseConstantBoundaryData
open scoped Classical

namespace IGBlueprint.Lib.N42_1PermittedWord

/-- In a permitted letter the cumulative at every mark is strictly above
the pinning threshold, since the outward one-sided limit is attained
on an unmarked original interval. -/
theorem initial_cum_gt_crit {b : Steps} (hb : b.valid) {k : ℝ} (hk : 0 < k) (θ : ℝ)
    (h : ∀ s : Side, ∀ y ∈ s.ray, y ∉ b.changes →
      avoid k - 2 < -1+s.sign*(b.value y+θ*chi k)/lam k) :
    ∀ s : Side, ∀ r : ℝ, 0 ≤ r → crit k < (b.word k 0 θ).cum s r := by
  intro s r hr
  cases s with
  | left =>
    rw [N5_2.left_cum_height hk hb 0 θ hr,zero_sub]
    obtain ⟨lo,hlo,hl⟩ := Sec5.Aux22ChartE.exists_forall_Ioo_eq_leftLim hb (-r)
    obtain ⟨y,hy1,hy2,hyJ⟩ := Sec4.exists_mem_Ioo_not_mem b.changes hlo
    have hy : y ∈ Side.left.ray := by unfold Side.ray Side.sign; change 0 < -1*y; linarith
    have hp := h .left y hy hyJ
    rw [hl y ⟨hy1,hy2⟩] at hp
    simp only [crit,avoid,Side.sign,Sec4.cumWeightLeft,chi] at hp ⊢
    have he : -1*(leftLim b.value (-r)+θ*QuantumZipper.chiC k)/lam k =
        -(leftLim b.value (-r)+θ*QuantumZipper.chiC k)/lam k := by ring
    rw [he] at hp
    linarith
  | right =>
    rw [N5_2.right_cum_height hk hb 0 θ hr,zero_add]
    obtain ⟨hi,hhi,hl⟩ := Sec5.Aux22ChartE.exists_forall_Ioo_eq_rightLim hb r
    obtain ⟨y,hy1,hy2,hyJ⟩ := Sec4.exists_mem_Ioo_not_mem b.changes hhi
    have hy : y ∈ Side.right.ray := by unfold Side.ray Side.sign; change 0 < 1*y; linarith
    have hp := h .right y hy hyJ
    rw [hl y ⟨hy1,hy2⟩] at hp
    simp only [crit,avoid,Side.sign,Sec4.cumWeightRight,chi,one_mul] at hp ⊢
    linarith

end IGBlueprint.Lib.N42_1PermittedWord

#print axioms IGBlueprint.Lib.N42_1PermittedWord.initial_cum_gt_crit
