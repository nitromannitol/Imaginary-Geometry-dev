import IGBlueprint.Lib.N7_2FinExpo
import IGBlueprint.Lib.N7_2FinTurn
import IGBlueprint.Profiles

/-!
# Node 7.2: walls as sequences of values

`vW u j` is the value of the wall `u` after its first `j` steps, `xW u s i` the position of the
`i`-th step on the shore `s`. The marks of a changed wall and the values of a flipped wall are read
off these sequences.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N7_2Fin

open IGBlueprint IGBlueprint.Lib

variable {u : Wall}

/-- The value of a wall after its first `j` steps. -/
def vW (u : Wall) (j : Fin (u.steps.length + 1)) : ℝ :=
  u.bottom + ∑ i : u.Idx, if i.castSucc < j then u.diff i else 0

/-- The positions of the steps on the shore `s`. -/
def xW (u : Wall) (s : Side) (i : u.Idx) : ℝ := s.sign * u.pos i

theorem vW_zero (u : Wall) : vW u 0 = u.bottom := by simp [vW]

theorem vW_last (u : Wall) : vW u (Fin.last _) = u.top := by
  simp [vW, Wall.top, Fin.castSucc_lt_last]

theorem jmp_vW (u : Wall) (i : u.Idx) : jmp (vW u) i = u.diff i := by
  unfold jmp vW
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · simp
  · intro m _ hm
    have : (m.castSucc < i.succ ↔ m.castSucc < i.castSucc) := by
      simp only [Fin.lt_def, Fin.val_succ, Fin.val_castSucc]
      have : m.1 ≠ i.1 := fun h => hm (Fin.ext h)
      omega
    simp only [this, sub_self]
  · simp

/-- A sequence is determined by its start and its increments. -/
theorem seq_ext {n : ℕ} {σ τ : Fin (n + 1) → ℝ} (h0 : σ 0 = τ 0) (h : ∀ i, jmp σ i = jmp τ i)
    (j : Fin (n + 1)) : σ j = τ j := by
  have h1 := tele σ j
  have h2 := tele τ j
  rw [Finset.sum_congr rfl fun i _ => by rw [h i]] at h1
  linarith

theorem vW_ext {n : ℕ} (h : n = u.steps.length) {τ : Fin (n + 1) → ℝ} (h0 : u.bottom = τ 0)
    (hj : ∀ i : Fin n, u.diff (Fin.cast h i) = jmp τ i) (j : Fin (n + 1)) :
    vW u (Fin.cast (congrArg (· + 1) h) j) = τ j := by
  subst h
  exact seq_ext (by rw [vW_zero, h0]) (fun i => by rw [jmp_vW]; exact hj i) j

theorem val_pos (hu : u.valid) (i : u.Idx) : u.val (u.pos i) = vW u i.succ := by
  unfold Wall.val vW
  congr 1
  refine Finset.sum_congr rfl fun m _ => if_congr ?_ rfl rfl
  rw [hu.1.le_iff_le, Fin.lt_def, Fin.le_def]; simp

theorem prior_pos (hu : u.valid) (i : u.Idx) : u.prior (u.pos i) = vW u i.castSucc := by
  unfold Wall.prior vW
  congr 1
  refine Finset.sum_congr rfl fun m _ => if_congr ?_ rfl rfl
  rw [hu.1.lt_iff_lt, Fin.lt_def, Fin.lt_def]; simp

theorem xW_mem (hu : u.valid) (s : Side) (i : u.Idx) : xW u s i ∈ s.ray := by
  show 0 < s.sign * (s.sign * u.pos i)
  rw [← mul_assoc, N6_6Pocket.sign_mul_self, one_mul]
  exact hu.2 i

theorem abs_xW (hu : u.valid) (s : Side) (i : u.Idx) : |xW u s i| = u.pos i := by
  rw [abs_ray (xW_mem hu s i)]
  show s.sign * (s.sign * u.pos i) = _
  rw [← mul_assoc, N6_6Pocket.sign_mul_self, one_mul]

theorem xW_mono (hu : u.valid) (s : Side) : StrictMono fun i => |xW u s i| := fun i j h => by
  simp only [abs_xW hu s]; exact hu.1 h

/-- The marks of a wall with values `g`. -/
def sideW (u : Wall) (s : Side) (g : ℝ → ℝ) : Marks :=
  (0, g u.bottom) :: List.ofFn fun i : u.Idx =>
    (xW u s i, g (vW u i.succ) - g (vW u i.castSucc))

theorem change_marks (hu : u.valid) (g : ℝ → ℝ) (s : Side) :
    (u.change g).marks s = sideW u s g := by
  unfold Wall.marks Wall.change sideW
  congr 1
  rw [List.map_map]
  conv_lhs => rw [← List.ofFn_get u.steps, List.map_ofFn]
  congr 1
  funext i
  have h1 := val_pos hu i
  have h2 := prior_pos hu i
  simp only [Function.comp_apply]
  rw [← h1, ← h2]
  rfl

/-! ### The flipped wall -/

theorem length_change (u : Wall) (g : ℝ → ℝ) : (u.change g).steps.length = u.steps.length := by
  simp [Wall.change]

theorem length_flip (u : Wall) : u.steps.length = u.flip.steps.length := by
  simp [Wall.flip, Wall.change, Wall.reverse]

theorem length_reverse (u : Wall) : u.steps.length = u.reverse.steps.length := by
  simp [Wall.reverse]

theorem pos_reverse (u : Wall) (i : u.Idx) :
    u.reverse.pos (Fin.cast (length_reverse u) i) = (u.pos i.rev)⁻¹ ∧
      u.reverse.diff (Fin.cast (length_reverse u) i) = -u.diff i.rev := by
  have key : u.reverse.steps.get (Fin.cast (length_reverse u) i) =
      ((u.steps.get i.rev).1⁻¹, -(u.steps.get i.rev).2) := by
    show (u.steps.reverse.map fun x => ((x.1)⁻¹, -x.2)).get ⟨i.1, by simp⟩ = _
    have : u.steps.length - 1 - i.1 = u.steps.length - (i.1 + 1) := by omega
    simp [List.getElem_reverse, this]
  exact ⟨congrArg Prod.fst key, congrArg Prod.snd key⟩

theorem valid_reverse (hu : u.valid) : u.reverse.valid := by
  have hs : ∀ j : u.reverse.Idx, ∃ i, Fin.cast (length_reverse u) i = j := fun j =>
    ⟨Fin.cast (length_reverse u).symm j, rfl⟩
  refine ⟨fun j j' h => ?_, fun j => ?_⟩
  · obtain ⟨i, rfl⟩ := hs j
    obtain ⟨i', rfl⟩ := hs j'
    rw [(pos_reverse u i).1, (pos_reverse u i').1]
    have h' : i < i' := h
    exact (inv_lt_inv₀ (hu.2 _) (hu.2 _)).2 (hu.1 (Fin.rev_lt_rev.2 h'))
  · obtain ⟨i, rfl⟩ := hs j
    rw [(pos_reverse u i).1]
    exact inv_pos.2 (hu.2 _)

theorem jmp_rev {n : ℕ} (σ : Fin (n + 1) → ℝ) (i : Fin n) :
    jmp (fun j => σ j.rev) i = -jmp σ i.rev := by
  simp only [jmp, Fin.rev_succ, Fin.rev_castSucc]; ring

theorem vW_reverse (u : Wall) (j : Fin (u.steps.length + 1)) :
    vW u.reverse (Fin.cast (congrArg (· + 1) (length_reverse u)) j) = vW u j.rev := by
  refine vW_ext (length_reverse u) (τ := fun j => vW u j.rev) ?_ (fun i => ?_) j
  · show u.top = vW u (Fin.rev 0)
    rw [Fin.rev_zero, vW_last]
  · rw [(pos_reverse u i).2, jmp_rev, jmp_vW]

theorem pos_change (u : Wall) (g : ℝ → ℝ) (i : u.Idx) :
    (u.change g).pos (Fin.cast (length_change u g).symm i) = u.pos i := by
  simp only [Wall.pos, Wall.change, List.get_eq_getElem, List.getElem_map]; rfl

theorem valid_change (hu : u.valid) (g : ℝ → ℝ) : (u.change g).valid := by
  have hs : ∀ j : (u.change g).Idx, ∃ i, Fin.cast (length_change u g).symm i = j := fun j =>
    ⟨Fin.cast (length_change u g) j, rfl⟩
  refine ⟨fun j j' h => ?_, fun j => ?_⟩
  · obtain ⟨i, rfl⟩ := hs j
    obtain ⟨i', rfl⟩ := hs j'
    rw [pos_change, pos_change]
    exact hu.1 h
  · obtain ⟨i, rfl⟩ := hs j
    rw [pos_change]
    exact hu.2 _

theorem vW_change (hu : u.valid) (g : ℝ → ℝ) (j : Fin (u.steps.length + 1)) :
    vW (u.change g) (Fin.cast (congrArg (· + 1) (length_change u g).symm) j) = g (vW u j) := by
  refine vW_ext (length_change u g).symm (τ := fun j => g (vW u j)) ?_ (fun i => ?_) j
  · show g u.bottom = g (vW u 0)
    rw [vW_zero]
  · show _ = g (vW u i.succ) - g (vW u i.castSucc)
    rw [← val_pos hu, ← prior_pos hu]
    simp only [Wall.diff, Wall.change, Wall.pos, List.get_eq_getElem, List.getElem_map]; rfl

theorem valid_flip (hu : u.valid) : u.flip.valid := valid_change (valid_reverse hu) _

theorem pos_flip (u : Wall) (i : u.Idx) :
    u.flip.pos (Fin.cast (length_flip u) i) = (u.pos i.rev)⁻¹ := by
  rw [← (pos_reverse u i).1]
  exact pos_change u.reverse _ (Fin.cast (length_reverse u) i)

theorem vW_flip (hu : u.valid) (j : Fin (u.steps.length + 1)) :
    vW u.flip (Fin.cast (congrArg (· + 1) (length_flip u)) j) = -vW u j.rev := by
  rw [← vW_reverse u j]
  exact vW_change (valid_reverse hu) (fun x => -x)
    (Fin.cast (congrArg (· + 1) (length_reverse u)) j)

theorem xW_flip (u : Wall) (s : Side) (i : u.Idx) :
    xW u.flip s.opp (Fin.cast (length_flip u) i) = -(xW u s i.rev)⁻¹ := by
  unfold xW
  rw [pos_flip, mul_inv]
  cases s <;> norm_num [Side.sign, Side.opp]

/-- The marks of the flipped wall. -/
theorem sideW_flip (hu : u.valid) (s : Side) (g : ℝ → ℝ) :
    sideW u.flip s.opp g = (0, g (-vW u (Fin.last _))) :: List.ofFn fun i : u.Idx =>
      (-(xW u s i.rev)⁻¹, g (-vW u (i.succ).rev) - g (-vW u (i.castSucc).rev)) := by
  unfold sideW
  congr 1
  · rw [← vW_zero u.flip]
    have := vW_flip hu 0
    rw [Fin.rev_zero] at this
    rw [← this]; rfl
  · rw [List.ofFn_congr (length_flip u).symm]
    congr 1
    funext i
    have h1 := vW_flip hu i.succ
    have h2 := vW_flip hu i.castSucc
    rw [← h1, ← h2, ← xW_flip]
    rfl

/-- The exponent of the flipped wall. -/
theorem lamE_flip (hu : u.valid) (k : ℝ) (c : Curve) (s : Side) (g : ℝ → ℝ) :
    lamE k c (xW u.flip s.opp) (fun j => g (vW u.flip j)) =
      lamE k c (fun i => -(xW u s i.rev)⁻¹) (fun j => g (-vW u j.rev)) := by
  have key : ∀ {n m : ℕ} (h : n = m) (x : Fin m → ℝ) (σ : Fin (m + 1) → ℝ),
      lamE k c x σ = lamE k c (fun i => x (Fin.cast h i))
        (fun j => σ (Fin.cast (congrArg (· + 1) h) j)) := by
    intro n m h x σ; subst h; rfl
  rw [key (length_flip u)]
  simp only [xW_flip, vW_flip hu]

end IGBlueprint.Lib.N7_2Fin
