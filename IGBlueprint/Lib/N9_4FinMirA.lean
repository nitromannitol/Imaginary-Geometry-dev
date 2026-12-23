import IGBlueprint.Lib.N8_1FinMv
import IGBlueprint.Lib.N8_1FinPay
import IGBlueprint.Lib.N8_4FinMir
import IGBlueprint.Lib.N42_1FinMWord

/-!
# Node 9.4: mirrored words

The word seen from a new root, the sites of a word and the word of a pass are mirrored with the word
(`atNewRoot_swap`, `sit_swap`, `nxt_swap`, `passWord_opp`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N9_4Fin

open IGBlueprint InteractingSLE PiecewiseConstantBoundaryData
open IGBlueprint.Lib.N8_1Fin
open IGBlueprint.Lib.N7_3Fin (breaks_valid)
open IGBlueprint.Lib.N5_2Fin (limL limR limL_eq limR_eq eventually_limL eventually_limR)
open IGBlueprint.Lib.N8_4Fin (heights_swap mem_breaks_swap swap_twice off_finite)

variable {k : ℝ} {w : Word}

theorem breaks_swap (w : Word) : w.swap.breaks = w.breaks.map (Equiv.neg ℝ).toEmbedding := by
  ext y
  rw [Finset.mem_map]
  constructor
  · intro h
    refine ⟨-y, ?_, neg_neg y⟩
    have := mem_breaks_swap h
    rwa [swap_twice] at this
  · rintro ⟨x, hx, rfl⟩
    exact mem_breaks_swap hx

theorem limL_swap (hw : w.ordered) (y : ℝ) : limL (w.swap.heights k) (-y) = -limR (w.heights k) y := by
  obtain ⟨S, hS, h⟩ := heights_swap (k := k) hw
  refine limL_eq ?_
  have h1 := eventually_limR (breaks_valid w k) y
  have h2 : Tendsto (fun z : ℝ => -z) (𝓝[<] (-y)) (𝓝[>] y) := by
    have := tendsto_neg_nhdsLT (a := -y)
    rwa [neg_neg] at this
  filter_upwards [h2.eventually h1, (off_finite hS (-y)).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with z h3 h4 h5
  rw [h z (h4 (ne_of_lt h5)), h3.2]

theorem limR_swap (hw : w.ordered) (y : ℝ) : limR (w.swap.heights k) (-y) = -limL (w.heights k) y := by
  obtain ⟨S, hS, h⟩ := heights_swap (k := k) hw
  refine limR_eq ?_
  have h1 := eventually_limL (breaks_valid w k) y
  have h2 : Tendsto (fun z : ℝ => -z) (𝓝[>] (-y)) (𝓝[<] y) := by
    have := tendsto_neg_nhdsGT (a := -y)
    rwa [neg_neg] at this
  filter_upwards [h2.eventually h1, (off_finite hS (-y)).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with z h3 h4 h5
  rw [h z (h4 (ne_of_gt h5)), h3.2]

theorem jumps_swap (hw : w.ordered) : jumpSet (w.swap.heights k) w.swap.breaks =
    (jumpSet (w.heights k) w.breaks).map (Equiv.neg ℝ).toEmbedding := by
  rw [breaks_swap]
  ext y
  simp only [jumpSet, Finset.mem_filter, Finset.mem_map]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hy⟩
    refine ⟨x, ⟨hx, fun h => hy ?_⟩, rfl⟩
    show limL _ (-x) = limR _ (-x)
    rw [limL_swap hw, limR_swap hw]
    exact congrArg Neg.neg h.symm
  · rintro ⟨x, ⟨hx, hy⟩, rfl⟩
    refine ⟨⟨x, hx, rfl⟩, fun h => hy ?_⟩
    have h' : limL (w.swap.heights k) (-x) = limR (w.swap.heights k) (-x) := h
    rw [limL_swap hw, limR_swap hw] at h'
    exact (neg_injective h').symm

theorem sort_neg (S : Finset ℝ) :
    (S.map (Equiv.neg ℝ).toEmbedding).sort = (S.sort.map fun y => -y).reverse := by
  refine List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun a b _ _ => le_antisymm)
    (Finset.pairwise_sort _ _) ?_ ?_
  · rw [List.pairwise_reverse, List.pairwise_map]
    exact (Finset.pairwise_sort S (· ≤ ·)).imp fun h => neg_le_neg h
  · refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) ?_).2 fun y => ?_
    · rw [List.nodup_reverse]
      exact (Finset.sort_nodup S _).map neg_injective
    · simp only [Finset.mem_sort, Finset.mem_map, List.mem_reverse, List.mem_map]
      rfl

/-- **The word seen from the mirrored root is the mirrored word.** -/
theorem atNewRoot_swap (hw : w.ordered) (x : ℝ) :
    w.swap.atNewRoot k (-x) = (w.atNewRoot k x).swap := by
  have hJ := jumps_swap (k := k) hw
  have hm : ∀ y, jmark k (w.swap.heights k) (-x) (-y) =
      (-(jmark k (w.heights k) x y).1, (jmark k (w.heights k) x y).2) := fun y => by
    have e1 := limL_swap (k := k) hw y
    have e2 := limR_swap (k := k) hw y
    refine Prod.ext ?_ ?_
    · show -y - -x = -(y - x)
      ring
    · show (limR _ (-y) - limL _ (-y)) / _ = (limR _ y - limL _ y) / _
      rw [e1, e2]
      ring
  have hsort : ∀ S : Finset ℝ, (S.map (Equiv.neg ℝ).toEmbedding).sort.map
      (jmark k (w.swap.heights k) (-x)) =
      ((S.sort.map (jmark k (w.heights k) x)).map fun p => (-p.1, p.2)).reverse := fun S => by
    rw [sort_neg, List.map_reverse, List.map_map, List.map_map]
    congr 1
    exact List.map_congr_left fun y _ => hm y
  have h1 : ((jumpSet (w.swap.heights k) w.swap.breaks).filter (-x < ·)) =
      ((jumpSet (w.heights k) w.breaks).filter (· < x)).map (Equiv.neg ℝ).toEmbedding := by
    rw [hJ, Finset.filter_map]
    congr 1
    exact Finset.filter_congr fun y _ => neg_lt_neg_iff
  have h2 : ((jumpSet (w.swap.heights k) w.swap.breaks).filter (· < -x)) =
      ((jumpSet (w.heights k) w.breaks).filter (x < ·)).map (Equiv.neg ℝ).toEmbedding := by
    rw [hJ, Finset.filter_map]
    congr 1
    exact Finset.filter_congr fun y _ => neg_lt_neg_iff
  have hl : (w.swap.atNewRoot k (-x)).left = (w.atNewRoot k x).swap.left := by
    show _ = (w.atNewRoot k x).right.map _
    unfold Word.atNewRoot
    rw [word_left, word_right, h2, hsort, List.reverse_reverse, List.map_cons]
    refine congrArg₂ List.cons (Prod.ext neg_zero.symm ?_) rfl
    show -(limL _ (-x) + _) / _ - 1 = (limR _ x + _) / _ - 1
    rw [limL_swap hw]
    ring
  have hr : (w.swap.atNewRoot k (-x)).right = (w.atNewRoot k x).swap.right := by
    show _ = (w.atNewRoot k x).left.map _
    unfold Word.atNewRoot
    rw [word_left, word_right, h1, hsort, List.map_cons, List.map_reverse]
    refine congrArg₂ List.cons (Prod.ext neg_zero.symm ?_) rfl
    show (limR _ (-x) + _) / _ - 1 = -(limL _ x + _) / _ - 1
    rw [limR_swap hw]
    ring
  exact Word.mk.injEq .. ▸ ⟨hl, hr⟩

theorem opp2 (s : Side) : s.opp.opp = s := by cases s <;> rfl

theorem oppsign (s : Side) : s.opp.sign = -s.sign := N7_3Fin.sign_opp s

theorem ready_swap : w.swap.ready ↔ w.ready := by
  have key : ∀ v : Word, v.ready → v.swap.ready := fun v h => by
    rw [N42_1Fin.ready_iff] at h ⊢
    refine ⟨N15_3.ordered_swap h.1, fun σ => ?_⟩
    rw [N5_4.cum_swap]
    exact h.2 σ.opp
  exact ⟨fun h => by rw [← swap_twice w]; exact key _ h, key w⟩

theorem mem_sit_swap (s : Side) {x : ℝ} : x ∈ sit s.opp w.swap ↔ -x ∈ sit s w := by
  have key : ∀ (v : Word) (σ : Side) {y : ℝ}, y ∈ sit σ v → -y ∈ sit σ.opp v.swap := by
    rintro v σ y ⟨h1, h2⟩
    refine ⟨N5_2Fin.sites_swap' h1, ?_⟩
    show 0 < σ.opp.sign * -y
    rw [oppsign, neg_mul_neg]
    exact h2
  constructor
  · intro h
    have := key _ _ h
    rwa [opp2, swap_twice] at this
  · intro h
    have := key _ _ h
    rwa [neg_neg] at this

theorem sit_swap_empty (s : Side) : sit s.opp w.swap = ∅ ↔ sit s w = ∅ := by
  simp only [eq_empty_iff_forall_notMem]
  exact ⟨fun h x hx => h (-x) ((mem_sit_swap s).2 (by rwa [neg_neg])),
    fun h x hx => h _ ((mem_sit_swap s).1 hx)⟩

theorem nxt_swap (s : Side) : nxt s.opp w.swap = -nxt s w := by
  have e : abs '' sit s.opp w.swap = abs '' sit s w := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨-x, (mem_sit_swap s).1 hx, abs_neg x⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨-x, (mem_sit_swap s).2 (by rwa [neg_neg]), abs_neg x⟩
  unfold nxt
  rw [e, oppsign, neg_mul]

theorem passWord_opp (k : ℝ) (s : Side) (u : Wall) : passWord k s.opp u = (passWord k s u).swap := by
  have h : ∀ s : Side, ((u.change fun x => -2 + x).marks s).map (fun p : ℝ × ℝ => (-p.1, p.2)) =
      (u.change fun x => -2 + x).marks s.opp := fun s => by
    unfold Wall.marks
    rw [List.map_cons, List.map_map]
    refine congrArg₂ List.cons (Prod.ext neg_zero rfl) (List.map_congr_left fun m _ => ?_)
    refine Prod.ext ?_ rfl
    show -(s.sign * m.1) = s.opp.sign * m.1
    rw [oppsign, neg_mul]
  have h0 : ([(0, avoid k)] : Marks).map (fun p : ℝ × ℝ => (-p.1, p.2)) = [(0, avoid k)] := by simp
  cases s
  · show (⟨_, _⟩ : Word) = ⟨_, _⟩
    exact Word.mk.injEq .. ▸ ⟨h0.symm, (h .left).symm⟩
  · show (⟨_, _⟩ : Word) = ⟨_, _⟩
    exact Word.mk.injEq .. ▸ ⟨(h .right).symm, h0.symm⟩

end IGBlueprint.Lib.N9_4Fin
