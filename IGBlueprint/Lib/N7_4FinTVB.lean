import IGBlueprint.Lib.N7_4FinBA
import IGBlueprint.Lib.N7_4FinI
import IGBlueprint.Lib.N42_1FinFine
import IGBlueprint.Lib.N7_1Check
import IGBlueprint.Lib.N7_3FinLists
import IGBlueprint.Lib.N8_2FinFar
import IGBlueprint.Lib.N8_4FinOne

/-!
# Node 7.4: the restarted word seen from a flank

`im g T v`: the word `v` moved by the flow of the driver `g` up to the time `T`. `ew d β u A`: the word `u`
seen from the point `A` on the side `d`, with a constant added; its weights do not depend on `A`.
`heights_ew`: its heights. `cum_near`: for two words `v`, `v'` that agree near the origin, the moved words
agree near the origin.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N6_1 (absMass massTot msum ccum negM)
open InteractingSLE.MartChar.RealFlow (rightImg rightImg_mono_index le_rightImg)
open InteractingSLE.WangWu (chartAR chartAL)

/-- The marks moved by `-A`. -/
def shM (A : ℝ) (l : Marks) : Marks := l.map fun m => (m.1 - A, m.2)

/-- The word `u` seen from `A`, with a constant added. -/
def ew (d : Side) (β : ℝ) (u : Word) (A : ℝ) : Word :=
  match d with
  | .right => ⟨(0, -2 - β) :: (-A, 2) :: shM A u.left, (0, β) :: shM A u.right⟩
  | .left => ⟨(0, -β) :: shM A u.left, (0, -2 + β) :: (-A, 2) :: shM A u.right⟩

/-- `A` is on the side `d`, before the marks of this side. -/
def Flank (d : Side) (u : Word) (A : ℝ) : Prop :=
  match d with
  | .right => 0 ≤ A ∧ ∀ m ∈ u.right, A ≤ m.1
  | .left => A ≤ 0 ∧ ∀ m ∈ u.left, m.1 ≤ A

theorem ew_ordered {d : Side} {β : ℝ} {u : Word} {A : ℝ} (hu : u.ordered) (hA : Flank d u A) :
    (ew d β u A).ordered := by
  rw [N7_1K.ordered_iff] at hu ⊢
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hu
  have h1' : (shM A u.left).Pairwise fun a b => b.1 ≤ a.1 := by
    rw [shM, List.pairwise_map]
    exact h1.imp fun h => sub_le_sub_right h A
  have h3' : (shM A u.right).Pairwise fun a b => a.1 ≤ b.1 := by
    rw [shM, List.pairwise_map]
    exact h3.imp fun h => sub_le_sub_right h A
  have mem : ∀ {l : Marks} {p : ℝ × ℝ}, p ∈ shM A l → ∃ m ∈ l, p.1 = m.1 - A := fun hp => by
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hp
    exact ⟨m, hm, rfl⟩
  cases d
  · obtain ⟨hA0, hA1⟩ := hA
    have hl : ∀ p ∈ shM A u.left, p.1 ≤ 0 := fun p hp => by
      obtain ⟨m, hm, e⟩ := mem hp
      rw [e]; linarith [hA1 m hm]
    have hr : ∀ p ∈ shM A u.right, -A ≤ p.1 := fun p hp => by
      obtain ⟨m, hm, e⟩ := mem hp
      rw [e]; linarith [h4 m hm]
    refine ⟨⟨List.pairwise_cons.2 ⟨hl, h1'⟩, ?_⟩, List.pairwise_cons.2 ⟨?_, List.pairwise_cons.2 ⟨hr, h3'⟩⟩, ?_⟩
    · exact List.forall_mem_cons.2 ⟨le_rfl, hl⟩
    · exact List.forall_mem_cons.2 ⟨by show 0 ≤ -A; linarith, fun p hp => (hr p hp).trans' (by linarith)⟩
    · exact List.forall_mem_cons.2 ⟨le_rfl, List.forall_mem_cons.2 ⟨by show 0 ≤ -A; linarith,
        fun p hp => (hr p hp).trans' (by linarith)⟩⟩
  · obtain ⟨hA0, hA1⟩ := hA
    have hr : ∀ p ∈ shM A u.right, 0 ≤ p.1 := fun p hp => by
      obtain ⟨m, hm, e⟩ := mem hp
      rw [e]; linarith [hA1 m hm]
    have hl : ∀ p ∈ shM A u.left, p.1 ≤ -A := fun p hp => by
      obtain ⟨m, hm, e⟩ := mem hp
      rw [e]; linarith [h2 m hm]
    refine ⟨⟨List.pairwise_cons.2 ⟨?_, List.pairwise_cons.2 ⟨hl, h1'⟩⟩, ?_⟩, List.pairwise_cons.2 ⟨hr, h3'⟩, ?_⟩
    · exact List.forall_mem_cons.2 ⟨by show -A ≤ 0; linarith, fun p hp => (hl p hp).trans (by linarith)⟩
    · exact List.forall_mem_cons.2 ⟨le_rfl, List.forall_mem_cons.2 ⟨by show -A ≤ 0; linarith,
        fun p hp => (hl p hp).trans (by linarith)⟩⟩
    · exact List.forall_mem_cons.2 ⟨le_rfl, hr⟩

theorem sum_sh (A : ℝ) (l : Marks) (F : ℝ × ℝ → ℝ) :
    ((shM A l).map F).sum = (l.map fun m => F (m.1 - A, m.2)).sum := by
  rw [shM, List.map_map]; rfl

theorem sum_zero {l : Marks} {P : ℝ → Prop} [DecidablePred P] (h : ∀ m ∈ l, ¬ P m.1) :
    (l.map fun m => if P m.1 then m.2 else 0).sum = 0 := by
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx
  exact ite_eq_right (h m hm)

/-- **The heights of the word seen from `A`.** -/
theorem heights_ew (k : ℝ) {d : Side} {β : ℝ} {u : Word} {A : ℝ} (hu : u.ordered) (hA : Flank d u A)
    {y : ℝ} (hy : y ≠ 0) (hyA : y ≠ -A) :
    (ew d β u A).heights k y = u.heights k (y + A) + lam k * β := by
  rw [N7_1K.ordered_iff] at hu
  obtain ⟨⟨-, h2⟩, -, h4⟩ := hu
  have hl : (fun m : ℝ × ℝ => if y < m.1 - A then m.2 else 0) =
      fun m : ℝ × ℝ => if y + A < m.1 then m.2 else 0 := funext fun m => if_congr lt_sub_iff_add_lt rfl rfl
  have hr : (fun m : ℝ × ℝ => if m.1 - A ≤ y then m.2 else 0) =
      fun m : ℝ × ℝ => if m.1 ≤ y + A then m.2 else 0 := funext fun m => if_congr sub_le_iff_le_add rfl rfl
  have hyA' : y + A ≠ 0 := fun h => hyA (by linarith)
  have hlam : lam k = Real.pi / √k := rfl
  rw [N7_1H.heights_eq, N7_1H.heights_eq, ← hlam]
  cases d
  · obtain ⟨hA0, hA1⟩ := hA
    show (if y < 0 then -lam k * (1 + (((0, -β) :: shM A u.left).map fun m => if y < m.1 then m.2 else 0).sum)
      else lam k * (1 + (((0, -2 + β) :: (-A, 2) :: shM A u.right).map fun m => if m.1 ≤ y then m.2 else 0).sum)) = _
    simp only [List.map_cons, List.sum_cons, sum_sh, hl, hr]
    rcases lt_or_gt_of_ne hy with h | h
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_left (by linarith)]
      ring
    · rw [ite_eq_right (not_lt.2 h.le), ite_eq_left h.le]
      rcases lt_or_gt_of_ne hyA with h' | h'
      · rw [ite_eq_right (not_le.2 h'), ite_eq_left (by linarith : y + A < 0)]
        rw [sum_zero (P := fun x => x ≤ y + A) fun m hm => not_le.2 (by linarith [h4 m hm]),
          sum_zero (P := fun x => y + A < x) fun m hm => not_lt.2 (by linarith [hA1 m hm])]
        ring
      · rw [ite_eq_left h'.le, ite_eq_right (by linarith : ¬ y + A < 0)]
        ring
  · obtain ⟨hA0, hA1⟩ := hA
    show (if y < 0 then -lam k * (1 + (((0, -2 - β) :: (-A, 2) :: shM A u.left).map fun m => if y < m.1 then m.2 else 0).sum)
      else lam k * (1 + (((0, β) :: shM A u.right).map fun m => if m.1 ≤ y then m.2 else 0).sum)) = _
    simp only [List.map_cons, List.sum_cons, sum_sh, hl, hr]
    rcases lt_or_gt_of_ne hy with h | h
    · rw [ite_eq_left h, ite_eq_left h]
      rcases lt_or_gt_of_ne hyA with h' | h'
      · rw [ite_eq_left h', ite_eq_left (by linarith : y + A < 0)]
        ring
      · rw [ite_eq_right (not_lt.2 h'.le), ite_eq_right (by linarith : ¬ y + A < 0)]
        rw [sum_zero (P := fun x => y + A < x) fun m hm => not_lt.2 (by linarith [h2 m hm]),
          sum_zero (P := fun x => x ≤ y + A) fun m hm => not_le.2 (by linarith [hA1 m hm])]
        ring
    · rw [ite_eq_right (not_lt.2 h.le), ite_eq_left h.le, ite_eq_right (by linarith : ¬ y + A < 0)]
      ring

/-- The word launched from `A` in the heights of `u` has the chords of the explicit word. -/
theorem wd_ew {k : ℝ} (hk : 0 < k) {d : Side} (c : ℝ) {u : Word} {A : ℝ} (hu : u.ordered)
    (hA : Flank d u A) :
    chordal k (wdOf k (fun y => u.heights k y + c) A) = chordal k (ew d (c / lam k) u A) ∧
      ((wdOf k (fun y => u.heights k y + c) A).ready ↔ (ew d (c / lam k) u A).ready) := by
  have hl : lam k ≠ 0 := (div_pos Real.pi_pos (Real.sqrt_pos.2 hk)).ne'
  have h1 := wdOf_heights hk ((stp_heights k u).add c) A
  have h2 : Aeq ((ew d (c / lam k) u A).heights k) fun y => u.heights k (y + A) + c := by
    refine ⟨{0, -A}, (finite_singleton _).insert _, fun y hy => ?_⟩
    rw [mem_insert_iff, mem_singleton_iff, not_or] at hy
    rw [heights_ew k hu hA hy.1 hy.2, mul_div_cancel₀ _ hl]
  obtain ⟨h3, h4, -⟩ := same_of_heights hk (wdOf_ordered k _ A) (ew_ordered hu hA) (h1.trans h2.symm)
  exact ⟨h3, h4⟩

/-! ### The moved word -/

/-- The word moved by the flow of the driver `g` up to the time `T`. -/
def im (g : ℝ → ℝ) (T : ℝ) (v : Word) : Word :=
  ⟨v.left.map fun m => (-rightImg (fun s => -g s) (-m.1) T - g T, m.2),
    v.right.map fun m => (rightImg g m.1 T - g T, m.2)⟩

/-- The images of the sides of the origin. -/
def fk (d : Side) (g : ℝ → ℝ) (T : ℝ) : ℝ :=
  match d with
  | .right => chartAR g T
  | .left => chartAL g T

theorem flk_eq (d : Side) (a : Stage) (T : ℝ≥0) : flk d a T = fk d a.toDrive.realDriver T := by
  cases d <;> rfl

theorem reword_eq {v : Word} {a : Stage} (hW : Continuous a.W) (h0 : a.W 0 = 0)
    (htr : a.toDrive.transports v) {T : ℝ≥0} (hT : (T : ℝ≥0∞) < a.life) :
    a.reword v T = im a.toDrive.realDriver T v := by
  have e : a.toDrive.realDriver T = a.W T := by
    show a.W (T : ℝ).toNNReal = _
    rw [Real.toNNReal_coe]
  unfold Stage.reword im
  congr 1
  · refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    rw [List.getElem_ofFn, List.getElem_map, N42_1Fin.left_img hW htr hT]
    exact Prod.ext (congrArg (_ - ·) e.symm) rfl
  · refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    rw [List.getElem_ofFn, List.getElem_map, N42_1Fin.right_img hW h0 htr hT]
    exact Prod.ext (congrArg (_ - ·) e.symm) rfl

section Move

variable {g : ℝ → ℝ} {T : ℝ} {v v' : Word}

theorem im_congr {g' : ℝ → ℝ} (hg' : Continuous g') (hT : 0 ≤ T) (h : EqOn g g' (Icc 0 T)) (v : Word)
    (d : Side) : im g T v = im g' T v ∧ fk d g T = fk d g' T := by
  have h1 : ∀ x, rightImg g x T = rightImg g' x T :=
    InteractingSLE.Sec7.Lemma71B.rightImg_congr hg' hT h
  have h2 : ∀ x, rightImg (fun s => -g s) x T = rightImg (fun s => -g' s) x T :=
    InteractingSLE.Sec7.Lemma71B.rightImg_congr (w' := fun s => -g' s) hg'.neg hT
      fun s hs => congrArg Neg.neg (h hs)
  have h3 : g T = g' T := h ⟨hT, le_rfl⟩
  refine ⟨by unfold im; simp only [h1, h2, h3], ?_⟩
  cases d
  · show -rightImg (fun s => -g s) 0 T - g T = -rightImg (fun s => -g' s) 0 T - g' T
    rw [h2, h3]
  · show rightImg g 0 T - g T = rightImg g' 0 T - g' T
    rw [h1, h3]

theorem im_ordered (hg : Continuous g) (hT : 0 ≤ T) (hv : v.ordered) : (im g T v).ordered := by
  rw [N7_1K.ordered_iff] at hv ⊢
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hv
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · show (v.left.map _).Pairwise _
    rw [List.pairwise_map]
    exact h1.imp fun h => sub_le_sub_right (neg_le_neg (rightImg_mono_index hg.neg hT (neg_le_neg h))) _
  · intro m hm
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
    have := le_rightImg (w := fun s => -g s) hg.neg (-p.1) hT
    show -rightImg (fun s => -g s) (-p.1) T - g T ≤ 0
    linarith
  · show (v.right.map _).Pairwise _
    rw [List.pairwise_map]
    exact h3.imp fun h => sub_le_sub_right (rightImg_mono_index hg hT h) _
  · intro m hm
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
    have := le_rightImg hg p.1 hT
    show 0 ≤ rightImg g p.1 T - g T
    linarith

theorem im_flank (hg : Continuous g) (hT : 0 ≤ T) (hv : v.ordered) (d : Side) :
    Flank d (im g T v) (fk d g T) := by
  rw [N7_1K.ordered_iff] at hv
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hv
  cases d
  · refine ⟨InteractingSLE.WangWu.chartAL_nonpos hg hT, fun m hm => ?_⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
    exact sub_le_sub_right (neg_le_neg (rightImg_mono_index hg.neg hT (neg_nonneg.2 (h2 p hp)))) _
  · refine ⟨InteractingSLE.WangWu.chartAR_nonneg hg hT, fun m hm => ?_⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
    exact sub_le_sub_right (rightImg_mono_index hg hT (h4 p hp)) _

/-! ### The weights -/

theorem mass_im (d : Side) (β A : ℝ) (v v' : Word) :
    massTot (ew d β (im g T v) A) (ew d β (im g T v') A) = massTot (ew d β v 0) (ew d β v' 0) := by
  unfold massTot
  simp only [N8_4Fin.mass_list]
  cases d <;> simp [ew, shM, im, Function.comp_def]

/-- Sums over the marks close to the origin. -/
theorem sum_near {X : ℝ} (hv : v.ordered) (hv' : v'.ordered) (hX : 0 < X)
    (hc : ∀ σ r, 0 ≤ r → r < X → v.cum σ r = v'.cum σ r) (σ : Side) {P : ℝ → Prop} [DecidablePred P]
    (hP : ∀ x, 0 ≤ σ.sign * x → P x → |x| < X) :
    ((v.atSide σ).map fun m => if P m.1 then m.2 else 0).sum =
      ((v'.atSide σ).map fun m => if P m.1 then m.2 else 0).sum := by
  cases σ
  · have e : ∀ l : Marks, (∀ p ∈ negM l, 0 ≤ p.1) → (l.map fun m => if P m.1 then m.2 else 0).sum =
        msum (negM l) fun x => if x < X then (if P (-x) then 1 else 0) else 0 := by
      intro l hl
      rw [N8_3Fin.msum_eq_list, negM, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun m hm => ?_)
      have h0 : 0 ≤ -m.1 := hl (-m.1, m.2) (List.mem_map.2 ⟨m, hm, rfl⟩)
      show _ = m.2 * if -m.1 < X then (if P (- -m.1) then 1 else 0) else 0
      rw [neg_neg]
      by_cases h : P m.1
      · have := hP m.1 (by simpa [Side.sign] using h0) h
        rw [ite_eq_left h, ite_eq_left ((neg_le_abs _).trans_lt this), ite_eq_left h, mul_one]
      · rw [ite_eq_right h, ite_eq_right h]
        split_ifs <;> simp
    show ((v.left).map _).sum = ((v'.left).map _).sum
    rw [e _ (N8_2Fin.left_nn hv), e _ (N8_2Fin.left_nn hv')]
    refine N8_2Fin.msum_near (N8_2Fin.left_nn hv) (N8_2Fin.left_nn hv') hX (fun y h0 hy => ?_) _
    rw [N6_1.ccum_negM, N6_1.ccum_negM]
    exact hc .left y h0 hy
  · have e : ∀ l : Marks, (∀ p ∈ l, 0 ≤ p.1) → (l.map fun m => if P m.1 then m.2 else 0).sum =
        msum l fun x => if x < X then (if P x then 1 else 0) else 0 := by
      intro l hl
      rw [N8_3Fin.msum_eq_list]
      refine congrArg List.sum (List.map_congr_left fun m hm => ?_)
      by_cases h : P m.1
      · have := hP m.1 (by simpa [Side.sign] using hl m hm) h
        rw [ite_eq_left h, ite_eq_left ((le_abs_self _).trans_lt this), ite_eq_left h, mul_one]
      · rw [ite_eq_right h, ite_eq_right h]
        split_ifs <;> simp
    show ((v.right).map _).sum = ((v'.right).map _).sum
    rw [e _ (N8_2Fin.right_nn hv), e _ (N8_2Fin.right_nn hv')]
    exact N8_2Fin.msum_near (N8_2Fin.right_nn hv) (N8_2Fin.right_nn hv') hX
      (fun y h0 hy => hc .right y h0 hy) _

/-- The position of the mark `x` of the side `σ` after the move. -/
def mv (g : ℝ → ℝ) (T : ℝ) (σ : Side) (x : ℝ) : ℝ :=
  match σ with
  | .right => rightImg g x T - g T
  | .left => -rightImg (fun s => -g s) (-x) T - g T

/-- **The moved words agree near the flank.** -/
theorem cum_near {X X' e : ℝ} (hv : v.ordered) (hv' : v'.ordered) (hX : 0 < X)
    (hc : ∀ σ r, 0 ≤ r → r < X → v.cum σ r = v'.cum σ r)
    (hr : 0 ≤ rightImg g 0 T ∧ rightImg g 0 T ≤ e ∧ ∀ x, 0 ≤ x → x ≤ rightImg g x T)
    (hl : 0 ≤ rightImg (fun s => -g s) 0 T ∧ rightImg (fun s => -g s) 0 T ≤ e ∧
      ∀ x, 0 ≤ x → x ≤ rightImg (fun s => -g s) x T) (hX' : X' + e ≤ X) (d : Side) (β : ℝ) :
    ∀ σ r, 0 ≤ r → r < X' → (ew d β (im g T v) (fk d g T)).cum σ r =
      (ew d β (im g T v') (fk d g T)).cum σ r := by
  intro σ r h0 hrX
  have key : ((v.atSide σ).map fun m => if |mv g T σ m.1 - fk d g T| ≤ r then m.2 else 0).sum =
      ((v'.atSide σ).map fun m => if |mv g T σ m.1 - fk d g T| ≤ r then m.2 else 0).sum := by
    refine sum_near (P := fun x => |mv g T σ x - fk d g T| ≤ r) hv hv' hX hc σ fun x hx hP => ?_
    obtain ⟨h1, h2, h3⟩ := hr
    obtain ⟨h4, h5, h6⟩ := hl
    have hP := abs_le.1 hP
    cases σ
    · have hx0 : x ≤ 0 := by simpa [Side.sign] using hx
      have h7 := h6 (-x) (neg_nonneg.2 hx0)
      rw [abs_of_nonpos hx0]
      cases d
      · have : (-rightImg (fun s => -g s) (-x) T - g T) - (-rightImg (fun s => -g s) 0 T - g T) ≥ -r := hP.1
        linarith
      · have : (-rightImg (fun s => -g s) (-x) T - g T) - (rightImg g 0 T - g T) ≥ -r := hP.1
        linarith
    · have hx0 : 0 ≤ x := by simpa [Side.sign] using hx
      have h7 := h3 x hx0
      rw [abs_of_nonneg hx0]
      cases d
      · have : (rightImg g x T - g T) - (-rightImg (fun s => -g s) 0 T - g T) ≤ r := hP.2
        linarith
      · have : (rightImg g x T - g T) - (rightImg g 0 T - g T) ≤ r := hP.2
        linarith
  rw [N7_3Fin.cum_list, N7_3Fin.cum_list]
  have hL : ∀ w : Word, w.atSide .left = w.left := fun _ => rfl
  have hR : ∀ w : Word, w.atSide .right = w.right := fun _ => rfl
  cases σ <;> cases d <;>
    simp only [hL, hR, ew, im, List.map_cons, List.sum_cons, sum_sh, List.map_map, Function.comp_def,
      mv] at key ⊢
  · exact congrArg (_ + ·) key
  · exact congrArg (fun z => _ + (_ + z)) key
  · exact congrArg (fun z => _ + (_ + z)) key
  · exact congrArg (_ + ·) key

end Move

end IGBlueprint.Lib.N7_4Fin
