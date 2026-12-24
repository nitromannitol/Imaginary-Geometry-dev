import IGBlueprint.Lib.N11_4GateNear
import IGBlueprint.Lib.N11_4TrimAltParts
import IGBlueprint.Lib.N11_4SideMatch

/-!
# Node 11.4: the weights of the alternative chord are a word

`trimAltWordStep_of_sides` derives `TrimAltWordStep` from one statement about each side of the alternative chord, `TrimAltSidesStep`, which is
open: the side passes the crossing, then points of the near window off the crossing, then points whose weight is that of the path's chord at a
radius which does not go back.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N11_4

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg IGBlueprint.Lib.N11_4W IGBlueprint.Lib.N11_4F

/-- The step word is ordered. -/
theorem ordered_stepWord (N : ℕ) (G : Side → ℝ → ℝ) (w : Word) (hN : ∀ s, (w.atSide s).length ≤ N)
    (hG : ∀ s r, 0 ≤ r → G s r = w.cum s r) : (stepWord N G).ordered := by
  have key : ∀ l : Marks, (l.map Prod.fst).Pairwise (· < ·) → ∀ (i j : ℕ) (hj : j < l.length) (hij : i ≤ j),
      (l[i]'(hij.trans_lt hj)).1 ≤ (l[j]).1 := by
    intro l h i j hj hij
    rcases hij.lt_or_eq with hlt | rfl
    · exact (List.pairwise_iff_getElem.1 (List.pairwise_map.1 h) i j _ hj hlt).le
    · exact le_rfl
  obtain ⟨l0, l1, -⟩ := jumps_side N G w hN hG .left
  obtain ⟨r0, r1, -⟩ := jumps_side N G w hN hG .right
  have eL : (stepWord N G).left = (jumps (G .left) N (-1) 0).map fun m => (-m.1, m.2) := rfl
  have eR : (stepWord N G).right = jumps (G .right) N (-1) 0 := rfl
  have hxL : ∀ i : Fin (stepWord N G).left.length, ∃ hi : (i : ℕ) < (jumps (G .left) N (-1) 0).length,
      (stepWord N G).xL i = -((jumps (G .left) N (-1) 0)[(i : ℕ)]).1 := by
    intro i
    refine ⟨by simpa [eL] using i.2, ?_⟩
    simp [Word.xL, eL]
  refine ⟨fun i j hij => ?_, fun i => ?_, fun i j hij => ?_, fun i => ?_⟩
  · obtain ⟨hi, ei⟩ := hxL i
    obtain ⟨hj, ej⟩ := hxL j
    rw [ei, ej]
    exact neg_le_neg (key _ l1 _ _ hj hij)
  · obtain ⟨hi, ei⟩ := hxL i
    rw [ei]
    exact neg_nonpos.2 (l0 _ (List.getElem_mem hi))
  · exact key _ r1 _ _ j.2 hij
  · exact r0 _ (List.getElem_mem i.2)

/-- The weights within `r` do not change just above `r`, where finitely many radii may be avoided. -/
theorem exists_within_right (l : Marks) (F : Finset ℝ) (r : ℝ) {a : ℝ} (ha : r < a) :
    ∃ r', r < r' ∧ r' < a ∧ r' ∉ F ∧ within l r' = within l r := by
  obtain ⟨q, h1, h2, h3⟩ := exists_right (J := F ∪ (l.map fun m => |m.1|).toFinset) ha
  refine ⟨q, h1, h2, fun h => ?_, ?_⟩
  · exact lt_irrefl _ (h3 _ (Finset.mem_union_left _ h) h1)
  · unfold within
    refine congrArg List.sum (List.map_congr_left fun m hm => ?_)
    by_cases h : |m.1| ≤ r
    · rw [if_pos h, if_pos (h.trans h1.le)]
    · have hm' : |m.1| ∈ F ∪ (l.map fun m => |m.1|).toFinset :=
        Finset.mem_union_right _ (List.mem_toFinset.2 (List.mem_map.2 ⟨m, hm, rfl⟩))
      rw [if_neg h, if_neg (not_le.2 (h3 _ hm' (not_le.1 h)))]

/-- **A weight transported along a radius which does not go back is a step function**: zero, then `q`, then the weights of `l` at the radius
`u r`. -/
theorem exists_marks_transport (l : Marks) (g u : ℝ → ℝ) (q rc rg : ℝ) (F : Finset ℝ) (hc : 0 < rc) (hcg : rc ≤ rg)
    (h0 : ∀ r, 0 ≤ r → r < rc → r ∉ F → g r = 0) (h1 : ∀ r, rc < r → r < rg → r ∉ F → g r = q)
    (h2 : ∀ r, rg < r → r ∉ F → g r = within l (u r)) (hu : MonotoneOn u (Ioi rg \ ↑F)) :
    ∃ (m : Marks) (F' : Finset ℝ), m.length = l.length + 2 ∧ within m 0 = 0 ∧
      ∀ r, 0 ≤ r → r ∉ F' → g r = within m r := by
  classical
  set T : ℝ × ℝ → Set ℝ := fun p => {r | rg < r ∧ r ∉ F ∧ |p.1| ≤ u r} with hT
  set t : ℝ × ℝ → ℝ := fun p => if (T p).Nonempty then sInf (T p) else rg with ht
  set v : ℝ × ℝ → ℝ := fun p => if (T p).Nonempty then p.2 else 0 with hv
  have hbdd : ∀ p, BddBelow (T p) := fun p => ⟨rg, fun y hy => hy.1.le⟩
  have htg : ∀ p, rg ≤ t p := by
    intro p
    simp only [ht]
    split_ifs with h
    · exact le_csInf h fun y hy => hy.1.le
    · exact le_rfl
  have hrg : 0 < rg := hc.trans_le hcg
  have hw : ∀ r, within ((rc, q) :: (rg, -q) :: l.map fun p => (t p, v p)) r =
      (if rc ≤ r then q else 0) + ((if rg ≤ r then -q else 0) + (l.map fun p => if t p ≤ r then v p else 0).sum) := by
    intro r
    rw [within_cons, within_cons, abs_of_pos hc, abs_of_pos hrg]
    congr 2
    unfold within
    rw [List.map_map]
    refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
    simp only [Function.comp_apply, abs_of_pos (hrg.trans_le (htg p))]
  have hzero : ∀ r, r < rg → (l.map fun p => if t p ≤ r then v p else 0).sum = 0 := by
    intro r hr
    refine List.sum_eq_zero fun y hy => ?_
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hy
    exact if_neg (not_le.2 (hr.trans_le (htg p)))
  refine ⟨(rc, q) :: (rg, -q) :: l.map fun p => (t p, v p), F ∪ {rc, rg} ∪ (l.map t).toFinset, by simp, ?_, ?_⟩
  · rw [hw, if_neg (not_le.2 hc), if_neg (not_le.2 hrg), hzero 0 hrg]
    ring
  intro r hr hF
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hF
  obtain ⟨⟨hrF, hrc, hrg'⟩, hrt⟩ := hF
  rw [hw]
  rcases lt_or_gt_of_ne hrc with h | h
  · rw [h0 r hr h hrF, if_neg (not_le.2 h), if_neg (not_le.2 (h.trans_le hcg)), hzero r (h.trans_le hcg)]
    ring
  rcases lt_or_gt_of_ne hrg' with h' | h'
  · rw [h1 r h h' hrF, if_pos h.le, if_neg (not_le.2 h'), hzero r h']
    ring
  have e : (l.map fun p => if t p ≤ r then v p else 0).sum = within l (u r) := by
    unfold within
    refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
    have htr : t p ≠ r := fun he => hrt (he ▸ List.mem_toFinset.2 (List.mem_map.2 ⟨p, hp, rfl⟩))
    by_cases hne : (T p).Nonempty
    · have et : t p = sInf (T p) := if_pos hne
      have ev : v p = p.2 := if_pos hne
      have iff : t p ≤ r ↔ |p.1| ≤ u r := by
        constructor
        · intro hle
          obtain ⟨y, hy, hyr⟩ := exists_lt_of_csInf_lt hne (et ▸ lt_of_le_of_ne hle htr)
          exact hy.2.2.trans (hu ⟨hy.1, hy.2.1⟩ ⟨h', hrF⟩ hyr.le)
        · intro hle
          rw [et]
          exact csInf_le (hbdd p) ⟨h', hrF, hle⟩
      rw [ev]
      exact if_congr iff rfl rfl
    · have ev : v p = 0 := if_neg hne
      have : ¬ |p.1| ≤ u r := fun h => hne ⟨r, h', hrF, h⟩
      rw [ev, if_neg this, ite_self]
  rw [h2 r h' hrF, if_pos h.le, if_pos h'.le, e]
  ring

/-- **What one side of the alternative chord passes**: the crossing, then points of the near window off it, then points at which the weight is
that of the path's chord at a radius `u r` which does not go back. -/
def TrimSideAt (J₀ J₁ : Junction) (κ : Shape) (r₀ : Side → ℝ) (Φ : MidRec → SphereMap) (x : MidChord) (s : Side) : Prop :=
  let z := trim J₀ J₁ κ x
  let p := fun r : ℝ => midF J₁ κ Φ z (realPt (s.sign * r))
  ∃ (rc rg : ℝ) (u : ℝ → ℝ) (F : Finset ℝ), 0 < rc ∧ rc ≤ rg ∧
    p rc = dilation (Real.exp (J₀.e.sign * (z.1.1 + (J₀.box κ).off))) z.2.2.start ∧
    (∀ r, 0 ≤ r → r < rc → r ∉ F →
      p r ∈ movedCross J₀ κ z ∧ p r ∈ nearWin J₀ κ z ∧ p r ∉ farWin J₁ z ∧ p r ∉ ⋃ t, (z.2.1 t).trace) ∧
    (∀ r, rc < r → r < rg → r ∉ F → p r ∈ nearWin J₀ κ z ∧ p r ∉ farWin J₁ z ∧
      (p r ∈ movedCross J₀ κ z → p r ∈ ⋃ t, (z.2.1 t).trace)) ∧
    (∀ r, rc ≤ r → r ≤ rg → p r ∈ nearWin J₀ κ z) ∧
    MonotoneOn u (Ioi rg \ ↑F) ∧
    ∀ r, rg < r → r ∉ F → 0 < u r ∧
      (p r = x.d.f (realPt (s.sign * u r)) ∧ p r ∉ x.P.trace ∧ p r ∉ movedCross J₀ κ z ∧
          (p r ∈ (⋃ t, (x.c t).trace) → p r ∈ farWin J₁ z ∨ p r ∈ ⋃ t, (z.2.1 t).trace) ∨
        p r ∈ farWin J₁ z ∧ x.d.f (realPt (s.sign * u r)) ∈ farWin J₁ z ∨
        p r ∈ nearWin J₀ κ z ∧ p r ∉ farWin J₁ z ∧
          (p r ∈ movedCross J₀ κ z → p r ∈ ⋃ t, (z.2.1 t).trace) ∧ x.d.w.cum s (u r) = r₀ s)

/-- **The sides of the alternative chord.**  Open. -/
def TrimAltSidesStep (κ : Shape) : Prop := MidSetupAt κ fun J₀ J₁ r₀ r₁ ρ N₀ B₀ =>
  J₀.LabelRoom κ → ∀ phys W x₀ R Φ, TrimAltSetup J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ →
    ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x → GateNear J₀ J₁ κ phys x → ∀ s, TrimSideAt J₀ J₁ κ r₀ Φ x s

/-- One side of the word. -/
theorem exists_marks_side {J₀ J₁ : Junction} {κ : Shape} {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ}
    {Φ : MidRec → SphereMap} {x : MidChord} (hJ₁ : J₁.OK) (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) (s : Side)
    (h : TrimSideAt J₀ J₁ κ r₀ Φ x s) :
    ∃ (m : Marks) (F : Finset ℝ), m.length ≤ N₀ + 2 ∧ within m 0 = 0 ∧
      (∀ r, 0 ≤ r → r ∉ F → farG J₀ J₁ κ ρ r₀ r₁ Φ (trim J₀ J₁ κ x) s r = within m r) ∧
      ∀ r, 0 ≤ r → |within m r| ≤ |r₀ s| + |B₀| := by
  classical
  obtain ⟨rc, rg, u, F, hc, hcg, -, hcross, hnear, -, hu, hfar⟩ := h
  set z := trim J₀ J₁ κ x with hz
  -- the far window lies in the window in which the far end is read
  have hoff : (J₁.box κ).off ≤ 8 * J₁.L := by
    refine (off_box_le hJ₁ κ).trans (mul_le_mul_of_nonneg_right ?_ hJ₁.pos.le)
    have : max J₁.a J₁.b ≤ 1 := max_le hJ₁.small.1 hJ₁.small.2.1
    exact_mod_cast this.trans (by norm_num : (1 : ℕ) ≤ 8)
  have read₁ : ∀ v : ℝ, 0 < v → x.d.f (realPt (s.sign * v)) ∈ farWin J₁ z → x.d.w.cum s v = r₁ s := by
    intro v hv hwin
    have hsv : s.sign * v ∈ s.ray := by
      show 0 < s.sign * (s.sign * v)
      cases s <;> simpa [Side.sign] using hv
    have habs : |s.sign * v| = v := by
      cases s <;> simp [Side.sign, abs_of_pos hv]
    have h := ok.readings₁ s _ hsv (by
      change dilation (Real.exp (-(J₁.e.sign * x.height₁ J₁ κ))) (x.d.f (realPt (s.sign * v))) ∈ J₁.e.near (-(20 * J₁.L))
      rw [zoom_mem_near]
      have hle : x.height₁ J₁ κ + -(20 * J₁.L) ≤ z.1.2 - 12 * J₁.L := by
        change x.D₁ + (J₁.box κ).off + -(20 * J₁.L) ≤ x.D₁ - 12 * J₁.L
        linarith
      exact Or.imp id (fun h => ⟨h.1, h.2.trans_le (neg_le_neg hle)⟩) hwin)
    rwa [habs] at h
  have g0 : ∀ r, 0 ≤ r → r < rc → r ∉ F → farG J₀ J₁ κ ρ r₀ r₁ Φ z s r = 0 := by
    intro r hr hlt hF
    obtain ⟨a, b, c, d⟩ := hcross r hr hlt hF
    unfold farG
    rw [if_neg c, if_pos b, if_neg (not_not.2 a)]
    unfold midG
    exact if_neg d
  have gn : ∀ r, midF J₁ κ Φ z (realPt (s.sign * r)) ∈ nearWin J₀ κ z → midF J₁ κ Φ z (realPt (s.sign * r)) ∉ farWin J₁ z →
      (midF J₁ κ Φ z (realPt (s.sign * r)) ∈ movedCross J₀ κ z →
        midF J₁ κ Φ z (realPt (s.sign * r)) ∈ ⋃ t, (z.2.1 t).trace) →
      farG J₀ J₁ κ ρ r₀ r₁ Φ z s r = r₀ s := by
    intro r a c b
    unfold farG
    rw [if_neg c, if_pos a]
    by_cases hm : midF J₁ κ Φ z (realPt (s.sign * r)) ∈ movedCross J₀ κ z
    · rw [if_neg (not_not.2 hm)]
      unfold midG
      exact if_pos (b hm)
    · exact if_pos hm
  have g1 : ∀ r, rc < r → r < rg → r ∉ F → farG J₀ J₁ κ ρ r₀ r₁ Φ z s r = r₀ s := by
    intro r hr hlt hF
    obtain ⟨a, c, b⟩ := hnear r hr hlt hF
    exact gn r a c b
  have g2 : ∀ r, rg < r → r ∉ F → farG J₀ J₁ κ ρ r₀ r₁ Φ z s r = x.d.w.cum s (u r) := by
    intro r hr hF
    obtain ⟨hu0, hcase⟩ := hfar r hr hF
    have hsv : s.sign * u r ∈ s.ray := by
      show 0 < s.sign * (s.sign * u r)
      cases s <;> simpa [Side.sign] using hu0
    have habs : |s.sign * u r| = u r := by
      cases s <;> simp [Side.sign, abs_of_pos hu0]
    rcases hcase with ⟨he, hP, hm, hflank⟩ | ⟨hp, hd⟩ | ⟨a, c, b, e⟩
    · unfold farG
      split_ifs with hfw hnw
      · exact (read₁ _ hu0 (he ▸ hfw)).symm
      · have h := (ok.readings₀ s _ hsv (by
          change dilation (Real.exp (-(J₀.e.sign * x.height₀ J₀ κ))) (x.d.f (realPt (s.sign * u r))) ∈
            J₀.e.near (-(20 * J₀.L))
          rw [zoom_mem_near, ← he]
          have e : x.height₀ J₀ κ + -(20 * J₀.L) = z.1.1 + (J₀.box κ).off - 20 * J₀.L := by
            change x.D₀ + (J₀.box κ).off + -(20 * J₀.L) = x.D₀ + (J₀.box κ).off - 20 * J₀.L
            ring
          rw [e]
          exact hnw)).1 (he ▸ hP)
        rw [habs] at h
        exact h.symm
      · unfold midG
        split_ifs with htr
        · have h := ok.off_path s _ hsv (he ▸ hP)
          rw [habs, ← he] at h
          exact h.symm
        · have h := ok.off_flanks s _ hsv (fun hmem => by
            rcases hflank (he ▸ hmem) with h | h
            · exact hfw h
            · exact htr h)
          rw [habs] at h
          exact h.symm
    · unfold farG
      rw [if_pos hp]
      exact (read₁ _ hu0 hd).symm
    · rw [gn r a c b, e]
  obtain ⟨m, F', hlen, h00, hm⟩ := exists_marks_transport (x.d.w.atSide s) (farG J₀ J₁ κ ρ r₀ r₁ Φ z s) u (r₀ s) rc rg F hc hcg
    g0 g1 (fun r hr hF => (g2 r hr hF).trans (cum_eq_within _ _ _)) hu
  refine ⟨m, F', ?_, h00, hm, fun r hr => ?_⟩
  · rw [hlen]
    exact Nat.add_le_add_right (ok.bounded s).1 2
  -- the bound, read just above `r` where the word is the weight
  obtain ⟨a, ha, hac⟩ : ∃ a, r < a ∧ True := ⟨r + 1, lt_add_one r, trivial⟩
  obtain ⟨r', hr', -, hF', he⟩ := exists_within_right m (F' ∪ F ∪ {rc, rg}) r ha
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hF'
  obtain ⟨⟨h1F, h2F⟩, h3F, h4F⟩ := hF'
  have h0' : 0 ≤ r' := hr.trans hr'.le
  rw [← he, ← hm r' h0' h1F]
  have hB : 0 ≤ |r₀ s| + |B₀| := add_nonneg (abs_nonneg _) (abs_nonneg _)
  rcases lt_or_gt_of_ne h3F with h | h
  · rw [g0 r' h0' h h2F, abs_zero]
    exact hB
  rcases lt_or_gt_of_ne h4F with h' | h'
  · rw [g1 r' h h' h2F]
    exact le_add_of_nonneg_right (abs_nonneg _)
  rw [g2 r' h' h2F]
  have := (ok.bounded s).2 (u r') (hfar r' h' h2F).1.le
  exact this.trans ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))

/-- **The weights are a word**, given the sides. -/
theorem trimAltWordStep_of_sides {κ : Shape} (h : TrimAltSidesStep κ) : MidSetupAt κ fun J₀ J₁ r₀ r₁ ρ N₀ B₀ =>
    J₀.LabelRoom κ → ∃ (N : ℕ) (B : ℝ), 0 < B ∧ ∀ phys W x₀ R Φ, TrimAltSetup J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ →
      ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x → GateNear J₀ J₁ κ phys x →
        TrimWordAt J₀ J₁ κ ρ r₀ r₁ N B Φ (trim J₀ J₁ κ x) := by
  intro J₀ J₁ hE hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ hroom
  refine ⟨N₀ + 2, |r₀ .left| + |r₀ .right| + |B₀| + 1, by positivity, ?_⟩
  intro phys W x₀ R Φ setup x ok hs hg
  have each := fun s => exists_marks_side (r₁ := r₁) (ρ := ρ) hE.ok₁ ok s
    (h J₀ J₁ hE hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ hroom phys W x₀ R Φ setup x ok hs hg s)
  choose m F hlen h00 hm hbd using each
  set w : Word := ⟨m .left, m .right⟩ with hw
  have hside : ∀ s, w.atSide s = m s := fun s => by cases s <;> rfl
  have hcum : ∀ s r, w.cum s r = within (m s) r := fun s r => by rw [cum_eq_within, hside]
  have hN : ∀ s, (w.atSide s).length ≤ N₀ + 2 := fun s => hside s ▸ hlen s
  have hF : ∀ s r, 0 ≤ r → r ∉ F .left ∪ F .right → farG J₀ J₁ κ ρ r₀ r₁ Φ (trim J₀ J₁ κ x) s r = w.cum s r := by
    intro s r hr hF'
    rw [hcum]
    refine hm s r hr fun hmem => hF' ?_
    cases s
    · exact Finset.mem_union_left _ hmem
    · exact Finset.mem_union_right _ hmem
  have hB : ∀ s r, 0 ≤ r → |w.cum s r| ≤ |r₀ .left| + |r₀ .right| + |B₀| + 1 := by
    intro s r hr
    rw [hcum]
    refine (hbd s r hr).trans ?_
    have h1 := abs_nonneg (r₀ .left)
    have h2 := abs_nonneg (r₀ .right)
    cases s <;> linarith
  refine ⟨?_, w, ⟨_, hF⟩, hN, hB⟩
  have hord : (farAlt J₀ J₁ κ ρ r₀ r₁ (N₀ + 2) Φ (trim J₀ J₁ κ x)).w.ordered :=
    ordered_stepWord (N₀ + 2) _ w hN fun s r hr => fromRight_eq w s _ (hF s) hr
  have h0 : ∀ s, (farAlt J₀ J₁ κ ρ r₀ r₁ (N₀ + 2) Φ (trim J₀ J₁ κ x)).w.cum s 0 = 0 := fun s => by
    rw [farAlt_cum (N := N₀ + 2) (trim J₀ J₁ κ x) w hN _ hF s le_rfl, hcum, h00]
  refine (N42_1EventRead.ready_eq hord).1 ⟨?_, ?_⟩ <;> rw [h0] <;> norm_num

end IGBlueprint.Lib.N11_4
