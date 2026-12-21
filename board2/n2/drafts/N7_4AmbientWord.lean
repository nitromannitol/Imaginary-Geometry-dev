import IGBlueprint.Lib.N7_4OnePass
import IGBlueprint.Lib.N7_4SideFieldLaw

/-!
# Node 7.4, Module 14 (board draft): Ambient shifted word `ambientWord p k s` and opening-collar alignment

Strict standard-only module (zero `sorry`) linking the ambient shifted GFF
`h̃_s := shift h (-s.sign * 2 * lp k)` in `H` to both:
- the `Raywise` opening-collar pair `(v_loc, w_loc)` of `N7_4OnePass` (so `n4_1` + `n5_3` apply
  for ALL `ordinary k`, including `k = 4`!), and
- the pocket pass word `passWord k s ((p.wall s).inSide (incident M s.sign))`!

Proves:
1. **`ambientWord p k s`**: explicit `Word` with `-2 + (p.wall s)` on side `s` and
   `(p.actual k)` shifted by `+k/2` on side `s.opp`.
2. **`ambientWord_ordered`**, **`ambientWord_cum_side`**, **`ambientWord_cum_opp`**:
   exact cumulative formulas on both rays.
3. **`ambientWord_heights_eq_shifted`**: `(ambientWord p k s).heights k x = (p.actual k).heights k x - s.sign * 2 * lp k`
   for all `x ∉ (p.actual k).marks`, hence `((p.actual k).field k).map (fun h => shift h (-s.sign * 2 * lp k)) = (ambientWord p k s).field k`.
4. **`ambientWord_ready_iff`**: for valid `endsOK` `p` and required `s`,
   `(ambientWord p k s).ready ↔ 0 < (p.wall s).bottom` AND
   `(passWord k s u').ready ↔ 0 < u'.bottom`, so at step `0` the ambient pass and pocket pass
   are simultaneously active (`bottom > 0`) or simultaneously connecting (`bottom = 0`)!
5. **`ambientWord_heights_eq_raywise_on_collar`**: on `Ioo (-r₀) r₀ \ {0}` below all nonzero marks,
   `(ambientWord p k s).heights k` agrees identically with the `Raywise` legal adjacent word `v_loc`
   from `N7_4OnePass.raywise_opening_pair_left`/`right`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical BigOperators

namespace IGBlueprint.Lib.N7_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2

/-! ### 1. Definition and cumulative weights of `ambientWord p k s` -/

/-- The marks on side `d` for the ambient field `shift h (-s.sign * 2 * lp k)` of a profile `p`. -/
def ambientMarks (p : Profile) (k : ℝ) (s d : Side) : Marks :=
  if d = s then ((p.wall s).change (fun x => -2 + x)).marks s
  else if p.required d then ((p.wall d).change (fun x => avoid k + k / 2 + x)).marks d
  else [(0, p.r + k / 2)]

/-- The exact word of the ambient shifted field `shift h (-s.sign * 2 * lp k)` in `H`. -/
def ambientWord (p : Profile) (k : ℝ) (s : Side) : Word :=
  ⟨ambientMarks p k s .left, ambientMarks p k s .right⟩

theorem ambientWord_ordered {p : Profile} (hp : p.valid) (k : ℝ) (s : Side) :
    (ambientWord p k s).ordered := by
  have hL : Antitone (ambientWord p k s).xL ∧ ∀ i, (ambientWord p k s).xL i ≤ 0 := by
    cases s with
    | left =>
      exact marks_ordered_left (Wall.valid_change (hp.1 .left) (fun x => -2 + x))
    | right =>
      by_cases hreq : p.required .left
      · have h := marks_ordered_left (Wall.valid_change (hp.1 .left) (fun x => avoid k + k / 2 + x))
        simpa [ambientWord, ambientMarks, hreq] using h
      · refine ⟨fun i j hij => ?_, fun i => ?_⟩
        · have hi0 : i.1 = 0 := by have := i.2; simp [ambientWord, ambientMarks, hreq] at this; omega
          have hj0 : j.1 = 0 := by have := j.2; simp [ambientWord, ambientMarks, hreq] at this; omega
          simp [ambientWord, ambientMarks, hreq, Word.xL, hi0, hj0]
        · have hi0 : i.1 = 0 := by have := i.2; simp [ambientWord, ambientMarks, hreq] at this; omega
          simp [ambientWord, ambientMarks, hreq, Word.xL, hi0]
  have hR : Monotone (ambientWord p k s).xR ∧ ∀ i, 0 ≤ (ambientWord p k s).xR i := by
    cases s with
    | right =>
      exact marks_ordered_right (Wall.valid_change (hp.1 .right) (fun x => -2 + x))
    | left =>
      by_cases hreq : p.required .right
      · have h := marks_ordered_right (Wall.valid_change (hp.1 .right) (fun x => avoid k + k / 2 + x))
        simpa [ambientWord, ambientMarks, hreq] using h
      · refine ⟨fun i j hij => ?_, fun i => ?_⟩
        · have hi0 : i.1 = 0 := by have := i.2; simp [ambientWord, ambientMarks, hreq] at this; omega
          have hj0 : j.1 = 0 := by have := j.2; simp [ambientWord, ambientMarks, hreq] at this; omega
          simp [ambientWord, ambientMarks, hreq, Word.xR, hi0, hj0]
        · have hi0 : i.1 = 0 := by have := i.2; simp [ambientWord, ambientMarks, hreq] at this; omega
          simp [ambientWord, ambientMarks, hreq, Word.xR, hi0]
  exact ⟨hL.1, hL.2, hR.1, hR.2⟩

theorem ambientWord_cum_side {p : Profile} (hp : p.valid) (k : ℝ) (s : Side)
    {r : ℝ} (hr : 0 ≤ r) :
    (ambientWord p k s).cum s r = -2 + (p.wall s).val r := by
  have h1 : (ambientWord p k s).cum s r = (passWord k s (p.wall s)).cum s r := by
    cases s <;> simp [ambientWord, ambientMarks, passWord, Word.cum, Side.select]
  rw [h1, passWord_cum_side (hp.1 s) k s hr]

theorem ambientWord_cum_opp {p : Profile} (hp : p.valid) (k : ℝ) (s : Side)
    {r : ℝ} (hr : 0 ≤ r) :
    (ambientWord p k s).cum s.opp r = (p.actual k).cum s.opp r + k / 2 := by
  have hne : s.opp ≠ s := by cases s <;> decide
  by_cases hreq : p.required s.opp
  · rw [Profile.actual_cum_required hp k hreq hr]
    have haux : ∀ (u : Wall), u.valid →
        let w : Word := ⟨((u.change (fun x => avoid k + k / 2 + x)).marks .left),
                         ((u.change (fun x => avoid k + k / 2 + x)).marks .right)⟩
        w.cum s.opp r = avoid k + k / 2 + u.val r := by
      intro u hu w
      have h1 : w.cum s.opp r = ((u.change (fun x => avoid k + k / 2 + x)).val r) := by
        -- Exact same `cum` computation as `passWord_cum_side`
        have hc := passWord_cum_side (Wall.valid_change hu (fun x => avoid k + k / 2 + x)) k s.opp hr
        -- Compute directly via `Wall.val_change_eq`:
        unfold Word.cum Wall.val
        cases hs : s.opp
        · simp only [w, Side.select, Word.ρL, Word.xL, Wall.marks, List.length_cons,
            Fin.sum_univ_succ, List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ,
            List.getElem_map, Side.sign, abs_zero, hr, ↓reduceIte, neg_mul, one_mul, abs_neg]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          have hpi : 0 < (u.change (fun x => avoid k + k / 2 + x)).pos ⟨i.1, by simpa [Wall.change] using i.2⟩ :=
            (Wall.valid_change hu _).2 _
          rw [abs_of_pos hpi]; rfl
        · simp only [w, Side.select, Word.ρR, Word.xR, Wall.marks, List.length_cons,
            Fin.sum_univ_succ, List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ,
            List.getElem_map, Side.sign, abs_zero, hr, ↓reduceIte, one_mul]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          have hpi : 0 < (u.change (fun x => avoid k + k / 2 + x)).pos ⟨i.1, by simpa [Wall.change] using i.2⟩ :=
            (Wall.valid_change hu _).2 _
          rw [abs_of_pos hpi]; rfl
      rw [h1, Wall.val_change_eq hu hr]
    have h2 : (ambientWord p k s).cum s.opp r =
        (⟨((p.wall s.opp).change (fun x => avoid k + k / 2 + x)).marks .left,
          ((p.wall s.opp).change (fun x => avoid k + k / 2 + x)).marks .right⟩ : Word).cum s.opp r := by
      cases s <;> simp [ambientWord, ambientMarks, hreq, Word.cum, Side.opp, Side.select]
    rw [h2, haux (p.wall s.opp) (hp.1 s.opp)]
    ring
  · rw [Profile.actual_cum_free k hreq hr]
    cases s <;> simp [ambientWord, ambientMarks, hreq, Word.cum, Side.opp, Side.select, Word.ρL, Word.ρR,
      Word.xL, Word.xR, hr]

/-! ### 2. Boundary height identity and exact shifted GFF law -/

theorem ambientWord_marks_subset {p : Profile} (k : ℝ) (s : Side) (hs : p.required s) :
    (ambientWord p k s).marks ⊆ (p.actual k).marks := by
  intro x hx
  simp only [Word.marks, InteractingSLE.forceJumpSet, mem_insert_iff, mem_union, mem_range] at hx ⊢
  rcases hx with rfl | ⟨i, hi⟩ | ⟨i, hi⟩
  · exact Or.inl rfl
  · cases s
    · -- `s = .left`: both `ambientWord` and `p.actual` have `(p.wall .left).marks .left` on `.left`
      right; left
      cases i using Fin.cases with
      | zero =>
        refine ⟨⟨0, by simp [Profile.actual, Profile.wordFor, Profile.wallWeights, hs, Wall.marks]⟩, ?_⟩
        simpa [ambientWord, ambientMarks, Profile.actual, Profile.wordFor, Profile.wallWeights, hs,
          Word.xL, Wall.marks] using hi
      | succ j =>
        refine ⟨⟨j.1 + 1, by simpa [ambientWord, ambientMarks, Profile.actual, Profile.wordFor,
            Profile.wallWeights, hs, Wall.marks, Wall.change] using j.succ.2⟩, ?_⟩
        simpa [ambientWord, ambientMarks, Profile.actual, Profile.wordFor, Profile.wallWeights, hs,
          Word.xL, Wall.marks, Wall.change] using hi
    · by_cases hL : p.required .left
      · right; left
        cases i using Fin.cases with
        | zero =>
          refine ⟨⟨0, by simp [Profile.actual, Profile.wordFor, Profile.wallWeights, hL, Wall.marks]⟩, ?_⟩
          simpa [ambientWord, ambientMarks, Profile.actual, Profile.wordFor, Profile.wallWeights, hL,
            Word.xL, Wall.marks] using hi
        | succ j =>
          refine ⟨⟨j.1 + 1, by simpa [ambientWord, ambientMarks, Profile.actual, Profile.wordFor,
              Profile.wallWeights, hL, Wall.marks, Wall.change] using j.succ.2⟩, ?_⟩
          simpa [ambientWord, ambientMarks, Profile.actual, Profile.wordFor, Profile.wallWeights, hL,
            Word.xL, Wall.marks, Wall.change] using hi
      · left
        have hi0 : i.1 = 0 := by have := i.2; simp [ambientWord, ambientMarks, hL] at this; omega
        have : (ambientWord p k .right).xL i = 0 := by
          simp [ambientWord, ambientMarks, hL, Word.xL, hi0]
        exact hi.symm.trans this
  · cases s
    · by_cases hR : p.required .right
      · right; right
        cases i using Fin.cases with
        | zero =>
          refine ⟨⟨0, by simp [Profile.actual, Profile.wordFor, Profile.wallWeights, hR, Wall.marks]⟩, ?_⟩
          simpa [ambientWord, ambientMarks, Profile.actual, Profile.wordFor, Profile.wallWeights, hR,
            Word.xR, Wall.marks] using hi
        | succ j =>
          refine ⟨⟨j.1 + 1, by simpa [ambientWord, ambientMarks, Profile.actual, Profile.wordFor,
              Profile.wallWeights, hR, Wall.marks, Wall.change] using j.succ.2⟩, ?_⟩
          simpa [ambientWord, ambientMarks, Profile.actual, Profile.wordFor, Profile.wallWeights, hR,
            Word.xR, Wall.marks, Wall.change] using hi
      · left
        have hi0 : i.1 = 0 := by have := i.2; simp [ambientWord, ambientMarks, hR] at this; omega
        have : (ambientWord p k .left).xR i = 0 := by
          simp [ambientWord, ambientMarks, hR, Word.xR, hi0]
        exact hi.symm.trans this
    · right; right
      cases i using Fin.cases with
      | zero =>
        refine ⟨⟨0, by simp [Profile.actual, Profile.wordFor, Profile.wallWeights, hs, Wall.marks]⟩, ?_⟩
        simpa [ambientWord, ambientMarks, Profile.actual, Profile.wordFor, Profile.wallWeights, hs,
          Word.xR, Wall.marks] using hi
      | succ j =>
        refine ⟨⟨j.1 + 1, by simpa [ambientWord, ambientMarks, Profile.actual, Profile.wordFor,
            Profile.wallWeights, hs, Wall.marks, Wall.change] using j.succ.2⟩, ?_⟩
        simpa [ambientWord, ambientMarks, Profile.actual, Profile.wordFor, Profile.wallWeights, hs,
          Word.xR, Wall.marks, Wall.change] using hi

theorem ambientWord_heights_eq_shifted {p : Profile} {k : ℝ} {s : Side}
    (hk : 0 < k) (hp : p.valid) (hs : p.required s)
    {x : ℝ} (hx : x ∉ (p.actual k).marks) :
    (ambientWord p k s).heights k x = (p.actual k).heights k x - s.sign * (2 * lp k) := by
  have ha_ord := Profile.wordFor_ordered hp k id
  have hw_ord := ambientWord_ordered hp k s
  have hx0 : x ≠ 0 := fun h => hx (h ▸ mem_insert 0 _)
  have hxw : x ∉ (ambientWord p k s).marks := fun h => hx (ambientWord_marks_subset k s hs h)
  have h2lp := two_lp_eq_half_k_lam hk
  have hlam : InteractingSLE.sleLambda k = lam k := rfl
  have hnot_aL : ∀ i, (p.actual k).xL i ≠ x := fun i h => hx (Or.inr (Or.inl ⟨i, h⟩))
  have hnot_wL : ∀ i, (ambientWord p k s).xL i ≠ x := fun i h => hxw (Or.inr (Or.inl ⟨i, h⟩))
  by_cases hlt : x < 0
  · rw [N5_3.heights_left hw_ord k hlt hnot_wL, N5_3.heights_left ha_ord k hlt hnot_aL, hlam]
    cases s
    · rw [ambientWord_cum_side hp k .left (abs_nonneg x),
        Profile.actual_cum_required hp k hs (abs_nonneg x)]
      simp only [Side.sign, avoid]; linarith [h2lp]
    · have h1 := ambientWord_cum_opp hp k .right (abs_nonneg x)
      simp only [Side.opp] at h1
      rw [h1]; simp only [Side.sign]; linarith [h2lp]
  · have hge : 0 ≤ x := le_of_not_gt hlt
    rw [N5_3.heights_right hw_ord k hge, N5_3.heights_right ha_ord k hge, hlam]
    cases s
    · have h1 := ambientWord_cum_opp hp k .left hge
      simp only [Side.opp] at h1
      rw [h1]; simp only [Side.sign]; linarith [h2lp]
    · rw [ambientWord_cum_side hp k .right hge,
        Profile.actual_cum_required hp k hs hge]
      simp only [Side.sign, avoid]; linarith [h2lp]

/-- Shifting `(p.actual k).field k` by `-s.sign * (2 * lp k)` produces the exact GFF law
`(ambientWord p k s).field k`. -/
theorem ambient_shifted_field_law {p : Profile} {k : ℝ} {s : Side}
    (hk : 0 < k) (hp : p.valid) (hs : p.required s) :
    ((p.actual k).field k).map (fun h => shift h (-s.sign * (2 * lp k))) =
      (ambientWord p k s).field k := by
  haveI : IsProbabilityMeasure ((p.actual k).field k) := N7_1F.isProb_word k (p.actual k)
  have hG := gff_boundary_shift (N7_1F.gff_word k (p.actual k)) (-s.sign * (2 * lp k))
  refine N14_1.map_eq_word_field_of_boundary hG k (ambientWord p k s)
    (ambientWord_marks_subset k s hs) fun x hx => ?_
  rw [ambientWord_heights_eq_shifted hk hp hs hx]
  ring

/-! ### 3. Step-0 readiness alignment and opening-collar agreement with `Raywise` `v_loc` -/

theorem ambientWord_ready_iff {p : Profile} {k : ℝ} {s : Side}
    (hk : ordinary k) (hp : p.valid) (he : p.endsOK) (hs : p.required s) :
    (ambientWord p k s).ready ↔ 0 < (p.wall s).bottom := by
  have hord := ambientWord_ordered hp k s
  have hopp_gt : -2 < (ambientWord p k s).cum s.opp 0 := by
    rw [ambientWord_cum_opp hp k s le_rfl]
    have h0 := Profile.actual_cum_zero_gt_neg_two hk hp he s.opp
    linarith [hk.1]
  have hside_eq : (ambientWord p k s).cum s 0 = -2 + (p.wall s).bottom := by
    rw [ambientWord_cum_side hp k s le_rfl, Wall.val_zero (hp.1 s)]
  constructor
  · intro hr
    by_contra hle
    push_neg at hle
    apply hr.2
    cases s with
    | left =>
      left
      rw [N61_1.sum_filter_left]
      linarith [hside_eq]
    | right =>
      right
      rw [N61_1.sum_filter_right]
      linarith [hside_eq]
  · intro hb
    refine N61_1.ready_of hord fun d => ?_
    by_cases hds : d = s
    · rw [hds, hside_eq]; linarith
    · have hdo : d = s.opp := by cases s <;> cases d <;> simp_all [Side.opp]
      rw [hdo]; exact hopp_gt

theorem passWord_ready_iff {k : ℝ} {s : Side} {u : Wall} (hk : ordinary k) (hu : u.valid) :
    (passWord k s u).ready ↔ 0 < u.bottom := by
  have hord := passWord_ordered hu (k := k) (s := s)
  have hopp_gt : -2 < (passWord k s u).cum s.opp 0 := by
    rw [passWord_cum_opp k s u le_rfl]
    unfold avoid; linarith [hk.1]
  have hside_eq : (passWord k s u).cum s 0 = -2 + u.bottom := by
    rw [passWord_cum_side hu k s le_rfl, Wall.val_zero hu]
  constructor
  · intro hr
    by_contra hle
    push_neg at hle
    apply hr.2
    cases s with
    | left => left; rw [N61_1.sum_filter_left]; linarith [hside_eq]
    | right => right; rw [N61_1.sum_filter_right]; linarith [hside_eq]
  · intro hb
    refine N61_1.ready_of hord fun d => ?_
    by_cases hds : d = s
    · rw [hds, hside_eq]; linarith
    · have hdo : d = s.opp := by cases s <;> cases d <;> simp_all [Side.opp]
      rw [hdo]; exact hopp_gt

/-- On the opening collar `(-r₀, r₀) \ {0}` below all nonzero wall marks of `p`,
`(ambientWord p k .left).heights k` agrees identically with the `Raywise` legal adjacent word
`v_loc` of `N7_4OnePass.raywise_opening_pair_left`. -/
theorem ambientWord_heights_eq_raywise_left {p : Profile} {k r₀ : ℝ}
    (hk : 0 < k) (hp : p.valid) (hL : p.required .left)
    (hr₀ : ∀ (d : Side) (i : (p.wall d).Idx), r₀ < (p.wall d).pos i)
    {x : ℝ} (hx0 : x ≠ 0) (hxr : |x| < r₀) :
    (ambientWord p k .left).heights k x =
      (Word.adjacent (-2 + (p.wall .left).bottom) ((p.actual k).cum .right 0 + k / 2)).heights k x := by
  have hxm : x ∉ (p.actual k).marks := by
    intro hm
    simp only [Word.marks, InteractingSLE.forceJumpSet, mem_insert_iff, mem_union, mem_range] at hm
    rcases hm with rfl | ⟨i, hi⟩ | ⟨i, hi⟩
    · exact hx0 rfl
    · cases i using Fin.cases with
      | zero =>
        exact hx0 (hi.symm.trans (by simp [Profile.actual, Profile.wordFor, Profile.wallWeights, hL, Word.xL, Wall.marks]))
      | succ j =>
        have hpos := hr₀ .left ⟨j.1, by simpa [Profile.actual, Profile.wordFor, Profile.wallWeights, hL, Wall.marks, Wall.change] using j.2⟩
        have hxeq : x = -((p.wall .left).pos ⟨j.1, by simpa [Profile.actual, Profile.wordFor, Profile.wallWeights, hL, Wall.marks, Wall.change] using j.2⟩) :=
          hi.symm.trans (by simp [Profile.actual, Profile.wordFor, Profile.wallWeights, hL, Word.xL, Wall.marks, Wall.change, Wall.pos, Side.sign])
        rw [hxeq, abs_neg, abs_of_pos ((hp.1 .left).2 _)] at hxr; linarith
    · by_cases hR : p.required .right
      · cases i using Fin.cases with
        | zero =>
          exact hx0 (hi.symm.trans (by simp [Profile.actual, Profile.wordFor, Profile.wallWeights, hR, Word.xR, Wall.marks]))
        | succ j =>
          have hpos := hr₀ .right ⟨j.1, by simpa [Profile.actual, Profile.wordFor, Profile.wallWeights, hR, Wall.marks, Wall.change] using j.2⟩
          have hxeq : x = (p.wall .right).pos ⟨j.1, by simpa [Profile.actual, Profile.wordFor, Profile.wallWeights, hR, Wall.marks, Wall.change] using j.2⟩ :=
            hi.symm.trans (by simp [Profile.actual, Profile.wordFor, Profile.wallWeights, hR, Word.xR, Wall.marks, Wall.change, Wall.pos, Side.sign])
          rw [hxeq, abs_of_pos ((hp.1 .right).2 _)] at hxr; linarith
      · exact hx0 (hi.symm.trans (by simp [Profile.actual, Profile.wordFor, Profile.wallWeights, hR, Word.xR]))
  rw [ambientWord_heights_eq_shifted hk hp hL hxm,
    actual_heights_eq_opening_on_collar hp k hr₀ hx0 hxr,
    N6_3Nest.adj_heights, N6_3Nest.adj_heights,
    Profile.actual_cum_required hp k hL le_rfl, Wall.val_zero (hp.1 .left)]
  have h2lp : 2 * lp k = (k / 2) * (π / √k) := by
    rw [two_lp_eq_half_k_lam hk]; rfl
  simp only [Side.sign, avoid]
  rw [h2lp]
  split_ifs <;> ring

/-- Right-side opening-collar agreement with `Raywise` `v_loc` of `N7_4OnePass.raywise_opening_pair_right`. -/
theorem ambientWord_heights_eq_raywise_right {p : Profile} {k r₀ : ℝ}
    (hk : 0 < k) (hp : p.valid) (hR : p.required .right)
    (hr₀ : ∀ (d : Side) (i : (p.wall d).Idx), r₀ < (p.wall d).pos i)
    {x : ℝ} (hx0 : x ≠ 0) (hxr : |x| < r₀) :
    (ambientWord p k .right).heights k x =
      (Word.adjacent ((p.actual k).cum .left 0 + k / 2) (-2 + (p.wall .right).bottom)).heights k x := by
  have hxm : x ∉ (p.actual k).marks := by
    intro hm
    simp only [Word.marks, InteractingSLE.forceJumpSet, mem_insert_iff, mem_union, mem_range] at hm
    rcases hm with rfl | ⟨i, hi⟩ | ⟨i, hi⟩
    · exact hx0 rfl
    · by_cases hL : p.required .left
      · cases i using Fin.cases with
        | zero =>
          exact hx0 (hi.symm.trans (by simp [Profile.actual, Profile.wordFor, Profile.wallWeights, hL, Word.xL, Wall.marks]))
        | succ j =>
          have hpos := hr₀ .left ⟨j.1, by simpa [Profile.actual, Profile.wordFor, Profile.wallWeights, hL, Wall.marks, Wall.change] using j.2⟩
          have hxeq : x = -((p.wall .left).pos ⟨j.1, by simpa [Profile.actual, Profile.wordFor, Profile.wallWeights, hL, Wall.marks, Wall.change] using j.2⟩) :=
            hi.symm.trans (by simp [Profile.actual, Profile.wordFor, Profile.wallWeights, hL, Word.xL, Wall.marks, Wall.change, Wall.pos, Side.sign])
          rw [hxeq, abs_neg, abs_of_pos ((hp.1 .left).2 _)] at hxr; linarith
      · exact hx0 (hi.symm.trans (by simp [Profile.actual, Profile.wordFor, Profile.wallWeights, hL, Word.xL]))
    · cases i using Fin.cases with
      | zero =>
        exact hx0 (hi.symm.trans (by simp [Profile.actual, Profile.wordFor, Profile.wallWeights, hR, Word.xR, Wall.marks]))
      | succ j =>
        have hpos := hr₀ .right ⟨j.1, by simpa [Profile.actual, Profile.wordFor, Profile.wallWeights, hR, Wall.marks, Wall.change] using j.2⟩
        have hxeq : x = (p.wall .right).pos ⟨j.1, by simpa [Profile.actual, Profile.wordFor, Profile.wallWeights, hR, Wall.marks, Wall.change] using j.2⟩ :=
          hi.symm.trans (by simp [Profile.actual, Profile.wordFor, Profile.wallWeights, hR, Word.xR, Wall.marks, Wall.change, Wall.pos, Side.sign])
        rw [hxeq, abs_of_pos ((hp.1 .right).2 _)] at hxr; linarith
  rw [ambientWord_heights_eq_shifted hk hp hR hxm,
    actual_heights_eq_opening_on_collar hp k hr₀ hx0 hxr,
    N6_3Nest.adj_heights, N6_3Nest.adj_heights,
    Profile.actual_cum_required hp k hR le_rfl, Wall.val_zero (hp.1 .right)]
  have h2lp : 2 * lp k = (k / 2) * (π / √k) := by
    rw [two_lp_eq_half_k_lam hk]; rfl
  simp only [Side.sign, avoid]
  rw [h2lp]
  split_ifs <;> ring

end IGBlueprint.Lib.N7_4
