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
      have h := marks_ordered_left (Wall.valid_change (hp.1 .left) (fun x => -2 + x))
      refine ⟨fun i j hij => ?_, fun i => h.2 i⟩
      rcases hij.eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact (h.1 i j hlt).le
    | right =>
      by_cases hreq : p.required .left
      · have h := marks_ordered_left (Wall.valid_change (hp.1 .left) (fun x => avoid k + k / 2 + x))
        let m := ((p.wall .left).change (fun x => avoid k + k / 2 + x)).marks .left
        have hm : (ambientWord p k .right).left = m := by simp [ambientWord, ambientMarks, hreq, m]
        refine ⟨fun i j hij => ?_, fun i => ?_⟩
        · rcases hij.eq_or_lt with rfl | hlt
          · exact le_rfl
          · have he : ∀ idx : Fin (ambientWord p k .right).left.length,
                (ambientWord p k .right).xL idx = (m.get (idx.cast (congrArg List.length hm))).1 := fun idx => by
              simp [Word.xL, List.get_eq_getElem, hm]
            rw [he i, he j]
            exact (h.1 (i.cast (congrArg List.length hm)) (j.cast (congrArg List.length hm)) hlt).le
        · have he : (ambientWord p k .right).xL i = (m.get (i.cast (congrArg List.length hm))).1 := by
            simp [Word.xL, List.get_eq_getElem, hm]
          rw [he]
          exact h.2 (i.cast (congrArg List.length hm))
      · have hm : (ambientWord p k .right).left = [(0, p.r + k / 2)] := by
          simp [ambientWord, ambientMarks, hreq]
        have hzero : ∀ idx : Fin (ambientWord p k .right).left.length, (ambientWord p k .right).xL idx = 0 := fun idx => by
          have h0 : idx.1 = 0 := by have hlt := idx.2; simp only [hm, List.length_singleton] at hlt; omega
          simp [Word.xL, List.get_eq_getElem, hm, h0]
        refine ⟨fun i j _ => by rw [hzero i, hzero j], fun i => by rw [hzero i]⟩
  have hR : Monotone (ambientWord p k s).xR ∧ ∀ i, 0 ≤ (ambientWord p k s).xR i := by
    cases s with
    | right =>
      have h := marks_ordered_right (Wall.valid_change (hp.1 .right) (fun x => -2 + x))
      refine ⟨fun i j hij => ?_, fun i => h.2 i⟩
      rcases hij.eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact (h.1 i j hlt).le
    | left =>
      by_cases hreq : p.required .right
      · have h := marks_ordered_right (Wall.valid_change (hp.1 .right) (fun x => avoid k + k / 2 + x))
        let m := ((p.wall .right).change (fun x => avoid k + k / 2 + x)).marks .right
        have hm : (ambientWord p k .left).right = m := by simp [ambientWord, ambientMarks, hreq, m]
        refine ⟨fun i j hij => ?_, fun i => ?_⟩
        · rcases hij.eq_or_lt with rfl | hlt
          · exact le_rfl
          · have he : ∀ idx : Fin (ambientWord p k .left).right.length,
                (ambientWord p k .left).xR idx = (m.get (idx.cast (congrArg List.length hm))).1 := fun idx => by
              simp [Word.xR, List.get_eq_getElem, hm]
            rw [he i, he j]
            exact (h.1 (i.cast (congrArg List.length hm)) (j.cast (congrArg List.length hm)) hlt).le
        · have he : (ambientWord p k .left).xR i = (m.get (i.cast (congrArg List.length hm))).1 := by
            simp [Word.xR, List.get_eq_getElem, hm]
          rw [he]
          exact h.2 (i.cast (congrArg List.length hm))
      · have hm : (ambientWord p k .left).right = [(0, p.r + k / 2)] := by
          simp [ambientWord, ambientMarks, hreq]
        have hzero : ∀ idx : Fin (ambientWord p k .left).right.length, (ambientWord p k .left).xR idx = 0 := fun idx => by
          have h0 : idx.1 = 0 := by have hlt := idx.2; simp only [hm, List.length_singleton] at hlt; omega
          simp [Word.xR, List.get_eq_getElem, hm, h0]
        refine ⟨fun i j _ => by rw [hzero i, hzero j], fun i => by rw [hzero i]⟩
  exact ⟨hL.1, hL.2, hR.1, hR.2⟩

theorem ambientWord_cum_side {p : Profile} (hp : p.valid) (k : ℝ) (s : Side)
    {r : ℝ} (hr : 0 ≤ r) :
    (ambientWord p k s).cum s r = -2 + (p.wall s).val r := by
  have h1 : (ambientWord p k s).cum s r = (passWord k s (p.wall s)).cum s r := by
    cases s <;> rfl
  rw [h1, passWord_cum_side (hp.1 s) hr]

theorem ambientWord_cum_opp {p : Profile} (hp : p.valid) (k : ℝ) (s : Side)
    {r : ℝ} (hr : 0 ≤ r) :
    (ambientWord p k s).cum s.opp r = (p.actual k).cum s.opp r + k / 2 := by
  by_cases hreq : p.required s.opp
  · rw [Profile.actual_cum_required hp k hreq hr]
    have haux : ∀ (u : Wall) (hu : u.valid) (c : ℝ),
        (⟨(u.change (fun x => c + x)).marks .left,
          (u.change (fun x => c + x)).marks .right⟩ : Word).cum s.opp r = c + u.val r := by
      intro u hu c
      let u' := u.change (fun x => c + x)
      have hu' : u'.valid := Wall.valid_change hu (fun x => c + x)
      have h1 : (⟨u'.marks .left, u'.marks .right⟩ : Word).cum s.opp r = u'.val r := by
        cases hs : s.opp
        · have hm : ((⟨u'.marks .left, u'.marks .right⟩ : Word).atSide .left) =
              (0, u'.bottom) :: u'.steps.map fun m => (-m.1, m.2) := by
            simp [Word.atSide, Side.select, Wall.marks, Side.sign]
          unfold Word.cum Wall.val
          have hsum : ∑ i : Fin ((⟨u'.marks .left, u'.marks .right⟩ : Word).atSide .left).length,
              (if |(((⟨u'.marks .left, u'.marks .right⟩ : Word).atSide .left).get i).1| ≤ r
                then (((⟨u'.marks .left, u'.marks .right⟩ : Word).atSide .left).get i).2 else 0) =
              ∑ i : Fin (u'.steps.length + 1),
              (if |(((0, u'.bottom) :: u'.steps.map fun m => (-m.1, m.2)).get (i.cast (by simp))).1| ≤ r
                then (((0, u'.bottom) :: u'.steps.map fun m => (-m.1, m.2)).get (i.cast (by simp))).2 else 0) :=
            Fintype.sum_equiv (finCongr (by rw [hm]; simp)) _ _ fun i => by
              simp [List.get_eq_getElem, hm]
          change (∑ i, _) = _
          rw [hsum, Fin.sum_univ_succ]
          simp only [List.get_eq_getElem, Fin.val_cast, Fin.val_zero, Fin.val_succ,
            List.getElem_cons_zero, List.getElem_cons_succ,
            List.getElem_map, abs_zero, hr, ↓reduceIte, abs_neg]
          refine congrArg (u'.bottom + ·) (Finset.sum_congr rfl fun i _ => ?_)
          have hpi : 0 < u'.pos i := hu'.2 i
          change (if |u'.pos i| ≤ r then u'.diff i else 0) = if u'.pos i ≤ r then u'.diff i else 0
          rw [abs_of_pos hpi]
        · have hm : ((⟨u'.marks .left, u'.marks .right⟩ : Word).atSide .right) =
              (0, u'.bottom) :: u'.steps.map fun m => (m.1, m.2) := by
            simp [Word.atSide, Side.select, Wall.marks, Side.sign]
          unfold Word.cum Wall.val
          have hsum : ∑ i : Fin ((⟨u'.marks .left, u'.marks .right⟩ : Word).atSide .right).length,
              (if |(((⟨u'.marks .left, u'.marks .right⟩ : Word).atSide .right).get i).1| ≤ r
                then (((⟨u'.marks .left, u'.marks .right⟩ : Word).atSide .right).get i).2 else 0) =
              ∑ i : Fin (u'.steps.length + 1),
              (if |(((0, u'.bottom) :: u'.steps.map fun m => (m.1, m.2)).get (i.cast (by simp))).1| ≤ r
                then (((0, u'.bottom) :: u'.steps.map fun m => (m.1, m.2)).get (i.cast (by simp))).2 else 0) :=
            Fintype.sum_equiv (finCongr (by rw [hm]; simp)) _ _ fun i => by
              simp [List.get_eq_getElem, hm]
          change (∑ i, _) = _
          rw [hsum, Fin.sum_univ_succ]
          simp only [List.get_eq_getElem, Fin.val_cast, Fin.val_zero, Fin.val_succ,
            List.getElem_cons_zero, List.getElem_cons_succ,
            List.getElem_map, abs_zero, hr, ↓reduceIte]
          refine congrArg (u'.bottom + ·) (Finset.sum_congr rfl fun i _ => ?_)
          have hpi : 0 < u'.pos i := hu'.2 i
          change (if |u'.pos i| ≤ r then u'.diff i else 0) = if u'.pos i ≤ r then u'.diff i else 0
          rw [abs_of_pos hpi]
      rw [h1, Wall.val_change_eq hu (fun x => c + x) r]
    have h2 : (ambientWord p k s).cum s.opp r =
        (⟨((p.wall s.opp).change (fun x => avoid k + k / 2 + x)).marks .left,
          ((p.wall s.opp).change (fun x => avoid k + k / 2 + x)).marks .right⟩ : Word).cum s.opp r := by
      have heq : (ambientWord p k s).atSide s.opp =
          (⟨((p.wall s.opp).change (fun x => avoid k + k / 2 + x)).marks .left,
            ((p.wall s.opp).change (fun x => avoid k + k / 2 + x)).marks .right⟩ : Word).atSide s.opp := by
        cases s with
        | left =>
          have hreq' : p.required .right := hreq
          simp [ambientWord, ambientMarks, Word.atSide, Side.opp, Side.select, hreq']
        | right =>
          have hreq' : p.required .left := hreq
          simp [ambientWord, ambientMarks, Word.atSide, Side.opp, Side.select, hreq']
      unfold Word.cum
      rw [heq]
    rw [h2, haux (p.wall s.opp) (hp.1 s.opp) (avoid k + k / 2)]
    ring
  · rw [Profile.actual_cum_free k hreq hr]
    have heq : (ambientWord p k s).atSide s.opp = [(0, p.r + k / 2)] := by
      cases s with
      | left =>
        have hreq' : ¬ p.required .right := hreq
        simp [ambientWord, ambientMarks, Word.atSide, Side.opp, Side.select, hreq']
      | right =>
        have hreq' : ¬ p.required .left := hreq
        simp [ambientWord, ambientMarks, Word.atSide, Side.opp, Side.select, hreq']
    unfold Word.cum
    rw [heq]
    simp [Fin.sum_univ_one, hr]

/-! ### 2. Boundary height identity and exact shifted GFF law -/

theorem ambientWord_marks_subset {p : Profile} (k : ℝ) (s : Side) (hs : p.required s) :
    (ambientWord p k s).marks ⊆ (p.actual k).marks := by
  have hmem_L : ∀ i, ∃ j, (p.actual k).xL j = (ambientWord p k s).xL i := fun i => by
    have hlen : (ambientWord p k s).left.length = (p.actual k).left.length := by
      cases s with
      | left =>
        simp [ambientWord, ambientMarks, Profile.actual, Profile.wordFor, Profile.wallWeights,
          hs, Wall.marks, Wall.change]
      | right =>
        by_cases hL : p.required .left <;>
          simp [ambientWord, ambientMarks, Profile.actual, Profile.wordFor, Profile.wallWeights,
            hL, Wall.marks, Wall.change]
    refine ⟨⟨i.1, hlen ▸ i.2⟩, ?_⟩
    cases s with
    | left =>
      have h1 : (p.actual k).left = ((p.wall .left).change (fun x => avoid k + id x)).marks .left := by
        simp [Profile.actual, Profile.wordFor, Profile.wallWeights, hs]
      have h2 : (ambientWord p k .left).left = ((p.wall .left).change (fun x => -2 + x)).marks .left := by
        simp [ambientWord, ambientMarks]
      simp only [Word.xL, List.get_eq_getElem]
      simp only [h1, h2, Wall.marks, Wall.change]
      rcases Nat.eq_zero_or_pos i.1 with h0 | hp0
      · simp only [h0, List.getElem_cons_zero]
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hp0.ne'
        simp only [hm, List.getElem_cons_succ, List.getElem_map]
    | right =>
      by_cases hL : p.required .left
      · have h1 : (p.actual k).left = ((p.wall .left).change (fun x => avoid k + id x)).marks .left := by
          simp [Profile.actual, Profile.wordFor, Profile.wallWeights, hL]
        have h2 : (ambientWord p k .right).left = ((p.wall .left).change (fun x => avoid k + k / 2 + x)).marks .left := by
          simp [ambientWord, ambientMarks, hL]
        simp only [Word.xL, List.get_eq_getElem]
        simp only [h1, h2, Wall.marks, Wall.change]
        rcases Nat.eq_zero_or_pos i.1 with h0 | hp0
        · simp only [h0, List.getElem_cons_zero]
        · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hp0.ne'
          simp only [hm, List.getElem_cons_succ, List.getElem_map]
      · have h1 : (p.actual k).left = [(0, p.r)] := by
          simp [Profile.actual, Profile.wordFor, Profile.wallWeights, hL]
        have h2 : (ambientWord p k .right).left = [(0, p.r + k / 2)] := by
          simp [ambientWord, ambientMarks, hL]
        simp only [Word.xL, List.get_eq_getElem]
        simp only [h1, h2, List.getElem_singleton]
  have hmem_R : ∀ i, ∃ j, (p.actual k).xR j = (ambientWord p k s).xR i := fun i => by
    have hlen : (ambientWord p k s).right.length = (p.actual k).right.length := by
      cases s with
      | right =>
        simp [ambientWord, ambientMarks, Profile.actual, Profile.wordFor, Profile.wallWeights,
          hs, Wall.marks, Wall.change]
      | left =>
        by_cases hR : p.required .right <;>
          simp [ambientWord, ambientMarks, Profile.actual, Profile.wordFor, Profile.wallWeights,
            hR, Wall.marks, Wall.change]
    refine ⟨⟨i.1, hlen ▸ i.2⟩, ?_⟩
    cases s with
    | right =>
      have h1 : (p.actual k).right = ((p.wall .right).change (fun x => avoid k + id x)).marks .right := by
        simp [Profile.actual, Profile.wordFor, Profile.wallWeights, hs]
      have h2 : (ambientWord p k .right).right = ((p.wall .right).change (fun x => -2 + x)).marks .right := by
        simp [ambientWord, ambientMarks]
      simp only [Word.xR, List.get_eq_getElem]
      simp only [h1, h2, Wall.marks, Wall.change]
      rcases Nat.eq_zero_or_pos i.1 with h0 | hp0
      · simp only [h0, List.getElem_cons_zero]
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hp0.ne'
        simp only [hm, List.getElem_cons_succ, List.getElem_map]
    | left =>
      by_cases hR : p.required .right
      · have h1 : (p.actual k).right = ((p.wall .right).change (fun x => avoid k + id x)).marks .right := by
          simp [Profile.actual, Profile.wordFor, Profile.wallWeights, hR]
        have h2 : (ambientWord p k .left).right = ((p.wall .right).change (fun x => avoid k + k / 2 + x)).marks .right := by
          simp [ambientWord, ambientMarks, hR]
        simp only [Word.xR, List.get_eq_getElem]
        simp only [h1, h2, Wall.marks, Wall.change]
        rcases Nat.eq_zero_or_pos i.1 with h0 | hp0
        · simp only [h0, List.getElem_cons_zero]
        · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hp0.ne'
          simp only [hm, List.getElem_cons_succ, List.getElem_map]
      · have h1 : (p.actual k).right = [(0, p.r)] := by
          simp [Profile.actual, Profile.wordFor, Profile.wallWeights, hR]
        have h2 : (ambientWord p k .left).right = [(0, p.r + k / 2)] := by
          simp [ambientWord, ambientMarks, hR]
        simp only [Word.xR, List.get_eq_getElem]
        simp only [h1, h2, List.getElem_singleton]
  intro x hx
  simp only [Word.marks, InteractingSLE.forceJumpSet, mem_insert_iff, mem_union, mem_range] at hx ⊢
  rcases hx with rfl | ⟨i, hi⟩ | ⟨i, hi⟩
  · exact Or.inl rfl
  · obtain ⟨j, hj⟩ := hmem_L i; exact Or.inr (Or.inl ⟨j, hj.trans hi⟩)
  · obtain ⟨j, hj⟩ := hmem_R i; exact Or.inr (Or.inr ⟨j, hj.trans hi⟩)

theorem ambientWord_heights_eq_shifted {p : Profile} {k : ℝ} {s : Side}
    (hk : 0 < k) (hp : p.valid) (hs : p.required s)
    {x : ℝ} (hx : x ∉ (p.actual k).marks) :
    (ambientWord p k s).heights k x = (p.actual k).heights k x - s.sign * (2 * lp k) := by
  have ha_ord := Profile.wordFor_ordered hp k id
  have hw_ord := ambientWord_ordered hp k s
  have hxw : x ∉ (ambientWord p k s).marks := fun h => hx (ambientWord_marks_subset k s hs h)
  have h2lp := two_lp_eq_half_k_lam hk
  have hnot_aL : ∀ i, (p.actual k).xL i ≠ x := fun i h => hx (Or.inr (Or.inl ⟨i, h⟩))
  have hnot_wL : ∀ i, (ambientWord p k s).xL i ≠ x := fun i h => hxw (Or.inr (Or.inl ⟨i, h⟩))
  by_cases hlt : x < 0
  · rw [N5_3.heights_left hw_ord k hlt hnot_wL]
    change _ = (p.wordFor k id).heights k x - s.sign * (2 * lp k)
    rw [N5_3.heights_left ha_ord k hlt hnot_aL]
    change -lam k * (1 + (ambientWord p k s).cum .left |x|) =
      -lam k * (1 + (p.actual k).cum .left |x|) - s.sign * (2 * lp k)
    cases s
    · rw [ambientWord_cum_side hp k .left (abs_nonneg x),
        Profile.actual_cum_required hp k hs (abs_nonneg x)]
      simp only [Side.sign, avoid]; linarith [h2lp]
    · have h1 := ambientWord_cum_opp hp k .right (abs_nonneg x)
      simp only [Side.opp] at h1
      rw [h1]; simp only [Side.sign]; linarith [h2lp]
  · have hge : 0 ≤ x := le_of_not_gt hlt
    rw [N5_3.heights_right hw_ord k hge]
    change _ = (p.wordFor k id).heights k x - s.sign * (2 * lp k)
    rw [N5_3.heights_right ha_ord k hge]
    change lam k * (1 + (ambientWord p k s).cum .right x) =
      lam k * (1 + (p.actual k).cum .right x) - s.sign * (2 * lp k)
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
    rw [passWord_cum_side hu le_rfl, Wall.val_zero hu]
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
theorem not_mem_actual_marks_of_collar {p : Profile} {k r₀ : ℝ}
    (hp : p.valid) (hr₀ : ∀ (d : Side) (i : (p.wall d).Idx), r₀ < (p.wall d).pos i)
    {x : ℝ} (hx0 : x ≠ 0) (hxr : |x| < r₀) : x ∉ (p.actual k).marks := by
  intro hm
  simp only [Word.marks, InteractingSLE.forceJumpSet, mem_insert_iff, mem_union, mem_range] at hm
  rcases hm with rfl | ⟨i, hi⟩ | ⟨i, hi⟩
  · exact hx0 rfl
  · by_cases hL : p.required .left
    · have hmem : x ∈ ((p.actual k).left).map Prod.fst := by
        rw [← hi]; exact List.mem_map_of_mem (f := Prod.fst) (List.get_mem _ _)
      simp only [Profile.actual, Profile.wordFor, Profile.wallWeights, hL, ↓reduceIte,
        Wall.marks, Wall.change, List.map_cons, List.mem_cons, List.map_map, List.mem_map] at hmem
      rcases hmem with rfl | ⟨⟨pos, diff⟩, hstep_mem, rfl⟩
      · exact hx0 rfl
      · obtain ⟨idx, hidx⟩ := List.mem_iff_get.1 hstep_mem
        have hpos_eq : pos = (p.wall .left).pos idx := by
          change pos = ((p.wall .left).steps.get idx).1; rw [hidx]
        have hpos_pos : 0 < (p.wall .left).pos idx := (hp.1 .left).2 idx
        dsimp only [Function.comp_apply] at hxr
        rw [show (Side.left.sign * pos : ℝ) = -pos by simp [Side.sign], abs_neg, hpos_eq, abs_of_pos hpos_pos] at hxr
        linarith [hr₀ .left idx]
    · have hmem : x ∈ ((p.actual k).left).map Prod.fst := by
        rw [← hi]; exact List.mem_map_of_mem (f := Prod.fst) (List.get_mem _ _)
      simp only [Profile.actual, Profile.wordFor, Profile.wallWeights, hL, ↓reduceIte,
        List.map_cons, List.map_nil, List.mem_singleton] at hmem
      exact hx0 hmem
  · by_cases hR : p.required .right
    · have hmem : x ∈ ((p.actual k).right).map Prod.fst := by
        rw [← hi]; exact List.mem_map_of_mem (f := Prod.fst) (List.get_mem _ _)
      simp only [Profile.actual, Profile.wordFor, Profile.wallWeights, hR, ↓reduceIte,
        Wall.marks, Wall.change, List.map_cons, List.mem_cons, List.map_map, List.mem_map] at hmem
      rcases hmem with rfl | ⟨⟨pos, diff⟩, hstep_mem, rfl⟩
      · exact hx0 rfl
      · obtain ⟨idx, hidx⟩ := List.mem_iff_get.1 hstep_mem
        have hpos_eq : pos = (p.wall .right).pos idx := by
          change pos = ((p.wall .right).steps.get idx).1; rw [hidx]
        have hpos_pos : 0 < (p.wall .right).pos idx := (hp.1 .right).2 idx
        dsimp only [Function.comp_apply] at hxr
        rw [show (Side.right.sign * pos : ℝ) = pos by simp [Side.sign], hpos_eq, abs_of_pos hpos_pos] at hxr
        linarith [hr₀ .right idx]
    · have hmem : x ∈ ((p.actual k).right).map Prod.fst := by
        rw [← hi]; exact List.mem_map_of_mem (f := Prod.fst) (List.get_mem _ _)
      simp only [Profile.actual, Profile.wordFor, Profile.wallWeights, hR, ↓reduceIte,
        List.map_cons, List.map_nil, List.mem_singleton] at hmem
      exact hx0 hmem

theorem ambientWord_heights_eq_raywise_left {p : Profile} {k r₀ : ℝ}
    (hk : 0 < k) (hp : p.valid) (hL : p.required .left)
    (hr₀ : ∀ (d : Side) (i : (p.wall d).Idx), r₀ < (p.wall d).pos i)
    {x : ℝ} (hx0 : x ≠ 0) (hxr : |x| < r₀) :
    (ambientWord p k .left).heights k x =
      (Word.adjacent (-2 + (p.wall .left).bottom) ((p.actual k).cum .right 0 + k / 2)).heights k x := by
  have hxm := not_mem_actual_marks_of_collar (k := k) hp hr₀ hx0 hxr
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
  have hxm := not_mem_actual_marks_of_collar (k := k) hp hr₀ hx0 hxr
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
