import IGBlueprint.Lib.N8_4WalkGen
import IGBlueprint.Lib.N8_4SmallChart
import IGBlueprint.Lib.N8_4SmallFirst
import IGBlueprint.Lib.N42_1EventRead
import IGBlueprint.Lib.N8_4Integrate

/-! 8.4: the words met in the first stage of the pass of a wall which opens at the bottom. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_4
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem N8_1StageAlign
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont N42_1RootCode

/-- The marks of the wall as seen by the left pass. -/
def farOf (w : Wall) : Marks := w.steps.map fun x => (-x.1, x.2)

/-- The pass word of the wall with the new bottom step placed at the tip. -/
def tildeWord (k : ℝ) (w : Wall) : Word :=
  ⟨(0, -2 - w.bottom) :: (0, 2 * w.bottom) :: farOf w, [(0, avoid k)]⟩

theorem passWord_left (k : ℝ) {w : Wall} (hw : w.valid) :
    passWord k .left w = ⟨(0, -2 + w.bottom) :: farOf w, [(0, avoid k)]⟩ := by
  have hj : ∀ j : Fin w.steps.length, w.val (w.pos j) - w.prior (w.pos j) = w.diff j := by
    intro j
    have e : (∑ i : Fin w.steps.length, if w.pos i ≤ w.pos j then w.diff i else 0) -
        (∑ i : Fin w.steps.length, if w.pos i < w.pos j then w.diff i else 0) = w.diff j := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
      · rw [if_pos le_rfl, if_neg (lt_irrefl _), sub_zero]
      · intro i _ hij
        rcases lt_or_gt_of_ne hij with h | h
        · rw [if_pos (hw.1 h).le, if_pos (hw.1 h), sub_self]
        · rw [if_neg (not_le.2 (hw.1 h)), if_neg (not_lt.2 (hw.1 h).le), sub_self]
      · exact fun h => absurd (Finset.mem_univ j) h
    show (w.bottom + _) - (w.bottom + _) = _
    rw [add_sub_add_left_eq_sub]
    exact e
  have hmap : w.steps.map (fun x => (x.1, (-2 + w.val x.1) - (-2 + w.prior x.1))) = w.steps := by
    conv_rhs => rw [← List.map_id w.steps]
    refine List.map_congr_left fun x hx => ?_
    obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hx
    refine Prod.ext rfl ?_
    show (-2 + w.val (w.pos j)) - (-2 + w.prior (w.pos j)) = w.diff j
    rw [add_sub_add_left_eq_sub]
    exact hj j
  show Word.mk ((0, -2 + w.bottom) ::
      (w.steps.map fun x => (x.1, (-2 + w.val x.1) - (-2 + w.prior x.1))).map
        (fun x => (Side.left.sign * x.1, x.2))) [(0, avoid k)] = _
  rw [hmap]
  have es : (fun x : ℝ × ℝ => (Side.left.sign * x.1, x.2)) = fun x => (-x.1, x.2) := by
    funext x
    simp [Side.sign]
  rw [es]
  rfl

/-- Order depends on the positions only. -/
theorem ordered_of_fst {v w : Word} (hl : w.left.map Prod.fst = v.left.map Prod.fst)
    (hr : w.right.map Prod.fst = v.right.map Prod.fst) (h : v.ordered) : w.ordered := by
  have lenL : w.left.length = v.left.length := by simpa using congrArg List.length hl
  have lenR : w.right.length = v.right.length := by simpa using congrArg List.length hr
  have eL : ∀ i : Fin w.left.length, w.xL i = v.xL (i.cast lenL) := by
    intro i
    have := congrArg (fun l => l.getD i.1 0) hl
    have hi : i.1 < v.left.length := lenL ▸ i.2
    simpa [Word.xL, List.getD_eq_getElem?_getD, i.2, hi] using this
  have eR : ∀ i : Fin w.right.length, w.xR i = v.xR (i.cast lenR) := by
    intro i
    have := congrArg (fun l => l.getD i.1 0) hr
    have hi : i.1 < v.right.length := lenR ▸ i.2
    simpa [Word.xR, List.getD_eq_getElem?_getD, i.2, hi] using this
  obtain ⟨hA, h0, hM, h1⟩ := h
  refine ⟨fun i j hij => ?_, fun i => ?_, fun i j hij => ?_, fun i => ?_⟩
  · rw [eL i, eL j]
    exact hA (show i.cast lenL ≤ j.cast lenL from hij)
  · rw [eL i]
    exact h0 _
  · rw [eR i, eR j]
    exact hM (show i.cast lenR ≤ j.cast lenR from hij)
  · rw [eR i]
    exact h1 _

theorem ordered_cons_zero {w : Word} (hw : w.ordered) (r : ℝ) :
    (⟨(0, r) :: w.left, w.right⟩ : Word).ordered := by
  obtain ⟨hA, h0, hM, h1⟩ := hw
  refine ⟨fun i j hij => ?_, fun i => ?_, hM, h1⟩
  · change Fin (w.left.length + 1) at i j
    induction j using Fin.cases with
    | zero =>
      have : i = 0 := le_antisymm hij (Fin.zero_le _)
      rw [this]
    | succ j =>
      induction i using Fin.cases with
      | zero => exact h0 j
      | succ i => exact hA (Fin.succ_le_succ_iff.1 hij)
  · change Fin (w.left.length + 1) at i
    induction i using Fin.cases with
    | zero => exact le_rfl
    | succ i => exact h0 i

theorem tildeWord_ok {k : ℝ} (hk : ordinary k) {w : Wall} (hw : w.valid) :
    PassWordOK k .left (tildeWord k w) := by
  have h := passWord_ok hk .left hw
  have h1 := ordered_cons_zero h.1 0
  rw [passWord_left k hw] at h1 h
  have h2 : (tildeWord k w).ordered := by
    refine ordered_of_fst ?_ ?_ h1 <;> rfl
  exact ⟨h2, h.2⟩

theorem merged_tilde {k : ℝ} (hk : ordinary k) {w : Wall} (hw : w.valid) :
    Merged (tildeWord k w) (passWord k .left w) := by
  have hfine := (tildeWord_ok hk hw).1
  have hco := (passWord_ok hk .left hw).1
  rw [passWord_left k hw] at hco ⊢
  refine ⟨hfine, hco, fun j => ?_, fun j => ?_, fun F => ?_, fun F => ?_⟩
  · refine rep_of_mem (l := (0, -2 + w.bottom) :: farOf w)
      (l' := (0, -2 - w.bottom) :: (0, 2 * w.bottom) :: farOf w) (fun m hm => ?_) j
    rcases List.mem_cons.1 hm with rfl | hm
    · exact ⟨_, List.mem_cons_self, rfl⟩
    · exact ⟨m, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm), rfl⟩
  · exact ⟨j, rfl⟩
  · change (∑ i : Fin ((0, -2 - w.bottom) :: (0, 2 * w.bottom) :: farOf w).length,
        (((0, -2 - w.bottom) :: (0, 2 * w.bottom) :: farOf w).get i).2 *
          F (((0, -2 - w.bottom) :: (0, 2 * w.bottom) :: farOf w).get i).1) =
      ∑ i : Fin ((0, -2 + w.bottom) :: farOf w).length,
        (((0, -2 + w.bottom) :: farOf w).get i).2 * F (((0, -2 + w.bottom) :: farOf w).get i).1
    rw [sum_marks, sum_marks]
    simp only [List.map_cons, List.sum_cons]
    ring
  · rfl

/-- A small stage moves every force point little and keeps the increments. -/
theorem reword_close {k : ℝ} {w : Word} {c : Stage} (h : FireOK k .left w c) (hw : w.ordered)
    {T : ℝ≥0} (hT0 : 0 < T) (hT : c.life = T) {ε : ℝ} (hε : 0 < ε)
    (hsmall : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ c.life → ‖c.η t‖ < ε) :
    (c.reword w T).left.map Prod.snd = w.left.map Prod.snd ∧
    (c.reword w T).right.map Prod.snd = w.right.map Prod.snd ∧
    (∀ i, |((c.reword w T).left.getD i (0, 0)).1 - (w.left.getD i (0, 0)).1| ≤ 14 * ε) ∧
    (∀ i, |((c.reword w T).right.getD i (0, 0)).1 - (w.right.getD i (0, 0)).1| ≤ 14 * ε) := by
  obtain ⟨hL, hR⟩ := small_word h hw hT0 hT hε hsmall
  have eL : (c.reword w T).left =
      List.ofFn fun i => (c.toDrive.left w i T - c.W T, w.ρL i) := rfl
  have eR : (c.reword w T).right =
      List.ofFn fun i => (c.toDrive.right w i T - c.W T, w.ρR i) := rfl
  have h14 : (0 : ℝ) ≤ 14 * ε := by positivity
  refine ⟨?_, ?_, fun i => ?_, fun i => ?_⟩
  · rw [eL, List.map_ofFn]
    show List.ofFn (fun i : Fin w.left.length => (w.left[i.1]).2) = _
    exact List.ofFn_getElem_eq_map w.left Prod.snd
  · rw [eR, List.map_ofFn]
    show List.ofFn (fun i : Fin w.right.length => (w.right[i.1]).2) = _
    exact List.ofFn_getElem_eq_map w.right Prod.snd
  · rw [eL]
    by_cases hi : i < w.left.length
    · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ hi,
        List.getElem_ofFn]
      exact hL ⟨i, hi⟩
    · rw [List.getD_eq_default _ _ (by simpa using not_lt.1 hi),
        List.getD_eq_default _ _ (not_lt.1 hi)]
      simpa using h14
  · rw [eR]
    by_cases hi : i < w.right.length
    · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ hi,
        List.getElem_ofFn]
      exact hR ⟨i, hi⟩
    · rw [List.getD_eq_default _ _ (by simpa using not_lt.1 hi),
        List.getD_eq_default _ _ (not_lt.1 hi)]
      simpa using h14

/-- The word left by a small first stage: the two marks near the tip are at the tip. -/
theorem small_form {k : ℝ} (hk : ordinary k) {w : Wall} (hw : w.valid) {a : ℝ} (ha0 : 0 < a)
    (ha : ∀ i, a < w.pos i) {c : Stage}
    (hc : FireOK k .left (passWord k .left (w.changeBottom a)) c)
    {T : ℝ≥0} (hT0 : 0 < T) (hT : c.life = T) {ε : ℝ} (hε : 0 < ε)
    (hsmall : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ c.life → ‖c.η t‖ < ε)
    (hgap : ∀ i, a + 29 * ε < w.pos i) (hsep : ∀ i j, i < j → w.pos i + 29 * ε < w.pos j) :
    ∃ (l : Marks) (δ : ℝ),
      c.reword (passWord k .left (w.changeBottom a)) T =
        ⟨(0, -2 - w.bottom) :: (0, 2 * w.bottom) :: l, [(δ, avoid k)]⟩ ∧
      l.map Prod.snd = (farOf w).map Prod.snd ∧
      (∀ i, |(l.getD i (0, 0)).1 - ((farOf w).getD i (0, 0)).1| ≤ 14 * ε) ∧
      0 ≤ δ ∧ δ ≤ 14 * ε := by
  have hV : passWord k .left (w.changeBottom a) =
      ⟨(0, -2 - w.bottom) :: (-a, 2 * w.bottom) :: farOf w, [(0, avoid k)]⟩ := by
    rw [passWord_changeBottom k hw ha, sub_eq_add_neg]
    rfl
  have hwf := hc.2.2.2.2.2.2.1 T hT.symm
  set V := passWord k .left (w.changeBottom a) with hVdef
  have hVo : V.ordered := (passWord_ok hk .left (changeBottom_valid hw ha0 ha)).1
  obtain ⟨sL, sR, cL, cR⟩ := reword_close hc hVo hT0 hT hε hsmall
  set q := c.reword V T with hq
  have hqo : q.ordered := hwf.1.1
  have hsL : q.left.map Prod.snd = (-2 - w.bottom) :: (2 * w.bottom) :: (farOf w).map Prod.snd := by
    rw [sL, hV]
    rfl
  have hsR : q.right.map Prod.snd = [avoid k] := by
    rw [sR, hV]
    rfl
  obtain ⟨x0, l1, e0, ex0, el1⟩ := List.map_eq_cons_iff.1 hsL
  obtain ⟨x1, l, e1, ex1, el⟩ := List.map_eq_cons_iff.1 el1
  obtain ⟨y0, r1, f0, ey0, er1⟩ := List.map_eq_cons_iff.1 hsR
  have hr1 : r1 = [] := List.map_eq_nil_iff.1 er1
  have hleft : q.left = x0 :: x1 :: l := by rw [e0, e1]
  have hright : q.right = [y0] := by rw [f0, hr1]
  have hlen : l.length = (farOf w).length := by
    have := congrArg List.length el
    simpa using this
  have hlen' : l.length = w.steps.length := by rw [hlen]; simp [farOf]
  have hfar : ∀ i : Fin w.steps.length, (farOf w).getD i.1 (0, 0) = (-w.pos i, w.diff i) := by
    intro i
    have hi : i.1 < (farOf w).length := by simp [farOf]
    rw [List.getD_eq_getElem _ _ hi]
    simp [farOf, Wall.pos, Wall.diff]
  have hl : ∀ i, |(l.getD i (0, 0)).1 - ((farOf w).getD i (0, 0)).1| ≤ 14 * ε := by
    intro i
    have h := cL (i + 2)
    rw [hleft, hV] at h
    simpa using h
  have h1 : |x1.1 - (-a)| ≤ 14 * ε := by
    have h := cL 1
    rw [hleft, hV] at h
    simpa using h
  have hδ : |y0.1| ≤ 14 * ε := by
    have h := cR 0
    rw [hright, hV] at h
    simpa using h
  have hfari : ∀ i : Fin w.steps.length, |(l.getD i.1 (0, 0)).1 + w.pos i| ≤ 14 * ε := by
    intro i
    have h := hl i.1
    rw [hfar i] at h
    simpa using h
  have hxL : ∀ (i : ℕ) (hi : i < q.left.length), q.xL ⟨i, hi⟩ = (q.left.getD i (0, 0)).1 := by
    intro i hi
    rw [List.getD_eq_getElem _ _ hi]
    rfl
  have hlq : q.left.length = w.steps.length + 2 := by rw [hleft]; simp [hlen']
  have hx0 : x0.1 ≤ 0 := by
    have h := hqo.2.1 ⟨0, by omega⟩
    rw [hxL, hleft] at h
    simpa using h
  have hx10 : x1.1 ≤ x0.1 := by
    have h := hqo.1 (show (⟨0, by omega⟩ : Fin q.left.length) ≤ ⟨1, by omega⟩ from
      Fin.mk_le_mk.2 (by omega))
    rw [hxL, hxL, hleft] at h
    simpa using h
  have hneg : ∀ i : Fin w.steps.length, (l.getD i.1 (0, 0)).1 < 0 := by
    intro i
    have h := (abs_le.1 (hfari i)).2
    have := hgap i
    linarith
  have hx1 : x1.1 = 0 := by
    by_contra hne
    have hx1neg : x1.1 < 0 := lt_of_le_of_ne (hx10.trans hx0) hne
    set y : Fin w.steps.length → ℝ := fun i => (l.getD i.1 (0, 0)).1 with hy
    have hinj : Function.Injective y := by
      intro i j hij
      have key : ∀ i j : Fin w.steps.length, i < j → y i ≠ y j := by
        intro i j h e
        have h1 := (abs_le.1 (hfari i)).1
        have h2 := (abs_le.1 (hfari j)).2
        have h3 := hsep i j h
        simp only [hy] at e
        linarith
      rcases lt_trichotomy i j with h | h | h
      · exact absurd hij (key i j h)
      · exact h
      · exact absurd hij.symm (key j i h)
    have hx1y : x1.1 ∉ Finset.univ.image y := by
      intro h
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h
      have h2 := (abs_le.1 (hfari i)).2
      have h3 := (abs_le.1 h1).1
      have h4 := hgap i
      simp only [hy] at hi
      linarith
    have hsub : (insert x1.1 (Finset.univ.image y) : Set ℝ) ⊆ q.sites .left ∩ Side.left.ray := by
      rintro z hz
      have hray : ∀ t : ℝ, t < 0 → t ∈ Side.left.ray := by
        intro t ht
        show 0 < Side.left.sign * t
        simp [Side.sign, ht]
      rcases hz with rfl | hz
      · refine ⟨⟨x1.2, ?_⟩, hray _ hx1neg⟩
        change (x1.1, x1.2) ∈ q.left
        rw [hleft]
        simp
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
        refine ⟨⟨(l.getD i.1 (0, 0)).2, ?_⟩, hray _ (hneg i)⟩
        change ((l.getD i.1 (0, 0)).1, (l.getD i.1 (0, 0)).2) ∈ q.left
        rw [hleft, List.getD_eq_getElem _ _ (by omega)]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.getElem_mem _))
    have hcq : w.steps.length + 1 ≤ sepSiteCount .left q := by
      have h := Set.ncard_le_ncard hsub ((finite_sites .left q).subset inter_subset_left)
      rw [← Finset.coe_insert, Set.ncard_coe_finset, Finset.card_insert_of_notMem hx1y,
        Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at h
      exact h
    have hcV : sepSiteCount .left V ≤ w.steps.length + 1 := by
      have hsubV : V.sites .left ∩ Side.left.ray ⊆
          (insert (-a) (Finset.univ.image fun i => -w.pos i) : Set ℝ) := by
        rintro z ⟨⟨b, hb⟩, hz⟩
        change (z, b) ∈ V.left at hb
        rw [hV] at hb
        have hz' : z < 0 := by
          have : 0 < Side.left.sign * z := hz
          simpa [Side.sign] using this
        rcases List.mem_cons.1 hb with h | hb
        · exact absurd (congrArg Prod.fst h) (ne_of_lt hz')
        rcases List.mem_cons.1 hb with h | hb
        · exact Or.inl (congrArg Prod.fst h)
        · obtain ⟨m, hm, e⟩ := List.mem_map.1 hb
          obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hm
          refine Or.inr (Finset.mem_image.2 ⟨j, Finset.mem_univ _, ?_⟩)
          exact congrArg Prod.fst e
      have h := Set.ncard_le_ncard hsubV ((Finset.finite_toSet _).insert _)
      refine h.trans ((Set.ncard_insert_le _ _).trans ?_)
      rw [Set.ncard_coe_finset]
      exact Nat.add_le_add_right (Finset.card_image_le.trans (by simp)) 1
    exact absurd (hwf.2.1) (not_lt.2 (hcV.trans hcq))
  have hx0z : x0.1 = 0 := le_antisymm hx0 (hx1 ▸ hx10)
  have hy0 : 0 ≤ y0.1 := by
    have h := hqo.2.2.2 ⟨0, by rw [hright]; simp⟩
    have e : q.xR ⟨0, by rw [hright]; simp⟩ = y0.1 := by
      change (q.right[0]'_).1 = _
      simp [hright]
    rwa [e] at h
  refine ⟨l, y0.1, ?_, el, hl, hy0, (le_abs_self _).trans hδ⟩
  have ex : x0 = (0, -2 - w.bottom) := Prod.ext hx0z ex0
  have ey : x1 = (0, 2 * w.bottom) := Prod.ext hx1 ex1
  have ez : y0 = (y0.1, avoid k) := Prod.ext rfl ey0
  cases hqq : q with
  | mk ql qr =>
    rw [hqq] at hleft hright
    change ql = _ at hleft
    change qr = _ at hright
    rw [hleft, hright, ← ex, ← ey, ← ez]

/-- The force point nearest to the tip is where the walk connects. -/
theorem connect_far {l : Marks} {r0 r1 : ℝ} {R : Marks} (hne : l ≠ [])
    (hneg : ∀ m ∈ l, m.1 < 0) (hle : ∀ m ∈ l, m.1 ≤ (l.head hne).1) :
    ((⟨(0, r0) :: (0, r1) :: l, R⟩ : Word).sites .left ∩ Side.left.ray).Nonempty ∧
    connectX .left ⟨(0, r0) :: (0, r1) :: l, R⟩ = (l.head hne).1 := by
  set v : Word := ⟨(0, r0) :: (0, r1) :: l, R⟩ with hv
  have hmem : ∀ z, z ∈ v.sites .left ∩ Side.left.ray ↔ ∃ m ∈ l, m.1 = z := by
    intro z
    have hray : z ∈ Side.left.ray ↔ z < 0 := by
      show 0 < Side.left.sign * z ↔ z < 0
      simp [Side.sign]
    rw [Set.mem_inter_iff, hray]
    constructor
    · rintro ⟨⟨b, hb⟩, hz⟩
      change (z, b) ∈ (0, r0) :: (0, r1) :: l at hb
      rcases List.mem_cons.1 hb with h | hb
      · exact absurd (congrArg Prod.fst h) (ne_of_lt hz)
      rcases List.mem_cons.1 hb with h | hb
      · exact absurd (congrArg Prod.fst h) (ne_of_lt hz)
      exact ⟨_, hb, rfl⟩
    · rintro ⟨m, hm, rfl⟩
      exact ⟨⟨m.2, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)⟩, hneg m hm⟩
  have hh := List.head_mem hne
  refine ⟨⟨_, (hmem _).2 ⟨_, hh, rfl⟩⟩, ?_⟩
  have hleast : IsLeast (abs '' (v.sites .left ∩ Side.left.ray)) (-(l.head hne).1) := by
    refine ⟨⟨_, (hmem _).2 ⟨_, hh, rfl⟩, abs_of_neg (hneg _ hh)⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨m, hm, rfl⟩ := (hmem z).1 hz
    rw [abs_of_neg (hneg m hm)]
    exact neg_le_neg (hle m hm)
  unfold N7_3Geometry.connectX
  rw [hleast.csInf_eq]
  simp [Side.sign]

/-- The marks left behind by the first walk. -/
def behindFar (b av x δ : ℝ) : Marks := [(0, -b), (-x, b), (δ - x, av)]

theorem behind_far {b av x δ : ℝ} {l : Marks} (hx : x < 0) (hδ : 0 ≤ δ)
    (hl : ∀ m ∈ l, m.1 < 0 ∧ m.1 ≤ x) :
    let v : Word := ⟨(0, -2 - b) :: (0, 2 * b) :: l, [(δ, av)]⟩
    (∀ F : ℝ → ℝ, ((behindFar b av x δ).map fun m => m.2 * F m.1).sum =
      ((behind v .left x).map fun m => m.2 * F m.1).sum) ∧
    (∀ m ∈ behind v .left x, ∃ m' ∈ behindFar b av x δ, m'.1 = m.1) ∧
    (⟨[], behindFar b av x δ⟩ : Word).ordered := by
  intro v
  have hx' : 0 < -x := neg_pos.2 hx
  have hz : (l.map fun m => if m.1 = 0 then m.2 else 0).sum = 0 := by
    refine List.sum_eq_zero fun z hz => ?_
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hz
    exact if_neg (ne_of_lt (hl m hm).1)
  have ht : (l.map fun m => if Side.left.sign * m.1 < Side.left.sign * x then m.2 else 0).sum
      = 0 := by
    refine List.sum_eq_zero fun z hz => ?_
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hz
    refine if_neg (not_lt.2 ?_)
    simp only [Side.sign, neg_one_mul]
    exact neg_le_neg (hl m hm).2
  have hf : l.filter (fun p => decide (0 < Side.left.sign * p.1 ∧
      Side.left.sign * p.1 < Side.left.sign * x)) = [] := by
    refine List.filter_eq_nil_iff.2 fun m hm => ?_
    rw [decide_eq_true_eq]
    rintro ⟨-, h⟩
    simp only [Side.sign, neg_one_mul] at h
    exact absurd h (not_lt.2 (neg_le_neg (hl m hm).2))
  have e1 : v.atSide .left = (0, -2 - b) :: (0, 2 * b) :: l := rfl
  have e2 : v.atSide Side.left.opp = [(δ, av)] := rfl
  have h0 : ¬(0 < Side.left.sign * (0 : ℝ) ∧ Side.left.sign * (0 : ℝ) < Side.left.sign * x) := by
    simp
  have h0x : Side.left.sign * (0 : ℝ) < Side.left.sign * x := by
    simpa [Side.sign] using hx'
  have htip : tipWeight v .left x = -b := by
    unfold tipWeight
    rw [e1, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ht, if_pos h0x,
      if_pos h0x]
    ring
  have hfil : (v.atSide .left).filter (fun p => decide (0 < Side.left.sign * p.1 ∧
      Side.left.sign * p.1 < Side.left.sign * x)) = [] := by
    rw [e1, List.filter_cons_of_neg (by simp), List.filter_cons_of_neg (by simp), hf]
  have hzero : ((v.atSide .left).map fun m => if m.1 = 0 then m.2 else 0).sum = -2 + b := by
    rw [e1, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, hz, if_pos rfl,
      if_pos rfl]
    ring
  have hbe : behind v .left x = (0, -b) :: (-x, 2 + (-2 + b) + (if δ = 0 then av else 0)) ::
      (([(δ, av)] : Marks).filter (fun p => decide (p.1 ≠ 0))).map (fun p => (p.1 - x, p.2)) := by
    unfold behind
    rw [hfil, hzero, htip, e2]
    simp
  refine ⟨fun F => ?_, fun m hm => ?_, ?_⟩
  · rw [hbe]
    unfold behindFar
    by_cases h : δ = 0
    · subst h
      rw [List.filter_cons_of_neg (by simp)]
      simp only [List.filter_nil, List.map_nil, List.map_cons, List.sum_cons, List.sum_nil,
        if_pos trivial, zero_sub]
      ring
    · rw [List.filter_cons_of_pos (by simpa using h)]
      simp only [List.filter_nil, List.map_nil, List.map_cons, List.sum_cons, List.sum_nil,
        if_neg h]
      ring
  · rw [hbe] at hm
    rcases List.mem_cons.1 hm with rfl | hm
    · exact ⟨(0, -b), List.mem_cons_self, rfl⟩
    rcases List.mem_cons.1 hm with rfl | hm
    · exact ⟨(-x, b), by simp [behindFar], rfl⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
    have hp' := List.mem_of_mem_filter hp
    rw [List.mem_singleton] at hp'
    subst hp'
    exact ⟨(δ - x, av), by simp [behindFar], rfl⟩
  · refine ⟨fun i => i.elim0, fun i => i.elim0, fun i j hij => ?_, fun i => ?_⟩
    · have hs : List.Pairwise (· ≤ ·) ([0, -x, δ - x] : List ℝ) := by
        simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
          List.Pairwise.nil, and_true]
        refine ⟨?_, ?_, by simp⟩
        · rintro z (rfl | rfl) <;> linarith
        · rintro z rfl
          linarith
      rcases lt_or_eq_of_le hij with h | rfl
      · change Fin 3 at i j
        fin_cases i <;> fin_cases j <;> simp_all [behindFar, Word.xR] <;> linarith
      · exact le_rfl
    · change Fin 3 at i
      fin_cases i <;> simp [behindFar, Word.xR] <;> linarith

end IGBlueprint.Lib.N8_4
