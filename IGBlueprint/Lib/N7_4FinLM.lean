import IGBlueprint.Lib.N7_4FinPC
import IGBlueprint.Lib.N7_4FinTVA
import IGBlueprint.Lib.N7_4FinTVB
import IGBlueprint.Lib.N7_4FinBB

/-!
# Node 7.4: the constant word of a word, and the second line after a small cut

`flat k w`: the normal form of the word with all its weight at the origin and the cumulatives of `w` at `0`.
`cum_small`, `oword_small`: the word `w` and the word of the second line agree with those of `flat k w` below
the first mark. `sw_ready`: the word of the second line, launched after a small cut of the first one, is ready.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin
open IGBlueprint.Lib.N7_3Fin (sign_opp sign_ne)
open IGBlueprint.Lib.N10_6Fin (ES contRD)
open IGBlueprint.Lib.N10_7Fin (exitS)
open InteractingSLE.MartChar.RealFlow (rightImg)

variable {k : ℝ} {s : Side} {w : Word}

/-- The word with the weight `a` on the left and `b` on the right of the origin. -/
def cw (a b : ℝ) : Word := ⟨[(0, a)], [(0, b)]⟩

theorem cw_ordered (a b : ℝ) : (cw a b).ordered := by
  rw [N7_1K.ordered_iff]
  simp [cw]

theorem cw_cum (a b : ℝ) (σ : Side) {r : ℝ} (hr : 0 ≤ r) : (cw a b).cum σ r = σ.select a b := by
  rw [N7_3Fin.cum_list]
  cases σ
  · show ([((0 : ℝ), a)].map _).sum = a
    simp [hr]
  · show ([((0 : ℝ), b)].map _).sum = b
    simp [hr]

/-- The constant word with the cumulatives of `w` at the origin. -/
def flat (k : ℝ) (w : Word) : Word := can k (cw (w.cum .left 0) (w.cum .right 0))

theorem select_cum (w : Word) (σ : Side) : σ.select (w.cum .left 0) (w.cum .right 0) = w.cum σ 0 := by
  cases σ <;> rfl

theorem flat_ordered (k : ℝ) (w : Word) : (flat k w).ordered := N5_2.word_ordered _ _ _ _

theorem flat_can (hk : 0 < k) (w : Word) : can k (flat k w) = flat k w := (can_facts hk (cw_ordered _ _)).2.2.2

theorem flat_cum (hk : 0 < k) (w : Word) (σ : Side) {r : ℝ} (hr : 0 ≤ r) : (flat k w).cum σ r = w.cum σ 0 := by
  have h1 := (can_facts hk (cw_ordered (w.cum .left 0) (w.cum .right 0))).2.2.1
  have h2 := (same_of_heights hk (flat_ordered k w) (cw_ordered (w.cum .left 0) (w.cum .right 0))
    ⟨∅, finite_empty, fun y _ => congrFun h1 y⟩).2.2.1 σ r hr
  rw [h2, cw_cum _ _ σ hr, select_cum]

theorem flat_raywise (hk : 0 < k) (w : Word) : Raywise (flat k w) := fun σ r hr => by
  rw [flat_cum hk w σ hr, flat_cum hk w σ le_rfl]

theorem flat_legal (hk : 0 < k) (hw : w.ready) : (flat k w).legal :=
  ⟨flat_ordered k w, fun σ r hr => by rw [flat_cum hk w σ hr]; exact N8_1Fin.cum_of_ready hw σ⟩

/-- The cumulatives do not change before the first mark. -/
theorem cum_small {X : ℝ} (hX : ∀ x ∈ w.marks, x ≠ 0 → X ≤ |x|) (σ : Side) {r : ℝ} (hr : 0 ≤ r)
    (hrX : r < X) : w.cum σ r = w.cum σ 0 := by
  rw [N7_3Fin.cum_list, N7_3Fin.cum_list]
  refine congrArg List.sum (List.map_congr_left fun m hm => if_congr ?_ rfl rfl)
  have h1 : m.1 ∈ w.marks := by
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem hm
    cases σ
    · exact .inr (.inl ⟨⟨i, hi⟩, congrArg Prod.fst e⟩)
    · exact .inr (.inr ⟨⟨i, hi⟩, congrArg Prod.fst e⟩)
  by_cases h0 : m.1 = 0
  · simp [h0, hr]
  · have h2 := hX _ h1 h0
    exact iff_of_false (not_le.2 (hrX.trans_le h2)) (not_le.2 (abs_pos.2 h0))

/-- Heights which are constant on a ray near the origin give constant cumulatives near the origin. -/
theorem cum_const_near (hk : 0 < k) {b : ℝ → ℝ} (hb : Stp b) {d : Side} {A X : ℝ} {S : Set ℝ} (hS : S.Finite)
    (h : ∀ y ∉ S, 0 < d.sign * y → d.sign * y < X → b y = d.sign * lam k * (1 + A)) {r : ℝ} (hr : 0 ≤ r)
    (hrX : r < X) : (wdOf k b 0).cum d r = A := by
  obtain ⟨z, h1, h2, h3, h4⟩ := ((near_word hk hb 0 d hr).and
    ((sgn_fin d 0 r hS).and (Ioo_mem_nhdsGT hrX))).exists
  have hz : 0 < z := lt_of_le_of_lt hr h3
  have h5 : d.sign * (d.sign * z + 0) = z := by
    rw [add_zero, ← mul_assoc, N7_3Fin.sign_sq, one_mul]
  rw [h _ h2 (by rw [h5]; exact hz) (by rw [h5]; exact h4)] at h1
  have := mul_left_cancel₀ (mul_ne_zero (sign_ne d) (lam_pos hk).ne') h1
  linarith

/-- **The word of the second line before the first mark.** -/
theorem oword_small (hk : 0 < k) (hw : w.ordered) {X : ℝ} (hX : ∀ x ∈ w.marks, x ≠ 0 → X ≤ |x|) (s d : Side)
    {r : ℝ} (hr : 0 ≤ r) (hrX : r < X) :
    (oword k s w 0).cum d r = w.cum d 0 - d.sign * s.sign * (k / 2) := by
  rw [oword_eq]
  refine cum_const_near hk (stp_up w) (N5_2Fin.finite_marks w) (fun y hy hd hyX => ?_) hr hrX
  have h1 : w.heights k y = d.sign * lam k * (1 + w.cum d 0) := by
    rw [N14_1.heights_of_unmarked_cum hw k hy]
    cases d
    · simp only [Side.sign, neg_mul, one_mul] at hd hyX
      rw [ite_eq_left (by linarith), cum_small hX .left (abs_nonneg y) (by rwa [abs_of_neg (by linarith)])]
      simp only [Side.sign, neg_mul, one_mul]
    · simp only [Side.sign, one_mul] at hd hyX
      rw [ite_eq_right (by linarith), cum_small hX .right (abs_nonneg y) (by rwa [abs_of_pos hd])]
      simp only [Side.sign, one_mul]
  rw [h1, show hh k s = hh k s / lam k * lam k from
    (div_mul_cancel₀ _ (lam_pos hk).ne').symm, hh_div hk]
  linear_combination (s.sign * (k / 2) * lam k) * (N7_3Fin.sign_sq d)

theorem oword_flat (hk : 0 < k) (w : Word) (s d : Side) {r : ℝ} (hr : 0 ≤ r) :
    (oword k s (flat k w) 0).cum d r = w.cum d 0 - d.sign * s.sign * (k / 2) := by
  rw [cum_oword hk (flat_ordered k w) (flat_raywise hk w) s d hr, flat_cum hk w d le_rfl]

/-- The word of the second line for the constant word is legal. -/
theorem oword_flat_legal (hk : 0 < k) (hw : w.ready) (ho : (oword k s w 0).ready) :
    (oword k s (flat k w) 0).legal := by
  refine ⟨N5_2.word_ordered _ _ _ _, fun d r hr => ?_⟩
  obtain ⟨X, hX, hm⟩ := exists_small w
  rw [oword_flat hk w s d hr, ← oword_small hk hw.1 hm s d le_rfl hX]
  exact N8_1Fin.cum_of_ready ho d

/-- The data of a pair for the constant word. -/
theorem flat_st (hk : 0 < k) (h : St k s w 0) : St k s (flat k w) 0 :=
  ⟨N5_2.ready_of_legal (flat_legal hk h.rdy), flat_can hk w,
    ⟨∅, finite_empty, fun y _ h1 h2 => absurd (h1.trans h2) (by simp)⟩,
    N5_2.ready_of_legal (oword_flat_legal hk h.rdy h.out)⟩

/-! ### The word after a small cut -/

/-- Two marks, one at the origin. -/
theorem sum_two (x y z : ℝ) : ([(0, x), (y, z)].map fun m : ℝ × ℝ => if |m.1| ≤ 0 then m.2 else 0).sum =
    x + if y = 0 then z else 0 := by
  simp [abs_nonpos_iff]

/-- Three marks, one at the origin. -/
theorem sum_three (x y z y' z' : ℝ) :
    ([(0, x), (y, z), (y', z')].map fun m : ℝ × ℝ => if |m.1| ≤ 0 then m.2 else 0).sum =
      x + ((if y = 0 then z else 0) + if y' = 0 then z' else 0) := by
  simp [abs_nonpos_iff]

/-- The moved constant word, seen from a flank, is above the threshold at the origin. -/
theorem ew_ready {g : ℝ → ℝ} {T : ℝ} (hg : Continuous g) (hT : 0 ≤ T) {d : Side} {β a b : ℝ}
    (h1 : d.sign * β < 0) (h2 : -2 < d.sign * β + d.select a b) (h3 : ∀ σ : Side, -2 < σ.select a b)
    (σ : Side) : -2 < (ew d β (im g T (cw a b)) (fk d g T)).cum σ 0 := by
  have hA : fk .left g T ≤ 0 := InteractingSLE.WangWu.chartAL_nonpos hg hT
  have hB : 0 ≤ fk .right g T := InteractingSLE.WangWu.chartAR_nonneg hg hT
  have eA : -rightImg (fun s => -g s) (-0) T - g T = fk .left g T := by rw [neg_zero]; rfl
  have ha : -2 < a := h3 .left
  have hb : -2 < b := h3 .right
  have hL : (im g T (cw a b)).left = [(fk .left g T, a)] := by rw [← eA]; rfl
  have hR : (im g T (cw a b)).right = [(fk .right g T, b)] := rfl
  rw [N7_3Fin.cum_list]
  obtain ⟨A, hAd⟩ : ∃ A, fk .left g T = A := ⟨_, rfl⟩
  obtain ⟨B, hBd⟩ : ∃ B, fk .right g T = B := ⟨_, rfl⟩
  rw [hAd] at hA hL
  rw [hBd] at hB hR
  cases d
  · replace h1 : -1 * β < 0 := h1
    replace h2 : -2 < -1 * β + a := h2
    rw [hAd]
    cases σ
    · have e : (ew .left β (im g T (cw a b)) A).atSide .left = [(0, -β), (A - A, a)] := by
        show (0, -β) :: shM A (im g T (cw a b)).left = _
        rw [hL]; rfl
      rw [e, sum_two, ite_eq_left (sub_self A)]
      linarith
    · have e : (ew .left β (im g T (cw a b)) A).atSide .right = [(0, -2 + β), (-A, 2), (B - A, b)] := by
        show (0, -2 + β) :: (-A, 2) :: shM A (im g T (cw a b)).right = _
        rw [hR]; rfl
      rw [e, sum_three]
      by_cases h : A = 0
      · rw [ite_eq_left (by linarith : -A = 0)]
        split_ifs <;> linarith
      · have h' : A < 0 := lt_of_le_of_ne hA h
        rw [ite_eq_right (by linarith : ¬ -A = 0), ite_eq_right (by linarith : ¬ B - A = 0)]
        linarith
  · replace h1 : 1 * β < 0 := h1
    replace h2 : -2 < 1 * β + b := h2
    rw [hBd]
    cases σ
    · have e : (ew .right β (im g T (cw a b)) B).atSide .left = [(0, -2 - β), (-B, 2), (A - B, a)] := by
        show (0, -2 - β) :: (-B, 2) :: shM B (im g T (cw a b)).left = _
        rw [hL]; rfl
      rw [e, sum_three]
      by_cases h : B = 0
      · rw [ite_eq_left (by linarith : -B = 0)]
        split_ifs <;> linarith
      · have h' : 0 < B := lt_of_le_of_ne hB (Ne.symm h)
        rw [ite_eq_right (by linarith : ¬ -B = 0), ite_eq_right (by linarith : ¬ A - B = 0)]
        linarith
    · have e : (ew .right β (im g T (cw a b)) B).atSide .right = [(0, β), (B - B, b)] := by
        show (0, β) :: shM B (im g T (cw a b)).right = _
        rw [hR]; rfl
      rw [e, sum_two, ite_eq_left (sub_self B)]
      linarith

/-- **The word launched after a small cut is ready.** -/
theorem sw_ready (hk : 0 < k) {v : Word} (hv : v.ready) {X : ℝ} (hX : 0 < X)
    (hc : ∀ σ r, 0 ≤ r → r < X → v.cum σ r = v.cum σ 0) {d : Side} {c : ℝ} (h1 : d.sign * (c / lam k) < 0)
    (h2 : -2 < d.sign * (c / lam k) + v.cum d 0) {R : ℝ} (hR : 8 * R ≤ X) {a : Stage} {T : ℝ≥0}
    (hn : Near R a T) (ht : a.toDrive.transports v) : (sw k d c v a T).ready := by
  have hgc : Continuous a.toDrive.realDriver := contRD hn.gst
  unfold sw
  rw [reword_eq hn.gst.2.1 hn.gst.2.2 ht hn.lt, flk_eq]
  have ho := im_ordered (v := v) hgc T.coe_nonneg hv.1
  have hF := im_flank (v := v) hgc T.coe_nonneg hv.1 d
  rw [(wd_ew hk (d := d) c ho hF).2, N42_1Fin.ready_iff]
  refine ⟨ew_ordered ho hF, fun σ => ?_⟩
  rw [cum_near (v := v) (v' := cw (v.cum .left 0) (v.cum .right 0)) (X' := X / 8) hv.1 (cw_ordered _ _) hX
    (fun σ r h0 hr => by rw [cw_cum _ _ σ h0, select_cum, hc σ r h0 hr]) hn.right hn.left (by linarith) d _ σ 0
    le_rfl (by positivity)]
  exact ew_ready hgc T.coe_nonneg h1 (by rw [select_cum]; exact h2)
    (fun σ => by rw [select_cum]; exact N8_1Fin.cum_of_ready hv σ) σ

/-- Almost surely, the word launched at the exit from a small ball is ready. -/
theorem ae_sw_ready (hk : ordinary k) {v : Word} (hv : v.ready) {X : ℝ} (hX : 0 < X)
    (hm : ∀ x ∈ v.marks, x ≠ 0 → X ≤ |x|) {d : Side} {c : ℝ} (h1 : d.sign * (c / lam k) < 0)
    (h2 : -2 < d.sign * (c / lam k) + v.cum d 0) {R : ℝ} (h0 : 0 < R) (hR : 8 * R ≤ X) :
    ∀ᵐ a ∂stageLaw k v, (sw k d c v a (exT R a)).ready := by
  filter_upwards [ae_leaves hk hv fun x hx h => (by linarith : R < X).trans_le (hm x hx h),
    N7_2Fin.ae_facts hk hv] with a ha hf
  exact sw_ready hk.1 hv hX (fun σ r h h' => cum_small hm σ h h') h1 h2 hR (near_of h0 ha) hf.2.2.2.2.1

end IGBlueprint.Lib.N7_4Fin
