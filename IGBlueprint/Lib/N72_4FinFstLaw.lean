import IGBlueprint.Lib.N72_4FinMrgPts

/-!
# Node 72.4, part 5: the law of the field of the pocket

The first line `c` (seen from its root) and a point `r > 0` which it does not visit. Let `q` be the pocket on the right of `c` over `r`, in a coordinate where `r` is the
image of `ρ`. `qch`, `qar`: its chart, read from the base point `ρ`. The field is turned by `b`. `frd_law`: if the heights over the base are those of the second line (`-lam` near `r` on the
left, `lam` on the right) and `lam - b`, the height of the bank of `c`, further on the left, and the jump is seen at `-1`, then the field has the law of the word `Word.one .left (-1) (b/lam-2)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_4Fin.Mg

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_2Fin

variable {k b r μ ρ : ℝ} {q : Pocket} {c : Curve} {w : Word}

/-- The chart of the pocket, read from the base point `ρ`. -/
def qch (q : Pocket) (ρ : ℝ) (z : ℂ) : ℂ := localCoord q.chart (z + (ρ : ℂ))
def qar (q : Pocket) (ρ : ℝ) (z : ℂ) : ℝ := q.arg (z + (ρ : ℂ))

/-- The field of the pocket, turned by `b`. -/
def frd (k : ℝ) (q : Pocket) (ρ b : ℝ) (h : HField) : HField := coordField hWin (qch q ρ) (qar q ρ) (chi k) (shift h (-b))

/-- The chord word. -/
def one1 (h : ℝ) : Word := .one .left (-1) h

theorem one1_left {h s : ℝ} : (one1 h).cum .left s = if 1 ≤ s then h else 0 := by
  rw [N14_1.cum_list']; simp [one1, Word.one, Word.atSide, Side.select]

theorem one1_right {h s : ℝ} : (one1 h).cum .right s = 0 := by
  rw [N14_1.cum_list']; simp [one1, Word.one, Word.atSide, Side.select]

theorem one1_legal {h : ℝ} (hh : -2 < h) : (one1 h).legal := by
  refine ⟨⟨fun i j _ => ?_, fun i => ?_, fun i => i.elim0, fun i => i.elim0⟩, fun s x _ => ?_⟩
  · rw [Subsingleton.elim (α := Fin 1) i j]
  · have : (one1 h).xL i = -1 := by rw [Subsingleton.elim (α := Fin 1) i 0]; rfl
    rw [this]; norm_num
  cases s
  · rw [one1_left]; split_ifs <;> linarith
  · rw [one1_right]; norm_num

/-- **What the word of the first line says about the heights** on the right of the root: a jump at `μ`, the second root at `r`. -/
structure Dat (k b r μ : ℝ) (w : Word) : Prop where
  legal : w.legal
  mu : 0 < μ
  lt : μ < r
  hgt : ∀ z, 0 < z → z ≠ μ → z ≠ r → w.heights k z = if z < μ then lam k else if z < r then b - lam k else b + lam k

/-- The pocket sees the jump at `-1`, from its base point. -/
structure Sees (r μ : ℝ) (c : Curve) (q : Pocket) (ρ : ℝ) : Prop where
  pock : q.ofChord c
  side : q.side = .right
  one : 1 ≤ ρ
  root : q.atReal ρ = r
  far : ∀ z, 0 < z → z < ρ - 1 → q.atReal z < μ
  near : ∀ z, ρ - 1 < z → z < ρ → μ < q.atReal z

theorem Sees.ray (h : Sees r μ c q ρ) {z : ℝ} (hz : 0 < z) : z ∈ q.side.ray := by rw [h.side]; show 0 < (1:ℝ) * z; linarith

theorem Sees.pos (h : Sees r μ c q ρ) {z : ℝ} (hz : 0 < z) : 0 < q.atReal z := by
  obtain ⟨y, hy, he⟩ := h.pock.2.2.2.2.2.1 (base_atReal h.pock (h.ray hz))
  have h1 : y = q.atReal z := by exact_mod_cast OnePoint.coe_injective he
  rw [h1, h.side] at hy
  have h2 : 0 < (1:ℝ) * q.atReal z := hy
  linarith

theorem pst_pos (h : Sees r μ c q ρ) {z : ℝ} (hz : 0 < z) : (pst h.pock w k).value z = w.heights k (q.atReal z) := ite_eq_left (h.ray hz)

theorem pst_neg (h : Sees r μ c q ρ) {z : ℝ} (hz : z ≤ 0) : (pst h.pock w k).value z = lam k := by
  refine (ite_eq_right fun h1 => ?_).trans ?_
  · rw [h.side] at h1; have h2 : 0 < (1:ℝ) * z := h1; linarith
  · rw [h.side]; exact one_mul _

/-- The law of a field with boundary data, seen from a point. -/
theorem steps_law {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (hk : 0 < k) {d : Steps} (hd : d.valid) {X : Ω → HField}
    (hG : InteractingSLE.IsGFFWithBoundaryData P X d.value (d.changes : Set ℝ)) (x φ : ℝ) :
    P.map (fun ω => N62_6Fin.mvf k x φ (X ω)) = (d.word k x φ).field k := by
  have h1 := InteractingSLE.Exist.isGFFWithBoundaryData_flowField hk hd x φ hG
  have e : (fun ω => InteractingSLE.Exist.flowField x (φ * QuantumZipper.chiC k) (X ω)) = fun ω => N62_6Fin.mvf k x φ (X ω) := by
    funext ω
    exact (N27_4Fin.translate_eq (InteractingSLE.Exist.isTranslateAddConst_flowField x _ (X ω))).symm
  rw [e] at h1
  refine N14_1.map_eq_word_field_of_boundary h1 k (d.word k x φ) ?_ fun y _ => heights_flow _ _ _ _ _
  intro y hy
  have h2 : y ∈ insert (0 : ℝ) (range (d.word k x φ).xL ∪ range (d.word k x φ).xR) := hy
  show y ∈ insert (0 : ℝ) (range _ ∪ range _)
  rcases h2 with h2 | ⟨i, hi⟩ | ⟨i, hi⟩
  · exact Or.inl h2
  · refine Or.inr (Or.inl ⟨Fin.cast (N5_2.word_left_length _ _ _ _) i, ?_⟩)
    rw [← hi]; exact (congrFun (N5_2.word_xL d k x φ) i).symm
  · refine Or.inr (Or.inr ⟨Fin.cast (N5_2.word_right_length _ _ _ _) i, ?_⟩)
    rw [← hi]; exact (congrFun (N5_2.word_xR d k x φ) i).symm

/-- The sums of the word of the pocket. -/
theorem sees_cum (hk : flowing k) (hD : Dat k b r μ w) (h : Sees r μ c q ρ) (s : Side) {x : ℝ} (hx : 0 ≤ x) :
    ((pst h.pock w k).word k ρ (-b / chi k)).cum s x = (one1 (b / lam k - 2)).cum s x := by
  have hl := N9_5Fin.lam_pos hk.1
  have hχ : chi k ≠ 0 := (InteractingSLE.Sec4.chiC_pos hk.1 hk.2).ne'
  have e1 := cum_out hk.1 (pst_valid h.pock w k) ρ (-b / chi k) s hx
  rw [div_mul_cancel₀ _ hχ] at e1
  have hm := atReal_mono h.pock
  have hρ : 0 < ρ := by linarith [h.one]
  have v1 : ∀ z, 0 < z → z < ρ - 1 → (pst h.pock w k).value z = lam k := fun z h0 h1 => by
    have h2 := h.far z h0 h1
    rw [pst_pos h h0, hD.hgt _ (h.pos h0) h2.ne (h2.trans hD.lt).ne, ite_eq_left h2]
  have v2 : ∀ z, ρ - 1 < z → z < ρ → (pst h.pock w k).value z = b - lam k := fun z h0 h1 => by
    have h3 : 0 < z := by linarith [h.one]
    have h2 := h.near z h0 h1
    have h4 : q.atReal z < r := h.root ▸ hm (h.ray h3) (h.ray hρ) h1
    rw [pst_pos h h3, hD.hgt _ (h.pos h3) h2.ne' h4.ne, ite_eq_right h2.not_gt, ite_eq_left h4]
  have v3 : ∀ z, ρ < z → (pst h.pock w k).value z = b + lam k := fun z h1 => by
    have h3 : 0 < z := hρ.trans h1
    have h4 : r < q.atReal z := h.root ▸ hm (h.ray hρ) (h.ray h3) h1
    rw [pst_pos h h3, hD.hgt _ (h.pos h3) (hD.lt.trans h4).ne' h4.ne', ite_eq_right (hD.lt.trans h4).not_gt, ite_eq_right h4.not_gt]
  have v4 : ∀ z, z < ρ - 1 → (pst h.pock w k).value z = lam k := fun z h1 => by
    rcases le_or_gt z 0 with h0 | h0
    · exact pst_neg h h0
    · exact v1 z h0 h1
  have fin : ∀ {a y : ℝ}, s.sign * lam k * (1 + a) = s.sign * lam k * (1 + y) → a = y := fun h => by
    have h3 : s.sign * lam k ≠ 0 := mul_ne_zero (by cases s <;> simp [Side.sign]) hl.ne'
    exact add_left_cancel (mul_left_cancel₀ h3 h)
  refine fin (e1.trans ?_)
  cases s
  · rw [one1_left]
    show outL _ .left (-1 * x + ρ) + -b = -1 * lam k * _
    split_ifs with h1
    · rw [outL_l (a := lam k)]
      · field_simp; ring
      · filter_upwards [self_mem_nhdsWithin] with z hz
        have : z < -1 * x + ρ := hz
        exact v4 z (by linarith)
    · rw [outL_l (a := b - lam k)]
      · ring
      · filter_upwards [Ioo_mem_nhdsLT (show ρ - 1 < -1 * x + ρ by linarith)] with z hz
        exact v2 z hz.1 (by linarith [hz.2])
  · rw [one1_right]
    show outL _ .right (1 * x + ρ) + -b = 1 * lam k * _
    rw [outL_r (a := b + lam k)]
    · ring
    · filter_upwards [self_mem_nhdsWithin] with z hz
      have : 1 * x + ρ < z := hz
      exact v3 z (by linarith)

/-- The turned field of the pocket, seen from the base point. -/
theorem frd_mvf (hk : flowing k) (hq : q.ofChord c) (h : HField) : frd k q ρ b h = N62_6Fin.mvf k ρ (-b / chi k) (q.inPocket k h) := by
  have hχ : chi k ≠ 0 := (InteractingSLE.Sec4.chiC_pos hk.1 hk.2).ne'
  obtain ⟨f1, f2, f3, -, f5⟩ := N4_5J.pocket_facts hq
  have hm : MapsTo (fun z : ℂ => z + (ρ : ℂ)) (points hWin) (points hWin) := shift_mapsTo ρ
  have hi : InjOn (fun z : ℂ => z + (ρ : ℂ)) (points hWin) := fun _ _ _ _ h => add_right_cancel h
  have hd : DifferentiableOn ℂ (fun z : ℂ => z + (ρ : ℂ)) (points hWin) := by fun_prop
  unfold frd N62_6Fin.mvf Pocket.inPocket coordField
  rw [div_mul_cancel₀ _ hχ]
  refine Eq.trans ?_ (N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) (W := hWin) (a := fun z => -chi k * q.arg z) (b := fun _ => -b) f1 f3 f2
    (continuousOn_const.mul f5) hd hi hm continuousOn_const h).symm
  have h1 := N21_2.pullAdd_shift_window (U := hWin) (V := hWin) (f := qch q ρ) (b := fun z => -chi k * qar q ρ z)
    (f1.comp hd hm) (f3.comp hi hm) (f2.comp hm) (continuousOn_const.mul (f5.comp hd.continuousOn hm)) h (-b)
  refine h1.trans ?_
  have h2 := N21_2Fin.pullAdd_shift (V := hWin) (U := hWin) (f := qch q ρ) (f1.comp hd hm) (f3.comp hi hm) (f2.comp hm)
    (g := fun z => -chi k * qar q ρ z) (g' := fun z => -chi k * qar q ρ z + -b) (continuousOn_const.mul (f5.comp hd.continuousOn hm)) 0 b (fun z _ => by ring) h
  rw [N25_2Pin.shift_zero, zero_sub] at h2
  rw [← h2]; rfl

/-- **The law of the field of the pocket.** -/
theorem frd_law (hk : flowing k) (hb : 0 < b) (hD : Dat k b r μ w) (h : Sees r μ c q ρ) {P : Measure HField} [IsProbabilityMeasure P]
    (hG : InteractingSLE.IsGFFWithBoundaryData P (q.inPocket k) (q.pocketHeights w k) (q.changes w)) :
    P.map (frd k q ρ b) = (one1 (b / lam k - 2)).field k := by
  have hl := N9_5Fin.lam_pos hk.1
  have hh : -2 < b / lam k - 2 := by linarith [div_pos hb hl]
  have e0 : ((pst h.pock w k).changes : Set ℝ) = q.changes w := (N4_5J.changes_finite h.pock w).coe_toFinset
  have h1 := steps_law hk.1 (pst_valid h.pock w k) (P := P) (X := q.inPocket k) (by rw [e0]; exact hG) ρ (-b / chi k)
  have e : frd k q ρ b = fun h' => N62_6Fin.mvf k ρ (-b / chi k) (q.inPocket k h') := funext fun h' => frd_mvf hk h.pock h'
  rw [e, h1]
  have hv := N5_2.word_ordered (pst h.pock w k) k ρ (-b / chi k)
  have hc := fun s x hx => sees_cum hk hD h s (x := x) hx
  have hv' : ((pst h.pock w k).word k ρ (-b / chi k)).legal := ⟨hv, fun s x hx => by rw [hc s x hx]; exact (one1_legal hh).2 s x hx⟩
  have h2 := N27_4Fin.paired_eq_of_cum ⟨hk.1, hk.2.le⟩ hv' (one1_legal hh) hc
  rw [← N37_3.paired_snd hk.1 hv, h2, N37_3.paired_snd hk.1 (one1_legal hh).1]

end IGBlueprint.Lib.N72_4Fin.Mg
