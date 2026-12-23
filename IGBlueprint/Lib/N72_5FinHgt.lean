import IGBlueprint.Lib.N72_5FinEdg
import IGBlueprint.Lib.N72_5FinBnd
import IGBlueprint.Lib.N69_4FinUseWrd

/-!
# Node 72.5, the walks: the heights on the real line

`Frm.real_pt`: a real point which the chart of a walk sends to a real point is a point of the diameter, or an end mark.
`Frm.hgt`, `Frm.mrk`: at the points of the diameter the boundary data of the candidate are the heights of the cover, and their marks are the marks.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ComplexConjugate NNReal Real Classical

namespace IGBlueprint.Lib.N72_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N72_2Fin.Fo IGBlueprint.Lib.N6_3Nest

variable {p : ConeProfile} {x : ℝ} {e : ℝ} {l : List ℂ} {M c : ℝ} {n : ℕ} {d : Candidate}

/-! ### The boundary data of a candidate for the pole -/

theorem bs_changes (he : d.e = pole) (K : ℝ) (v : Word) (y : ℝ) : y ∈ (bs d K v).changes ↔ y + d.x = 0 ∨ -(y + d.x)⁻¹ ∈ v.marks := by
  have e1 : bs d K v = (v.outerSteps K).moved d.x := by unfold bs Candidate.profile; rw [ite_eq_left he]
  have hb : ∀ z : ℝ, z ∈ v.breaks ↔ z ∈ v.marks := fun z => by
    rw [N7_1H.mem_marks]; unfold Word.breaks
    simp only [Finset.mem_insert, List.mem_toFinset, List.mem_map, List.mem_append]
    constructor
    · rintro (h | ⟨m, h | h, e⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨m, h, e⟩)
      · exact Or.inr (Or.inr ⟨m, h, e⟩)
    · rintro (h | ⟨m, h, e⟩ | ⟨m, h, e⟩)
      · exact Or.inl h
      · exact Or.inr ⟨m, Or.inl h, e⟩
      · exact Or.inr ⟨m, Or.inr h, e⟩
  rw [e1]
  show y ∈ (insert 0 (v.breaks.image fun x => -x⁻¹)).image (fun t => t - d.x) ↔ _
  rw [Finset.mem_image]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [sub_add_cancel]
    rcases Finset.mem_insert.1 hz with h | h
    · exact Or.inl h
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 h
      right; rw [inv_neg, inv_inv, neg_neg]; exact (hb w).1 hw
  · rintro (h | h)
    · exact ⟨0, Finset.mem_insert_self _ _, by linarith⟩
    · refine ⟨y + d.x, Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨_, (hb _).2 h, ?_⟩), by ring⟩
      rw [inv_neg, inv_inv, neg_neg]

theorem bs_value (he : d.e = pole) (K : ℝ) (v : Word) (y : ℝ) :
    (bs d K v).value y = -(v.heights K (-(y + d.x)⁻¹)) + if y + d.x < 0 then -(-π * chi (dual K)) else -π * chi (dual K) := by
  unfold bs Candidate.profile; rw [ite_eq_left he]; rfl

/-! ### The real points of the chart -/

/-- A real point which goes to a real point. -/
theorem Frm.real_pt (h : Frm p e l M c n) {y t : ℝ} (hy : y + x ≠ 0) (hf : fc (el e l n) x (realPt y) = realPt t) :
    ∃ s : ℝ, zt x y = s ∧ ee s = -(y + x)⁻¹ ∧ s ≠ 0 ∧ ((|s| < 1 ∧ t = -1 / (el e l n s).im) ∨ ∃ i : Side, -(y + x)⁻¹ = i.sign / 2) := by
  have hy0 : 0 ≤ (y : ℂ).im := by simp
  have hm := zt_mem (x := x) hy0
  have h0 := zt_ne (x := x) hy0
  have hb := h.slt.mem hm
  have hl0 : el e l n (zt x y) ≠ 0 := fun e1 => h0 (h.slt.inj hb (h.slt.mem ⟨le_rfl, by simp⟩) (by simp only [e1, h.slt.zero]))
  have hf1 : fc (el e l n) x (realPt y) = pt (-Complex.I / el e l n (zt x y)) := cv_ne hl0
  rw [hf1] at hf
  have hf2 : -Complex.I / el e l n (zt x y) = (t : ℂ) := OnePoint.coe_injective hf
  have hre : (el e l n (zt x y)).re = 0 := by
    have ht : (t : ℂ) ≠ 0 := by rw [← hf2]; exact div_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) hl0
    have h3 : el e l n (zt x y) = -Complex.I / t := by rw [← hf2]; field_simp
    rw [h3, Complex.div_ofReal_re]; simp
  have him : (zt x y).im = 0 := by
    by_contra hc
    exact absurd hre (h.slt.up _ hb (lt_of_le_of_ne hm.1 (Ne.symm hc))).ne
  have hs : zt x y = (((zt x y).re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him])
  set s := (zt x y).re with hsd
  have hs1 : |s| ≤ 1 := by have := hm.2; rwa [hs, Complex.norm_real] at this
  have hk := kE_mE (zt_half (x := x) hy0)
  have hyc : (y + x : ℂ) ≠ 0 := by exact_mod_cast hy
  have he : ee s = -(y + x)⁻¹ := by
    have h4 : kE (zt x y) = pt (-(y + x : ℂ)⁻¹) := hk.trans (N59_2Fin.exchange_of_ne hyc)
    have h5 : kE (zt x y) = pt (sE s) := by
      rw [hs]; unfold kE
      exact ite_eq_right fun h6 => by have := congrArg Complex.im h6; simp at this
    have h6 : sE s = -(y + x : ℂ)⁻¹ := OnePoint.coe_injective (h5.symm.trans h4)
    have h7 := congrArg Complex.re h6
    rw [sE_real] at h7
    rw [h7, show -(y + x : ℂ)⁻¹ = ((-(y + x)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
  have hs0 : s ≠ 0 := fun h1 => h0 (by rw [hs, h1]; simp)
  refine ⟨s, hs, he, hs0, ?_⟩
  rcases hs1.lt_or_eq with h1 | h1
  · left; refine ⟨h1, ?_⟩
    rw [hs] at hf2 hre hl0
    have h3 : el e l n s = ((el e l n s).im : ℂ) * Complex.I := Complex.ext (by simp [hre]) (by simp)
    have h4 : (el e l n s).im ≠ 0 := fun h5 => hl0 (by rw [h3, h5]; simp)
    have h5 : ((-1 / (el e l n s).im : ℝ) : ℂ) = t := by
      rw [← hf2]; conv_rhs => rw [h3]
      have : ((el e l n s).im : ℂ) ≠ 0 := by exact_mod_cast h4
      push_cast; field_simp
    exact_mod_cast h5.symm
  · right
    rcases (abs_eq zero_le_one).1 h1 with h2 | h2
    · exact ⟨.right, by rw [← he, h2]; norm_num [ee, Side.sign]⟩
    · exact ⟨.left, by rw [← he, h2]; norm_num [ee, Side.sign]⟩

/-! ### The angle -/

/-- The side, the angle on the circle and the branch of a point of the diameter. -/
theorem Frm.side_pt (h : Frm p e l M c n) {s : ℝ} (hs : |s| < 1) (h0 : s ≠ 0) :
    ∃ (i : Side) (a : ℝ) (j : ℤ), 0 < i.sign * s ∧ qq (Qm (ze e) l n) s ∈ i.ray ∧ a ∈ Ioo (0 : ℝ) fullTurn ∧ (el e l n s).im = a + fullTurn * j ∧
      j = i.select (-1) 0 ∧ chS (op p e l M c) (realPt (qq (Qm (ze e) l n) s)) = cpt a := by
  have hsR := hs.trans (one_lt_rn n)
  have hz0 : |(0 : ℝ)| < 1 / rn n := by rw [abs_zero]; exact h.sym.pos
  have q0 : qq (Qm (ze e) l n) 0 = 0 := by unfold qq; rw [Complex.ofReal_zero, h.sym.zero]; rfl
  have hc : ∀ (a : ℝ) (j : ℤ), (el e l n s).im = a + fullTurn * j → chS (op p e l M c) (realPt (qq (Qm (ze e) l n) s)) = cpt a := fun a j hj => by
    show chS _ (pt ((qq (Qm (ze e) l n) s : ℝ) : ℂ)) = pt (cis a)
    rw [← val_real h hs, chS_pt, ← exp_el_f h (mem_ball_zero_iff.2 (by rw [Complex.norm_real]; exact hsR))]
    have h3 : el e l n s = ((el e l n s).im : ℂ) * Complex.I := Complex.ext (by simp [(el_real h hs).1]) (by simp)
    rw [h3, hj]
    congr 1
    unfold cis fullTurn
    push_cast
    rw [show ((a : ℂ) + 2 * π * j) * Complex.I = a * Complex.I + j * (2 * π * Complex.I) by ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rcases lt_or_gt_of_ne h0 with h1 | h1
  · have h2 := el_neg h hs h1
    have h3 : (el e l n s).im = ((el e l n s).im + 2 * π) + fullTurn * ((-1 : ℤ) : ℝ) := by unfold fullTurn; push_cast; ring
    refine ⟨.left, _, -1, by show 0 < (-1 : ℝ) * s; linarith, ?_, ?_, h3, rfl, hc _ _ h3⟩
    · have := h.sym.strictMono hsR hz0 h1
      have h5 : qq (Qm (ze e) l n) s < 0 := by rw [← q0]; exact this
      show 0 < (-1 : ℝ) * _; linarith
    · unfold fullTurn; constructor <;> linarith [h2.1, h2.2]
  · have h2 := el_pos h hs h1
    have h3 : (el e l n s).im = (el e l n s).im + fullTurn * ((0 : ℤ) : ℝ) := by push_cast; ring
    refine ⟨.right, _, 0, by show 0 < (1 : ℝ) * s; linarith, ?_, h2, h3, rfl, hc _ _ h3⟩
    have := h.sym.strictMono hz0 hsR h1
    have h5 : 0 < qq (Qm (ze e) l n) s := by rw [← q0]; exact this
    show 0 < (1 : ℝ) * _; linarith

/-- A site of the word of the disc is a mark. -/
theorem site_mark (h : Frm p e l M c n) {i : Side} {q : ℝ} (hq : q ∈ i.ray) : q ∈ (op p e l M c).word.sites i ↔ q ∈ (op p e l M c).word.marks := by
  rw [marks_side]
  constructor
  · rintro ⟨b, hb⟩; exact Or.inr ⟨i, b, hb⟩
  · have hw := (tie_legal h.good h.low h.tie).1
    rintro (h1 | ⟨i', b, hb⟩)
    · exfalso; rw [h1] at hq; have h2 : 0 < i.sign * (0 : ℝ) := hq; simp at h2
    · have h2 := ((N8_4Fin.ordered_iff _).1 hw i').2 _ hb
      by_cases hi : i' = i
      · rw [← hi]; exact ⟨b, hb⟩
      · exfalso
        cases i <;> cases i'
        · exact hi rfl
        · have h3 : 0 < (-1 : ℝ) * q := hq; have h4 : 0 ≤ (1 : ℝ) * q := h2; linarith
        · have h3 : 0 < (1 : ℝ) * q := hq; have h4 : 0 ≤ (-1 : ℝ) * q := h2; linarith
        · exact hi rfl

theorem lap_im {t φ : ℝ} (ht : t = -1 / φ) (hφ : φ ≠ 0) : fullTurn * coverLap t = φ := by
  have := Real.pi_pos
  unfold coverLap fullTurn; rw [ht]; field_simp

/-- A mark of the cover lies over a mark of the circle. -/
theorem mark_cover (hg : p.good) {t φ a : ℝ} {j : ℤ} (ht : t = -1 / φ) (ha : a ∈ Ioo (0 : ℝ) fullTurn) (hφ : φ = a + fullTurn * j) (h0 : φ ≠ 0) :
    p.realMark t ↔ N72_2Fin.circleMark p a := by
  have hF : (0 : ℝ) < fullTurn := by unfold fullTurn; positivity
  have h1 := lap_im ht h0
  have hco : coverLap t = φ / fullTurn := by rw [← h1]; field_simp
  constructor
  · rintro (h2 | ⟨m, b, hb, h2⟩)
    · exfalso; rw [ht] at h2; exact (div_ne_zero (by norm_num) h0) h2
    · have hbI : b ∈ Icc 0 fullTurn := by
        obtain ⟨-, g1, g2, g3, g4, -⟩ := hg
        rcases hb with rfl | rfl | hb | hb
        · exact ⟨le_rfl, hF.le⟩
        · exact ⟨g1.le, g2.le⟩
        · obtain ⟨r, hr⟩ := hb
          have h5 := ((N8_4Fin.ordered_iff _).1 g3 .right).2 _ hr
          have h6 : 0 ≤ (1 : ℝ) * b := h5
          exact ⟨by linarith, (g4 .right b ⟨r, hr⟩).2.1.le⟩
        · obtain ⟨r, hr⟩ := hb
          have h5 := ((N8_4Fin.ordered_iff _).1 g3 .left).2 _ hr
          have h6 : 0 ≤ (-1 : ℝ) * (b - fullTurn) := h5
          exact ⟨by linarith [(g4 .left _ ⟨r, hr⟩).1], by linarith⟩
      have h3 : a + fullTurn * j = fullTurn * m + b := by
        rw [← hφ, ← h1, h2]; field_simp
      have h4 : m = j := by
        have h5 : (m : ℝ) < j + 1 := by nlinarith [ha.1, ha.2, hbI.1, hbI.2]
        have h6 : (j : ℝ) < m + 1 := by nlinarith [ha.1, ha.2, hbI.1, hbI.2]
        have h7 : m < j + 1 := by exact_mod_cast h5
        have h8 : j < m + 1 := by exact_mod_cast h6
        omega
      have h5 : b = a := by rw [h4] at h3; linarith
      rw [h5] at hb
      rcases hb with hb | hb
      · exact absurd hb ha.1.ne'
      · exact hb
  · intro h2
    refine Or.inr ⟨j, a, Or.inr h2, ?_⟩
    rw [hco, hφ]; field_simp; ring

/-- The height of the cover at a point over the angle `a`. -/
theorem cover_val {t φ a : ℝ} {j : ℤ} (ht : t = -1 / φ) (ha : a ∈ Ioo (0 : ℝ) fullTurn) (hφ : φ = a + fullTurn * j) (h0 : φ ≠ 0) :
    p.coverHeight t = -lam (dual p.K) - p.clockwiseSum a * lam p.K - j * p.r - chi (dual p.K) * (π / 2 - 2 * (t : ℂ).arg) := by
  have hF : (0 : ℝ) < fullTurn := by unfold fullTurn; positivity
  have h1 : ⌊φ / fullTurn⌋ = j := by
    rw [hφ, add_div, mul_div_cancel_left₀ _ hF.ne', Int.floor_add_intCast, Int.floor_eq_zero_iff.2 ⟨div_nonneg ha.1.le hF.le, (div_lt_one hF).2 ha.2⟩, zero_add]
  unfold ConeProfile.coverHeight
  simp only [lap_im ht h0, h1]
  rw [show φ - fullTurn * j = a by rw [hφ]; ring]

/-- **The heights and the marks of the walk.** -/
theorem Frm.hgt (h : Frm p e l M c n) (he : d.e = pole) {y t : ℝ} (hf : fc (el e l n) d.x (realPt y) = realPt t) :
    (p.realMark t → y ∈ (bs d p.K (vw p e l M c n)).changes) ∧
    (y ∉ (bs d p.K (vw p e l M c n)).changes → ‖zt d.x y‖ < 1 ∧ (bs d p.K (vw p e l M c n)).value y = p.coverHeight t) := by
  have hK : 4 < p.K := h.good.1
  have hK0 : 0 < p.K := by linarith
  by_cases h0 : y + d.x = 0
  · have h1 := (bs_changes he p.K (vw p e l M c n) y).2 (Or.inl h0)
    exact ⟨fun _ => h1, fun h2 => absurd h1 h2⟩
  obtain ⟨s, hs, hes, hs0, h2 | ⟨i, h2⟩⟩ := h.real_pt h0 hf
  swap
  · have h1 := (bs_changes he p.K (vw p e l M c n) y).2 (Or.inr (by rw [h2]; exact end_mark i))
    exact ⟨fun _ => h1, fun h2 => absurd h1 h2⟩
  obtain ⟨h1, ht⟩ := h2
  obtain ⟨i, a, j, g1, g2, g3, g4, g5, g6⟩ := h.side_pt h1 hs0
  have hleg := tie_legal h.good h.low h.tie
  have hφ : (el e l n s).im ≠ 0 := by
    rcases lt_or_gt_of_ne hs0 with h3 | h3
    · exact (el_neg h h1 h3).2.ne
    · exact (el_pos h h1 h3).1.ne'
  obtain ⟨m1, m2⟩ := (frm_good h.good h.low h.tie).marks i _ g2 a g3 g6
  have hsI : s ∈ Ioo (-1 : ℝ) 1 := abs_lt.1 h1
  have hch : y ∈ (bs d p.K (vw p e l M c n)).changes ↔ N72_2Fin.circleMark p a := by
    rw [bs_changes he, or_iff_right h0, ← hes, cut_marks (one_lt_rn n) h.sym hleg.1 hsI, ← site_mark h g2]; exact m1
  refine ⟨fun h3 => hch.2 ((mark_cover h.good ht g3 g4 hφ).1 h3), fun h3 => ?_⟩
  have h4 : ¬N72_2Fin.circleMark p a := fun h5 => h3 (hch.2 h5)
  refine ⟨by rw [hs, Complex.norm_real]; exact h1, ?_⟩
  have h5 : qq (Qm (ze e) l n) s ∉ (op p e l M c).word.marks := fun h6 => h4 (m1.1 ((site_mark h g2).2 h6))
  have h6 := cut_heights (one_lt_rn n) h.sym hleg.1 p.K hsI h5
  have h7 : 0 < i.sign * qq (Qm (ze e) l n) s := g2
  have h8 := N7_3Fin.heights_cum (k := p.K) hleg.1 i h7 fun m hm e1 => h5 (marks_side.2 (Or.inr ⟨i, m.2, by rw [← e1]; exact hm⟩))
  have h9 : (op p e l M c).word.cum i (i.sign * qq (Qm (ze e) l n) s) = N72_2Fin.sideSum p i a := by
    rw [← m2 h4]; congr 1
    rw [← abs_side h7.le]
  rw [bs_value he, ← hes, ← h6, h8, h9, cover_val ht g3 g4 hφ]
  obtain ⟨-, k1, k2, -⟩ := N69_4Use.consts hK
  have k3 : p.r = lam p.K * (p.c + 2) := by
    have := N17_1Fin.lam_pos hK0
    unfold ConeProfile.c; field_simp; ring
  have hpos : (y + d.x < 0) ↔ 0 < s := by
    have h10 : 0 < 1 + s ^ 2 := by positivity
    have h11 : s / (1 + s ^ 2) = -(y + d.x)⁻¹ := hes
    constructor
    · intro h12
      have : 0 < s / (1 + s ^ 2) := by rw [h11, neg_pos]; exact inv_lt_zero.2 h12
      exact (div_pos_iff_of_pos_right h10).1 this
    · intro h12
      have : 0 < s / (1 + s ^ 2) := div_pos h12 h10
      rw [h11, neg_pos] at this; exact inv_lt_zero.1 this
  cases i
  · have hs1 : s < 0 := by have : 0 < (-1 : ℝ) * s := g1; linarith
    have ht1 : 0 < t := by rw [ht]; exact div_pos_of_neg_of_neg (by norm_num) (el_neg h h1 hs1).2
    rw [ite_eq_right (fun h => absurd (hpos.1 h) hs1.le.not_gt), Complex.arg_ofReal_of_nonneg ht1.le, g5, k3]
    show -((-1 : ℝ) * lam p.K * (1 + (p.c - p.clockwiseSum a))) + -π * chi (dual p.K) = -lam (dual p.K) - p.clockwiseSum a * lam p.K - ((-1 : ℤ) : ℝ) * _ - _
    push_cast
    linear_combination -k1 - (1 / 2) * k2
  · have hs1 : 0 < s := by have : 0 < (1 : ℝ) * s := g1; linarith
    have ht1 : t < 0 := by rw [ht]; exact div_neg_of_neg_of_pos (by norm_num) (el_pos h h1 hs1).1
    rw [ite_eq_left (hpos.2 hs1), Complex.arg_ofReal_of_neg ht1, g5]
    show -((1 : ℝ) * lam p.K * (1 + p.clockwiseSum a)) + -(-π * chi (dual p.K)) = -lam (dual p.K) - p.clockwiseSum a * lam p.K - ((0 : ℤ) : ℝ) * _ - _
    push_cast
    linear_combination -k1 - (1 / 2) * k2

end IGBlueprint.Lib.N72_5Fin
