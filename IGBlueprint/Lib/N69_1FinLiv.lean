import IGBlueprint.Lib.N69_1FinHld

/-!
# Node 69.1: a held angle in a gap lives for ever

`turn_legal`: the word of the first strand is legal. `live_ae`: so the strand of a strict angle in the field of a gap runs for all times. `held_law`: there is a
measurable curve which is almost surely the path `wayG` of the angle, in the field of a gap of the plane.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_4Fin
open IGBlueprint.Lib.N42_3Fin (hK_dual outer_valid)
open IGBlueprint.Lib.N42_1Fin (turnW)
open IGBlueprint.Lib.N48_4Fin (sgn)

variable {K k : ℝ}

theorem turn_legal (hk : flowing k) {θ : ℝ} (hθ : θ ∈ strictAngles) : (turnW k ((gapHeights k).word k 0 0) θ).legal := by
  have hl : 0 < lam k := InteractingSLE.Sec4.sleLambda_pos hk.1
  have hc : 0 < chi k := N27_5Fin.chi_pos hk
  have e2 : π * chi k = (2 - k / 2) * lam k := N16_1Fin.pi_chi hk.1
  have e4 : lp k = lam k * k / 4 := N7_4Fin.lp_eq hk.1
  have h1 : ∀ x < 0, (gapHeights k).value x = lp k - π * chi k := fun x hx => by
    show (if x < 0 then lp k else -lp k) - π * chi k = _
    rw [ite_eq_left hx]
  have h2 : ∀ x > 0, (gapHeights k).value x = -lp k - π * chi k := fun x hx => by
    show (if x < 0 then lp k else -lp k) - π * chi k = _
    rw [ite_eq_right (not_lt.2 (le_of_lt hx))]
  have hw := word_two (k := k) h1 h2
  set w := (gapHeights k).word k 0 0
  have ho : (turnW k w θ).ordered := N42_1Fin.turnW_ordered (N5_2.word_ordered _ k 0 0) θ
  have hm : ∀ x : ℝ, x ≠ 0 → x ∉ (turnW k w θ).marks := fun x hx h => by
    rw [N42_1Fin.turnW_marks, N7_1H.mem_marks, hw] at h
    simp [Word.adjacent] at h
    exact h.elim hx fun h => hx h.symm
  have key : ∀ (s : Side) (r : ℝ), 0 < r → -2 < (turnW k w θ).cum s r := fun s r hr => by
    have hs := N7_3Fin.sign_sq s
    have hx : s.sign * r ∈ s.ray := by show 0 < s.sign * (s.sign * r); rw [← mul_assoc, hs, one_mul]; exact hr
    have hx0 : s.sign * r ≠ 0 := fun h => by have : 0 < s.sign * (s.sign * r) := hx; rw [h, mul_zero] at this; exact lt_irrefl _ this
    have ha : |s.sign * r| = r := by cases s <;> simp [Side.sign, abs_of_pos hr]
    have h3 := N42_1Fin.cum_heights hk.1 ho hx (hm _ hx0)
    rw [ha] at h3
    rw [h3, N42_1Fin.turnW_heights hk.1 _ _ hx0, hw]
    cases s
    · have : (Side.left).sign * r < 0 := by show (-1 : ℝ) * r < 0; linarith
      rw [(adj_heights k _ _ _).1 this]
      show -2 < -1 + (-1 : ℝ) * (-(lam k * (1 + (-(lp k - π * chi k) / lam k - 1))) + θ * chi k) / lam k
      have h5 : θ * chi k < 3 * π / 2 * chi k := mul_lt_mul_of_pos_right hθ.2 hc
      have h6 : -(lam k * (1 + (-(lp k - π * chi k) / lam k - 1))) = lp k - π * chi k := by field_simp; ring
      rw [h6, ← sub_neg_eq_add, neg_one_mul, neg_div, sub_neg_eq_add]
      have h7 : (lp k - π * chi k + θ * chi k) / lam k < 1 := by
        rw [div_lt_one hl]; nlinarith
      linarith
    · have : 0 < (Side.right).sign * r := by show 0 < (1 : ℝ) * r; linarith
      rw [(adj_heights k _ _ _).2 this]
      show -2 < -1 + (1 : ℝ) * (lam k * (1 + ((-lp k - π * chi k) / lam k - 1)) + θ * chi k) / lam k
      have h5 : π / 2 * chi k < θ * chi k := mul_lt_mul_of_pos_right hθ.1 hc
      have h6 : lam k * (1 + ((-lp k - π * chi k) / lam k - 1)) = -lp k - π * chi k := by field_simp; ring
      rw [h6, one_mul]
      have h7 : -1 < (-lp k - π * chi k + θ * chi k) / lam k := by
        rw [lt_div_iff₀ hl]; nlinarith
      linarith
  refine ⟨ho, fun s r hr => ?_⟩
  obtain ⟨r', h3, h4⟩ := ((N42_1Fin.cum_right (turnW k w θ) s r).and self_mem_nhdsWithin).exists
  rw [← h3]; exact key s r' (hr.trans_lt h4)

theorem live_ae (hk : flowing k) {θ : ℝ} (hθ : θ ∈ strictAngles) : ∀ᵐ g ∂(gapHeights k).law,
    (gst k g).runs k θ ∧ ((gst k g).strand k θ).life = ⊤ := by
  have hb := N40_4Fin.heights_valid k
  have hL := turn_legal hk hθ
  have h1 : (gapHeights k).law.map (fun h : HField => pullAdd hWin (fun z => z + ((0 : ℝ) : ℂ)) (fun _ => 0) h) = ((gapHeights k).word k 0 0).field k := by
    simp only [N42_1Fin.pullAdd_zero]
    rw [Measure.map_id', N42_1Fin.field_word hk.1 hb]
  have hY : Measurable fun h : HField => pullAdd hWin (fun z => z + ((0 : ℝ) : ℂ)) (fun _ => 0) h := by
    simp only [N42_1Fin.pullAdd_zero]; exact measurable_id
  have := N42_1Fin.prob_law hk hb
  have h2 := N42_1Fin.map_turn hk.1 hY h1 θ
  have h3 := N40_1Fin.ae_sample hk (N5_2.ready_of_legal hL) (p := fun a => a.life = ⊤)
    ((N7_2Fin.ae_facts ⟨hk.1, hk.2.le⟩ (N5_2.ready_of_legal hL)).mono fun a h => h.2.2.2.2.2 hL)
  rw [← h2] at h3
  have h4 := ae_of_ae_map ((meas_shift _).comp hY).aemeasurable h3
  have e : ∀ g : HField, (gst k g).turn k θ = turnW k ((gapHeights k).word k 0 0) θ := fun g => by
    rw [N42_1Fin.turn_eq]; congr 1; exact sub_zero θ
  filter_upwards [h4] with g hg
  refine ⟨⟨rfl, by rw [e]; exact N5_2.ready_of_legal hL⟩, ?_⟩
  unfold SwitchState.strand
  rw [e]; exact hg

/-- **The path of the field of a gap.** -/
theorem held_law (hK : 4 < K) {θ : ℝ} (hθ : θ ∈ strictAngles) : ∃ G : HField → Curve, Measurable G ∧ ∀ᵐ g ∂(gapHeights (dual K)).law,
    (∀ T : OwnTest, ((gst (dual K) g).run (dual K) [(θ, T)]).past.finish = pole → ((gst (dual K) g).run (dual K) [(θ, T)]).past = G g) ∧
      (∀ D F, wayG D K F (held θ) (sgn K g) = G g) ∧ (G g).finish = pole ∧ (G g).start = pt 0 ∧ (G g).Simple ∧ (G g).trace ⊆ closure half := by
  have hk := hK_dual hK
  obtain ⟨G, hG, h⟩ := held_ae hK hθ
  refine ⟨G, hG, ?_⟩
  filter_upwards [h, live_ae hk hθ, state_ok hk (ps := fun _ => (θ, fun _ _ => ⊤)) fun _ => ⟨N40_1Fin.valid_const ⊤, hθ⟩] with g a1 ⟨a2, a3⟩ a4
  have h1 : N42_1Fin.StrandOK (dual K) ((gst (dual K) g).turn (dual K) θ) ((gst (dual K) g).strand (dual K) θ) := ((a4 0 rfl).2 a2).ok
  obtain ⟨b1, b2, b3, b4, -⟩ := N42_1Fin.Reg.path_facts h1.reg h1.pos a3
  have h2 : ((gst (dual K) g).run (dual K) [(θ, fun _ _ => ⊤)]).past = ((gst (dual K) g).strand (dual K) θ).path := by
    show ((gst (dual K) g).step (dual K) (hold θ)).past = _
    rw [N40_4Fin.hold_past a2 a3]
    show (Curve.const (realPt 0)).join (((gst (dual K) g).strand (dual K) θ).path.map (translate ((0 : ℝ) : ℂ))) = _
    rw [N42_1Fin.translate_zero, N1_1.map_id]
    have := N7_4Fin.const_join_all ((gst (dual K) g).strand (dual K) θ).path
    rwa [b1, ← N7_3Fin.realPt_zero] at this
  obtain ⟨c1, c2⟩ := a1 (fun _ _ => ⊤) (by rw [h2]; exact b2)
  rw [h2] at c1
  exact ⟨fun T hT => (a1 T hT).1, c2, c1 ▸ b2, c1 ▸ b1, c1 ▸ b4, c1 ▸ b3⟩

end IGBlueprint.Lib.N69_1Fin
