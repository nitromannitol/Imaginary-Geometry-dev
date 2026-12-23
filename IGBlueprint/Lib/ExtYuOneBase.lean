import IGBlueprint.Lib.ExtYuOneStar

/-!
# The reversal of the bumped word, and its scaling

`bump`: for `0 ≤ a, b` the star reversal of the word with partial sums `a, b, a` and marks `1, R` is the word with
the same partial sums and marks `1 / R, 1`, weighted by the side derivatives at its marks;
`far_scale`: the two words are dilations of each other.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint.Lib.N7_2Fin
open IGBlueprint.Lib.N3_2 (starPath measurable_starPath Free)
open IGBlueprint.Lib.N5_3Fin (Good)
open IGBlueprint.Lib.N1_1 (cmap iso_mirror map_eq_cmap measurable_cmap)
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtYuOne

open IGBlueprint IGBlueprint.Lib

variable {c : Curve} {k a b : ℝ} {n : ℕ} {p : Fin n → ℝ}

theorem rV_gt (hp : Pos p) {σ : Fin (n + 1) → ℝ} (h : ∀ j, 0 ≤ σ j) : ∀ s j, -2 < rV p hp σ s j := by
  intro s j
  cases s
  · show (-2 : ℝ) < 0; norm_num
  · exact show -2 < σ j by linarith [h j]

theorem shape_left (hp : Pos p) (σ : Fin (n + 1) → ℝ) :
    ((rS p hp).word (rV p hp σ)).left = [(0, 0)] := by
  have h : ∀ f : Fin 0 → ℝ × ℝ, ((0 : ℝ), (0 : ℝ)) :: List.ofFn f = [(0, 0)] := fun f => by
    rw [List.ofFn_zero]
  exact h _

/-- **The word with constant partial sums is reversible.** -/
theorem base (hk : flowing k) (hp : Pos p) (ha : 0 ≤ a) :
    ReversalByPowers k ((rS p hp).word (rV p hp fun _ => a)) := by
  set w := (rS p hp).word (rV p hp fun _ => a) with hw
  have hl : w.legal := (rS p hp).legal (σ := rV p hp fun _ => a) (rV_gt hp fun _ => ha)
  have hcl := N7_1K.legal_check hl
  have hc : ∀ (s : Side) (r : ℝ), 0 ≤ r → w.cum s r = s.select 0 a := by
    intro s r hr
    obtain ⟨j, hj⟩ := (rS p hp).cum_val (rV p hp fun _ => a) s hr
    rw [hw, hj]; cases s <;> rfl
  have h1 : chordal k w = chordal k (Word.one .right 0 a) := by
    refine N14_1.chordal_eq_of_cum hk.1 hl.1 (ExtZhan.ordered_one .right a) fun s r hr => ?_
    rw [hc s r hr, N5_3Fin.cum_list]
    cases s <;> simp [Word.one, Word.atSide, Side.select, hr]
  have h2 : chordal k w.check = (chordal k (Word.one .right 0 a)).map (cmap iso_mirror) := by
    rw [← N15_3.chordal_swap hk.1 (ExtZhan.ordered_one .right a)]
    refine N14_1.chordal_eq_of_cum hk.1 hcl.1 (N15_3.ordered_swap (ExtZhan.ordered_one .right a)) fun s r hr => ?_
    have h3 : w.check.cum s r = s.select a 0 := by
      have := N6_5Fin.check_const (s := s.opp) (hc s.opp) hr
      cases s <;> exact this
    rw [h3, N5_3Fin.cum_list]
    cases s <;> simp [Word.one, Word.swap, Word.atSide, Side.select, hr]
  have h4 : reverseLaw (chordal k w) = chordal k w.check := by
    have h5 := ExtZhan.star_right hk.1 hk.2 (ρ := a) (by linarith [hk.2])
    have h6 : changeEnds = cmap iso_mirror ∘ starPath := funext fun c => by
      show _ = cmap iso_mirror (starPath c)
      rw [star_eq, N6_5Fin.mirror_invol]
    unfold reverseLaw
    rw [h2, h1, h6, ← Measure.map_map (measurable_cmap iso_mirror) measurable_starPath, h5]
  have h7 : powers k w = fun _ => 1 := by
    funext c
    have h8 : ∀ s : Side, sideTilt k (w.atSide s) c = 1 := fun s => by
      rw [N6_5Fin.sideTilt_prod]
      refine List.prod_eq_one fun x hx => ?_
      obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx
      unfold N6_5Fin.markD
      split_ifs with h0
      · rfl
      · have h9 : m.2 = 0 := by
          rw [hw, (rS p hp).atSide] at hm
          rcases List.mem_cons.1 hm with rfl | hm
          · exact absurd rfl h0
          · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hm
            cases s
            · exact i.elim0
            · show a - a = 0; ring
        rw [h9]; simp [reversalExponent]
    show sideTilt k (w.atSide .right) c * sideTilt k (w.atSide .left) c = 1
    rw [h8, h8, one_mul]
  have := StageLaw.isProbabilityMeasure_chordal hk.1 hcl.1
  unfold ReversalByPowers
  rw [h4, h7]
  refine tilt_of_nn aemeasurable_const (ae_of_all _ fun _ => one_pos) one_ne_zero ?_
  simp

/-- The word with two separated marks, written out. -/
theorem rW_two (p : Fin 2 → ℝ) (a b : ℝ) :
    rW p ![a, b, a] = ⟨[], [(0, a), (p 0, b - a), (p 1, a - b)]⟩ := by
  simp [rW, List.ofFn_succ, jmp]

/-- **The bump.** -/
theorem bump (hk : flowing k) (ha : 0 ≤ a) (hb : 0 ≤ b) (m : ℕ) : ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ∞ ∧
    (chordal k (rW (farP m) ![a, b, a])).map starPath =
      C • (chordal k (rW (nearP m) ![a, b, a])).withDensity fun c =>
        ENNReal.ofReal (sideD c 1 ^ ((4 - k) / (2 * k) * (b - a)) *
          sideD c ((m : ℝ) + 2)⁻¹ ^ (-((4 - k) / (2 * k) * (b - a)))) := by
  have hko : ordinary k := ⟨hk.1, hk.2.le⟩
  have hp := farP_pos m
  have hσ := three_nn ha hb
  set w := (rS (farP m) hp).word (rV (farP m) hp ![a, b, a]) with hw
  have hl : w.legal := (rS (farP m) hp).legal (σ := rV (farP m) hp ![a, b, a]) (rV_gt hp hσ)
  have hcl := N7_1K.legal_check hl
  have hav : avoid k ≤ 0 := by unfold avoid; linarith [hk.2]
  have h1 : ReversalByPowers k w := by
    refine rev_of_rev hko (σ := rV (farP m) hp fun _ => a) (rV_gt hp fun _ => ha) (rV_gt hp hσ)
      (fun s => ?_) (fun s => ?_) (fun s => ?_) (base hk hp ha)
    · cases s <;> rfl
    · cases s <;> rfl
    · cases s
      · exact .inl (show IsEmpty (Fin 0) from inferInstance)
      · exact .inr fun j => ⟨hav.trans ha, hav.trans (hσ j)⟩
  obtain ⟨C, C0, C1, h2⟩ := N6_5Fin.smul_of_tilt (g := N6_5Fin.Gv k w)
    ((N6_5Fin.ae_clear hko hcl w).mono fun _ hx => hx.powers) h1
  refine ⟨C, C0, C1, ?_⟩
  have mm := measurable_cmap iso_mirror
  have h6 : (starPath : Curve → Curve) = cmap iso_mirror ∘ changeEnds := funext star_eq
  have h3 : chordal k w.check = (chordal k (rW (nearP m) ![a, b, a])).map (cmap iso_mirror) := by
    have hn := legal_nn (nearP_pos m) hσ
    rw [← N15_3.chordal_swap hk.1 hn.1]
    refine N14_1.chordal_eq_of_cum hk.1 hcl.1 (N15_3.ordered_swap hn.1) fun s r hr => ?_
    have e1 : w.right = [(0, a), (1, b - a), ((m : ℝ) + 2, a - b)] :=
      congrArg Word.right (rW_two (farP m) a b)
    have e2 : w.left = [(0, 0)] := by
      exact shape_left hp _
    have hm : (m : ℝ) + 2 ≠ 0 := by positivity
    rw [rW_two, N5_3Fin.cum_list, N5_3Fin.cum_list]
    have e3 : w.total .right = a := by
      rw [hw, Shp.total_eq]; rfl
    have e4 : w.total .left = 0 := by
      rw [hw, Shp.total_eq]; rfl
    cases s
    · show ((w.checkSide .right).map _).sum = _
      unfold Word.checkSide
      rw [e3, show w.atSide .right = w.right from rfl, e1]
      simp [Word.swap, Word.atSide, Side.select, nearP, hr, hm, abs_inv]
    · show ((w.checkSide .left).map _).sum = _
      unfold Word.checkSide
      rw [e4, show w.atSide .left = w.left from rfl, e2]
      simp [Word.swap, Word.atSide, Side.select]
  have h4 : (reverseLaw (chordal k w)).map (cmap iso_mirror) =
      (chordal k (rW (farP m) ![a, b, a])).map starPath := by
    rw [chordal_shape hk.1 hp fun j => by linarith [hσ j], h6,
      ← Measure.map_map mm N17_2Rev.measurable_changeEnds]
    rfl
  rw [← h4, h2, Measure.map_smul _ mm.aemeasurable, h3,
    N6_5Fin.invol_withDensity mm N6_5Fin.mirror_invol (N6_5Fin.measurable_Gv _ _).ennreal_ofReal]
  congr 1
  refine withDensity_congr_ae ?_
  filter_upwards [ae_free_r hk (nearP_pos m) hσ] with c hc
  show ENNReal.ofReal (N6_5Fin.Gv k w (cmap iso_mirror c)) = _
  congr 1
  have hg := good_of_free hc
  have hg2 : Good (cmap iso_mirror c) := by
    rw [← map_eq_cmap iso_mirror]; exact N6_5Fin.good_mirror hg
  have key : ∀ x : ℝ, 0 < x → N6_5Fin.Dv (-x) (cmap iso_mirror c) = sideD c x := fun x hx => by
    have hn := star_free_miss hc hx
    have h7 := N6_5Fin.sideD_mirror hg hx.ne' hn
    rw [map_eq_cmap iso_mirror] at h7
    rw [N6_5Fin.Dv_eq hg2 (neg_ne_zero.2 hx.ne') ?_, h7]
    rw [← map_eq_cmap iso_mirror, N7_1C.trace_map c iso_mirror.continuous,
      ← N6_5Fin.sym_mirror.real x hx.ne', N6_5Fin.sym_mirror.inj.mem_set_image]
    exact hn
  have e1 : w.right = [(0, a), (1, b - a), ((m : ℝ) + 2, a - b)] :=
    congrArg Word.right (rW_two (farP m) a b)
  have e2 : w.left = [(0, 0)] := by
    exact shape_left hp _
  have hm : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  have k1 := key 1 one_pos
  have k2 := key _ (inv_pos.2 hm)
  have t1 : N6_5Fin.Tv k [(0, a), (1, b - a), ((m : ℝ) + 2, a - b)] (cmap iso_mirror c) =
      sideD c 1 ^ reversalExponent k (-(b - a)) *
        sideD c ((m : ℝ) + 2)⁻¹ ^ reversalExponent k (-(a - b)) := by
    unfold N6_5Fin.Tv
    refine (Fin.prod_univ_three _).trans ?_
    simp [hm.ne', k1, k2]
  have t2 : N6_5Fin.Tv k [(0, 0)] (cmap iso_mirror c) = 1 := by
    unfold N6_5Fin.Tv; simp
  rw [N6_5Fin.Gv, e1, e2, t1, t2, mul_one]
  unfold reversalExponent
  congr 2 <;> ring

/-- **The two words are dilations of each other.** -/
theorem far_scale (hk : flowing k) (ha : 0 ≤ a) (hb : 0 ≤ b) (m : ℕ) :
    chordal k (rW (farP m) ![a, b, a]) =
      (chordal k (rW (nearP m) ![a, b, a])).map fun c => c.map (dilation ((m : ℝ) + 2)) := by
  have hm : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  rw [← N61_1.chordal_wdil' hk.1 (legal_nn (nearP_pos m) (three_nn ha hb)).1 hm]
  congr 1
  rw [rW_two, rW_two]
  simp [N61_1.wdil, nearP, farP, hm.ne']

end IGBlueprint.Lib.ExtYuOne
