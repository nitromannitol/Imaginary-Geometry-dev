import IGBlueprint.Lib.N72_5FinTpg
import IGBlueprint.Lib.N72_5FinTpl
import IGBlueprint.Lib.N72_7FinAbuPol

/-!
# Node 72.7, `MisLo`: a boundary point next to the driver is not met

One mark at the angle `g` from the driver, total weight `crit K` with `K < 8`. `hit_ae`: a given point of the circle at an angle `x ≠ g` is not met while the mark is free
(seen from a pole just beyond the mark no weight separates it from the driver). `hit_real`: the same for a realization of the driver.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Kmo

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_5Fin
open IGBlueprint.Lib.N24_1Fin
open IGBlueprint.Lib.N72_2Fin.Fo
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N61_2Fin (Par rotH)
open IGBlueprint.Lib.N40_2Rep (tw turnA)
open N15_3

variable {K μ : ℝ}

/-! ### The chord -/

/-- **A chord does not hit a point of the line** at which the reading is above the critical weight. -/
theorem polar_side (hK : 0 < K) {w : Word} (hw : w.legal) {s : Side} {x : ℝ} (h : 0 < s.sign * x) (hc : crit K < w.cum s |x|) :
    ∀ᵐ c ∂chordal K w, x ∉ c.realTrace := by
  have hf := N6_3.ae_finish_legal hK hw
  cases s with
  | right =>
    simp only [Side.sign, one_mul] at h
    obtain ⟨n, hn, hlo, hhi⟩ := exists_split hw.1.2.2.1 x
    have ho := ordered_insR hw.1 hn h.le hlo (fun i hi => (hhi i hi).le)
    have he := chordal_insR hK hw.1 hn h.le hlo (fun i hi => (hhi i hi).le)
    let j : Fin (insR w n x).right.length := ⟨n, by rw [← len_insR hn]; omega⟩
    have hj : (insR w n x).xR j = x := xR_ins_self hn x
    rw [abs_of_pos h] at hc
    have hv := novisit_right hK ho j (by rwa [hj]) (fun r hr _ => by rw [cum_insR w hn]; exact hw.2 _ r hr) (by rw [hj, cum_insR w hn]; exact hc)
    rw [he, hj] at hv
    filter_upwards [hv, hf] with c hv hf using hv hf
  | left =>
    have hx : x < 0 := by simp only [Side.sign, neg_mul, one_mul] at h; linarith
    obtain ⟨n, hn, hlo', hhi'⟩ := exists_split (f := fun i => -w.xL i) (fun i j hij => neg_le_neg (hw.1.1 hij)) (-x)
    have hlo : ∀ i : Fin w.left.length, (i : ℕ) < n → x ≤ w.xL i := fun i h => by linarith [hlo' i h]
    have hhi : ∀ i : Fin w.left.length, n ≤ (i : ℕ) → w.xL i ≤ x := fun i h => by linarith [hhi' i h]
    have ho := ordered_insL hw.1 hn hx.le hlo hhi
    have he := chordal_insL hK hw.1 hn hx.le hlo hhi
    let j : Fin (insL w n x).left.length := ⟨n, by rw [← len_insL hn]; omega⟩
    have hj : (insL w n x).xL j = x := by
      show ((insL w n x).left.get _).1 = x
      rw [get_insL_self hn]
    have hv := N15_2.novisit_left hK ho j (by rwa [hj]) (fun r hr _ => by rw [cum_insL w hn]; exact hw.2 _ r hr) (by rw [hj, cum_insL w hn]; exact hc)
    rw [he, hj] at hv
    filter_upwards [hv, hf] with c hv hf using hv hf

/-! ### The radial path -/

/-- What the law says of a driver: the point at the angle `x` from the angle `w` is not met while the mark at the angle `g` is free. -/
def HitP (w g x : ℝ) (W : Angle) : Prop := ∀ T : ℝ≥0, N49_3Fin.Free W T (w + g) → radialTip W T ≠ cis (w + x)

theorem gap_mem {w g c : ℝ} (i : (CircleWord.one w (w + g) c).Idx) : (CircleWord.one w (w + g) c).gap i = g := by
  have hi : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  subst hi
  show w + g + 2 * π * ((0 : ℤ) : ℝ) - w = g
  simp

theorem hit_law (hK : 4 < K) (hK8 : K < 8) {g x : ℝ} (hg : g ∈ Ioo 0 (2 * π)) (hx : x ∈ Ioo 0 (2 * π)) (hxg : x ≠ g) :
    ∀ᵐ r ∂radial K μ (.one 0 (0 + g) (crit K)), Whole r → ∀ T : ℝ≥0, cis g ∈ closure (r.dom T) \ r.trace T → r.tip T ≠ cis x := by
  have hK0 : 0 < K := by linarith
  have hc0 : crit K < 0 := by unfold crit; linarith
  set b : CircleWord := .one 0 (0 + g) (crit K) with hbd
  have hb : b.legal := N35_2Fin.one_legal ⟨hg.1.le, hg.2.le⟩ (by unfold crit; linarith)
  have hw : b.w = 0 := rfl
  have hgap : ∀ i, b.gap i = g := gap_mem
  obtain ⟨Q, hQ, hQd⟩ := TopologicalSpace.exists_countable_dense ℝ
  have hall : ∀ᵐ r ∂radial K μ b, ∀ e ∈ Q, e ∈ Ioo g (2 * π) → (x < g ∨ e < x) → Whole r → ∀ T, cis e ∈ closure (r.dom T) \ r.trace T → r.tip T ≠ cis x := by
    refine (ae_ball_iff hQ).2 fun e _ => ?_
    by_cases h : e ∈ Ioo g (2 * π) ∧ (x < g ∨ e < x)
    swap
    · exact ae_of_all _ fun r h1 h2 => absurd ⟨h1, h2⟩ h
    obtain ⟨he, hxe⟩ := h
    have he0 : e ∈ Ioo 0 (2 * π) := ⟨hg.1.trans he.1, he.2⟩
    have hm : ∀ i, cis (b.v i) ≠ cis e := cis_off hb.1 hw he0 fun i => by rw [hgap i]; exact he.1.ne
    obtain ⟨φ, hP, hS⟩ := spar hb hw he0 hm
    have hle : (opb b e).word.legal := word_legal (show 0 < (opb b e).z.im from ze_im he0) (by rw [opb_pole hw]; exact hm) hb
    obtain ⟨s, y, hy, hyx, hcum⟩ : ∃ s : Side, ∃ y, 0 < s.sign * y ∧ φ y = x ∧ (opb b e).word.cum s |y| = 0 := by
      rcases hxe with h | h
      · obtain ⟨y, h1, h2⟩ := (hS .right).exi x hx (by simp only [Side.sign, one_mul]; exact h.trans he.1)
        refine ⟨.right, y, h1, h2, ?_⟩
        rw [(hS .right).cum y h1, h2]
        exact Finset.sum_eq_zero fun i _ => ite_eq_right (by rw [hgap i]; simp only [Side.sign, one_mul]; exact not_le.2 h)
      · obtain ⟨y, h1, h2⟩ := (hS .left).exi x hx (by simp only [Side.sign, neg_mul, one_mul]; linarith)
        refine ⟨.left, y, h1, h2, ?_⟩
        rw [(hS .left).cum y h1, h2]
        exact Finset.sum_eq_zero fun i _ => ite_eq_right (by rw [hgap i]; simp only [Side.sign, neg_mul, one_mul]; linarith [he.1])
    filter_upwards [(chord_of (μ := μ) hK0 hb hw he0 hm (polar_side hK0 hle hy (by rw [hcum]; exact hc0))).2] with r hr _ _ hW T hT htip
    obtain ⟨C, τ, hτ, -, -, c2, c3, c4⟩ := hr hW T hT
    have hcH : (C.part 0 τ).trace ⊆ closure half := (N17_3Fin.part_sub C ⟨le_rfl, zero_le_one⟩ hτ hτ.1).trans c2
    refine c3 (N17_3Fin.part_sub C ⟨le_rfl, zero_le_one⟩ hτ hτ.1 ?_)
    obtain ⟨σ, hσ⟩ := N47_2Fin.exists_seen (hP.cts.mono hcH) (hP.inj.mono hcH)
    have h2 : (r.arc T).finish ∈ (r.arc T).trace := N47_2Fin.run_mem _ ⟨zero_le_one, le_rfl⟩
    rw [c4, hσ.trace] at h2
    obtain ⟨z, hz, hz'⟩ := h2
    have h3 := hP.eq y (by rintro rfl; rw [mul_zero] at hy; exact lt_irrefl _ hy)
    rw [← c4, hW.arc_finish, htip, ← hyx, ← zero_add (φ y)] at hz'
    rwa [← hP.inj (hcH hz) (N9_8.realPt_mem_closure_half y) (hz'.trans h3.symm)]
  filter_upwards [hall] with r hr hW T hfree
  have hnh := w_arc hW hfree
  rcases lt_or_gt_of_ne hxg with h | h
  · obtain ⟨e, h1, h2, h3, h4⟩ := near_pole hQd (s := .left) (g := g) (ψ := 2 * π) (by simp only [Side.sign, neg_mul, one_mul]; linarith [hg.2]) hnh
    simp only [Side.sign, neg_mul, one_mul] at h3 h4
    exact hr e h1 ⟨by linarith, by linarith⟩ (Or.inl h) hW T h2
  · obtain ⟨e, h1, h2, h3, h4⟩ := near_pole hQd (s := .left) (g := g) (ψ := x) (by simp only [Side.sign, neg_mul, one_mul]; linarith) hnh
    simp only [Side.sign, neg_mul, one_mul] at h3 h4
    exact hr e h1 ⟨by linarith, by linarith [hx.2]⟩ (Or.inr (by linarith)) hW T h2

/-- **A given boundary point next to the driver is not met** before the gap closes. -/
theorem hit_ae (hK : 4 < K) (hK8 : K < 8) {w g x : ℝ} (hg : g ∈ Ioo 0 (2 * π)) (hx : x ∈ Ioo 0 (2 * π)) (hxg : x ≠ g) :
    ∀ᵐ r ∂radial K μ (.one w (w + g) (crit K)), HitP w g x r.W := by
  have hK0 : 0 < K := by linarith
  set b : CircleWord := .one w (w + g) (crit K) with hbd
  have hb : b.legal := N35_2Fin.one_legal ⟨hg.1.le, hg.2.le⟩ (by unfold crit; linarith)
  set c := -w with hc
  have hbt : tw c b = .one 0 (0 + g) (crit K) := by
    show CircleWord.one (w + c) (w + g + c) (crit K) = _
    rw [show w + c = 0 by rw [hc]; ring, show w + g + c = 0 + g by rw [hc]; ring]
  have h1 := hit_law (μ := μ) hK hK8 hg hx hxg
  rw [← hbt] at h1
  have h2 := ae_whole (μ := μ) hK0 (N61_3Fin.legal_tw hb c)
  rw [N40_2Rep.radial_tw hK0 hb.1 c] at h1 h2
  have hm := (N40_2Rep.measurable_turnA b.data.length c).aemeasurable (μ := radial K μ b)
  filter_upwards [ae_of_ae_map hm h1, ae_of_ae_map hm h2, ae_whole (μ := μ) hK0 hb] with r h3 h4 hr T hfree htip
  have e0 : (turnA b.data.length c r).W = fun s => c + r.W s := funext fun s => add_comm _ _
  have et : ∀ v, (turnA b.data.length c r).tip v = cis c * r.tip v := fun v => by
    show radialTip (turnA b.data.length c r).W v = _
    rw [e0]; exact N61_2Fin.tip_rot hr.cont (hr.gen v) c
  have ec : ∀ x, cis c * cis (w + x) = cis x := fun x => by rw [← N61_2Fin.cis_add]; congr 1; rw [hc]; ring
  have hcn : cis c ≠ 0 := N61_2Fin.cis_ne c
  refine h3 h4 T ⟨?_, ?_⟩ (by rw [et, show r.tip T = _ from htip, ec])
  · show cis g ∈ closure (radialDomain (turnA b.data.length c r).W T)
    rw [e0, N20_1.closure_radialDomain_rotate]
    exact ⟨_, hfree.2, ec g⟩
  · rintro ⟨v, hv, h⟩
    refine hfree.1 v hv.2 ?_
    have h' : (turnA b.data.length c r).tip v = cis g := h
    rw [et, ← ec g] at h'
    exact mul_left_cancel₀ hcn h'

/-- The same for each realization of the driver. -/
theorem hit_real (hK : 4 < K) (hK8 : K < 8) {w g x : ℝ} (hg : g ∈ Ioo 0 (2 * π)) (hx : x ∈ Ioo 0 (2 * π)) (hxg : x ≠ g) {Ω : Type} [MeasurableSpace Ω]
    {J : Measure Ω} {Y : Ω → Angle} (hY : AEMeasurable Y J) (hl : J.map Y = (radial K μ (.one w (w + g) (crit K))).map Radial.W)
    (hc : ∀ᵐ o ∂J, Continuous (Y o)) : ∀ᵐ o ∂J, HitP w g x (Y o) := by
  have hK0 : 0 < K := by linarith
  set b : CircleWord := .one w (w + g) (crit K) with hbd
  have hb : b.legal := N35_2Fin.one_legal ⟨hg.1.le, hg.2.le⟩ (by unfold crit; linarith)
  have hP : IsProbabilityMeasure (radial K μ b) := N24_2Fin.prob_radial hK0 hb.1
  have hcs : ∀ᵐ r ∂radial K μ b, r ∈ N21_3.Cset := RepDisk.ae_cont hK0 hb.1
  have hem : Measurable N21_1Pair.encodeRadial := N21_1Pair.measurable_encodeRadial
  have hdm : Measurable N21_1Pair.decodeRadial := N21_1Pair.measurable_decodeRadial
  set Q := (radial K μ b).map N21_1Pair.encodeRadial with hQ
  have hQp : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hem.aemeasurable).2 hP
  have hbk : Q.map N21_1Pair.decodeRadial = radial K μ b := by
    rw [hQ, Measure.map_map hdm hem]
    refine (Measure.map_congr ?_).trans Measure.map_id
    filter_upwards [hcs] with r hr using N21_1Pair.decodeRadial_encode hr
  have hX : Measurable fun c => (N21_1Pair.decodeRadial c).W := N61_2Fin.measurable_drv.comp hdm
  have hXl : Q.map (fun c => (N21_1Pair.decodeRadial c).W) = J.map Y := by
    rw [hl, ← hbk, Measure.map_map N61_2Fin.measurable_drv hdm]; rfl
  refine N61_2Fin.ae_move hX.aemeasurable hY hXl ?_ hc (p := HitP w g x) ?_
  · have h1 := (ae_whole (μ := μ) hK0 hb).mono fun r h => h.cont
    rw [← hbk] at h1
    exact ae_of_ae_map hdm.aemeasurable h1
  · have h1 := hit_ae (μ := μ) hK hK8 (w := w) hg hx hxg
    rw [← hbd, ← hbk] at h1
    exact ae_of_ae_map hdm.aemeasurable h1

end IGBlueprint.Lib.N72_7Fin.Kmo
