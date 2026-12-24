import IGBlueprint.Lib.N78_MwbCur
import IGBlueprint.Lib.N78_MwbGeo
import IGBlueprint.Lib.N5_1Full

/-!
# Node 78.1, `ChordStep`: the chord misses the walls

`word_ready`: the word of the rule in a chamber is ready. `wall_ae`: a chord whose word is, off the outer edge, the word of the rule misses the places
of each closed set of `walls` almost surely.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mwb

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N79_1RulHld (exists_pt pt_emb)
open IGBlueprint.Lib.N79_1Rul (IsFirst nearest)

attribute [-instance] IGBlueprint.curveTopology

variable {p : PairParameters} {I : AnnularCut} {A X : Curve} {s : Bool} {D : Chamber}

/-- The place of a nearest contact in the first chamber. -/
theorem near_place (hI : I.marked) (o : I.ordered (X, A)) (hD : D ∈ I.disks A false) (he : D.enter = I.start false) (σ : Side) :
    0 ≤ nearest I A D σ ∧ D.chart (realPt (σ.sign * nearest I A D σ)) = pt ((I.nearestBase A σ : ℂ) * Complex.I) ∧
      (value (InverseOn D.chart (closure half) (pt (I.nearestBase A σ * Complex.I)))).re = σ.sign * nearest I A D σ := by
  obtain ⟨x, h0, hx⟩ := N78_Mto.base_side (second := false) hI o rfl hD he σ
  have hs : σ.sign * σ.sign = 1 := by cases σ <;> simp [Side.sign]
  have h1 : InverseOn D.chart (closure half) (pt (I.nearestBase A σ * Complex.I)) = realPt x := by
    have h5 := Classical.epsilon_spec (p := fun u => u ∈ closure half ∧ D.chart u = pt (I.nearestBase A σ * Complex.I))
      ⟨realPt x, N9_8.realPt_mem_closure_half x, hx⟩
    exact N79_1Rul.chart_inj hD.2.1 h5.1 (N9_8.realPt_mem_closure_half x) (h5.2.trans hx.symm)
  have h2 : nearest I A D σ = σ.sign * x := by
    unfold N79_1Rul.nearest; rw [h1]; show σ.sign * ((x : ℂ)).re = _; rw [Complex.ofReal_re]
  have h3 : σ.sign * nearest I A D σ = x := by rw [h2, ← mul_assoc, hs, one_mul]
  refine ⟨h2 ▸ h0, by rw [h3]; exact hx, ?_⟩
  rw [h1, h3]; show ((x : ℂ)).re = x; exact Complex.ofReal_re x

/-- The word of the rule in the first chamber. -/
theorem word_first (hI : I.marked) (o : I.ordered (X, A)) (hD : D ∈ I.disks A false) (he : D.enter = I.start false) :
    I.word p false A D = ⟨[(-nearest I A D .left, p.right)], [(nearest I A D .right, p.left)]⟩ := by
  have h1 := (near_place hI o hD he .left).2.2
  have h2 := (near_place hI o hD he .right).2.2
  have e1 : Side.left.sign = -1 := rfl
  have e2 : Side.right.sign = 1 := rfl
  rw [e1, neg_one_mul] at h1
  rw [e2, one_mul] at h2
  unfold AnnularCut.word
  simp only [Bool.false_eq_true, ite_false, ite_eq_left he]
  rw [h1, h2]

/-- **The word of the rule is ready.** -/
theorem word_ready (hp : p.good) (hI : I.marked) (o : I.ordered (if s then (A, X) else (X, A))) (hD : D ∈ I.disks A s) : (I.word p s A D).ready := by
  have hl : 0 < lam p.q := div_pos Real.pi_pos (Real.sqrt_pos.2 hp.1.1)
  have r1 : -2 < p.right := by have := div_pos hp.2.1 hl; unfold PairParameters.right; linarith
  have r2 : -2 < p.left := by have := div_pos (sub_pos.2 hp.2.2) hl; unfold PairParameters.left; linarith
  have r3 : -2 < p.swap.right := by have := div_pos (sub_pos.2 hp.2.2) hl; simp only [PairParameters.right, PairParameters.swap]; linarith
  have r4 : -2 < p.swap.left := by
    have := div_pos hp.2.1 hl; simp only [PairParameters.left, PairParameters.swap, sub_sub_cancel]; linarith
  cases s
  · by_cases he : D.enter = I.start false
    · rw [word_first hI o hD he]
      exact IGBlueprint.Piece.one_ready (by linarith [(near_place hI o hD he .left).1]) (near_place hI o hD he .right).1 r1 r2
    · unfold AnnularCut.word
      simp only [Bool.false_eq_true, ite_false, ite_eq_right he]
      exact IGBlueprint.Piece.one_ready le_rfl le_rfl r4 r3
  · exact IGBlueprint.Piece.one_ready le_rfl le_rfl r2 r1

/-- What is known of the word of a chord in a chamber: off the outer edge it is the word of the rule. -/
def OffEdge (p : PairParameters) (I : AnnularCut) (A : Curve) (s : Bool) (D : Chamber) (w : Word) : Prop :=
  w.ready ∧ ∀ σ r, 0 ≤ r → D.chart (realPt (σ.sign * r)) ∉ I.oneEdge → w.cum σ r = (I.word p s A D).cum σ r

/-- A point off the outer edge, not one of the two marks, is missed. -/
theorem point_ae (hp : p.good) (hD : D.marked) {w : Word} (hw : OffEdge p I A s D w) {z : Sph} (h0 : z ∉ I.oneEdge) (h1 : z ≠ D.enter)
    (h2 : z ≠ D.leave) : ∀ᵐ c ∂chordal p.q w, ∀ q ∈ closure half, D.chart q = z → q ∉ c.trace := by
  by_cases hx : ∃ q ∈ closure half, D.chart q = z
  · obtain ⟨q, hq, hqz⟩ := hx
    have h3 : q ≠ pt 0 := fun h => h1 (by rw [← hqz, h, N79_1Rul.chart_zero hD])
    have h4 : q ≠ pole := fun h => h2 (by rw [← hqz, h, (N79_1Rul.chart_strip hD).1.2.2])
    filter_upwards [N78_Mhd.chordal_miss ⟨hp.1.1, hp.1.2.le⟩ hw.1 hq h3 h4 fun σ r r0 h5 => by
      rw [hw.2 σ r r0 (by rw [← h5, hqz]; exact h0)]; exact N79_1RulMov.cum_word hp σ r0] with c hc q' hq' h5
    rwa [N79_1Rul.chart_inj hD hq' hq (h5.trans hqz.symm)]
  · exact Eventually.of_forall fun c q hq h => absurd ⟨q, hq, h⟩ hx

theorem base_off (hI : I.marked) {y : ℝ} : pt ((y : ℂ) * Complex.I) ∉ I.oneEdge := by
  rintro ⟨u, hu, h⟩
  have hu : u.re = I.modulus := hu
  rw [pt_emb.injective h] at hu; simp at hu
  exact hI.2.2.2.1.ne hu

/-- In the first chamber the chord misses one side up to the nearest contact. -/
theorem side_ae (hp : p.good) (hI : I.marked) (o : I.ordered (X, A)) (hD : D ∈ I.disks A false) (he : D.enter = I.start false) {w : Word}
    (hw : OffEdge p I A false D w) (σ : Side) :
    ∀ᵐ c ∂chordal p.q w, ∀ x ∈ σ.ray, |x| ≤ nearest I A D σ → realPt x ∉ c.trace := by
  have hk : ordinary p.q := ⟨hp.1.1, hp.1.2.le⟩
  have hdm : D.marked := hD.2.1
  obtain ⟨hR0, hR, -⟩ := near_place hI o hD he σ
  set R := nearest I A D σ with hRdef
  rcases hR0.eq_or_lt with h | hRpos
  · refine Eventually.of_forall fun c x hx hxR => ?_
    have := (N79_1RulWal.ray_abs hx).2
    linarith
  have hedge : ∀ r, 0 < r → r ≤ R → D.chart (realPt (σ.sign * r)) ∉ I.oneEdge := fun r r0 hr h1 => by
    have hne : (closure D.U ∩ I.oneEdge).Nonempty := ⟨_, N79_1Rul.chart_image hdm ⟨_, N9_8.realPt_mem_closure_half _, rfl⟩, h1⟩
    have h2 := (N78_Mto.last_facts (second := false) hI o hD hne).2.1 (σ.sign * r) (R / r) h1 ((one_le_div r0).2 hr)
    rw [show R / r * (σ.sign * r) = σ.sign * R by field_simp] at h2
    rw [hR] at h2; exact base_off hI h2
  have hzero : ∀ r, 0 < r → r < R → w.cum σ r = 0 := fun r r0 hr => by
    rw [hw.2 σ r r0.le (hedge r r0 hr.le), word_first hI o hD he, IGBlueprint.Piece.one_cum]
    refine ite_eq_right ?_
    cases σ
    · show ¬ |-nearest I A D .left| ≤ r
      rw [abs_neg, abs_of_pos hRpos]; exact not_le.2 hr
    · show ¬ |nearest I A D .right| ≤ r
      rw [abs_of_pos hRpos]; exact not_le.2 hr
  -- the end point
  have a1 : ∀ᵐ c ∂chordal p.q w, realPt (σ.sign * R) ∉ c.trace := by
    refine N78_Mhd.chordal_miss hk hw.1 (N9_8.realPt_mem_closure_half _) (fun h => ?_) (OnePoint.coe_ne_infty _) fun τ r r0 h5 => ?_
    · have h1 := pt_emb.injective h
      have h2 : σ.sign * R = 0 := by exact_mod_cast h1
      cases σ <;> simp [Side.sign] at h2 <;> linarith
    · rw [hw.2 τ r r0 (by rw [← h5, hR]; exact base_off hI)]; exact N79_1RulMov.cum_word hp τ r0
  -- the open interval
  have a2 : ∀ᵐ c ∂chordal p.q w, ∀ x ∈ σ.ray, |x| < R → realPt x ∉ c.trace := by
    obtain ⟨J, hJ, hJ'⟩ : ∃ J : Set ℝ, OpenReading w σ J 0 ∧ ∀ x ∈ σ.ray, |x| < R → x ∈ J := by
      cases σ
      · refine ⟨Ioo (-R) 0, ⟨isOpen_Ioo, isConnected_Ioo (by linarith), fun x hx => ?_, fun x hx => ?_⟩, fun x hx h => ?_⟩
        · show 0 < Side.left.sign * x
          simp only [Side.sign]; linarith [hx.2]
        · exact hzero _ (abs_pos.2 hx.2.ne) (abs_lt.2 ⟨hx.1, by linarith [hx.2]⟩)
        · have h1 : 0 < Side.left.sign * x := hx
          simp only [Side.sign] at h1
          exact ⟨(abs_lt.1 h).1, by linarith⟩
      · refine ⟨Ioo 0 R, ⟨isOpen_Ioo, isConnected_Ioo hRpos, fun x hx => ?_, fun x hx => ?_⟩, fun x hx h => ?_⟩
        · show 0 < Side.right.sign * x
          simp only [Side.sign]; linarith [hx.1]
        · exact hzero _ (abs_pos.2 hx.1.ne') (abs_lt.2 ⟨by linarith [hx.1], hx.2⟩)
        · have h1 : 0 < Side.right.sign * x := hx
          simp only [Side.sign] at h1
          exact ⟨by linarith, (abs_lt.1 h).2⟩
    filter_upwards [N5_1Full.n5_1_full p.q w σ J 0 hk hw.1 hJ (by unfold avoid; linarith [hp.1.2])] with c hc x hx hxR h
    exact Set.disjoint_left.1 hc h (hJ' x hx hxR)
  filter_upwards [a1, a2] with c c1 c2 x hx hxR
  rcases hxR.lt_or_eq with h | h
  · exact c2 x hx h
  · rw [← h, (N79_1RulWal.ray_abs hx).1] at c1; exact c1

/-- **The chord misses the walls.** -/
theorem wall_ae (hp : p.good) (hI : I.marked) (o : I.ordered (if s then (A, X) else (X, A))) (hD : D ∈ I.disks A s) {w : Word}
    (hw : OffEdge p I A s D w) : ∀ᵐ c ∂chordal p.q w, ∀ K ∈ walls I s D, ∀ q ∈ closure half, D.chart q ∈ K → q ∉ c.trace := by
  have hdm : D.marked := hD.2.1
  refine (ae_ball_iff walls_countable).2 fun K hK => ?_
  have hoff := walls_off hI hK
  rcases hK with (⟨x, h1, h2, rfl⟩ | ⟨j, e, h1, h2, rfl⟩) | ⟨hs, n, rfl⟩
  · refine point_ae hp hdm hw h1 h2 fun h => ?_
    rw [← (N79_1Rul.chart_strip hdm).1.2.2] at h
    exact OnePoint.coe_ne_infty _ (N79_1Rul.chart_inj hdm (N9_8.realPt_mem_closure_half _) N1_1.pole_mem_closure_half h)
  · exact point_ae hp hdm hw (disjoint_singleton_left.1 hoff) h1 h2
  · subst hs
    by_cases he : D.enter = I.start false
    · filter_upwards [side_ae hp hI o hD he hw .left, side_ae hp hI o hD he hw .right] with c c1 c2 q hq hqK
      obtain ⟨y, hy, hqy⟩ := hqK
      have hyd : y ≠ I.driver := fun h => hy.2 (by rw [h]; constructor <;> simp <;> positivity)
      obtain ⟨-, σ, x, hx, rfl, hxR⟩ := seg_place hI o hD hy.1 hyd hq hqy.symm
      cases σ
      · exact c1 x hx hxR
      · exact c2 x hx hxR
    · refine Eventually.of_forall fun c q hq hqK => ?_
      obtain ⟨y, hy, hqy⟩ := hqK
      have hyd : y ≠ I.driver := fun h => hy.2 (by rw [h]; constructor <;> simp <;> positivity)
      exact absurd (seg_place hI o hD hy.1 hyd hq hqy.symm).1.2 he

end IGBlueprint.Lib.N78_Mwb
