import IGBlueprint.Lib.N72_7FinCcbCov
import IGBlueprint.Lib.N61_3FinMk

/-!
# Node 72.7, `AbkOld`: free points of the circle (not random)

`free_btw`: a point between two free points is free. `no_touch`: from a late time `v` on the path does not touch the arc from the first mark up to the point of the collision.
`span_out`: a point between the marks is cut off at the collision.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Abo

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (T Good markedWord all_offset)
open IGBlueprint.Lib.N49_3Fin (Flow Free Marks2 flow_of_deriv gap_sheet)
open IGBlueprint.Lib.N58_1Fin (start_lt between_at gap_unif free_of_line)
open IGBlueprint.Lib.N61_3Fin (real_drv)
open IGBlueprint.Lib.N23_1 (radialCoverTip radialCoverInv radialCoverInv_spec)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N64_1Fin (exp_inv cis_eq)
open IGBlueprint.Lib.RadSew (shiftW)
open IGBlueprint.Lib.N28_1Fin (allGen_shift)

variable {W : Angle}

theorem cis_inj {x y : ℝ} (h : cis x = cis y) (h1 : |x - y| < 2 * π) : x = y := by
  obtain ⟨n, hn⟩ := cis_eq h
  rw [show x - y = 2 * π * n by linarith, abs_mul, abs_of_pos Real.two_pi_pos] at h1
  have h2 : |(n : ℝ)| < 1 := by by_contra h3; nlinarith [Real.two_pi_pos, not_lt.1 h3]
  have h3 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
  rw [hn, h3]; simp

/-- The line of a free point. -/
theorem free_line (hA : AllGen W) {t : ℝ≥0} {a : ℝ} (ha : a ∈ Ioo (W 0) (W 0 + 2 * π)) (hf : Free W t a) :
    ∃ θ : ℝ → ℝ, θ 0 = a ∧ Flow (fun r => W r.toNNReal) θ t ∧ (∀ r ∈ Icc (0 : ℝ) t, θ r - W r.toNNReal ∈ Ioo 0 (2 * π)) ∧
      radialInv W t (cis (θ t)) = cis a := by
  obtain ⟨θ, hθ, hd, hs⟩ := N38_3Fin.alive_of_closure hA hf.1 hf.2
  have hw := real_drv hA.cont
  have hc : ContinuousOn θ (Icc 0 (t : ℝ)) := fun r hr => (hd r hr).continuousWithinAt
  have hg := gap_sheet (g := fun r => θ r - W r.toNNReal) (hc.sub hw.continuousOn)
    (by simp only [hθ, Real.toNNReal_zero]; exact ⟨by linarith [ha.1], by linarith [ha.2]⟩) hs
  obtain ⟨ε, hε, hg'⟩ := gap_unif t.coe_nonneg (hc.sub hw.continuousOn) hg
  exact ⟨θ, hθ, flow_of_deriv t.coe_nonneg hw.continuousOn hd hg, hg, by rw [← hθ]; exact (N20_1J.inv_circle hw.continuousOn hd hε.1 hε.2 hg').2⟩

/-- **A point between two free points is free.** -/
theorem free_btw (hA : AllGen W) {t : ℝ≥0} {x y c : ℝ} (hx : x ∈ Ioo (W 0) (W 0 + 2 * π)) (hy : y ∈ Ioo (W 0) (W 0 + 2 * π)) (fx : Free W t x)
    (fy : Free W t y) (hc : c ∈ Icc x y) : Free W t c := by
  rcases hc.1.eq_or_lt with rfl | h1
  · exact fx
  rcases hc.2.eq_or_lt with rfl | h2
  · exact fy
  have hw := real_drv hA.cont
  obtain ⟨X, X0, FX, gX, eX⟩ := free_line hA hx fx
  obtain ⟨Y, Y0, FY, gY, eY⟩ := free_line hA hy fy
  have hpi := Real.pi_pos
  have htt : (t : ℝ) ∈ Icc (0 : ℝ) t := ⟨t.coe_nonneg, le_rfl⟩
  have hXY : X t < Y t := by
    rcases lt_trichotomy (X t) (Y t) with h | h | h
    · exact h
    · rw [← h, eX] at eY
      have := cis_inj eY (by rw [abs_lt]; constructor <;> linarith [hx.1, hy.2])
      linarith
    · have := start_lt t.coe_nonneg FY FX h
      rw [X0, Y0] at this; linarith
  set G : ℝ → ℂ := fun ξ => radialInv W t (cis ξ) with hG
  have hGc : Continuous G := by
    have e : G = fun ξ : ℝ => Complex.exp (Complex.I * radialCoverInv W t ξ) := funext fun ξ => (exp_inv hA t ξ).symm
    rw [e]
    exact Complex.continuous_exp.comp (continuous_const.mul ((radialCoverInv_spec hA.cont (hA.gen0 t)).1.comp_continuous Complex.continuous_ofReal fun y => by simp))
  have hcis : Continuous cis := by unfold cis; fun_prop
  have key : ∀ ξ ∈ Ioo (X t) (Y t), ∃ a ∈ Ioo x y, G ξ = cis a ∧ Free W t a := fun ξ hξ => by
    obtain ⟨θ, e1, ε, hε, hd, hg⟩ := between_at t.coe_nonneg hw FX FY (fun r hr => by linarith [(gX r hr).1]) (fun r hr => by linarith [(gY r hr).2]) hξ.1 hξ.2
    have F := flow_of_deriv t.coe_nonneg hw.continuousOn hd fun r hr => ⟨by linarith [(hg r hr).1, hε.1], by linarith [(hg r hr).2, hε.1]⟩
    refine ⟨θ 0, ⟨?_, ?_⟩, ?_, free_of_line hA hε hd hg⟩
    · rw [← X0]; exact start_lt t.coe_nonneg FX F (by rw [e1]; exact hξ.1)
    · rw [← Y0]; exact start_lt t.coe_nonneg F FY (by rw [e1]; exact hξ.2)
    · rw [← e1]; exact (N20_1J.inv_circle hw.continuousOn hd hε.1 hε.2 hg).2
  have hall : ∀ ξ ∈ Icc (X t) (Y t), ∃ a ∈ Icc x y, G ξ = cis a := fun ξ hξ => by
    rcases hξ.1.eq_or_lt with h | h
    · exact ⟨x, ⟨le_rfl, by linarith⟩, by rw [← h]; exact eX⟩
    rcases hξ.2.eq_or_lt with h' | h'
    · exact ⟨y, ⟨by linarith, le_rfl⟩, by rw [h']; exact eY⟩
    · obtain ⟨a, ha, e, -⟩ := key ξ ⟨h, h'⟩
      exact ⟨a, Ioo_subset_Icc_self ha, e⟩
  have cl : ∀ a b : ℝ, IsClosed (G ⁻¹' (cis '' Icc a b)) := fun a b => ((isCompact_Icc.image hcis).isClosed).preimage hGc
  obtain ⟨ξ, hξ, ⟨a, ha, e1⟩, a', ha', e2⟩ := isPreconnected_closed_iff.1 (isPreconnected_Icc (a := X t) (b := Y t)) _ _ (cl x c) (cl c y)
    (fun ξ hξ => by
      obtain ⟨a, ha, e⟩ := hall ξ hξ
      rcases le_total a c with h | h
      · exact Or.inl ⟨a, ⟨ha.1, h⟩, e.symm⟩
      · exact Or.inr ⟨a, ⟨h, ha.2⟩, e.symm⟩)
    ⟨X t, ⟨le_rfl, hXY.le⟩, x, ⟨le_rfl, h1.le⟩, eX.symm⟩ ⟨Y t, ⟨hXY.le, le_rfl⟩, y, ⟨h2.le, le_rfl⟩, eY.symm⟩
  have h3 : a = a' := cis_inj (e1.trans e2.symm) (by rw [abs_lt]; constructor <;> linarith [ha.1, ha.2, ha'.1, ha'.2, hx.1, hy.2])
  have h4 : G ξ = cis c := by rw [← e1, show a = c by linarith [ha.2, ha'.1]]
  have hξi : ξ ∈ Ioo (X t) (Y t) := by
    refine ⟨hξ.1.lt_of_ne fun h => ?_, hξ.2.lt_of_ne fun h => ?_⟩
    · rw [← h] at h4
      have := cis_inj (eX.symm.trans h4) (by rw [abs_lt]; constructor <;> linarith [hx.1, hy.2]); linarith
    · rw [h] at h4
      have := cis_inj (eY.symm.trans h4) (by rw [abs_lt]; constructor <;> linarith [hx.1, hy.2]); linarith
  obtain ⟨b, -, e, hb⟩ := key ξ hξi
  have e' : cis b = cis c := e.symm.trans h4
  exact ⟨fun s hs => by rw [← e']; exact hb.1 s hs, by rw [← e']; exact hb.2⟩

/-- A later tip is a limit of the domain. -/
theorem tip_cl (hA : AllGen W) {u s : ℝ≥0} (h : u ≤ s) : radialTip W s ∈ closure (radialDomain W u) := by
  have h1 := RadSew.radialTip_add hA.cont (s := u) (r := s - u) (hA.gen0 u).1 ((allGen_shift hA u).gen0 (s - u)).1
  rw [add_tsub_cancel_of_le h] at h1
  rw [h1]
  have hm : radialTip (shiftW W u) (s - u) ∈ closure D := by
    have := N49_3Fin.norm_tip (allGen_shift hA u) (s - u)
    rw [show closure D = Metric.closedBall (0 : ℂ) 1 from closure_ball _ one_ne_zero, mem_closedBall_zero_iff]; exact this
  exact closure_mono (hA.gen0 u).2.2.1.mapsTo.image_subset (((hA.gen0 u).1 _ hm).mono subset_closure |>.mem_closure_image hm)

variable {p : ConeProfile} {r : Radial}

/-- What is used of a late time `v`, with the angle `α` of the collision point. -/
structure Lt (p : ConeProfile) (r : Radial) (v : ℝ≥0) (α : ℝ) : Prop where
  good : Good p r
  unt : ∀ s < T p r, r.untouched (markedWord p) s
  lt : v < T p r
  mem : α ∈ Ioo (r.W v) (r.W v + 2 * π)
  low : r.W v < r.V 0 v
  mark : r.V (lst p) v < α
  tip : radialTip (shiftW r.W v) (T p r - v) = cis α
  new : ∀ u, v ≤ u → u < T p r → r.tip u ≠ r.tip (T p r)
  inn : ∀ u, v ≤ u → u ≤ T p r → r.tip u ∈ D

variable {v : ℝ≥0} {α : ℝ} (h : Lt p r v α)
include h

theorem Lt.gen : AllGen r.W := h.good.sound.gen

theorem Lt.step {u : ℝ≥0} : r.tip (v + u) = r.inv v (radialTip (shiftW r.W v) u) :=
  RadSew.radialTip_add h.gen.cont (h.gen.gen0 v).1 ((allGen_shift h.gen v).gen0 u).1

theorem Lt.tipα : r.tip (T p r) = r.inv v (cis α) := by
  rw [← h.tip, ← h.step, add_tsub_cancel_of_le h.lt.le]

/-- The image of a point between the marks. -/
theorem Lt.span {θ : ℝ} (hθ : θ ∈ Ioo (r.V 0 v) (r.V (lst p) v)) : ∃ b ∈ Ioo 0 (2 * π), radialCoverInv r.W v θ = ((b : ℝ) : ℂ) ∧
    r.inv v (cis θ) = cis b ∧ Free r.W v b ∧ ∀ u ≤ T p r, r.tip u ≠ cis b := by
  have hu := h.unt v h.lt
  obtain ⟨b, hb, e⟩ := arc_range h.good hu hθ
  have e1 : r.inv v (cis θ) = cis b := by rw [N23_1Fin.cis_eq_exp b, ← e]; exact (exp_inv h.gen v θ).symm
  have h1 := (hu.2.2.2 θ hθ).1
  have hno : ∀ u ≤ v, r.tip u ≠ cis b := fun u hu' e2 => h1.2 ⟨u, ⟨zero_le, hu'⟩, e2.trans e1.symm⟩
  refine ⟨b, hb, e, e1, ⟨hno, ?_⟩, fun u hu' => ?_⟩
  · rw [← e1]
    have h2 := (h.gen.gen0 v).1 (cis θ) (RadSew.mem_closure_D_cis _)
    exact closure_mono (h.gen.gen0 v).2.2.1.mapsTo.image_subset (h2.mono subset_closure |>.mem_closure_image (RadSew.mem_closure_D_cis _))
  · rcases le_total u v with h3 | h3
    · exact hno u h3
    · intro e2
      have h4 := h.inn u h3 hu'
      rw [e2] at h4
      have h5 := mem_ball_zero_iff.1 h4
      rw [N60_2Fin.norm_cis] at h5; exact lt_irrefl _ h5

/-- Some point between the marks is free up to a given time before the collision. -/
theorem Lt.live {u : ℝ≥0} (hu : v + u < T p r) : ∃ x ∈ Ioo (r.V 0 v) (r.V (lst p) v), Free (shiftW r.W v) u x := by
  have hA := h.gen
  have hAs := allGen_shift hA v
  have hM := good_marks h.good
  have hle : v ≤ v + u := le_self_add
  have hvm : (v : ℝ) ∈ Icc (0 : ℝ) (v + u : ℝ≥0) := ⟨v.coe_nonneg, NNReal.coe_le_coe.2 hle⟩
  have e0 : ((v + u : ℝ≥0) : ℝ) - v = u := by rw [NNReal.coe_add]; ring
  have hflow : ∀ M : Angle, Flow (fun r' => r.W r'.toNNReal) (fun r' => M r'.toNNReal) (v + u : ℝ≥0) →
      Flow (fun x => shiftW r.W v x.toNNReal) (fun x => M (v + x.toNNReal)) u := fun M hF => by
    rw [← e0]
    exact N61_2Fin.flow_shift hF hvm (fun x hx => by rw [RadSew.toNNReal_add hx.1]; rfl) (fun x hx => by rw [RadSew.toNNReal_add hx.1])
  have FP := hflow _ (hM.flowP hA.cont (v + u))
  have FQ := hflow _ (hM.flowQ hA.cont (v + u))
  have hlt : r.V 0 (v + u) < r.V (lst p) (v + u) := good_apart h.good hu
  obtain ⟨θ, e1, ε, hε, hd, hg⟩ := between_at (ξ := (r.V 0 (v + u) + r.V (lst p) (v + u)) / 2) u.coe_nonneg (real_drv hAs.cont) FP FQ
    (fun x _ => hM.low _) (fun x _ => hM.high _) (by simp only [Real.toNNReal_coe]; linarith) (by simp only [Real.toNNReal_coe]; linarith)
  have F := flow_of_deriv u.coe_nonneg (real_drv hAs.cont).continuousOn hd fun r hr => ⟨by linarith [(hg r hr).1, hε.1], by linarith [(hg r hr).2, hε.1]⟩
  have a1 := start_lt u.coe_nonneg FP F (by simp only [Real.toNNReal_coe]; rw [e1]; linarith)
  have a2 := start_lt u.coe_nonneg F FQ (by simp only [Real.toNNReal_coe]; rw [e1]; linarith)
  simp only [Real.toNNReal_zero, add_zero] at a1 a2
  exact ⟨θ 0, ⟨a1, a2⟩, free_of_line hAs hε hd hg⟩

/-- **From `v` on the path does not touch the arc before `α`.** -/
theorem Lt.no_touch {u : ℝ≥0} (hu : u ≤ T p r - v) {θ : ℝ} (hθ : θ ∈ Ioo (r.V 0 v) α) : radialTip (shiftW r.W v) u ≠ cis θ := by
  have hlow := h.low
  have hm := h.mem
  have hvu : v + u ≤ T p r := by rw [← add_tsub_cancel_of_le h.lt.le]; gcongr
  rcases hu.eq_or_lt with rfl | hu'
  · intro e
    rw [h.tip] at e
    have := cis_inj e (by rw [abs_lt]; constructor <;> linarith [hθ.1, hθ.2, hm.2])
    linarith [hθ.2]
  have hvu' : v + u < T p r := by rw [← add_tsub_cancel_of_le h.lt.le]; gcongr
  rcases lt_or_ge θ (r.V (lst p) v) with h1 | h1
  · obtain ⟨b, -, -, e, -, hno⟩ := h.span ⟨hθ.1, h1⟩
    intro e2
    exact hno _ hvu (by rw [h.step, e2, e])
  · obtain ⟨x, hx, fx⟩ := h.live hvu'
    have e0 : shiftW r.W v 0 = r.W v := by unfold RadSew.shiftW; rw [add_zero]
    have fα : Free (shiftW r.W v) u α := by
      refine ⟨fun s hs e => ?_, ?_⟩
      · refine h.new (v + s) le_self_add ((add_le_add_right hs v).trans_lt hvu') ?_
        rw [h.step, e, h.tipα]
      · rw [← h.tip]; exact tip_cl (allGen_shift h.gen v) hu
    have := free_btw (allGen_shift h.gen v) (by rw [e0]; exact ⟨hlow.trans hx.1, by linarith [hx.2, h.mark, hm.2]⟩) (by rw [e0]; exact hm) fx fα
      ⟨hx.2.le.trans h1, hθ.2.le⟩
    exact this.1 u le_rfl

/-- **A point between the marks is cut off at the collision.** -/
theorem Lt.span_out {θ : ℝ} (hθ : θ ∈ Ioo (r.V 0 v) (r.V (lst p) v)) : cis θ ∉ closure (radialDomain (shiftW r.W v) (T p r - v)) := fun hc => by
  obtain ⟨b, -, -, e, -, hno⟩ := h.span hθ
  have hA := h.gen
  have hM := good_marks h.good
  have hsub : radialInv r.W v '' radialDomain (shiftW r.W v) (T p r - v) ⊆ radialDomain r.W (T p r) := by
    rintro _ ⟨z, hz, rfl⟩
    have hzD : z ∈ D := ((N64_1Fin.dom_facts (allGen_shift hA v) (T p r - v)).2.1 hz).1
    have h1 := (hA.gen0 v).2.2.1.mapsTo hzD
    have h2 := (hA.gen0 v).2.2.2.1.1 hzD
    have h3 := (RadSew.mem_radialDomain_add_iff (W := r.W) (s := v) (r := T p r - v) (z := radialInv r.W v z)).2 ⟨h1, by rw [h2]; exact hz⟩
    rwa [add_tsub_cancel_of_le h.lt.le] at h3
  have h4 : cis b ∈ closure (radialDomain r.W (T p r)) := by
    rw [← e]
    refine closure_mono hsub (((hA.gen0 v).1 _ (RadSew.mem_closure_D_cis _)).mono (fun z hz => ?_) |>.mem_closure_image hc)
    exact subset_closure ((N64_1Fin.dom_facts (allGen_shift hA v) (T p r - v)).2.1 hz).1
  refine N49_3Fin.endStep r.W (r.V 0) (r.V (lst p)) hA hM (T p r) ?_ b ⟨hno, h4⟩
  have hg : ∀ i : (markedWord p).Idx, r.V i.val (T p r) = r.W (T p r) := fun i => by
    have := h.good.full i
    unfold Radial.gap at this; rw [all_offset, add_zero] at this; linarith
  exact (hg (N72_3Fin.i0 p)).trans (hg (N72_3Fin.i1 p)).symm

/-- **Up to `b` the circle is free** beyond a free point. -/
theorem Lt.free_up {y b : ℝ} (hy : y ∈ Ioo 0 (2 * π)) (hb : b ∈ Ioo 0 (2 * π)) (fy : Free r.W v y) (fb : Free r.W v b) {c : ℝ} (hc : c ∈ Icc y b) :
    Free r.W v c ∧ ∀ u ≤ T p r, r.tip u ≠ cis c := by
  have h0 := h.good.sound.seed
  have h1 := free_btw h.gen (by rw [h0, zero_add]; exact hy) (by rw [h0, zero_add]; exact hb) fy fb hc
  refine ⟨h1, fun u hu e => ?_⟩
  rcases le_total u v with h3 | h3
  · exact h1.1 u h3 e
  · have h4 := h.inn u h3 hu
    rw [e] at h4
    have h5 := mem_ball_zero_iff.1 h4
    rw [N60_2Fin.norm_cis] at h5; exact lt_irrefl _ h5

end IGBlueprint.Lib.N72_7Fin.Abo
