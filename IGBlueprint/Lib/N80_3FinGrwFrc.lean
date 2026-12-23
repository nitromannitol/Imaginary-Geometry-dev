import IGBlueprint.Lib.N80_3FinGrwArm
import IGBlueprint.Lib.N79_1Retrace

/-!
# Node 80.3, `GrowStep`: the marked point of the new cut

`no_interval`: no interval of the circle is read into both arms.
`force_mark`: hence the marked point of the new cut and the marked point of the radial path agree.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real Classical NNReal

namespace IGBlueprint.Lib.N80_3Fin.Grw

open IGBlueprint IGBlueprint.Lib
open Clk Edg

variable {I J : AnnularCut} {e : PlaneRay} {Θ Θ' : ℂ → ℂ} {θ θ' : ℝ → ℝ} {C : Curve} {σ : ℝ → ℝ}

theorem cover_not_const (he : e.generated) {s : ℝ} (t : ℝ≥0) {c c' : ℝ} (hc : c < c') (b : ℂ)
    (h : ∀ y ∈ Icc c c', N23_1.radialCoverInv (e.inward s).W t (y : ℂ) = b) : False := by
  have hA := N28_1Fin.inward_allGen he s
  have k6 := (N23_1.radialCoverInv_spec hA.cont (hA.gen0 t)).2.2.2.2.2.1
  have hstep := ((he (s + t)).2.2.2 s (by simp)).2.2.2 t le_rfl
  refine ArcNonconstancy.not_const_on_arc (rec_disk he (s + t)).1 hc (e.inv s (pt (Complex.exp (Complex.I * b)))) fun β hβ => ?_
  have h1 := k6 (β : ℂ) (by simp)
  rw [h β (Ioo_subset_Icc_self hβ)] at h1
  have h2 : cis β ∈ closure D := by
    rw [show D = Metric.ball (0 : ℂ) 1 from rfl, closure_ball _ one_ne_zero, mem_closedBall_zero_iff]
    unfold cis; exact (Complex.norm_exp_ofReal_mul_I _).le
  have h3 := hstep.2.2 _ h2
  rw [show Complex.exp (Complex.I * (β : ℂ)) = cis β by unfold cis; rw [mul_comm]] at h1
  rw [h1]; exact h3

section
variable (hI : I.marked) (he : e.generated) (hst : I.stub = e.prefixTo I.time) (S : StripC I e Θ θ)
include hI he hst S

/-- **No interval is read into both arms.** -/
theorem no_interval (hC : Piece I e C σ) (t : ℝ≥0) {w x F F' : ℝ} (hF : F < F')
    (h1 : ∀ y ∈ Icc F F', (∃ s ∈ Icc (w - x) w, N23_1.radialCoverInv (e.inward I.time).W t (y : ℂ) = (s : ℂ)) ∨
      ∃ u ∈ Icc (0 : ℝ) 1, N23_1.radialCoverInv (e.inward I.time).W t (y : ℂ) = Θ (value (C.run u)))
    (h2 : ∀ y ∈ Icc F F', (∃ s ∈ Icc (w - 2 * π) (w - x), N23_1.radialCoverInv (e.inward I.time).W t (y : ℂ) = (s : ℂ)) ∨
      ∃ u ∈ Icc (0 : ℝ) 1, N23_1.radialCoverInv (e.inward I.time).W t (y : ℂ) = Θ (value (C.run u)) - 2 * π) : False := by
  have hm := hI.2.2.2.1
  have hA := N28_1Fin.inward_allGen he I.time
  have hnI : -Complex.I ≠ 0 := neg_ne_zero.2 Complex.I_ne_zero
  have k1 := (N23_1.radialCoverInv_spec hA.cont (hA.gen0 t)).1
  set L := N23_1.radialCoverInv (e.inward I.time).W t with hL
  set α : ℝ → ℂ := fun u => -Complex.I * Θ (value (C.run u)) with hα
  have hreal : ∀ s : ℝ, -Complex.I * (s : ℂ) = ((-s : ℝ) : ℂ) * Complex.I := fun s => by push_cast; ring
  obtain ⟨u1, u2, hu, hsub, h⟩ := N79_1RingEdge.retrace_interval (α := α) (d := -w) (f := x - w) (F := F) (F' := F')
    (φ := fun y => -Complex.I * L (y : ℂ))
    (continuousOn_const.mul (S.cont.comp (hC.cont_c hm) fun s hs => (hC.mem hm hs).1))
    (fun a ha b hb hab => hC.inj_c hm ha hb (S.inj (hC.mem hm ha).1 (hC.mem hm hb).1 (mul_left_cancel₀ hnI hab))) hF
    (continuousOn_const.mul (k1.comp Complex.continuous_ofReal.continuousOn fun y _ => by simp))
    (fun c c' hc _ b hb => cover_not_const he (s := I.time) t hc (Complex.I * b) fun y hy => by
      rw [← hb y hy, ← hL]; linear_combination (L (y : ℂ)) * Complex.I_sq)
    (fun y hy => by
      rcases h1 y hy with ⟨s, hs, h⟩ | ⟨u, hu, h⟩
      · exact Or.inl ⟨-s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, by simp only [h]; exact hreal s⟩
      · exact Or.inr ⟨u, hu, by simp only [h, hα]⟩)
    fun y hy => by
      rcases h2 y hy with ⟨s, hs, h⟩ | ⟨u, hu, h⟩
      · exact Or.inl ⟨-s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, by simp only [h]; exact hreal s⟩
      · exact Or.inr ⟨u, hu, by simp only [h, hα, N79_1RingEdge.τ]; ring⟩
  have ha := hsub ⟨le_rfl, hu.le⟩
  have hb := hsub ⟨hu.le, le_rfl⟩
  have h4 : radialTip (e.inward I.time).W '' Icc 0 (σ u1).toNNReal ∩ D = radialTip (e.inward I.time).W '' Icc 0 (σ u2).toNNReal ∩ D := by
    rw [hC.tips_eq hI he hst S ha, hC.tips_eq hI he hst S hb]
    ext z
    refine ⟨fun ⟨⟨u, hu', hz⟩, hD⟩ => ⟨⟨u, ⟨hu'.1, hu'.2.trans hu.le⟩, hz⟩, hD⟩, fun ⟨⟨u, hu', hz⟩, hD⟩ => ?_⟩
    rcases le_or_gt u u1 with h5 | h5
    · exact ⟨⟨u, ⟨hu'.1, h5⟩, hz⟩, hD⟩
    · have huI := hsub ⟨h5.le, hu'.2⟩
      rcases h u ⟨h5.le, hu'.2⟩ with h6 | ⟨v, hv, n, h6⟩
      · exfalso
        have h7 : (Θ (value (C.run u))).im = 0 := by simpa [hα] using h6
        have h8 := S.im0 _ (hC.mem hm huI).1 h7
        have h9 := (E_mem S (hC.mem hm huI).1).1 (by rw [← hz] at hD; exact hD)
        exact h9.ne' h8
      · refine ⟨⟨v, hv, ?_⟩, hD⟩
        rw [← hz]
        show Complex.exp _ = Complex.exp _
        refine Complex.exp_eq_exp_iff_exists_int.2 ⟨n, ?_⟩
        have h7 : -Complex.I * Θ (value (C.run u)) = -Complex.I * Θ (value (C.run v)) + n * (2 * π * Complex.I) := h6
        linear_combination h7
  have h6 := (N24_2.clock hA.cont hA.cont (hA.gen0 _) (hA.gen0 _) (dom_eq (hA.gen0 _) (hA.gen0 _) h4)).1
  have h7 := hC.strict hI he hst S ha hb hu
  have h8 := congrArg NNReal.toReal h6
  rw [Real.coe_toNNReal _ (hC.nonneg ha), Real.coe_toNNReal _ (hC.nonneg hb)] at h8
  exact h7.ne h8

variable (hJ : J.marked) (S' : StripC J e Θ' θ') {t : ℝ≥0} (ht : J.time = I.time + t)
include hJ S' ht

/-- **The marked point.** -/
theorem force_mark (hIs : I.separated) {w x V : ℝ} (hθ : θ I.driver = e.w I.time) (hw : e.w I.time = w) (hθf : θ I.force = w - x)
    (hC : Piece I e C σ) (h1 : σ 1 = t) (hθ' : θ' J.driver = (e.inward I.time).W t) (hgr : I.grownAlong C J)
    (hV : V ∈ Icc ((e.inward I.time).W t - 2 * π) ((e.inward I.time).W t))
    (hV1 : ∀ u ∈ Icc V ((e.inward I.time).W t), N23_1.radialCoverInv (e.inward I.time).W t (u : ℂ) ∈
      N23_1.radialCoverTip (e.inward I.time).W '' Icc 0 t ∪ Complex.ofReal '' Icc (w - x) w)
    (hV2 : ∀ u ∈ Icc ((e.inward I.time).W t) (V + fullTurn), N23_1.radialCoverInv (e.inward I.time).W t (u : ℂ) ∈
      N23_1.radialCoverTip (e.inward I.time).W '' Icc 0 t ∪ Complex.ofReal '' Icc w (w - x + fullTurn)) : θ' J.force = V := by
  have hm := hI.2.2.2.1
  have hA := N28_1Fin.inward_allGen he I.time
  obtain ⟨-, -, -, -, -, -, k7⟩ := N23_1.radialCoverInv_spec hA.cont (hA.gen0 t)
  obtain ⟨Φ, hc, hΦ, -, hd, hl, hr⟩ := hgr
  have hg := glue hI he hst S hJ S' ht hθ hC h1 hθ' hc hΦ hd
  have hread := fun (y : ℝ) (z : ℂ) hz hl => read_edge he S hJ S' (y := y) (z := z) (fun w hw => (hΦ w hw).1) hg hz hl
  have h0m : ∀ s : ℝ, ((s : ℂ) * Complex.I).re ∈ Ico 0 I.modulus := fun s => by simpa using hm
  have h2π : fullTurn = 2 * π := rfl
  -- the two arms of the strip
  have s1 : ∀ y ∈ Icc J.driver J.force, (∃ s ∈ Icc (w - x) w, N23_1.radialCoverInv (e.inward I.time).W t (θ' y : ℂ) = (s : ℂ)) ∨
      ∃ u ∈ Icc (0 : ℝ) 1, N23_1.radialCoverInv (e.inward I.time).W t (θ' y : ℂ) = Θ (value (C.run u)) := fun y hy => by
    obtain ⟨z, hz, hz'⟩ := hl y hy
    rcases arm_left hC.start hz with ⟨s, hs, rfl⟩ | ⟨u, hu, rfl⟩
    · rw [uIcc_of_ge (by linarith [hIs.1])] at hs
      refine Or.inl ⟨θ s, ⟨?_, ?_⟩, (hread y _ (h0m s) hz').trans (S.edge s)⟩
      · rw [← hθf]; exact S.anti.antitone hs.2
      · rw [← hw, ← hθ]; exact S.anti.antitone hs.1
    · exact Or.inr ⟨u, hu, hread y _ (hC.mem hm hu).1 hz'⟩
  have s2 : ∀ y ∈ Icc J.force (J.driver + fullTurn),
      (∃ s ∈ Icc (w - 2 * π) (w - x), N23_1.radialCoverInv (e.inward I.time).W t (θ' y : ℂ) = (s : ℂ)) ∨
      ∃ u ∈ Icc (0 : ℝ) 1, N23_1.radialCoverInv (e.inward I.time).W t (θ' y : ℂ) = Θ (value (C.run u)) - 2 * π := fun y hy => by
    obtain ⟨z, hz, hz'⟩ := hr y hy
    rcases arm_right hC.start (fun u hu => (hC.mem hm hu).2) hz with ⟨s, hs, rfl⟩ | ⟨u, hu, rfl⟩
    · rw [uIcc_of_le (by linarith [hIs.2])] at hs
      refine Or.inl ⟨θ s, ⟨?_, ?_⟩, (hread y _ (h0m s) hz').trans (S.edge s)⟩
      · rw [← hw, ← hθ, ← S.perθ]; exact S.anti.antitone hs.2
      · rw [← hθf]; exact S.anti.antitone hs.1
    · refine Or.inr ⟨u, hu, (hread y _ ?_ hz').trans (S.per _ (hC.mem hm hu).1)⟩
      simpa using (hC.mem hm hu).1
  -- the two arms of the radial path
  have htip : ∀ z ∈ N23_1.radialCoverTip (e.inward I.time).W '' Icc 0 t, ∃ u ∈ Icc (0 : ℝ) 1, z = Θ (value (C.run u)) := by
    rintro _ ⟨v, hv, rfl⟩
    have h3 : (v : ℝ) ∈ Icc (σ 0) (σ 1) := by rw [hC.zero, h1]; exact ⟨v.2, NNReal.coe_le_coe.2 hv.2⟩
    obtain ⟨u, hu, huv⟩ := intermediate_value_Icc zero_le_one hC.cont h3
    have h4 := hC.lift_eq hI he hst S hθ hu
    rw [huv, Real.toNNReal_coe] at h4
    exact ⟨u, hu, h4⟩
  have v1 : ∀ u ∈ Icc V ((e.inward I.time).W t), (∃ s ∈ Icc (w - x) w, N23_1.radialCoverInv (e.inward I.time).W t (u : ℂ) = (s : ℂ)) ∨
      ∃ v ∈ Icc (0 : ℝ) 1, N23_1.radialCoverInv (e.inward I.time).W t (u : ℂ) = Θ (value (C.run v)) := fun u hu => by
    rcases hV1 u hu with h | ⟨s, hs, h⟩
    · exact Or.inr (htip _ h)
    · exact Or.inl ⟨s, hs, h.symm⟩
  have v2 : ∀ u ∈ Icc ((e.inward I.time).W t - 2 * π) V,
      (∃ s ∈ Icc (w - 2 * π) (w - x), N23_1.radialCoverInv (e.inward I.time).W t (u : ℂ) = (s : ℂ)) ∨
      ∃ v ∈ Icc (0 : ℝ) 1, N23_1.radialCoverInv (e.inward I.time).W t (u : ℂ) = Θ (value (C.run v)) - 2 * π := fun u hu => by
    have h3 := k7 (u : ℂ) 1
    rw [Int.cast_one, mul_one, show (u : ℂ) + 2 * π = ((u + 2 * π : ℝ) : ℂ) by push_cast; ring] at h3
    rcases hV2 (u + 2 * π) ⟨by linarith [hu.1], by rw [h2π]; linarith [hu.2]⟩ with h | ⟨s, hs, h⟩
    · obtain ⟨v, hv, h⟩ := htip _ h
      exact Or.inr ⟨v, hv, by rw [← h, h3]; ring⟩
    · rw [h2π] at hs
      exact Or.inl ⟨s - 2 * π, ⟨by linarith [hs.1], by linarith [hs.2]⟩, by push_cast; rw [h, h3]; ring⟩
  -- points of the strip edge
  have hJf := hJ.2.2.2.2.2.2.1
  have surj : ∀ a b : ℝ, a ≤ b → ∀ u ∈ Icc (θ' b) (θ' a), ∃ y ∈ Icc a b, θ' y = u := fun a b hab u hu =>
    intermediate_value_Icc' hab S'.contθ.continuousOn hu
  have hend : θ' (J.driver + fullTurn) = (e.inward I.time).W t - 2 * π := by rw [h2π, S'.perθ, hθ']
  rcases lt_trichotomy (θ' J.force) V with h | h | h
  · refine (no_interval hI he hst S hC t (w := w) (x := x) h (fun y hy => ?_) fun y hy => v2 y ⟨?_, hy.2⟩).elim
    · obtain ⟨y', hy', rfl⟩ := surj J.driver J.force (by linarith [hJf.1]) y ⟨hy.1, by rw [hθ']; exact hy.2.trans hV.2⟩
      exact s1 y' hy'
    · rw [← hend]; exact (S'.anti.antitone (by linarith [hJf.2])).trans hy.1
  · exact h
  · refine (no_interval hI he hst S hC t (w := w) (x := x) h (fun y hy => v1 y ⟨hy.1, ?_⟩) fun y hy => ?_).elim
    · rw [← hθ']; exact hy.2.trans (S'.anti.antitone (by linarith [hJf.1]))
    · obtain ⟨y', hy', rfl⟩ := surj J.force (J.driver + fullTurn) (by linarith [hJf.2]) y ⟨by rw [hend]; exact hV.1.trans hy.1, hy.2⟩
      exact s2 y' hy'

end

end IGBlueprint.Lib.N80_3Fin.Grw
