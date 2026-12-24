import IGBlueprint.Lib.N69_2FinResE

/-!
# Node 69.2: the first step after the landing

**`resume_det`**: a walk (`Spot`) lands with the last part of the ray of the arrival `a`. Then the walk after the landing and the first step of the marked continuation at
the chosen corner, seen in the slit chart, agree at the start. If the weight of the corner is at most `-2` both run along the real line, otherwise both are
flow lines of the same field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin (turnW ready_iff)
open IGBlueprint.Lib.N62_7Fin (Slit)
open IGBlueprint.Lib.N62_8Fin (Sample Rigid Reads)
open IGBlueprint.Lib.N59_1Fin (Tested Near LandsAt Restart clean arc_image arc_open)
open IGBlueprint.Lib.N65_4Fin (Spot)
open IGBlueprint.Lib.N69_1Fin (arc_clock)

variable {a : Arrival}

theorem part_pre (Y : Curve) {x b : ℝ} (hxb : x ≤ b) (hb : b ≤ 1) (h1 : x < 1) : (Y.part x b).Prefix (Y.part x 1) := by
  obtain ⟨κ, k0, k1, k2, -⟩ := arc_clock (G := Y.run) (a := x) (c := 1) h1 (N17_2Window.continuous_run Y).continuousOn
  have h1 := k2 x b le_rfl hxb hb
  have h2 := (k2 b 1 hxb hb le_rfl).1
  rw [k0] at h1; rw [k1] at h2
  exact ⟨κ b, ⟨h1.1, h2⟩, h1.2⟩

/-- **The reading of the walk just after the landing is the weight of the corner.** -/
theorem near_weight (hk : 0 < a.k) (hb : a.b.valid) (hx : a.x ∉ a.b.changes) {σ : Side} {α : ℝ}
    (htie : σ.opp.sign * lam a.k - α * chi a.k = arriveHeight a.k a.index σ - a.θ * chi a.k) {Q : ℝ → Prop} (h : Near (clean a.b) a.k α σ a.x Q) :
    Q (a.forwardWeight σ) := by
  have hl := N4_3.lam_pos hk
  have hne : (𝓝[{x | 0 < σ.sign * (x - a.x)}] a.x).NeBot := by
    cases σ
    · have : {x : ℝ | 0 < Side.left.sign * (x - a.x)} = Iio a.x := by
        ext x; show 0 < (-1:ℝ) * (x - a.x) ↔ x < a.x; constructor <;> intro h <;> linarith
      rw [this]; infer_instance
    · have : {x : ℝ | 0 < Side.right.sign * (x - a.x)} = Ioi a.x := by
        ext x; show 0 < (1:ℝ) * (x - a.x) ↔ a.x < x; constructor <;> intro h <;> linarith
      rw [this]; infer_instance
  have h1 : ∀ᶠ x in 𝓝 a.x, (clean a.b).value x = a.b.value a.x := by
    filter_upwards [eventually_eventually_nhds.2 (hb _ hx)] with x hx
    exact N5_2Fin.limR_eq (hx.filter_mono nhdsWithin_le_nhds)
  obtain ⟨x, h2, h3⟩ := (h.and (h1.filter_mono nhdsWithin_le_nhds)).exists
  unfold Steps.reading at h2
  rw [h3] at h2
  have e : a.c + a.cornerShift σ = a.b.value a.x + α * chi a.k := by
    show a.b.value a.x + a.θ * chi a.k + (-σ.sign * lam a.k - arriveHeight a.k a.index σ) = _
    cases σ <;> simp only [Side.opp, Side.sign] at htie ⊢ <;> linarith
  unfold Arrival.forwardWeight
  rw [e]
  rwa [show -1 + σ.sign * (a.b.value a.x + α * chi a.k) / lam a.k = σ.sign * (a.b.value a.x + α * chi a.k) / lam a.k - 1 by ring] at h2

theorem resume_det (S : Slit a.stem a.z a.x a.port a.seam) (hk : flowing a.k) (hb : a.b.valid) (hx : a.x ∉ a.b.changes)
    {C : Set Sample} (hR : Rigid a.k C) (hC : ∀ p ∈ C, Reads a.k p.1 p.2.2)
    (hst : let W := turnW a.k ((sngD a).word a.k 0 0) 0
      W.ready → Tested a.k (bothOf C) W (sampleStage (a.k, W, sngU a a.unzipped)) (sngU a a.unzipped))
    {α : ℝ} (htie : a.chosen.opp.sign * lam a.k - α * chi a.k = arriveHeight a.k a.index a.chosen - a.θ * chi a.k)
    {W A : Curve} {r t b c : ℝ} (hSp : Spot (bothOf C) a.k α (clean a.b) (shift a.h (α * chi a.k)) r W A a.chosen t a.x) (hlan : LandsAt A t)
    (hbI : b ∈ Ico (0 : ℝ) t) (hcI : c ∈ Ico (0 : ℝ) 1) (h : A.part b t = a.stem.part c 1) :
    ∃ q ∈ Ioc t 1, (A.part t q).initialAgreement
      ((Outward.step a.k [lt0] (Outward.initial a.k (sngD a) (sngU a a.unzipped))).state.past.map (a.place a.chosen)) := by
  obtain ⟨c1, c2⟩ := single_near S hk hb hx
  have c1 : ((sngD a).word a.k 0 0).cum .left 0 = 0 := c1
  have c2 : ((sngD a).word a.k 0 0).cum .right 0 = a.forwardWeight a.chosen := c2
  have ho := N5_2.word_ordered (sngD a) a.k 0 0
  have ho' := N42_1Fin.turnW_ordered (k := a.k) ho 0
  have e1 : (turnW a.k ((sngD a).word a.k 0 0) 0).cum .left 0 = 0 := by rw [N63_4Fin.turn_cum]; exact c1
  have e2 : (turnW a.k ((sngD a).word a.k 0 0) 0).cum .right 0 = a.forwardWeight a.chosen := by rw [N63_4Fin.turn_cum]; exact c2
  rcases hSp.go with ⟨hN, y', hy', hgo⟩ | ⟨hN, q, hq, hgo, -⟩
  · -- both run along the line
    have hw := near_weight hk.1 hb hx htie hN
    have hnr : ¬ (turnW a.k ((sngD a).word a.k 0 0) 0).ready := fun hr => by
      have := (ready_iff.1 hr).2 .right
      rw [e2] at this; linarith
    have key : ∀ D : Curve, D.Simple → D.start = pt 0 → D.trace ⊆ closure half → (∀ p ∈ D.trace, p = pole ∨ ∃ x, p = realPt x ∧ 0 ≤ x) →
        ∃ q ∈ Ioc t 1, (A.part t q).initialAgreement (D.map (a.place a.chosen)) := fun D d1 d2 d3 d4 => by
      obtain ⟨x, x1, x2, x3⟩ := place_go S a.chosen d1 d2 d3 d4 hy'
      obtain ⟨q, hq, hq'⟩ := hgo x x1 x2
      have hne : a.x ≠ x := fun e => by rw [e, sub_self, mul_zero] at x1; exact lt_irrefl _ x1
      refine ⟨q, hq, linePiece a.x x, ?_, ?_, x3⟩
      · rw [← hq']; exact N59_1Fin.arc_nontrivial hSp.simple hSp.time.1.le hq.1 hq.2
      · rw [hq']; exact ⟨1, ⟨zero_le_one, le_rfl⟩, N1_1.part_zero_one _⟩
    obtain ⟨-, h1 | ⟨e, he, h1⟩⟩ := step_line (f := sngU a a.unzipped) ho (by rw [e1]; norm_num) hnr
    · rw [h1]
      have htr : ∀ p ∈ (alongRay .right).trace, p = pole ∨ ∃ x, p = realPt x ∧ 0 ≤ x := fun p hp => by
        rw [N7_3Fin.alongRay_trace] at hp
        rcases hp with hp | ⟨x, hx, rfl⟩
        · exact Or.inl hp
        · exact Or.inr ⟨x, rfl, by have h3 : 0 ≤ (1:ℝ) * x := hx; rwa [one_mul] at h3⟩
      refine key _ (N7_3Fin.alongRay_simple _) (N14_1.alongRay_start _) (fun p hp => ?_) htr
      rcases htr p hp with rfl | ⟨x, rfl, -⟩
      · exact N1_1.pole_mem_closure_half
      · exact N7_3Fin.realPt_mem x
    · rw [h1]
      have htr : ∀ p ∈ (linePiece 0 e).trace, ∃ x, p = realPt x ∧ 0 ≤ x := fun p hp => by
        rw [Slit.line_trace, uIcc_of_le he.le] at hp
        obtain ⟨x, hx, rfl⟩ := hp
        exact ⟨x, rfl, hx.1⟩
      refine key _ (N59_1Fin.line_simple he.ne).1 ?_ (fun p hp => ?_) fun p hp => Or.inr (htr p hp)
      · rw [(N59_1Fin.line_simple he.ne).2]; unfold realPt; rw [Complex.ofReal_zero]
      · obtain ⟨x, rfl, -⟩ := htr p hp; exact N7_3Fin.realPt_mem x
  · -- both are flow lines
    have hw := near_weight hk.1 hb hx htie hN
    have hr : (turnW a.k ((sngD a).word a.k 0 0) 0).ready := ready_iff.2 ⟨ho', fun s => by
      cases s
      · rw [e1]; norm_num
      · rw [e2]; exact hw⟩
    have hT := hst hr
    rw [step_ready hr hT]
    obtain ⟨f, θ, w₁, c₁, h', F, tA, k1, rfl, k3, k4, k5, k6, k7, k8, -⟩ := hgo (Or.inl hlan)
    obtain ⟨ρ, hρ, hρ1, hd⟩ := land_disc S hSp.simple hSp.time hbI hcI h hSp.real hSp.off a.chosen
    refine ⟨q, hq, ?_⟩
    rw [← k8]
    exact flow_go S hk.1 hR hC htie tA hρ hρ1 hd k1 hT.self k3 k4 (N4_1.trace_path_subset hT.reg.gen) k5 k6 k7

end IGBlueprint.Lib.N69_2Fin
