import IGBlueprint.Lib.N72_7FinFnrCmp
import IGBlueprint.Lib.N72_7FinFnrSma
import IGBlueprint.Lib.N72_7FinFnrClk
import IGBlueprint.Lib.N72_4FinGeo

/-!
# Node 72.7, `GlueStep`

`glueStep`: the start of the pair at a landing `τ` shortly before the visit `S` of the foot, brought back by the map of the cover, is the picture at the foot. The landing of a
rational level is before `S`: else the pair after `S` would visit the line left of its tip (`Start.neg`), that is: points of the line beyond the foot.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Fnr

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.RadSew
open IGBlueprint.Lib.N23_1 (radialCoverTip radialCoverInv)
open IGBlueprint.Lib.N23_1Fin (AllGen coverStep coverTip_step tip_step coverStep_near)
open IGBlueprint.Lib.N72_3Fin (Fit T Good)
open IGBlueprint.Lib.N72_3Fin.Lap (em)
open IGBlueprint.Lib.N72_3Fin.Roo (cv)
open IGBlueprint.Lib.N72_4Fin (fut Fut)
open IGBlueprint.Lib.N72_7Fin.Fot (Extreme bp)
open QuantumZipper (H Hbar)

variable {p : ConeProfile} {δ ρ : ℝ} {u : DiskPair} {t : ℝ≥0} {g : HField} {m : SphereMap} {e : ℂ → ℝ} {V : Window} {O : Region} {κ : ℝ}

theorem ft_pos : 0 < fullTurn := by unfold fullTurn; positivity

theorem tip_cv (r : Radial) (t : ℝ≥0) : radialCoverTip r.W t = r.W 0 + fullTurn * cv r t := by
  unfold cv; rw [mul_div_cancel₀ _ ft_ne]; ring

theorem em_cv {r : Radial} (hA : AllGen r.W) (s v : ℝ≥0) : Et r s (pt (cv (r.rest s) v)) = pt (cv r (s + v)) := by
  rw [Et_pt]
  congr 1
  show (N72_3Fin.Lap.em r.W s (cv (r.rest s) v) - r.W 0) / fullTurn = (radialCoverTip r.W (s + v) - r.W 0) / fullTurn
  have h1 := coverTip_step hA (u := s) (v := s + v) le_self_add
  rw [add_tsub_cancel_left] at h1
  have h2 := tip_cv (r.rest s) v
  rw [show (r.rest s).W 0 = r.W s by show r.W (s + 0) = _; rw [add_zero]] at h2
  rw [h1, show radialCoverTip (shiftW r.W s) v = radialCoverTip (r.rest s).W v from rfl, h2]
  unfold N72_3Fin.Lap.em fullTurn; push_cast; rfl

theorem cv_rest {r : Radial} (s v : ℝ≥0) : (fullTurn : ℂ) * cv (r.rest s) v = coverStep r.W s (s + v) (r.W (s + v)) - r.W s := by
  have h1 := tip_step (W := r.W) s (s + v) le_self_add
  rw [add_tsub_cancel_left] at h1
  have h2 := tip_cv (r.rest s) v
  rw [show (r.rest s).W 0 = r.W s by show r.W (s + 0) = _; rw [add_zero]] at h2
  rw [← h1, show radialCoverTip (shiftW r.W s) v = radialCoverTip (r.rest s).W v from rfl, h2]; ring

theorem cv_zero {r : Radial} (hA : AllGen r.W) : cv r 0 = 0 := by
  unfold cv; rw [N23_1.radialCoverTip_zero hA.cont (hA.gen0 0), sub_self, zero_div]

theorem cv_im {r : Radial} (hA : AllGen r.W) (t : ℝ≥0) : 0 ≤ (cv r t).im := by
  unfold cv
  rw [Complex.div_ofReal_im, Complex.sub_im, Complex.ofReal_im, sub_zero]
  have h := N23_1Fin.radialCoverTip_im_nonneg' hA 0 t
  rw [N23_1Fin.shiftW_zero] at h
  exact div_nonneg h ft_pos.le

/-- The composed chart is increasing on the left line. -/
theorem cmp_line {x : ℝ} (hF : Flank u.1 t x) (hx2 : δ ≤ 1 - x) (h : Start p δ ρ (aft p u t) g m e V O κ) :
    ∃ l : ℝ → ℝ, StrictMonoOn l (Ioo (-κ) 0) ∧ ∀ y ∈ Ioo (-κ) 0, cmp u t m (realPt y) = realPt (l y) ∧ l y ∈ Ioo (-1 : ℝ) 0 ∧ ∀ c : ℝ, Et u.1 t (pt 0) = realPt c → l y < c := by
  obtain ⟨μ, h1, h2⟩ := h.real
  obtain ⟨ν, n1, n2⟩ := hF.line
  have hκ := h.pos
  have hsub : Ioo (-κ) 0 ⊆ Icc (-κ) κ := fun y hy => ⟨hy.1.le, by linarith [hy.2]⟩
  have hμ : ∀ y ∈ Ioo (-κ) 0, μ y ∈ Ioo (x - 1) 0 := fun y hy => by
    obtain ⟨c, c1, c2, c3⟩ := h.mu hy
    have h3 : μ y = c := by have := OnePoint.coe_injective ((h2 y (hsub hy)).symm.trans c1); exact_mod_cast this
    rw [h3]; exact ⟨by linarith, c2⟩
  have h0 : (0 : ℝ) ∈ Ioc (x - 1) 0 := ⟨by linarith [hF.gap.2], le_rfl⟩
  refine ⟨ν ∘ μ, fun a ha b hb hab => n1 ⟨(hμ a ha).1, (hμ a ha).2.le⟩ ⟨(hμ b hb).1, (hμ b hb).2.le⟩ (h1 (hsub ha) (hsub hb) hab), fun y hy => ?_⟩
  have h3 := n2 _ ⟨(hμ y hy).1, (hμ y hy).2.le⟩
  refine ⟨by show Et u.1 t (m (realPt y)) = _; rw [h2 y (hsub hy)]; exact h3.1, h3.2, fun c hc => ?_⟩
  have h4 := (n2 0 h0).1
  rw [show realPt 0 = pt 0 by show pt _ = _; rw [Complex.ofReal_zero], hc] at h4
  have h5 : c = ν 0 := by have := OnePoint.coe_injective h4; exact_mod_cast this
  rw [h5]; exact n1 ⟨(hμ y hy).1, (hμ y hy).2.le⟩ h0 (hμ y hy).2

/-- **After a time with a start, a real point left of the tip is visited at once.** -/
theorem beyond (hA : AllGen u.1.W) {x : ℝ} (hF : Flank u.1 t x) (hx2 : δ ≤ 1 - x) (hρ : 0 < ρ) (h : Start p δ ρ (aft p u t) g m e V O κ) {c : ℝ} (hc : cv u.1 t = c) :
    ∃ t' : ℝ≥0, ∃ y : ℝ, cv u.1 t' = y ∧ y < c := by
  have hA' : AllGen (u.1.rest t).W := N28_1Fin.allGen_shift hA t
  -- a short time
  have h1 : ∀ᶠ v in 𝓝 (0 : ℝ≥0), ‖cv (u.1.rest t) v‖ < ρ := by
    refine (cv_cont hA').norm.continuousAt.eventually_lt continuousAt_const ?_
    rw [cv_zero hA', norm_zero]; exact hρ
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 h1
  set a : ℝ≥0 := ⟨ε / 2, by positivity⟩ with ha
  have ha0 : 0 < a := show (0 : ℝ) < ε / 2 by positivity
  obtain ⟨α, a1, a2, a3, a4, a5⟩ := h.path a ha0 fun s hs => h2 (by
    rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg s.coe_nonneg]
    have : (s : ℝ) ≤ ε / 2 := NNReal.coe_le_coe.2 hs
    linarith)
  have hαa : 0 < α a := by rw [← a3]; exact a2 ⟨le_rfl, bot_le⟩ ⟨bot_le, le_rfl⟩ ha0
  obtain ⟨v, hv, y, hy, e1⟩ := h.neg _ hαa
  obtain ⟨s, hs, e2⟩ := intermediate_value_Icc (bot_le : (0 : ℝ≥0) ≤ a) a1 (show v ∈ Icc (α 0) (α a) by rw [a3]; exact ⟨hv.1.le, hv.2.le⟩)
  have e3 := a5 s hs
  rw [e2, e1] at e3
  have hsρ : ‖cv (u.1.rest t) s‖ < ρ := h2 (by
    rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg s.coe_nonneg]
    have : (s : ℝ) ≤ ε / 2 := NNReal.coe_le_coe.2 hs.2
    linarith)
  obtain ⟨ζ, z1, z2⟩ := h.near (realPt y) (N4_5.pt_mem_closure_half (by simp)) _ hsρ e3
  have z3 : (y : ℂ) = ζ := OnePoint.coe_injective z1
  rw [← z3, Complex.norm_real, Real.norm_eq_abs] at z2
  obtain ⟨l, -, l2⟩ := cmp_line hF hx2 h
  obtain ⟨l3, -, l5⟩ := l2 y ⟨(abs_lt.1 z2).1, hy⟩
  have e4 : Et u.1 t (pt 0) = realPt c := by
    have := em_cv hA t 0
    rw [cv_zero hA', add_zero, hc] at this; exact this
  refine ⟨t + s, l y, OnePoint.coe_injective ?_, l5 c e4⟩
  show pt (cv u.1 (t + s)) = realPt (l y)
  rw [← em_cv hA, ← l3]
  show _ = Et u.1 t (m (realPt y))
  rw [e3]; rfl

/-- **The picture from a landing before the foot.** -/
theorem spot_at (hK : 0 < p.K) (hA : AllGen u.1.W) {d : ConeCollision} (hfld : d.field = u.2) {β : ℝ≥0 → ℝ} (b1 : Continuous β) (b2 : StrictMono β) (b3 : ∀ t, 0 ≤ β t ∧ β t < 1)
    (b4 : ∀ v ∈ Ico (0 : ℝ) 1, ∃ t, β t = v) (b5 : ∀ t, d.future.run (β t) = pt (cv u.1 t)) (b6 : d.future.run 1 = pole) {S τ a₁ : ℝ≥0} (hτ : τ < S)
    (hS : cv u.1 S = d.foot) (hS1 : ∀ t, cv u.1 t = d.foot → t = S) (hl : ∀ (t : ℝ≥0) (y : ℝ), cv u.1 t = y → d.foot ≤ y) (hq0 : d.foot < 0) {x : ℝ} (hF : Flank u.1 τ x)
    (hδ : δ ≤ 1 / 2) (hx1 : δ ≤ x) (hx2 : δ ≤ 1 - x) (h : Start p δ ρ (aft p u τ) g m e V O κ) (ha : S < τ + a₁) (hsm : ∀ v ≤ a₁, ‖cv (u.1.rest τ) v‖ < ρ) :
    ∃ (e' : ℂ → ℝ) (q v₀ v₁ σ₀ σ₁ : ℝ), Spot p (u.1.W 0) d g (cmp u τ m) e' V O q v₀ v₁ σ₀ σ₁ := by
  have hA' : AllGen (u.1.rest τ).W := N28_1Fin.allGen_shift hA τ
  obtain ⟨c1, c2, c3, e', c4, c5, c6⟩ := cmp_of hK hA hF hδ hx1 hx2 h
  obtain ⟨l, l1, l2⟩ := cmp_line hF hx2 h
  set a := S - τ with haD
  have hSa : τ + a = S := add_tsub_cancel_of_le hτ.le
  have ha0 : 0 < a := tsub_pos_of_lt hτ
  have haa : a < a₁ := by rw [← hSa] at ha; exact lt_of_add_lt_add_left ha
  have ha₁ : 0 < a₁ := ha0.trans haa
  obtain ⟨α, r1, r2, r3, r4, r5⟩ := h.path a₁ ha₁ hsm
  have i0 : (0 : ℝ≥0) ∈ Icc 0 a₁ := ⟨le_rfl, bot_le⟩
  have ia : a ∈ Icc 0 a₁ := ⟨bot_le, haa.le⟩
  have i1 : a₁ ∈ Icc 0 a₁ := ⟨bot_le, le_rfl⟩
  have v0 : 0 < α a := by rw [← r3]; exact r2 i0 ia ha0
  have v1 : α a < α a₁ := r2 ia i1 haa
  have hrun : ∀ s ∈ Icc 0 a₁, cmp u τ m ((bp p.K g).run (α s)) = pt (cv u.1 (τ + s)) := fun s hs => by
    show Et u.1 τ (m _) = _
    rw [r5 s hs]; exact em_cv hA τ s
  have hαI : ∀ s ∈ Icc 0 a₁, α s ∈ Icc (0 : ℝ) 1 := fun s hs => ⟨by rw [← r3]; exact r2.monotoneOn i0 hs hs.1, (r2.monotoneOn hs i1 hs.2).trans r4.le⟩
  have hcl : ∀ s ∈ Icc 0 a₁, (bp p.K g).run (α s) ∈ closure half := fun s hs => h.upper ⟨_, hαI s hs, rfl⟩
  have hnear : ∀ s ∈ Icc 0 a₁, ∃ ζ : ℂ, (bp p.K g).run (α s) = pt ζ ∧ ‖ζ‖ < κ := fun s hs => h.near _ (hcl s hs) _ (hsm s hs.2) (r5 s hs)
  have hsurj : ∀ v ∈ Icc (0 : ℝ) (α a₁), ∃ s ∈ Icc 0 a₁, α s = v := fun v hv => intermediate_value_Icc i1.1 r1 (by rw [r3]; exact hv)
  -- the foot in the chart
  have f0 := hrun a ia
  rw [hSa, hS] at f0
  obtain ⟨ζ, z1, z2⟩ := hnear a ia
  have hζ0 : 0 ≤ ζ.im := N59_2Fin.closure_half_im (z1 ▸ hcl a ia)
  have hζr : ζ.im = 0 := by
    rcases hζ0.eq_or_lt with h1 | h1
    · exact h1.symm
    exfalso
    have h2 := c3 ⟨pt ζ, ⟨ζ, h1, rfl⟩, rfl⟩
    rw [← z1, f0] at h2
    exact N7_3Fin.realPt_not_half _ h2
  set q := ζ.re with hq
  have eζ : ζ = (q : ℂ) := Complex.ext (by simp [hq]) (by simp [hζr])
  have hqκ : |q| < κ := by rw [eζ, Complex.norm_real] at z2; exact z2
  have hqa := abs_lt.1 hqκ
  have ev : (bp p.K g).run (α a) = realPt q := by rw [z1, eζ]; rfl
  have hq1 : q < 0 := by
    obtain ⟨μ, m1, m2⟩ := h.real
    have hκ := h.pos
    have j0 : (0 : ℝ) ∈ Icc (-κ) κ := ⟨by linarith, hκ.le⟩
    have jq : q ∈ Icc (-κ) κ := ⟨hqa.1.le, hqa.2.le⟩
    have h1 := r5 a ia
    rw [ev, m2 q jq] at h1
    have h2 : cv (u.1.rest τ) a = (μ q : ℝ) := (OnePoint.coe_injective h1).symm
    have h3 : μ 0 = 0 := by
      have h4 := m2 0 j0
      rw [show realPt 0 = pt 0 by show pt _ = _; rw [Complex.ofReal_zero], h.zero] at h4
      have h6 := OnePoint.coe_injective h4
      exact_mod_cast h6.symm
    by_contra hn
    have h4 := m1.monotoneOn j0 jq (not_lt.1 hn)
    rw [h3] at h4
    have h5 : μ q < 1 := by
      obtain ⟨c, k1, -, k3⟩ := h.pt_of (z := realPt q) (N4_5.pt_mem_closure_half (by simp))
      have k4 : ((μ q : ℝ) : ℂ) = c := OnePoint.coe_injective ((m2 q jq).symm.trans k1)
      rw [← k4, Complex.norm_real, Real.norm_eq_abs] at k3
      linarith [(abs_lt.1 k3).2]
    have h6 := cv_rest (r := u.1) τ a
    rw [hSa, h2] at h6
    have h7 : coverStep u.1.W τ S (u.1.W S) = ((u.1.W τ + fullTurn * μ q : ℝ) : ℂ) := by push_cast; rw [h6]; ring
    have hft := ft_pos
    refine foot_left hA hτ (q := u.1.W 0 + fullTurn * d.foot) (by rw [tip_cv, hS]; push_cast; ring) (by nlinarith) (fun t ht h8 => ?_) (fun t ht h8 => ?_) ?_
    · rw [tip_cv] at h8
      push_cast at h8
      exact ht.ne (hS1 t (mul_left_cancel₀ ft_ne (add_left_cancel h8)))
    · rw [tip_cv] at h8
      have h9 : cv u.1 t = ((d.foot - 1 : ℝ) : ℂ) := by
        refine mul_left_cancel₀ ft_ne (add_left_cancel (h8.trans ?_))
        rw [show (2 * π : ℝ) = fullTurn from rfl]; push_cast; ring
      linarith [hl t _ h9]
    · rw [h7, Complex.ofReal_im, Complex.ofReal_re]
      refine ⟨rfl, by nlinarith, ?_⟩
      show _ ≤ u.1.W τ + fullTurn
      nlinarith
  have hqm : q ∈ Ioo (-κ) 0 := ⟨hqa.1, hq1⟩
  have elq : l q = d.foot := by
    have h1 := (l2 q hqm).1
    rw [← ev, f0] at h1
    have := OnePoint.coe_injective h1
    exact_mod_cast this.symm
  refine ⟨e', q, α a, α a₁, β τ, β (τ + a₁), ⟨c1, c2, c3, by rw [← ev]; exact f0, ?_, ⟨hq1, ⟨v0, v1, r4⟩, ev, ?_, ?_, ?_⟩, ⟨(b3 τ).1, b2 (lt_add_of_pos_right _ ha₁), (b3 _).2.le⟩, ?_, ?_, c4, c5 q hqm, h.opn, h.win,
    h.here q hqm, by rw [hfld]; exact c6⟩⟩
  · -- the line
    refine ⟨min (-q) (q + κ) / 2, by have := lt_min (neg_pos.2 hq1) (show 0 < q + κ by linarith); positivity, fun y hy => ?_⟩
    have k1 := min_le_left (-q) (q + κ)
    have k2 := min_le_right (-q) (q + κ)
    have h1 := l2 y ⟨by linarith [hy.1], by linarith [hy.2]⟩
    exact ⟨l y, h1.2.1, h1.1.symm⟩
  · -- the last point
    intro v hv y hy
    obtain ⟨s, hs, rfl⟩ := hsurj v hv
    by_contra hn
    have hn := not_le.1 hn
    obtain ⟨ζ', k1, k2⟩ := hnear s hs
    have k3 : (y : ℂ) = ζ' := OnePoint.coe_injective (hy.symm.trans k1)
    rw [← k3, Complex.norm_real, Real.norm_eq_abs] at k2
    have hym : y ∈ Ioo (-κ) 0 := ⟨(abs_lt.1 k2).1, hn.trans hq1⟩
    have k4 := l1 hym hqm hn
    have k5 := hrun s hs
    rw [hy, (l2 y hym).1] at k5
    have k6 := hl (τ + s) (l y) (OnePoint.coe_injective k5).symm
    rw [elq] at k4; linarith
  · -- once
    intro v hv h1
    obtain ⟨s, hs, rfl⟩ := hsurj v ⟨v0.le.trans hv.1.le, hv.2⟩
    have k5 := hrun s hs
    rw [h1, ← ev, f0] at k5
    have k6 := hS1 (τ + s) (OnePoint.coe_injective k5).symm
    have k7 : s = a := add_left_cancel (k6.trans hSa.symm)
    rw [k7] at hv; exact lt_irrefl _ hv.1
  · intro v hv h1
    obtain ⟨s, hs, rfl⟩ := hsurj v hv
    obtain ⟨ζ', k1, -⟩ := hnear s hs
    rw [k1] at h1; exact OnePoint.coe_ne_infty _ h1
  · -- the path
    have hr : ∀ s ∈ Icc (0 : ℝ) a₁, s.toNNReal ∈ Icc 0 a₁ := fun s hs => ⟨bot_le, Real.toNNReal_le_iff_le_coe.2 hs.2⟩
    have hu' : ∀ s ∈ Icc (0 : ℝ) 1, 0 + ((a₁ : ℝ) - 0) * s ∈ Icc (0 : ℝ) a₁ := fun s hs => by
      rw [zero_add, sub_zero]; exact ⟨mul_nonneg a₁.coe_nonneg hs.1, mul_le_of_le_one_right a₁.coe_nonneg hs.2⟩
    have hmono : ∀ s t : ℝ, 0 ≤ t → s ≤ t → s.toNNReal ≤ t.toNNReal := fun s t _ hst => Real.toNNReal_le_toNNReal hst
    have k1c : ContinuousOn (fun s : ℝ => α s.toNNReal) (Icc 0 a₁) := r1.comp continuous_real_toNNReal.continuousOn hr
    have k1 := N47_2Fin.part_of (d := bp p.K g) (G := fun s : ℝ => (bp p.K g).run (α s.toNNReal)) (σ := fun s : ℝ => α s.toNNReal) a₁.coe_nonneg k1c
      (fun s hs t ht hst => r2.monotoneOn (hr s hs) (hr t ht) (hmono s t ht.1 hst)) fun _ _ => rfl
    have k2 := N47_2Fin.part_of (d := d.future) (G := fun s : ℝ => pt (cv u.1 (τ + s.toNNReal))) (σ := fun s : ℝ => β (τ + s.toNNReal)) a₁.coe_nonneg
      (b1.comp (continuous_const.add continuous_real_toNNReal)).continuousOn (fun s hs t ht hst => b2.monotone (add_le_add_right (hmono s t ht.1 hst) τ)) fun s _ => b5 _
    simp only [Real.toNNReal_zero, Real.toNNReal_coe, r3, add_zero] at k1 k2
    rw [k1, k2]
    have k3 : ContinuousOn (fun s : ℝ => (bp p.K g).run (α (0 + ((a₁ : ℝ) - 0) * s).toNNReal)) (Icc 0 1) :=
      (N17_2Window.continuous_run _).comp_continuousOn (k1c.comp (f := fun s : ℝ => 0 + ((a₁ : ℝ) - 0) * s) (by fun_prop) hu')
    rw [N62_7Fin.map_ofFun k3 (c1.2.comp k3 fun s hs => hcl _ (hr _ (hu' s hs)))]
    exact N1_2.ofFun_congr fun s hs => hrun _ (hr _ (hu' s hs))
  · -- the rest of the path
    have hc : Continuous d.future.run := N17_2Window.continuous_run d.future
    set A : Set ℝ := Icc 0 (β τ) ∪ Icc (β (τ + a₁)) 1 with hAD
    have hAc : IsCompact A := isCompact_Icc.union isCompact_Icc
    have hAn : realPt d.foot ∉ d.future.run '' A := by
      rintro ⟨σ, hσ, h1⟩
      have hσ1 : σ < 1 := by
        rcases hσ with hσ | hσ
        · exact hσ.2.trans_lt (b3 τ).2
        · refine lt_of_le_of_ne hσ.2 fun h2 => ?_
          rw [h2, b6] at h1; exact OnePoint.infty_ne_coe _ h1
      have hσ0 : 0 ≤ σ := hσ.elim (fun h => h.1) fun h => (b3 _).1.trans h.1
      obtain ⟨t, rfl⟩ := b4 σ ⟨hσ0, hσ1⟩
      rw [b5] at h1
      have h2 := hS1 t (OnePoint.coe_injective h1)
      rw [h2] at hσ
      rcases hσ with hσ | hσ
      · exact (b2 hτ).not_ge hσ.2
      · exact (b2 ha).not_ge hσ.1
    refine ⟨(d.future.run '' A)ᶜ, (hAc.image hc).isClosed.isOpen_compl.mem_nhds hAn, fun σ hσ h1 => ?_⟩
    by_contra h2
    refine h1 ⟨σ, ?_, rfl⟩
    rw [mem_Icc, not_and_or, not_le, not_le] at h2
    exact h2.elim (fun h => Or.inl ⟨hσ.1, h.le⟩) fun h => Or.inr ⟨h.le, hσ.2⟩

end IGBlueprint.Lib.N72_7Fin.Fnr
