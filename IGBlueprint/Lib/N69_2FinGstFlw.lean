import IGBlueprint.Lib.N69_2FinGstRig
import IGBlueprint.Lib.N69_2FinGstPrt
import IGBlueprint.Lib.N69_2FinResF
import IGBlueprint.Lib.N47_2FinPieRun

/-!
# Node 69.2, `GoStep`: the step at the right port

At the right port the bank lands with the stem and the right walk of the first copy arrives along the line. Both are compared with the marked continuation at the right corner: the bank by
`flow_go`, the walk by `port_flow` (`rigid_mov` for the coordinate change of the copy near the port). **`port_step`**: the two start together; **`port_go`**: they have common outgoing paths.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_2Fin (Co)
open IGBlueprint.Lib.N42_1Fin (turnW ready_iff)
open IGBlueprint.Lib.N59_1Fin (clean LandsAt LineAt Restart Track Tested seen part_param arc_simple)
open IGBlueprint.Lib.N59_2Fin (hf)
open IGBlueprint.Lib.N62_8Fin (Sample Rigid Reads)
open IGBlueprint.Lib.N65_4Fin (Spot)
open IGBlueprint.Lib.N69_3Fin (toO toO_cont)
open QuantumZipper (Hbar)

variable {a : Arrival} {y : ℝ} {C : Set Sample} {W A S' : Curve} {v q t r : ℝ}

/-- The two forms of the height at the corner. -/
theorem tie_right (hθ : a.θ = Side.right.θ) : Side.right.opp.sign * lam a.k - (Side.right.θ - fullTurn * a.index) * chi a.k = arriveHeight a.k a.index .right - a.θ * chi a.k := by
  rw [hθ]
  show (-1:ℝ) * lam a.k - _ = (-lam a.k + a.index * (2 * π * chi a.k)) - _
  unfold fullTurn; ring

/-- **The walk after the port and the marked continuation.** -/
theorem port_flow (h : RPort a y) (hk : 0 < a.k) (hR : Rigid a.k C) (hC : ∀ p ∈ C, Reads a.k p.1 p.2.2) (hθ : a.θ = Side.right.θ) (hch : a.chosen = .right) {b : Steps}
    (hsn : ∀ z ∈ seen S' W v, z.im = 0 ∧ z.re ≤ y) (hRs : Restart C a.k b (shift (ofV a 0) (Side.right.θ * chi a.k)) 0 S' W .right v y q)
    {w₁ : Word} {c₁ : Curve} (h₁ : (w₁, (c₁, sngU a a.unzipped)) ∈ C) (hc0 : c₁.start = pt 0) (hs₁ : c₁.trace ⊆ closure half) :
    (c₁.map (a.place .right)).initialAgreement ((W.part v q).map (toO a 0)) := by
  obtain ⟨fB, θB, w₂, c₂, h₂, F, tB, m1, m2, m3, m4, m5, m6, -, m8, -⟩ := hRs
  obtain ⟨N, η, ρ₀, hρ₀, hN, hN0, hNr, hNt, hNη⟩ := port_mov h.slit h.gap h.isFin h.img
  have e0 : ((0 : ℝ) : ℂ) = 0 := Complex.ofReal_zero
  have hy : (N ((0 : ℝ) : ℂ)).re = y := by rw [e0]; exact hN0
  have hw : 0 < a.width := sub_pos.2 (h.mid.1.trans h.mid.2)
  -- the radius
  have hc := hN.rcont (x := 0) (mem_ball_self hρ₀)
  have hev : ∀ᶠ x : ℝ in 𝓝 0, 0 < (N x).re := hc.eventually (lt_mem_nhds (show 0 < (N ((0 : ℝ) : ℂ)).re by rw [hy]; exact h.pos))
  obtain ⟨ρ₁, hρ₁, hb₁⟩ := Metric.eventually_nhds_iff_ball.1 hev
  set ρ := min ρ₀ (min ρ₁ a.width) with hρd
  have hρ : 0 < ρ := lt_min hρ₀ (lt_min hρ₁ hw)
  have hle : ρ ≤ ρ₀ := min_le_left _ _
  have hM := hN.small hle
  have hsb : ∀ z ∈ ball ((0 : ℝ) : ℂ) ρ, z ∈ ball (0 : ℂ) ρ₀ := fun z hz => by rw [e0] at hz; exact ball_subset_ball hle hz
  have hreal : ∀ x : ℝ, (x : ℂ) ∈ ball ((0 : ℝ) : ℂ) ρ → |x| < ρ := fun x hx => by
    rwa [e0, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs] at hx
  have tB' : N59_1Fin.Tip 0 .right (seen S' W v ∪ wall .right (N ((0 : ℝ) : ℂ)).re) (N ((0 : ℝ) : ℂ)).re fB θB := by rw [hy]; exact widen tB
  have hT : ∀ z ∈ ball ((0 : ℝ) : ℂ) ρ, z ∈ wall .right 0 ↔ N z ∈ seen S' W v ∪ wall .right (N ((0 : ℝ) : ℂ)).re := fun z hz => by
    rw [wall_mov hM hz]
    refine ⟨Or.inr, fun h1 => h1.elim (fun h2 => ?_) id⟩
    obtain ⟨h3, h4⟩ := hsn _ h2
    exact ⟨h3, by rw [hy]; show (1:ℝ) * _ ≤ 0; linarith⟩
  have hsee := port_seen (σ := .right) (c := fullTurn * a.index) (p := Side.right.θ - fullTurn * a.index) (q := Side.right.θ) h.slit h.gap hM
    (fun z hz => hNr z (ball_subset_ball hle hz)) (fun z => by rw [hNη z, h.turn]) rfl
  have hfe := field_eq h.slit (φ := (Side.right.θ - fullTurn * a.index) * chi a.k) (by rw [hch]; exact tie_right hθ)
  rw [hch] at hfe
  have hfe : sngU a a.unzipped = _ := hfe
  rw [hfe] at h₁
  rw [m2] at m1
  have hplace : ∀ z ∈ Hbar, a.place .right (pt z) = pt (hf a.stem (a.port .right + z)) := fun z hz => by
    have hz : 0 ≤ z.im := hz
    show a.stem.hydroChart (pt (z + (a.port .right : ℂ))) = _
    rw [h.slit.f_pt (by rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hz), add_comm]
  have hcT := toO_cont h.slit h.gap (i := 0)
  have hFm : MapsTo F (closure half) (closure half) := fun p hp => by
    rcases N5_2Fin.closure_half_cases' hp with ⟨z, hz, rfl⟩ | rfl | ⟨x, rfl⟩
    · rw [m5 z (N59_1Fin.H_sub hz)]; exact subset_closure ⟨_, tB.plate.up hz, rfl⟩
    · rw [N59_1Fin.fix_pole tB.plate m5 m6]; exact N1_1.pole_mem_closure_half
    · have h5 := m5 (x : ℂ) (N59_1Fin.real_mem x)
      show F (pt (x : ℂ)) ∈ _
      rw [h5]; exact N10_8Fin.mem_closed.2 (tB.plate.maps (N59_1Fin.real_mem x))
  have key := rigid_mov (F₁ := a.place .right) (F₂ := toO a 0 ∘ F) hk hR hC hρ hM tB' hT (fun x hx => by
      show 0 < (1:ℝ) * _
      have := hb₁ x (by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact (hreal x hx).trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      linarith) hsee h₁ m1 hc0 hs₁ m4 (N62_7Fin.place_facts h.slit .right).1 (hcT.comp m6 hFm) (fun z hz hz' w hw e => by
      show _ = toO a 0 (F (pt w))
      rw [hplace z hz', m5 w hw, e, hNt z (hsb z hz) hz']) (fun z hz hz' e => by
      rw [(N62_7Fin.place_facts h.slit .right).2.1, hplace z hz'] at e
      have hz' : 0 ≤ z.im := hz'
      rcases hz'.eq_or_lt with h1 | h1
      · have h2 : z = (z.re : ℂ) := N59_1Fin.real_of h1.symm
        rw [h2] at e hz ⊢
        rw [← Complex.ofReal_add, ← h.slit.f_real] at e
        have h3 := hreal _ hz
        have h4 := h3.trans_le ((min_le_right _ _).trans (min_le_right _ _))
        have h5 : a.width = a.port .right - a.port .left := rfl
        rw [abs_lt] at h4
        rcases (h.slit.corner _).1 e with h6 | h6
        · linarith [h4.1]
        · rw [show z.re = 0 by linarith, e0]
      · exfalso
        have h2 : hf a.stem (a.port .right + z) ∈ H := (h.slit.ext_sub_H (h.slit.bij.mapsTo (show 0 < ((a.port .right : ℂ) + z).im by
          rw [Complex.add_im, Complex.ofReal_im, zero_add]; exact h1))).1
        have h3 : hf a.stem (a.port .right + z) = (a.x : ℂ) := OnePoint.coe_injective e
        rw [h3] at h2
        exact lt_irrefl (0:ℝ) (by simpa using (show 0 < ((a.x : ℝ) : ℂ).im from h2)))
  rwa [← N17_2Chart.map_map isClosed_closure.isCompact isClosed_closure.isCompact m4 m6 hFm hcT, m8] at key

theorem line_prefix {p x x' : ℝ} (h : p < x) (h' : x ≤ x') : (linePiece p x).Prefix (linePiece p x') := by
  obtain ⟨r, r', k1, k2, k3, k4, -, k5⟩ := line_piece (p := p) (q := x') (v := p) (v' := x) le_rfl h h'
  rw [k5 rfl] at k2 k4
  exact ⟨r', ⟨k2.le, k3⟩, k4⟩

/-- **The bank and the walk start together at the port.** -/
theorem port_step (h : RPort a y) (hk : flowing a.k) (hb : a.b.valid) (hx : a.x ∉ a.b.changes) (hθ : a.θ = Side.right.θ) (hch : a.chosen = .right)
    (hR : Rigid a.k C) (hC : ∀ p ∈ C, Reads a.k p.1 p.2.2)
    (hst : let W := turnW a.k ((sngD a).word a.k 0 0) 0
      W.ready → Tested a.k (bothOf C) W (sampleStage (a.k, W, sngU a a.unzipped)) (sngU a a.unzipped))
    {α : ℝ} (htie : Side.right.opp.sign * lam a.k - α * chi a.k = arriveHeight a.k a.index .right - a.θ * chi a.k)
    {b c : ℝ} (hSp : Spot (bothOf C) a.k α (clean a.b) (shift a.h (α * chi a.k)) r S' A .right t a.x) (hlan : LandsAt A t)
    (hbI : b ∈ Ico (0 : ℝ) t) (hcI : c ∈ Ico (0 : ℝ) 1) (hbc : A.part b t = a.stem.part c 1)
    (hT : Track C a.k Side.right.θ (clean (stp a 0)) (shift (ofV a 0) (Side.right.θ * chi a.k)) 0 (Curve.const (realPt 0)) W)
    (hv : v ∈ Ioo (0 : ℝ) 1) (hyv : W.run v = realPt y) (hln : ∀ s ∈ Icc 0 v, ∃ x ∈ Icc 0 y, W.run s = realPt x) :
    ∃ q ∈ Ioc t 1, ∃ p ∈ Ioc v 1, (A.part t q).initialAgreement ((W.part v p).map (toO a 0)) := by
  have hs0 : 0 < Side.right.sign * (y - 0) := by show 0 < (1:ℝ) * _; linarith [h.pos]
  rcases hSp.go with ⟨hN, y', hy', hgo⟩ | ⟨hN, q, hq, hgo, -⟩ <;> rcases hT.go v hv y hyv .right hs0 with ⟨mN, y₂', hy₂', mgo⟩ | ⟨mN, p, hp, mgo, -⟩
  · -- both run along the line
    have hy' : 0 < (1:ℝ) * (y' - a.x) := hy'
    have hy₂' : 0 < (1:ℝ) * (y₂' - y) := hy₂'
    obtain ⟨y₂, hy₂, x₂, hx₂, e⟩ := h.line (y' := y₂') (by linarith)
    obtain ⟨p, hp, e'⟩ := mgo y₂ (by show 0 < (1:ℝ) * _; linarith [hy₂.1]) (by show 0 ≤ (1:ℝ) * _; linarith [hy₂.2])
    have hm : a.x < min x₂ y' := lt_min hx₂ (by linarith)
    obtain ⟨q, hq, e''⟩ := hgo (min x₂ y') (by show 0 < (1:ℝ) * _; linarith) (by show 0 ≤ (1:ℝ) * _; linarith [min_le_right x₂ y'])
    refine ⟨q, hq, p, hp, A.part t q, N59_1Fin.arc_nontrivial hSp.simple hSp.time.1.le hq.1 hq.2, ⟨1, ⟨zero_le_one, le_rfl⟩, N1_1.part_zero_one _⟩, ?_⟩
    rw [e', e, e'']; exact line_prefix hm (min_le_left _ _)
  · have h1 := near_weight hk.1 hb hx htie hN
    have h2 := h.weight hb hx hθ mN
    exact absurd h1 (not_le.2 h2)
  · have h1 := near_weight hk.1 hb hx htie hN
    have h2 := h.weight hb hx hθ mN
    exact absurd h2 (not_le.2 h1)
  · -- both are flow lines
    have hwt : -2 < a.forwardWeight a.chosen := by rw [hch]; exact near_weight hk.1 hb hx htie hN
    obtain ⟨c1, c2⟩ := single_near h.slit hk hb hx
    have c1 : ((sngD a).word a.k 0 0).cum .left 0 = 0 := c1
    have c2 : ((sngD a).word a.k 0 0).cum .right 0 = a.forwardWeight a.chosen := c2
    have ho' := N42_1Fin.turnW_ordered (k := a.k) (N5_2.word_ordered (sngD a) a.k 0 0) 0
    have hr : (turnW a.k ((sngD a).word a.k 0 0) 0).ready := ready_iff.2 ⟨ho', fun s => by
      cases s
      · rw [N63_4Fin.turn_cum]; show -2 < ((sngD a).word a.k 0 0).cum .left 0; rw [c1]; norm_num
      · rw [N63_4Fin.turn_cum]; show -2 < ((sngD a).word a.k 0 0).cum .right 0; rw [c2]; exact hwt⟩
    have hTs := hst hr
    obtain ⟨f, θ, w₁, c₁, h', F, tA, k1, rfl, k3, k4, k5, k6, k7, k8, -⟩ := hgo (Or.inl hlan)
    obtain ⟨ρ, hρ, hρ1, hd⟩ := land_disc h.slit hSp.simple hSp.time hbI hcI hbc hSp.real hSp.off a.chosen
    have hT2 := N4_1.trace_path_subset hTs.reg.gen
    have g1 := flow_go h.slit hk.1 hR hC (hch.symm ▸ htie) (hch.symm ▸ tA) hρ hρ1 hd k1 hTs.self k3 k4 hT2 k5 k6 k7
    rw [hch, k8] at g1
    have g2 := port_flow h hk.1 hR hC hθ hch (fun z hz => ?_) (mgo (Or.inr (line_at hT.simple h.pos hv hyv hln))) hTs.self.1 (N4_3Start.path_start hTs.reg.gen) hT2
    · exact ⟨q, hq, p, hp, agree_trans g1 g2⟩
    · rcases (N59_1Fin.seen_iff hv.1.le hv.2.le).1 hz with h1 | ⟨s, hs, h1⟩
      · obtain ⟨s, -, h1⟩ := h1
        have h2 : pt 0 = pt z := (N47_2Fin.Pie.run_const _).symm.trans h1
        rw [← OnePoint.coe_injective h2]; exact ⟨by simp, by simpa using h.pos.le⟩
      · obtain ⟨x, hx, h2⟩ := hln s hs
        rw [← OnePoint.coe_injective (h2.symm.trans h1)]; exact ⟨by simp, by simpa using hx.2⟩

/-- **The bank and the walk have common outgoing paths at the port.** -/
theorem port_go (h : RPort a y) (hA : A.Simple) (ht : t ∈ Ioo (0 : ℝ) 1) (hAx : A.run t = realPt a.x) (hW : W.Simple) (hWc : W.trace ⊆ closure half) (h0 : W.run 0 = realPt 0)
    (hv : v ∈ Ioo (0 : ℝ) 1) (hyv : W.run v = realPt y) (hln : ∀ s ∈ Icc 0 v, ∃ x ∈ Icc 0 y, W.run s = realPt x)
    (hag : ∃ q ∈ Ioc t 1, ∃ p ∈ Ioc v 1, (A.part t q).initialAgreement ((W.part v p).map (toO a 0))) :
    Co (fun x => value (A.run x)) (fun x => value (toO a 0 (W.run x))) t v := by
  obtain ⟨q, hq, p, hp, hag⟩ := hag
  have hcT := toO_cont h.slit h.gap (i := 0)
  have hWI : ∀ s ∈ Icc (0:ℝ) 1, W.run s ∈ closure half := fun s hs => hWc (mem_image_of_mem _ hs)
  have hcW := N17_2Window.continuous_run W
  have hc1 : ContinuousAt (fun s => toO a 0 (W.run s)) v := ((hcT.comp hcW.continuousOn hWI) : ContinuousOn (toO a 0 ∘ W.run) (Icc 0 1)).continuousAt (Icc_mem_nhds hv.1 hv.2)
  have e1 : toO a 0 (W.run v) = realPt a.x := by rw [hyv]; exact h.out_y.1
  have hev : ∀ᶠ s in 𝓝 v, toO a 0 (W.run s) ≠ pole ∧ Rm a 0 (W.run s) ≠ realPt (a.port .left) := by
    refine (hc1.eventually_ne (by rw [e1]; exact OnePoint.coe_ne_infty _)).and ?_
    refine (((Rm_mob h.gap).cont.comp hcW).continuousAt).eventually_ne ?_
    show Rm a 0 (W.run v) ≠ _
    rw [hyv, Rm_real h.isFin, h.img]
    exact fun e => (h.mid.1.trans h.mid.2).ne' (N43_3Fin.realPt_injective e)
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 hev
  rw [Real.ball_eq_Ioo] at hb
  set p' := min p (v + ε / 2) with hp'
  have hvp : v < p' := lt_min hp.1 (by linarith)
  have hp'1 : p' ≤ 1 := (min_le_left _ _).trans hp.2
  have hin : ∀ s ∈ Icc v p', toO a 0 (W.run s) ≠ pole ∧ Rm a 0 (W.run s) ≠ realPt (a.port .left) := fun s hs =>
    hb s ⟨by linarith [hs.1], by linarith [hs.2.trans (min_le_right p (v + ε / 2))]⟩
  have hI : ∀ s ∈ Icc v p', s ∈ Icc (0:ℝ) 1 := fun s hs => ⟨hv.1.le.trans hs.1, hs.2.trans hp'1⟩
  -- the points of the line are behind
  have hback : ∀ s ∈ Icc v p', ∀ x ∈ Ico 0 y, W.run s ≠ realPt x := fun s hs x hx e => by
    have hcr : ContinuousOn (fun s => (value (W.run s)).re) (Icc 0 v) := fun s hs => by
      obtain ⟨x, -, e⟩ := hln s hs
      exact (Complex.continuous_re.continuousAt.comp (val_cont W (by rw [e]; exact OnePoint.coe_ne_infty _))).continuousWithinAt
    have hva : ∀ x : ℝ, (value (realPt x)).re = x := fun x => Complex.ofReal_re x
    obtain ⟨s', hs', e'⟩ := intermediate_value_Icc hv.1.le hcr (show x ∈ Icc _ _ by simp only [h0, hyv, hva]; exact ⟨hx.1, hx.2.le⟩)
    obtain ⟨x', -, e''⟩ := hln s' hs'
    have e' : (value (W.run s')).re = x := e'
    rw [e'', hva] at e'
    have h1 := hW (hI s hs) ⟨hs'.1, hs'.2.trans hv.2.le⟩ (by rw [e, e'', e'])
    have h2 : s' = v := le_antisymm hs'.2 (h1 ▸ hs.1)
    rw [h2, hyv] at e''
    have := N43_3Fin.realPt_injective e''
    linarith [hx.2]
  have hinj : InjOn (fun s => toO a 0 (W.run s)) (Icc v p') := fun s hs s' hs' e =>
    hW (hI s hs) (hI s' hs') (h.inj ⟨hWI s (hI s hs), hback s hs, (hin s hs).2⟩ ⟨hWI s' (hI s' hs'), hback s' hs', (hin s' hs').2⟩ e)
  have hcp : ∀ x : ℝ, x ≤ 1 → v ≤ x → ContinuousOn (toO a 0) (W.part v x).trace := fun x hx hx' => hcT.mono ((N67_1Fin.part_sub hv.1.le hx' hx).trans hWc)
  -- the shorter piece
  obtain ⟨φ, hφ⟩ := part_param hW hv.1.le hp.1 hp.2
  obtain ⟨z, hz, ez⟩ := hφ.surj ⟨hvp.le, min_le_left p (v + ε / 2)⟩
  have hz0 : 0 < z := hz.1.lt_of_ne fun e => hvp.ne (by rw [← hφ.zero, e, ez])
  have h1 := hφ.part hW (arc_simple hW hv.1.le hp.1 hp.2) hv.1.le hp.2 le_rfl hz0 hz.2
  rw [hφ.zero, ez] at h1
  have h2 : ((W.part v p').map (toO a 0)).Prefix ((W.part v p).map (toO a 0)) := h1 ▸ N69_4Fin.map_prefix (hcp p hp.2 hp.1.le) hz
  have h3 : ((W.part v p').map (toO a 0)).Nontrivial := by
    show ((W.part v p').map (toO a 0)).trace.Nontrivial
    rw [(N59_2Fin.map_facts' (N4_1.isCompact_trace _) subset_rfl (hcp p' hp'1 hvp.le)).2.2, N47_3Fin.trace_part W hv.1.le hvp.le hp'1]
    exact ⟨_, ⟨_, ⟨v, ⟨le_rfl, hvp.le⟩, rfl⟩, rfl⟩, _, ⟨_, ⟨p', ⟨hvp.le, le_rfl⟩, rfl⟩, rfl⟩, fun e => hvp.ne (hinj ⟨le_rfl, hvp.le⟩ ⟨hvp.le, le_rfl⟩ e)⟩
  have h4 := agree_symm (N69_4Fin.agree_down (agree_symm hag) h2 h3)
  exact agree_co hA ⟨ht.1.le, ht.2⟩ hq hv.1.le ⟨hvp, hp'1⟩ (hcp p' hp'1 hvp.le) hinj (fun s hs => (hin s hs).1) (by rw [hAx, e1]) h4

end IGBlueprint.Lib.N69_2Fin
