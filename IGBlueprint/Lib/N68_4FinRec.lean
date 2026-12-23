import IGBlueprint.Lib.N68_4FinPai
import IGBlueprint.Lib.N68_4FinWnd
import IGBlueprint.Lib.N14_1
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N3_2FullBranch
import IGBlueprint.Lib.N6_4FinFollow

/-!
# Node 68.4: the first clause

`rect_of`: if no two separate intervals of the path wind around each other, there are no two separate pieces which cross a topological rectangle in the two directions.
In the coordinates of the rectangle the two pieces have winding one or minus one (`cross_ne`), and an injective map multiplies the winding by an odd number.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N68_4Fin

open IGBlueprint IGBlueprint.Lib

variable {P Q y : ℝ → ℂ} {a b c d : ℝ}

theorem gd_congr {P' Q' : ℝ → ℂ} (h : Gd P a b Q c d) (e1 : EqOn P' P (Icc a b)) (e2 : EqOn Q' Q (Icc c d)) : Gd P' a b Q' c d ∧ box P' a b Q' c d = box P a b Q c d := by
  have ha := left_mem_Icc.2 h.hab
  have hb := right_mem_Icc.2 h.hab
  have hc := left_mem_Icc.2 h.hcd
  have hd := right_mem_Icc.2 h.hcd
  have g : Gd P' a b Q' c d := ⟨h.hab, h.hcd, h.cP.congr e1, h.cQ.congr e2, fun t ht => by rw [e1 ha, e2 ht]; exact h.p0 t ht, fun t ht => by
    rw [e1 hb, e2 ht]; exact h.p1 t ht, fun s hs => by rw [e1 hs, e2 hc]; exact h.q0 s hs, fun s hs => by rw [e1 hs, e2 hd]; exact h.q1 s hs⟩
  refine ⟨g, ?_⟩
  rw [box, inc_congr h.hab g.n1 (δ := fun s => P s - Q c) fun s hs => by simp only [e1 hs, e2 hc], inc_congr h.hcd g.n2 (δ := fun t => P b - Q t) fun t ht => by
    simp only [e1 hb, e2 ht], inc_congr h.hab g.n3 (δ := fun s => P s - Q d) fun s hs => by simp only [e1 hs, e2 hd],
    inc_congr h.hcd g.n4 (δ := fun t => P a - Q t) fun t ht => by simp only [e1 ha, e2 ht], box]

/-! ### Two crossing paths in the square -/

theorem log_neg_pos {z : ℂ} (h : 0 < z.im) : Complex.log (-z) = Complex.log z - π * Complex.I := by
  rw [Complex.log, Complex.log, norm_neg, Complex.arg_neg_eq_arg_sub_pi_of_im_pos h]; push_cast; ring

theorem log_neg_neg {z : ℂ} (h : z.im < 0) : Complex.log (-z) = Complex.log z + π * Complex.I := by
  rw [Complex.log, Complex.log, norm_neg, Complex.arg_neg_eq_arg_add_pi_of_im_neg h]; push_cast; ring

theorem inc_slit {γ : ℝ → ℂ} (hab : a ≤ b) (h : ContinuousOn γ (Icc a b)) (hs : ∀ s ∈ Icc a b, γ s ∈ Complex.slitPlane) :
    inc γ a b = Complex.log (γ b) - Complex.log (γ a) :=
  inc_eq (L := fun s => Complex.log (γ s)) ⟨h.clog hs, fun s hs' => Complex.exp_log (Complex.slitPlane_ne_zero (hs s hs'))⟩ hab

theorem inc_slit_neg {γ : ℝ → ℂ} (hab : a ≤ b) (h : ContinuousOn γ (Icc a b)) (hs : ∀ s ∈ Icc a b, (γ s).re < 0) :
    inc γ a b = Complex.log (-γ b) - Complex.log (-γ a) := by
  have h1 : ∀ s ∈ Icc a b, -γ s ∈ Complex.slitPlane := fun s hs' => Or.inl (by rw [Complex.neg_re]; linarith [hs s hs'])
  rw [← inc_slit (γ := fun s => -γ s) hab h.neg h1, ← inc_neg ⟨h, fun s hs' e => by have := hs s hs'; rw [e] at this; simp at this⟩ hab]

/-- The square without a corner. -/
def Sq : Set ℂ := {z | z.re ∈ Icc (0 : ℝ) 1 ∧ z.im ∈ Icc (0 : ℝ) 1 ∧ z ≠ 0}

/-- `P` joins the left and the right side, `Q` the lower and the upper one. -/
structure Crs (P : ℝ → ℂ) (a b : ℝ) (Q : ℝ → ℂ) (c d : ℝ) : Prop where
  hab : a ≤ b
  hcd : c ≤ d
  cP : ContinuousOn P (Icc a b)
  cQ : ContinuousOn Q (Icc c d)
  iP : ∀ s ∈ Icc a b, (P s).re ∈ Icc (0 : ℝ) 1 ∧ (P s).im ∈ Ioo (0 : ℝ) 1
  iQ : ∀ t ∈ Icc c d, (Q t).re ∈ Ioo (0 : ℝ) 1 ∧ (Q t).im ∈ Icc (0 : ℝ) 1
  eP : ((P a).re = 0 ∧ (P b).re = 1) ∨ ((P a).re = 1 ∧ (P b).re = 0)
  eQ : ((Q c).im = 0 ∧ (Q d).im = 1) ∨ ((Q c).im = 1 ∧ (Q d).im = 0)

theorem Crs.gd (h : Crs P a b Q c d) : Gd P a b Q c d := by
  refine ⟨h.hab, h.hcd, h.cP, h.cQ, fun t ht e => ?_, fun t ht e => ?_, fun s hs e => ?_, fun s hs e => ?_⟩
  · have := (h.iQ t ht).1; rw [← e] at this; rcases h.eP with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] at this <;> simp at this
  · have := (h.iQ t ht).1; rw [← e] at this; rcases h.eP with ⟨-, h1⟩ | ⟨-, h1⟩ <;> rw [h1] at this <;> simp at this
  · have := (h.iP s hs).2; rw [e] at this; rcases h.eQ with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] at this <;> simp at this
  · have := (h.iP s hs).2; rw [e] at this; rcases h.eQ with ⟨-, h1⟩ | ⟨-, h1⟩ <;> rw [h1] at this <;> simp at this

/-- **Crossing paths wind.** -/
theorem Crs.ne (h : Crs P a b Q c d) : (box P a b Q c d).im ≠ 0 := by
  have ha := left_mem_Icc.2 h.hab
  have hb := right_mem_Icc.2 h.hab
  have hc := left_mem_Icc.2 h.hcd
  have hd := right_mem_Icc.2 h.hcd
  have hp := Real.pi_pos
  have im1 : ∀ s ∈ Icc a b, P s - Q c ∈ Complex.slitPlane := fun s hs => Or.inr fun e => by
    have := (h.iP s hs).2; rw [Complex.sub_im] at e; rcases h.eQ with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] at e <;> linarith [this.1, this.2]
  have im2 : ∀ s ∈ Icc a b, P s - Q d ∈ Complex.slitPlane := fun s hs => Or.inr fun e => by
    have := (h.iP s hs).2; rw [Complex.sub_im] at e; rcases h.eQ with ⟨-, h1⟩ | ⟨-, h1⟩ <;> rw [h1] at e <;> linarith [this.1, this.2]
  have rp : ∀ z : ℂ, z.re = 1 → ∀ t ∈ Icc c d, z - Q t ∈ Complex.slitPlane := fun z hz t ht => Or.inl (by
    rw [Complex.sub_re, hz]; linarith [(h.iQ t ht).1.2])
  have rn : ∀ z : ℂ, z.re = 0 → ∀ t ∈ Icc c d, (z - Q t).re < 0 := fun z hz t ht => by
    rw [Complex.sub_re, hz]; linarith [(h.iQ t ht).1.1]
  have e1 := inc_slit (γ := fun s => P s - Q c) h.hab (h.cP.sub continuousOn_const) im1
  have e3 := inc_slit (γ := fun s => P s - Q d) h.hab (h.cP.sub continuousOn_const) im2
  have e2 : ∀ z : ℂ, z.re = 1 → inc (fun t => z - Q t) c d = Complex.log (z - Q d) - Complex.log (z - Q c) := fun z hz =>
    inc_slit (γ := fun t => z - Q t) h.hcd (continuousOn_const.sub h.cQ) (rp z hz)
  have e4 : ∀ z : ℂ, z.re = 0 → inc (fun t => z - Q t) c d = Complex.log (-(z - Q d)) - Complex.log (-(z - Q c)) := fun z hz =>
    inc_slit_neg (γ := fun t => z - Q t) h.hcd (continuousOn_const.sub h.cQ) (rn z hz)
  have pos : ∀ s ∈ Icc a b, ∀ w : ℂ, w.im = 0 → 0 < (P s - w).im := fun s hs w hw => by rw [Complex.sub_im, hw]; linarith [(h.iP s hs).2.1]
  have neg : ∀ s ∈ Icc a b, ∀ w : ℂ, w.im = 1 → (P s - w).im < 0 := fun s hs w hw => by rw [Complex.sub_im, hw]; linarith [(h.iP s hs).2.2]
  have fin : ∀ σ : ℝ, σ ≠ 0 → box P a b Q c d = σ * (2 * π * Complex.I) → (box P a b Q c d).im ≠ 0 := fun σ hσ e => by
    rw [e]; simp [hσ, hp.ne']
  rcases h.eP with ⟨p1, p2⟩ | ⟨p1, p2⟩ <;> rcases h.eQ with ⟨q1, q2⟩ | ⟨q1, q2⟩
  · refine fin (-1) (by norm_num) ?_
    rw [box, e1, e3, e2 _ p2, e4 _ p1, log_neg_neg (neg a ha _ q2), log_neg_pos (pos a ha _ q1)]; push_cast; ring
  · refine fin 1 (by norm_num) ?_
    rw [box, e1, e3, e2 _ p2, e4 _ p1, log_neg_pos (pos a ha _ q2), log_neg_neg (neg a ha _ q1)]; push_cast; ring
  · refine fin 1 (by norm_num) ?_
    rw [box, e1, e3, e2 _ p1, e4 _ p2, log_neg_neg (neg b hb _ q2), log_neg_pos (pos b hb _ q1)]; push_cast; ring
  · refine fin (-1) (by norm_num) ?_
    rw [box, e1, e3, e2 _ p1, e4 _ p2, log_neg_pos (pos b hb _ q2), log_neg_neg (neg b hb _ q1)]; push_cast; ring

theorem Crs.mP (h : Crs P a b Q c d) : MapsTo P (Icc a b) Sq := fun s hs =>
  ⟨(h.iP s hs).1, Ioo_subset_Icc_self (h.iP s hs).2, fun e => by have := (h.iP s hs).2.1; rw [e] at this; simp at this⟩

theorem Crs.mQ (h : Crs P a b Q c d) : MapsTo Q (Icc c d) Sq := fun s hs =>
  ⟨Ioo_subset_Icc_self (h.iQ s hs).1, (h.iQ s hs).2, fun e => by have := (h.iQ s hs).1.1; rw [e] at this; simp at this⟩

theorem sq_convex : Convex ℝ Sq := by
  rintro x ⟨x1, x2, x3⟩ z ⟨z1, z2, z3⟩ p q hp hq hpq
  refine ⟨?_, ?_, fun e => ?_⟩
  · have := (convex_Icc (0 : ℝ) 1) x1 z1 hp hq hpq; simpa using this
  · have := (convex_Icc (0 : ℝ) 1) x2 z2 hp hq hpq; simpa using this
  · have h1 := congrArg Complex.re e
    have h2 := congrArg Complex.im e
    simp at h1 h2
    have a1 := mul_nonneg hp x1.1
    have a2 := mul_nonneg hq z1.1
    have a3 := mul_nonneg hp x2.1
    have a4 := mul_nonneg hq z2.1
    rcases hp.eq_or_lt with rfl | hp'
    · have hq1 : q = 1 := by linarith
      subst hq1
      exact z3 (Complex.ext (by simp; linarith) (by simp; linarith))
    · have b1 : p * x.re = 0 := by linarith
      have b2 : p * x.im = 0 := by linarith
      exact x3 (Complex.ext (by simpa [hp'.ne'] using b1) (by simpa [hp'.ne'] using b2))

theorem sq_ball : closedBall ((1 + Complex.I) / 2) (1/4) ⊆ Sq := fun z hz => by
  rw [mem_closedBall, dist_eq_norm] at hz
  have h1 := (Complex.abs_re_le_norm _).trans hz
  have h2 := (Complex.abs_im_le_norm _).trans hz
  have e1 : ((1 + Complex.I) / 2).re = 1/2 := by simp
  have e2 : ((1 + Complex.I) / 2).im = 1/2 := by simp
  rw [Complex.sub_re, e1] at h1
  rw [Complex.sub_im, e2] at h2
  have h3 := abs_le.1 h1
  have h4 := abs_le.1 h2
  exact ⟨⟨by linarith [h3.1], by linarith [h3.2]⟩, ⟨by linarith [h4.1], by linarith [h4.2]⟩, fun e => by rw [e] at h3; simp at h3; linarith [h3.1]⟩

/-- **An injective image of two crossing paths winds.** -/
theorem Crs.image (h : Crs P a b Q c d) {F : ℂ → ℂ} (hc : ContinuousOn F Sq) (hi : InjOn F Sq) :
    Gd (F ∘ P) a b (F ∘ Q) c d ∧ box (F ∘ P) a b (F ∘ Q) c d ≠ 0 := by
  obtain ⟨k, hk, h1⟩ := pair_odd sq_convex sq_ball (by norm_num) hc hi
  have g := h.gd
  refine ⟨⟨h.hab, h.hcd, hc.comp h.cP h.mP, hc.comp h.cQ h.mQ, fun t ht e => g.p0 t ht (hi (h.mP (left_mem_Icc.2 h.hab)) (h.mQ ht) e),
    fun t ht e => g.p1 t ht (hi (h.mP (right_mem_Icc.2 h.hab)) (h.mQ ht) e), fun s hs e => g.q0 s hs (hi (h.mP hs) (h.mQ (left_mem_Icc.2 h.hcd)) e),
    fun s hs e => g.q1 s hs (hi (h.mP hs) (h.mQ (right_mem_Icc.2 h.hcd)) e)⟩, ?_⟩
  rw [h1 P Q a b c d g h.mP h.mQ]
  exact mul_ne_zero (mul_ne_zero (Int.cast_ne_zero.2 hk) (Complex.ofReal_ne_zero.2 h.ne)) Complex.I_ne_zero

/-! ### The finite chart of the sphere without one point -/

/-- `-1 / (z - ζ)`, zero at the pole. -/
def Mo (ζ : ℂ) (x : Sph) : ℂ := x.elim 0 fun z => -(z - ζ)⁻¹

theorem Mo_pt (ζ z : ℂ) : Mo ζ (pt z) = -(z - ζ)⁻¹ := rfl
theorem Mo_pole (ζ : ℂ) : Mo ζ pole = 0 := rfl

theorem Mo_cont (ζ : ℂ) : ContinuousOn (Mo ζ) {pt ζ}ᶜ := by
  intro x hx
  refine ContinuousAt.continuousWithinAt ?_
  induction x using OnePoint.rec with
  | infty =>
    rw [OnePoint.continuousAt_infty', coclosedCompact_eq_cocompact, ← cobounded_eq_cocompact]
    have h1 : Tendsto (fun z : ℂ => z - ζ) (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) := tendsto_sub_const_cobounded ζ
    simpa [Function.comp_def] using! (tendsto_inv₀_cobounded.comp h1).neg
  | coe z =>
    have hz : z - ζ ≠ 0 := sub_ne_zero.2 fun e => hx (by rw [e]; rfl)
    rw [OnePoint.continuousAt_coe]
    exact ((continuousAt_id.sub continuousAt_const).inv₀ hz).neg

theorem Mo_inj (ζ : ℂ) : InjOn (Mo ζ) {pt ζ}ᶜ := by
  intro x hx y hy h
  induction x using OnePoint.rec with
  | infty =>
    induction y using OnePoint.rec with
    | infty => rfl
    | coe z =>
      have hz : z - ζ ≠ 0 := sub_ne_zero.2 fun e => hy (by rw [e]; rfl)
      exact absurd h.symm (neg_ne_zero.2 (inv_ne_zero hz))
  | coe z =>
    have hz : z - ζ ≠ 0 := sub_ne_zero.2 fun e => hx (by rw [e]; rfl)
    induction y using OnePoint.rec with
    | infty => exact absurd h (neg_ne_zero.2 (inv_ne_zero hz))
    | coe w =>
      have : z - ζ = w - ζ := inv_injective (neg_injective h)
      rw [sub_left_inj] at this; rw [this]

/-- The change of the chart keeps the winding. -/
theorem box_mo {ζ : ℂ} (h : Gd P a b Q c d) (hP : ∀ s ∈ Icc a b, P s ≠ ζ) (hQ : ∀ t ∈ Icc c d, Q t ≠ ζ) :
    box (fun s => -(P s - ζ)⁻¹) a b (fun t => -(Q t - ζ)⁻¹) c d = box P a b Q c d := by
  have n1 := nz_left h.cP hP
  have n2 := nz_left h.cQ hQ
  obtain ⟨L, hL⟩ := n1.log h.hab
  obtain ⟨M, hM⟩ := n2.log h.hcd
  have key : ∀ s ∈ Icc a b, ∀ t ∈ Icc c d, -(P s - ζ)⁻¹ - -(Q t - ζ)⁻¹ = (P s - Q t) * Complex.exp (-(L s) - M t) := fun s hs t ht => by
    have h1 : P s - ζ ≠ 0 := n1.2 s hs
    have h2 : Q t - ζ ≠ 0 := n2.2 t ht
    rw [Complex.exp_sub, Complex.exp_neg, hL.2 s hs, hM.2 t ht]
    field_simp; ring
  have ne : ∀ s ∈ Icc a b, ∀ t ∈ Icc c d, P s ≠ Q t → -(P s - ζ)⁻¹ ≠ -(Q t - ζ)⁻¹ := fun s hs t ht h1 e => h1 (by
    have := inv_injective (neg_injective e); exact sub_left_injective this)
  have ha := left_mem_Icc.2 h.hab
  have hb := right_mem_Icc.2 h.hab
  have hc := left_mem_Icc.2 h.hcd
  have hd := right_mem_Icc.2 h.hcd
  refine box_ratio (L := fun p => -(L p.1) - M p.2) h ⟨h.hab, h.hcd, (n1.1.inv₀ n1.2).neg, (n2.1.inv₀ n2.2).neg, fun t ht => ne a ha t ht (h.p0 t ht),
    fun t ht => ne b hb t ht (h.p1 t ht), fun s hs => ne s hs c hc (h.q0 s hs), fun s hs => ne s hs d hd (h.q1 s hs)⟩
    ((hL.1.comp continuousOn_fst fun p hp => hp.1).neg.sub (hM.1.comp continuousOn_snd fun p hp => hp.2)) ?_ ?_ ?_ ?_
  · exact fun s hs => key s hs c hc
  · exact fun s hs => key s hs d hd
  · exact fun t ht => key a ha t ht
  · exact fun t ht => key b hb t ht

/-! ### The clause -/

/-- The position of the points of a crossing piece. -/
def Zone (v : Bool) (z : ℂ) : Prop := if v then z.re ∈ Icc (0 : ℝ) 1 ∧ z.im ∈ Ioo (0 : ℝ) 1 else z.re ∈ Ioo (0 : ℝ) 1 ∧ z.im ∈ Icc (0 : ℝ) 1

/-- The coordinate across. -/
def ac (v : Bool) (z : ℂ) : ℝ := if v then z.re else z.im

theorem piece_pts {B : Curve} {F : SphereMap} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) {v : Bool} (h : crossesRectangle (B.part a b) F v) :
    (∀ s ∈ Icc a b, ∃ z, B.run s = F (pt z) ∧ Zone v z) ∧ ∃ z z', B.run a = F (pt z) ∧ B.run b = F (pt z') ∧ Zone v z ∧ Zone v z' ∧
      ((ac v z = 0 ∧ ac v z' = 1) ∨ (ac v z = 1 ∧ ac v z' = 0)) := by
  obtain ⟨h1, h2⟩ := h
  have side : ∀ (e : Side) (p : Sph), p ∈ F '' rectangleSide e v → ∃ z, p = F (pt z) ∧ Zone v z ∧ ac v z = e.select 0 1 := by
    rintro e _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    refine ⟨_, rfl, ?_⟩
    cases v <;> cases e <;> simp [Zone, ac, Side.select, ht.1, ht.2]
  rw [N1_1J.part_start, N1_1J.part_finish] at h2
  have ends : ∃ z z', B.run a = F (pt z) ∧ B.run b = F (pt z') ∧ Zone v z ∧ Zone v z' ∧ ((ac v z = 0 ∧ ac v z' = 1) ∨ (ac v z = 1 ∧ ac v z' = 0)) := by
    rcases h2 with ⟨k1, k2⟩ | ⟨k1, k2⟩ <;> obtain ⟨z, e1, e2, e3⟩ := side _ _ k1 <;> obtain ⟨z', e1', e2', e3'⟩ := side _ _ k2
    · exact ⟨z, z', e1, e1', e2, e2', Or.inl ⟨e3, e3'⟩⟩
    · exact ⟨z, z', e1, e1', e2, e2', Or.inr ⟨e3, e3'⟩⟩
  refine ⟨fun s hs => ?_, ends⟩
  have h3 : B.run s ∈ (B.part a b).trace := by rw [N15_1.trace_part B ha hab hb]; exact ⟨s, hs, rfl⟩
  obtain ⟨r, hr, e⟩ := h3
  obtain ⟨z, z', e1, e1', e2, e2', -⟩ := ends
  rcases hr.1.eq_or_lt with rfl | r0
  · exact ⟨z, by rw [← e, ← e1]; exact N1_1J.part_start B a b, e2⟩
  rcases hr.2.eq_or_lt with rfl | r1
  · exact ⟨z', by rw [← e, ← e1']; exact N1_1J.part_finish B a b, e2'⟩
  obtain ⟨_, ⟨x, ⟨x1, x2⟩, rfl⟩, e4⟩ := h1 ⟨r, ⟨r0, r1⟩, rfl⟩
  refine ⟨x, by rw [← e, e4], ?_⟩
  cases v
  · exact ⟨x1, Ioo_subset_Icc_self x2⟩
  · exact ⟨Ioo_subset_Icc_self x1, x2⟩

/-- **The first clause.** -/
theorem rect_of (B : Curve) (hfin : ∀ t ∈ unitInterval, B.run t ≠ pole) (h : Nox fun s => value (B.run s)) : noRectangleCrossing B := by
  intro F R hFc hFi a b c d ha hb hc hd hab hbc hcd v h1 h2
  obtain ⟨p1, za, zb, a1, b1, a2, b2, e1⟩ := piece_pts ha.1 hab.le hb.2 h1
  obtain ⟨p2, zc, zd, c1, d1, c2, d2, e2⟩ := piece_pts hc.1 hcd.le hd.2 h2
  have hR : IsCompact R := by
    have : IsCompact {z : ℂ | z.re ∈ Icc (0 : ℝ) 1 ∧ z.im ∈ Icc (0 : ℝ) 1} := by
      have := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).reProdIm (isCompact_Icc (a := (0 : ℝ)) (b := 1))
      exact this
    exact this.image OnePoint.continuous_coe
  have zR : ∀ {v z}, Zone v z → z.re ∈ Icc (0 : ℝ) 1 ∧ z.im ∈ Icc (0 : ℝ) 1 := fun {v z} hz => by
    cases v
    · exact ⟨Ioo_subset_Icc_self hz.1, hz.2⟩
    · exact ⟨hz.1, Ioo_subset_Icc_self hz.2⟩
  set u : ℝ → ℂ := fun s => value (InverseOn F R (B.run s)) with hu
  have uz : ∀ {s : ℝ} {z : ℂ}, B.run s = F (pt z) → z.re ∈ Icc (0 : ℝ) 1 ∧ z.im ∈ Icc (0 : ℝ) 1 → u s = z := fun {s z} e hz => by
    simp only [hu]; rw [e, N6_4Fin.inverseOn_eq hFi ⟨z, hz, rfl⟩]; rfl
  have ucont : ∀ {x y : ℝ} {v : Bool}, (∀ s ∈ Icc x y, ∃ z, B.run s = F (pt z) ∧ Zone v z) → ContinuousOn u (Icc x y) := fun {x y v} hz s hs => by
    have k1 : ContinuousOn (fun s => InverseOn F R (B.run s)) (Icc x y) :=
      (N14_1.continuousOn_inverseOn hR hFc hFi).comp (N59_2Fin.continuous_run B).continuousOn fun s hs => by
        obtain ⟨z, e, hz'⟩ := hz s hs
        exact ⟨pt z, ⟨z, zR hz', rfl⟩, e.symm⟩
    obtain ⟨z, e, hz'⟩ := hz s hs
    have k2 : ContinuousAt value (InverseOn F R (B.run s)) := WindSwap.continuousAt_value (by
      rw [e, N6_4Fin.inverseOn_eq hFi ⟨z, zR hz', rfl⟩]; exact OnePoint.coe_ne_infty _)
    exact ContinuousAt.comp_continuousWithinAt (g := value) (f := fun s => InverseOn F R (B.run s)) k2 (k1 s hs)
  -- no crossing of two pieces of the types `true`, `false`
  have key : ∀ a b c d : ℝ, a ∈ unitInterval → b ∈ unitInterval → c ∈ unitInterval → d ∈ unitInterval → a ≤ b → c ≤ d →
      (∀ s ∈ Icc a b, ∃ z, B.run s = F (pt z) ∧ Zone true z) → (∀ s ∈ Icc c d, ∃ z, B.run s = F (pt z) ∧ Zone false z) →
      ((u a).re = 0 ∧ (u b).re = 1 ∨ (u a).re = 1 ∧ (u b).re = 0) → ((u c).im = 0 ∧ (u d).im = 1 ∨ (u c).im = 1 ∧ (u d).im = 0) →
      (Gd (fun s => value (B.run s)) a b (fun s => value (B.run s)) c d → box (fun s => value (B.run s)) a b (fun s => value (B.run s)) c d = 0) → False := by
    intro a b c d ha hb hc hd hab hcd q1 q2 e1 e2 h0
    have crs : Crs u a b u c d := ⟨hab, hcd, ucont q1, ucont q2, fun s hs => by
        obtain ⟨z, e, hz⟩ := q1 s hs; rw [uz e (zR hz)]; exact hz, fun s hs => by
        obtain ⟨z, e, hz⟩ := q2 s hs; rw [uz e (zR hz)]; exact hz, e1, e2⟩
    have fu : ∀ s, (s ∈ Icc a b ∨ s ∈ Icc c d) → F (pt (u s)) = B.run s ∧ s ∈ unitInterval := fun s hs => by
      rcases hs with hs | hs
      · obtain ⟨z, e, hz⟩ := q1 s hs; exact ⟨by rw [uz e (zR hz), e], ha.1.trans hs.1, hs.2.trans hb.2⟩
      · obtain ⟨z, e, hz⟩ := q2 s hs; exact ⟨by rw [uz e (zR hz), e], hc.1.trans hs.1, hs.2.trans hd.2⟩
    have sub : ∀ z ∈ Sq, pt z ∈ R := fun z hz => ⟨z, ⟨hz.1, hz.2.1⟩, rfl⟩
    have r0 : pt 0 ∈ R := ⟨0, by simp, rfl⟩
    have ne0 : ∀ z ∈ Sq, F (pt z) ≠ F (pt 0) := fun z hz e => hz.2.2 (OnePoint.coe_injective (hFi (sub z hz) r0 e))
    have cS : ContinuousOn (fun z : ℂ => F (pt z)) Sq := hFc.comp OnePoint.continuous_coe.continuousOn sub
    have iS : InjOn (fun z : ℂ => F (pt z)) Sq := fun x hx y hy e => OnePoint.coe_injective (hFi (sub x hx) (sub y hy) e)
    have cv : ContinuousOn (fun s => value (B.run s)) unitInterval := fun s hs =>
      (WindSwap.continuousAt_value (hfin s hs)).comp_continuousWithinAt (N59_2Fin.continuous_run B).continuousWithinAt
    have vp : ∀ s ∈ unitInterval, pt (value (B.run s)) = B.run s := fun s hs => N4_5.pt_value' (hfin s hs)
    -- a chart with values in the plane
    obtain ⟨M, m1, m2, m3⟩ : ∃ M : Sph → ℂ, ContinuousOn M {F (pt 0)}ᶜ ∧ InjOn M {F (pt 0)}ᶜ ∧
        (Gd (fun s => value (B.run s)) a b (fun s => value (B.run s)) c d → box (fun s => M (B.run s)) a b (fun s => M (B.run s)) c d = 0) := by
      by_cases hp : F (pt 0) = pole
      · rw [hp]
        exact ⟨value, fun x hx => (WindSwap.continuousAt_value hx).continuousWithinAt, fun x hx y hy e => by
          rw [← N4_5.pt_value' hx, ← N4_5.pt_value' hy, e], h0⟩
      · set ζ := value (F (pt 0)) with hζ
        have eζ : F (pt 0) = pt ζ := (N4_5.pt_value' hp).symm
        rw [eζ]
        refine ⟨Mo ζ, Mo_cont ζ, Mo_inj ζ, fun g => ?_⟩
        have off : ∀ s, (s ∈ Icc a b ∨ s ∈ Icc c d) → value (B.run s) ≠ ζ := fun s hs e => by
          obtain ⟨f1, f2⟩ := fu s hs
          have : u s ∈ Sq := by rcases hs with hs | hs; exacts [crs.mP hs, crs.mQ hs]
          exact ne0 _ this (by rw [f1, eζ, ← e, vp s f2])
        have k := box_mo g (fun s hs => off s (Or.inl hs)) fun s hs => off s (Or.inr hs)
        rw [h0 g] at k
        have eM : ∀ s, (s ∈ Icc a b ∨ s ∈ Icc c d) → Mo ζ (B.run s) = -(value (B.run s) - ζ)⁻¹ := fun s hs => by
          rw [← Mo_pt, vp s (fu s hs).2]
        have g' : Gd (fun s => -(value (B.run s) - ζ)⁻¹) a b (fun s => -(value (B.run s) - ζ)⁻¹) c d := by
          have ne : ∀ s ∈ Icc a b, ∀ t ∈ Icc c d, value (B.run s) ≠ value (B.run t) → -(value (B.run s) - ζ)⁻¹ ≠ -(value (B.run t) - ζ)⁻¹ := fun s _ t _ h1 e =>
            h1 (sub_left_injective (inv_injective (neg_injective e)))
          have n1 := nz_left g.cP fun s hs => off s (Or.inl hs)
          have n2 := nz_left g.cQ fun s hs => off s (Or.inr hs)
          exact ⟨hab, hcd, (n1.1.inv₀ n1.2).neg, (n2.1.inv₀ n2.2).neg, fun t ht => ne a (left_mem_Icc.2 hab) t ht (g.p0 t ht), fun t ht =>
            ne b (right_mem_Icc.2 hab) t ht (g.p1 t ht), fun s hs => ne s hs c (left_mem_Icc.2 hcd) (g.q0 s hs), fun s hs => ne s hs d (right_mem_Icc.2 hcd) (g.q1 s hs)⟩
        exact (gd_congr g' (fun s hs => eM s (Or.inl hs)) fun s hs => eM s (Or.inr hs)).2.trans k
    obtain ⟨g, n⟩ := crs.image (F := fun z => M (F (pt z))) (m1.comp cS fun z hz => ne0 z hz) fun x hx y hy e => iS hx hy (m2 (ne0 x hx) (ne0 y hy) e)
    have eB : ∀ s, (s ∈ Icc a b ∨ s ∈ Icc c d) → M (B.run s) = M (F (pt (u s))) := fun s hs => by rw [(fu s hs).1]
    obtain ⟨g1, e1⟩ := gd_congr g (P' := fun s => M (B.run s)) (Q' := fun s => M (B.run s)) (fun s hs => eB s (Or.inl hs)) fun s hs => eB s (Or.inr hs)
    have sab : Icc a b ⊆ unitInterval := fun s hs => (fu s (Or.inl hs)).2
    have scd : Icc c d ⊆ unitInterval := fun s hs => (fu s (Or.inr hs)).2
    have back : ∀ {s t : ℝ}, s ∈ unitInterval → t ∈ unitInterval → M (B.run s) ≠ M (B.run t) → value (B.run s) ≠ value (B.run t) := fun hs ht h1 e =>
      h1 (by rw [← vp _ hs, ← vp _ ht, e])
    refine n (e1 ▸ m3 ⟨hab, hcd, cv.mono sab, cv.mono scd, fun t ht => back ha (scd ht) (g1.p0 t ht), fun t ht => back hb (scd ht) (g1.p1 t ht),
      fun s hs => back (sab hs) hc (g1.q0 s hs), fun s hs => back (sab hs) hd (g1.q1 s hs)⟩)
  cases v
  · refine key c d a b hc hd ha hb hcd.le hab.le p2 p1 ?_ ?_ fun g => ?_
    · rw [uz c1 (zR c2), uz d1 (zR d2)]; exact e2
    · rw [uz a1 (zR a2), uz b1 (zR b2)]; exact e1
    · rw [box_swap g.swap, h a b c d ha.1 hbc.le hd.2 g.swap, neg_zero]
  · refine key a b c d ha hb hc hd hab.le hcd.le p1 p2 ?_ ?_ fun g => h a b c d ha.1 hbc.le hd.2 g
    · rw [uz a1 (zR a2), uz b1 (zR b2)]; exact e1
    · rw [uz c1 (zR c2), uz d1 (zR d2)]; exact e2

end IGBlueprint.Lib.N68_4Fin
