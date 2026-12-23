import IGBlueprint.Lib.N11_1FinStaSep
import IGBlueprint.Lib.N11_1FinCycC
import IGBlueprint.Lib.N13_2FinInc
import IGBlueprint.Lib.N4_1Refl
import IGBlueprint.Lib.N4_6BoundaryTurn
import IGBlueprint.Lib.N29_5FinLog
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Node 11.1, the two launches: one launch

`Leg q W E`: a coordinate `q` of the closed half-plane, the walls `W` and a connected set `E` that joins the image
of the pole to the pole and does not meet the free part of the image. The boundary value of `q` on the free part
of the line is increasing (`Leg.mono`) and a normalized argument of the derivative vanishes there (`Leg.arg`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N11_1FinSta

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N10_8Fin (mem_closed pt_inj)

structure Leg (q : SphereMap) (W E : Set Sph) : Prop where
  cont : ContinuousOn q (closure half)
  inj : InjOn q (closure half)
  maps : MapsTo q (closure half) (closure half)
  up : MapsTo q half half
  holo : DifferentiableOn ℂ (localCoord q) IGBlueprint.H
  closedW : IsClosed W
  upW : ∀ p ∈ half, q p ∉ W
  bd : ∀ x : ℝ, q (realPt x) ∉ W → q (realPt x) ∉ half
  conn : IsPreconnected E
  sub : E ⊆ closure half
  pE : pole ∈ E
  qE : q pole ∈ E
  dis : ∀ z : ℂ, 0 ≤ z.im → q (pt z) ∉ W → q (pt z) ∉ E

/-- The free part of the line. -/
def free (q : SphereMap) (W : Set Sph) : Set ℝ := {x | q (realPt x) ∉ W}

/-- The boundary value. -/
def bb (q : SphereMap) (x : ℝ) : ℝ := (value (q (realPt x))).re

namespace Leg

variable {q : SphereMap} {W E : Set Sph}

theorem ne_pole (h : Leg q W E) {z : ℂ} (hz : 0 ≤ z.im) (hW : q (pt z) ∉ W) : q (pt z) ≠ pole :=
  fun e => h.dis z hz hW (e ▸ h.pE)

theorem pt_ff (h : Leg q W E) {z : ℂ} (hz : 0 ≤ z.im) (hW : q (pt z) ∉ W) : pt (localCoord q z) = q (pt z) :=
  N11_1FinGeo.pt_value (h.ne_pole hz hW)

theorem mem_H (h : Leg q W E) {z : ℂ} (hz : z ∈ IGBlueprint.H) : q (pt z) ∉ W := h.upW _ (half_iff.2 hz)

theorem pt_H (h : Leg q W E) {z : ℂ} (hz : z ∈ IGBlueprint.H) : pt (localCoord q z) = q (pt z) :=
  h.pt_ff (le_of_lt hz) (h.mem_H hz)

theorem maps_H (h : Leg q W E) : MapsTo (localCoord q) IGBlueprint.H IGBlueprint.H := fun z hz => by
  have h1 := h.up (half_iff.2 hz)
  rw [← h.pt_H hz] at h1
  exact half_iff.1 h1

theorem inj_H (h : Leg q W E) : InjOn (localCoord q) IGBlueprint.H := fun z hz w hw e => by
  refine pt_inj (h.inj (subset_closure (half_iff.2 hz)) (subset_closure (half_iff.2 hw)) ?_)
  rw [← h.pt_H hz, ← h.pt_H hw, e]

theorem real_eq (h : Leg q W E) {x : ℝ} (hx : x ∈ free q W) : q (realPt x) = realPt (bb q x) := by
  have h1 : q (realPt x) ≠ pole := h.ne_pole (z := (x : ℂ)) (by simp) hx
  obtain ⟨y, hy⟩ := N4_5B.frontier_real ⟨h.maps (real_mem x), h.bd x hx⟩ h1
  rw [bb, hy]
  rfl

theorem ff_real (h : Leg q W E) {x : ℝ} (hx : x ∈ free q W) : localCoord q (x : ℂ) = (bb q x : ℂ) := by
  show value (q (realPt x)) = _
  rw [h.real_eq hx]; rfl

theorem real_cont (h : Leg q W E) : Continuous fun x : ℝ => q (realPt x) :=
  h.cont.comp_continuous (OnePoint.continuous_coe.comp Complex.continuous_ofReal) real_mem

theorem op (h : Leg q W E) : IsOpen (free q W) := h.closedW.isOpen_compl.preimage h.real_cont

theorem ff_cont (h : Leg q W E) {z : ℂ} (hz : 0 ≤ z.im) (hW : q (pt z) ∉ W) :
    ContinuousWithinAt (localCoord q) {z | 0 ≤ z.im} z := by
  have h1 : ContinuousWithinAt (fun z : ℂ => q (pt z)) {z | 0 ≤ z.im} z :=
    ContinuousWithinAt.comp (t := closure half) (f := pt) (h.cont (pt z) (mem_closed.2 hz))
      OnePoint.continuous_coe.continuousWithinAt fun w hw => mem_closed.2 hw
  exact ContinuousAt.comp_continuousWithinAt (g := value) (f := fun z : ℂ => q (pt z))
    (N4_5.continuousAt_value (h.ne_pole hz hW)) h1

theorem ext (h : Leg q W E) {x : ℝ} (hx : x ∈ free q W) :
    Tendsto (localCoord q) (𝓝[IGBlueprint.H] (x : ℂ)) (𝓝 ((bb q x : ℝ) : ℂ)) := by
  have h1 := (h.ff_cont (z := (x : ℂ)) (by simp) hx).tendsto
  rw [h.ff_real hx] at h1
  exact h1.mono_left (nhdsWithin_mono _ fun z (hz : 0 < z.im) => (le_of_lt hz : 0 ≤ z.im))

theorem bb_inj (h : Leg q W E) : InjOn (bb q) (free q W) := fun x hx y hy e => by
  have h1 : realPt x = realPt y := h.inj (real_mem x) (real_mem y) (by rw [h.real_eq hx, h.real_eq hy, e])
  exact Complex.ofReal_injective (pt_inj h1)

/-- Reflection at a free point. -/
theorem reflect (h : Leg q W E) {x : ℝ} (hx : x ∈ free q W) : ∃ r > 0, ∃ g : ℂ → ℂ,
    DifferentiableOn ℂ g (ball (x : ℂ) r) ∧ (∀ z ∈ ball (x : ℂ) r, 0 ≤ z.im → g z = localCoord q z) ∧
    (∀ z ∈ ball (x : ℂ) r, z.im = 0 → (g z).im = 0) ∧
    MapsTo g (ball (x : ℂ) r ∩ QuantumZipper.H) QuantumZipper.H ∧
    InjOn g (ball (x : ℂ) r ∩ QuantumZipper.H) ∧
    ∀ y : ℝ, (y : ℂ) ∈ ball (x : ℂ) r → y ∈ free q W := by
  obtain ⟨r, hr, hr1⟩ := Metric.isOpen_iff.1 h.op x hx
  have hf : ∀ y : ℝ, (y : ℂ) ∈ ball (x : ℂ) r → y ∈ free q W := fun y hy => hr1 (by
    rw [mem_ball, Complex.dist_of_im_eq (by simp)] at hy
    simpa using hy)
  have hre : ∀ z : ℂ, z.im = 0 → z = ((z.re : ℝ) : ℂ) := fun z hz => Complex.ext (by simp) (by simp [hz])
  have hg : ∀ z ∈ ball (x : ℂ) r, 0 ≤ z.im → q (pt z) ∉ W := fun z hz h0 => by
    rcases h0.lt_or_eq with h1 | h1
    · exact h.mem_H h1
    · rw [hre z h1.symm] at hz ⊢
      exact hf _ hz
  have hreal : ∀ z ∈ ball (x : ℂ) r, z.im = 0 → (localCoord q z).im = 0 := fun z hz h0 => by
    rw [hre z h0] at hz ⊢
    rw [h.ff_real (hf _ hz), Complex.ofReal_im]
  obtain ⟨g, h1, h2, -⟩ := N4_1.reflection_conj (localCoord q) x r hr
    (fun z hz => (h.ff_cont hz.2 (hg z hz.1 hz.2)).mono inter_subset_right)
    (h.holo.mono fun z hz => hz.2) hreal
  have h3 : EqOn g (localCoord q) (ball (x : ℂ) r ∩ QuantumZipper.H) := fun z hz => h2 z hz.1 (le_of_lt hz.2)
  refine ⟨r, hr, g, h1, h2, fun z hz h0 => ?_, fun z hz => ?_, ?_, hf⟩
  · rw [h2 z hz h0.ge]; exact hreal z hz h0
  · rw [h3 hz]; exact h.maps_H hz.2
  · exact (h.inj_H.mono inter_subset_right).congr h3.symm

/-- The boundary value increases near a free point. -/
theorem local_mono (h : Leg q W E) {x : ℝ} (hx : x ∈ free q W) :
    ∃ d > 0, HasDerivAt (bb q) d x := by
  obtain ⟨r, hr, g, h1, h2, h3, h4, h5, h6⟩ := h.reflect hx
  obtain ⟨d, hd, hd1⟩ := N4_6PositiveReal.reflected_deriv_positive hr h1 h3 h4 h5
  have h7 := (h1.differentiableAt (ball_mem_nhds _ hr)).hasDerivAt
  rw [hd1] at h7
  refine ⟨d, hd, ?_⟩
  have h8 := h7.real_of_complex
  rw [Complex.ofReal_re] at h8
  refine h8.congr_of_eventuallyEq ?_
  have h9 : ∀ᶠ y : ℝ in 𝓝 x, (y : ℂ) ∈ ball (x : ℂ) r :=
    Complex.continuous_ofReal.continuousAt.eventually (ball_mem_nhds _ hr)
  filter_upwards [h9] with y hy
  rw [h2 _ hy (by simp), h.ff_real (h6 y hy), Complex.ofReal_re]

/-- **The order of the free part.** -/
theorem mono (h : Leg q W E) : StrictMonoOn (bb q) (free q W) := by
  intro x hx y hy hxy
  by_contra hn
  have hlt : bb q y < bb q x := lt_of_le_of_ne (not_lt.1 hn) fun e => hxy.ne' (h.bb_inj hy hx e)
  obtain ⟨d, hd, hder⟩ := h.local_mono hx
  obtain ⟨x', h1, h2, h3, hx'⟩ : ∃ x' < x, bb q y < bb q x' ∧ bb q x' < bb q x ∧ x' ∈ free q W := by
    have e1 : ∀ᶠ v in 𝓝[<] x, bb q y < bb q v :=
      nhdsWithin_le_nhds (hder.continuousAt.eventually (lt_mem_nhds hlt))
    have e2 : ∀ᶠ v in 𝓝[<] x, 0 < slope (bb q) x v :=
      (hasDerivAt_iff_tendsto_slope.1 hder).mono_left
        (nhdsWithin_mono _ fun v (hv : v < x) => hv.ne) |>.eventually (lt_mem_nhds hd)
    have e3 : ∀ᶠ v in 𝓝[<] x, v ∈ free q W := nhdsWithin_le_nhds (h.op.mem_nhds hx)
    obtain ⟨v, h1, h2, h4, h3⟩ := (e1.and (e2.and (e3.and self_mem_nhdsWithin))).exists
    refine ⟨v, h3, h1, ?_, h4⟩
    rw [slope_def_field] at h2
    have h4 : v - x < 0 := sub_neg.2 h3
    rcases div_pos_iff.1 h2 with h5 | h5
    · linarith [h5.2]
    · linarith [h5.1]
  -- the arc above the interval
  set σ : ℝ → ℂ := fun t => ((x + t * (y - x) : ℝ) : ℂ) + ((t * (1 - t) : ℝ) : ℂ) * Complex.I with hσ
  have hσc : Continuous σ := by simp only [hσ]; fun_prop
  have hre : ∀ t, (σ t).re = x + t * (y - x) := fun t => by simp [hσ]
  have him : ∀ t, (σ t).im = t * (1 - t) := fun t => by simp [hσ]
  have hσ0 : σ 0 = (x : ℂ) := by simp [hσ]
  have hσ1 : σ 1 = (y : ℂ) := by simp [hσ]
  have himn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (σ t).im := fun t ht => by
    rw [him]; exact mul_nonneg ht.1 (sub_nonneg.2 ht.2)
  have hfr : ∀ t ∈ Icc (0 : ℝ) 1, q (pt (σ t)) ∉ W := fun t ht => by
    rcases ht.1.eq_or_lt with rfl | h4
    · rw [hσ0]; exact hx
    rcases ht.2.eq_or_lt with rfl | h5
    · rw [hσ1]; exact hy
    · refine h.mem_H ?_
      show 0 < (σ t).im
      rw [him]; exact mul_pos h4 (sub_pos.2 h5)
  have hJc : ContinuousOn (fun t => localCoord q (σ t)) (Icc 0 1) := fun t ht =>
    ContinuousWithinAt.comp (g := localCoord q) (f := σ) (t := {z : ℂ | 0 ≤ z.im})
      (h.ff_cont (himn t ht) (hfr t ht)) hσc.continuousWithinAt himn
  -- the ray to the left of the interval
  set R : Set Sph := insert pole (realPt '' Iic x') with hR
  have hRc : IsPreconnected R := by
    refine (isPreconnected_Iic.image realPt
      (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousOn).subset_closure
      (subset_insert _ _) (insert_subset ?_ subset_closure)
    exact mem_closure_of_tendsto (N13_2Fin.tendsto_realPt_pole tendsto_abs_atBot_atTop)
      ((eventually_le_atBot x').mono fun v hv => mem_image_of_mem _ hv)
  have hRs : R ⊆ closure half := insert_subset pole_mem (by rintro _ ⟨v, -, rfl⟩; exact real_mem v)
  have hS : IsPreconnected (q '' R ∪ E) :=
    (hRc.image _ (h.cont.mono hRs)).union (q pole) (mem_image_of_mem _ (mem_insert _ _)) h.qE h.conn
  refine sep' (J := (fun t => localCoord q (σ t)) '' Icc 0 1) (a := bb q y) (b := bb q x) (x := bb q x')
    (S := q '' R ∪ E) (isCompact_Icc.image_of_continuousOn hJc) (isPreconnected_Icc.image _ hJc) ?_
    (Or.inl ⟨h2, h3⟩) ⟨1, by simp, ?_⟩ ⟨0, by simp, ?_⟩ hS (union_subset ?_ h.sub) ?_ ?_ (Or.inr h.pE)
  · rintro _ ⟨t, ht, rfl⟩
    refine mem_closed.1 ?_
    rw [h.pt_ff (himn t ht) (hfr t ht)]
    exact h.maps (mem_closed.2 (himn t ht))
  · show localCoord q (σ 1) = _
    rw [hσ1, h.ff_real hy]
  · show localCoord q (σ 0) = _
    rw [hσ0, h.ff_real hx]
  · rintro _ ⟨p, hp, rfl⟩
    exact h.maps (hRs hp)
  · rintro _ ⟨t, ht, rfl⟩
    rw [h.pt_ff (himn t ht) (hfr t ht)]
    rintro (⟨p, hp, e⟩ | h4)
    · have h5 := h.inj (hRs hp) (mem_closed.2 (himn t ht)) e
      rcases hp with rfl | ⟨v, hv, rfl⟩
      · exact OnePoint.infty_ne_coe _ h5
      · have h6 := congrArg Complex.re (pt_inj h5)
        rw [hre, Complex.ofReal_re] at h6
        have h7 : 0 ≤ t * (y - x) := mul_nonneg ht.1 (sub_nonneg.2 hxy.le)
        have h8 : v ≤ x' := hv
        linarith
    · exact h.dis _ (himn t ht) (hfr t ht) h4
  · rw [← h.real_eq hx']
    exact Or.inl ⟨realPt x', Or.inr ⟨x', mem_Iic.2 le_rfl, rfl⟩, rfl⟩

/-- The straight path from `i` to a free point. -/
theorem acc (h : Leg q W E) {x : ℝ} (hx : x ∈ free q W) :
    Tendsto (fun t : ℝ => (1 - t : ℂ) * Complex.I + t * x) (𝓝[<] 1) (𝓝[IGBlueprint.H] (x : ℂ)) ∧
    N11_1FinCyc.Acc IGBlueprint.H (fun z => z) (localCoord q) Complex.I
      (fun t : ℝ => (1 - t : ℂ) * Complex.I + t * x) x (bb q x) := by
  have hc : Continuous fun t : ℝ => (1 - t : ℂ) * Complex.I + t * x := by fun_prop
  have him : ∀ t : ℝ, ((1 - t : ℂ) * Complex.I + t * x).im = 1 - t := fun t => by simp
  have h1 : Tendsto (fun t : ℝ => (1 - t : ℂ) * Complex.I + t * x) (𝓝[<] 1) (𝓝 (x : ℂ)) := by
    have := hc.tendsto 1
    simp only [Complex.ofReal_one, sub_self, zero_mul, zero_add, one_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hm : ∀ t : ℝ, t < 1 → (1 - t : ℂ) * Complex.I + t * x ∈ IGBlueprint.H := fun t ht => by
    show 0 < ((1 - t : ℂ) * Complex.I + t * x).im
    rw [him]; linarith
  have h2 := tendsto_nhdsWithin_iff.2 ⟨h1, by
    filter_upwards [self_mem_nhdsWithin] with t ht using hm t ht⟩
  exact ⟨h2, hc.continuousOn, by simp, fun t ht => hm t ht.2, h1, (h.ext hx).comp h2⟩

/-- Reflection along the straight path. -/
theorem reg (h : Leg q W E) {x : ℝ} (hx : x ∈ free q W) :
    N11_1FinCyc.Reg (fun z => z) (localCoord q) (fun t : ℝ => (1 - t : ℂ) * Complex.I + t * x) x (bb q x) := by
  obtain ⟨r, hr, g, h1, h2, h3, h4, h5, h6⟩ := h.reflect hx
  obtain ⟨d, hd, hd1⟩ := N4_6PositiveReal.reflected_deriv_positive hr h1 h3 h4 h5
  refine ⟨g, d, h1.analyticOnNhd isOpen_ball _ (mem_ball_self hr), ?_, hd1, hd, ?_⟩
  · rw [h2 _ (mem_ball_self hr) (by simp), h.ff_real hx]
  · have h7 := (h.acc hx).1.eventually (inter_mem_nhdsWithin IGBlueprint.H (ball_mem_nhds (x : ℂ) hr))
    filter_upwards [h7] with t ht
    have h8 : IGBlueprint.H ∩ ball (x : ℂ) r ∈ 𝓝 ((1 - t : ℂ) * Complex.I + t * x) :=
      (QuantumZipper.isOpen_H.inter isOpen_ball).mem_nhds ht
    filter_upwards [h8] with z hz
    exact (h2 z hz.2 (le_of_lt hz.1)).symm

theorem duo (h : Leg q W E) : N11_1FinCyc.Duo IGBlueprint.H (fun z => z) (localCoord q) where
  op := QuantumZipper.isOpen_H
  d := differentiableOn_id
  d' := h.holo
  i := injOn_id _
  i' := h.inj_H
  u := fun _ hz => hz
  u' := fun _ hz => h.maps_H hz

/-- A lift of the argument has a limit at every free point. -/
theorem turn (h : Leg q W E) {a : ℂ → ℝ} (ha : Lift IGBlueprint.H (localCoord q) a) {x : ℝ} (hx : x ∈ free q W) :
    ∃ n : ℤ, Tendsto a (𝓝[IGBlueprint.H] (x : ℂ)) (𝓝 (n * (2 * Real.pi))) := by
  obtain ⟨r, hr, g, h1, h2, h3, h4, h5, h6⟩ := h.reflect hx
  obtain ⟨δ, hδ, n, hn⟩ := N4_6BoundaryTurn.local_boundary_turn ha hr h1
    (fun z hz => h2 z hz.1 (le_of_lt hz.2)) h3 h4 h5
  exact ⟨n, hn x (mem_ball_self hδ)⟩

/-- **The normalized argument vanishes on the free part.** -/
theorem arg (h : Leg q W E) (h0 : (0 : ℝ) ∈ free q W) : ∃ a : ℂ → ℝ, Lift IGBlueprint.H (localCoord q) a ∧
    ∀ x ∈ free q W, Tendsto a (𝓝[IGBlueprint.H] (x : ℂ)) (𝓝 0) := by
  have hne : ∀ z ∈ IGBlueprint.H, deriv (localCoord q) z ≠ 0 := fun z hz =>
    QuantumZipper.CA.deriv_ne_zero_of_injOn QuantumZipper.isOpen_H h.holo h.inj_H hz
  obtain ⟨a, ha⟩ : ∃ a, Lift IGBlueprint.H (localCoord q) a := by
    obtain ⟨l, h1, h2⟩ := N29_5Fin.exists_log_convex (convex_halfSpace_im_gt 0) QuantumZipper.isOpen_H
      ⟨Complex.I, by simp⟩ (h.holo.deriv QuantumZipper.isOpen_H).continuousOn hne
    refine ⟨fun z => (l z).im, Complex.continuous_im.comp_continuousOn h1, fun z hz => ?_⟩
    rw [← h2 z hz]
    exact N11_1FinRail.isArg_exp (l z)
  obtain ⟨n, hn⟩ := h.turn ha h0
  have hcis : ∀ x : ℝ, cis (x - n * (2 * Real.pi)) = cis x := fun x => by
    unfold cis
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨-n, by push_cast; ring⟩
  refine ⟨fun z => a z - n * (2 * Real.pi), ⟨ha.1.sub continuousOn_const, fun z hz => ?_⟩, fun x hx => ?_⟩
  · refine ⟨(ha.2 z hz).1, ?_⟩
    rw [hcis]; exact (ha.2 z hz).2
  obtain ⟨m, hm⟩ := h.turn ha hx
  have e : (m : ℝ) * (2 * Real.pi) = n * (2 * Real.pi) := by
    by_cases hx0 : x = 0
    · subst hx0
      exact tendsto_nhds_unique ((hm.comp (h.acc h0).1)) (hn.comp (h.acc h0).1)
    obtain ⟨α, α', h1, h2, h3⟩ := N11_1FinCyc.wind h.duo (h.acc h0).2 (h.acc hx).2 (h.reg h0) (h.reg hx)
      (Ne.symm hx0) (fun e => hx0 (h.bb_inj h0 hx e).symm) ha.1 fun z hz => by
        rw [show deriv (fun z : ℂ => z) z = 1 from deriv_id z, div_one]
        exact ha.2 z hz
    have e1 := tendsto_nhds_unique h1 (hn.comp (h.acc h0).1)
    have e2 := tendsto_nhds_unique h2 (hm.comp (h.acc hx).1)
    have e3 : (bb q x < bb q 0 ↔ x < 0) := h.mono.lt_iff_lt hx h0
    have e4 : (bb q 0 < bb q x ↔ 0 < x) := h.mono.lt_iff_lt h0 hx
    simp only [e3, e4, sub_self] at h3
    linarith
  have h1 := hm.sub_const ((n : ℝ) * (2 * Real.pi))
  rwa [e, sub_self] at h1

end Leg

end IGBlueprint.Lib.N11_1FinSta
