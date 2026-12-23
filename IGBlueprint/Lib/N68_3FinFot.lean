import IGBlueprint.Lib.N68_3FinDefs
import IGBlueprint.Lib.N68_3FinTrn
import IGBlueprint.Lib.N68_2FinStp
import IGBlueprint.Lib.N67_2FinTai
import IGBlueprint.Lib.N67_2FinSit
import IGBlueprint.Lib.N40_4FinArg

/-!
# Node 68.3: the bank after its stop

A stopped arm is the image of its bank up to a time `τ`, at which the bank is on the real line over the shore, in the lap next to the root (`Foot`). The rest
of the bank and the rest of the ray of the cover bound gaps, over which the projection is holomorphic; so the turn of the rest of the bank is the turn of
the shore up to a number `≥ 0` of full turns (`Foot.turn`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N68_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (mem0 mem1 run_mem)
open IGBlueprint.Lib.N57_2Fin (wp)
open IGBlueprint.Lib.N67_2Fin (sh cover_real toH_cis sh_in lap_wp sheet_left sheet_right two_arg)
open IGBlueprint.Lib.N67_2Fin.Core (wp_ray)
open IGBlueprint.Lib.N68_2Fin (Lft exists_lft pic_of path cturns_run Ext)

local notation "I" => unitInterval

/-- The stop of the bank `s`. -/
structure Foot (K : ℝ) (w : Word) (u : ℂ) (g : HField) (s : Side) (τ α x : ℝ) : Prop where
  time : τ ∈ Ioo (0 : ℝ) 1
  arm : stoppedArm K w u g s = ((geometricBanks K w u g s).part 0 τ).map (coverIn u)
  run : (geometricBanks K w u g s).run τ = wp α
  lap : s.opp.sign * α ∈ Ioo 0 (2 * π)
  val : coverIn u (wp α) = realPt x
  pos : 0 < s.opp.sign * x

/-- What is used of the banks at `u`. -/
structure Bks (u : ℂ) (Z : BankPair) (X : Curve) : Prop where
  mem : u ∈ H
  occ : Z.occupiedAt u X
  start : X.start = pole
  finish : X.finish = pt 0

variable {K : ℝ} {w : Word} {u p : ℂ} {g : HField} {s : Side} {Z : BankPair} {X : Curve}

theorem bks_of (hu : u ∈ H) (h : properShape K w u g (geometricBanks K w u g)) : Bks u (geometricBanks K w u g) (N56_9Fin.fullLift K w u g) :=
  ⟨hu, h.2.2.2.2, h.1.2.1, h.2.1⟩

namespace Bks

variable (h : Bks u Z X)
include h

theorem simple (s : Side) : (Z s).Simple := (h.occ.1.1.1 s).1
theorem run0 (s : Side) : (Z s).start = pt 0 := (h.occ.1.1.1 s).2.1.trans h.finish
theorem run1 (s : Side) : (Z s).finish = pole := (h.occ.1.1.1 s).2.2.trans h.start
omit h in
theorem rim (s : Side) : (Z s).trace ⊆ Z.rim := by cases s; exacts [subset_union_left, subset_union_right]
theorem sub (s : Side) : (Z s).trace ⊆ closure half := (rim s).trans (subset_union_right.trans h.occ.1.2.2.1)

end Bks

theorem foot_of (hu : u ∈ H) (h : properShape K w u g (geometricBanks K w u g)) (hl : stoppingLaw K w u g) (s : Side) : ∃ τ α x, Foot K w u g s τ α x := by
  have hB := bks_of hu h
  obtain ⟨⟨hM, hsh, τ, hτ, hv, hlap, hpre⟩, -, -⟩ := hl s
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, -⟩ := hM
  set a := N56_9Fin.matchingAccess K w u g s with ha
  set x : ℝ := (value a.vertex).re with hx
  have hx0 : 0 < s.opp.sign * x := m5
  have hvc := hB.sub s (run_mem _ (⟨hτ.1.le, hτ.2.le⟩ : τ ∈ I))
  have hFv : coverIn u ((geometricBanks K w u g s).run τ) = realPt x := hv.symm.trans m4
  obtain ⟨α, eα⟩ : ∃ α : ℝ, (geometricBanks K w u g s).run τ = wp α := by
    generalize (geometricBanks K w u g s).run τ = v at hvc hFv
    have h1 : v ∉ half := fun h' => N7_3Fin.realPt_not_half x (hFv ▸ N64_8Fin.P_half hu h')
    have hx1 : x ≠ 0 := fun h2 => by rw [h2, mul_zero] at hx0; exact lt_irrefl _ hx0
    induction v using OnePoint.rec with
    | infty =>
      exfalso
      have h2 : coverIn u pole = realPt x := hFv
      rw [N56_9Fin.coverIn_pole hu, ← N7_3Fin.realPt_zero] at h2
      exact hx1 (Complex.ofReal_injective (OnePoint.coe_injective h2)).symm
    | coe q =>
      have h2 : 0 ≤ q.im := N1_1.mem_closure_half hvc
      have h3 : q.im = 0 := le_antisymm (not_lt.1 fun h' => h1 ⟨q, h', rfl⟩) h2
      have h4 : q = (q.re : ℂ) := Complex.ext rfl (by simpa using h3)
      have h5 : q.re ≠ 0 := fun h' => by
        have h6 : coverIn u (pt q) = realPt x := hFv
        rw [h4, h', Complex.ofReal_zero, N56_9Fin.coverIn_zero] at h6
        exact N7_3Fin.realPt_not_half x (h6 ▸ ⟨u, hu, rfl⟩)
      refine ⟨-(q.re)⁻¹, ?_⟩
      show pt q = exchange (pt _)
      rw [N59_2Fin.exchange_of_ne (Complex.ofReal_ne_zero.2 (neg_ne_zero.2 (inv_ne_zero h5)))]
      refine congrArg pt ?_
      conv_lhs => rw [h4]
      push_cast; rw [inv_neg, inv_inv, neg_neg]
  refine ⟨τ, α, x, hτ, hpre, eα, ?_, eα ▸ hFv, hx0⟩
  have h1 := hlap
  rw [eα, lap_wp, hsh] at h1
  have hpi := Real.pi_pos
  have h2 : α = α / (2 * π) * (2 * π) := by field_simp
  rw [h2]
  cases s
  · rw [sheet_left] at h1
    simp only [Side.opp, Side.sign]
    constructor <;> nlinarith [h1.1, h1.2]
  · rw [sheet_right] at h1
    simp only [Side.opp, Side.sign]
    constructor <;> nlinarith [h1.1, h1.2]

/-! ### The argument below a point -/

/-- The argument of `y - p` for points `y` which are not above the real line. -/
def low (p : ℂ) (y : Sph) : ℝ := (value y - p).arg

theorem low_of (hp : p ∈ H) {y : Sph} (hy : y ∉ half) (hy' : y ≠ pole) : ArgOf (low p y) (value y - p) ∧ (value y - p) ∈ Complex.slitPlane := by
  have h1 : (value y - p).im < 0 := by
    have h2 : ¬ 0 < (value y).im := fun h3 => hy ⟨value y, h3, N47_2Fin.pt_value hy'⟩
    have h3 : 0 < p.im := hp
    rw [Complex.sub_im]; linarith
  have h2 : value y - p ∈ Complex.slitPlane := Or.inr h1.ne
  exact ⟨N40_4Fin.argOf_arg (Complex.slitPlane_ne_zero h2), h2⟩

theorem low_lft (hp : p ∈ H) {f : ℝ → Sph} {a b : ℝ} (hf : ContinuousOn f (Icc a b)) (h : ∀ t ∈ Icc a b, f t ∉ half ∧ f t ≠ pole) :
    Lft (fun t => value (f t)) p a b fun t => low p (f t) := by
  refine ⟨fun t ht => ?_, fun t ht => (low_of hp (h t ht).1 (h t ht).2).1⟩
  have h1 : ContinuousWithinAt (fun t => value (f t) - p) (Icc a b) t :=
    ((WindSwap.continuousAt_value (h t ht).2).comp_continuousWithinAt (hf t ht)).sub continuousWithinAt_const
  exact ContinuousAt.comp_continuousWithinAt (f := fun t => value (f t) - p) (g := Complex.arg)
    (Complex.continuousAt_arg (low_of hp (h t ht).1 (h t ht).2).2) h1

/-! ### The rest of the ray -/

section Ray

variable {τ α x : ℝ}

theorem Foot.angle (hu : u ∈ H) (h : Foot K w u g s τ α x) : 2 * u.arg + α ∈ Ioo 0 (2 * π) ∧ sh u (2 * u.arg + α) = x :=
  sh_in hu h.lap h.pos (by rw [← cover_real]; exact h.val)

/-- The ray of the bank from its stop on lies over the shore. -/
theorem Foot.over (hu : u ∈ H) (h : Foot K w u g s τ α x) {R : Curve} (hR : Ray' s R) {r₀ : ℝ} (hr₀ : r₀ ∈ I) (e : R.run r₀ = wp α) {r : ℝ} (hr : r ∈ Icc r₀ 1) :
    ∃ y : ℝ, coverIn u (R.run r) = realPt y := by
  have hσσ : s.opp.sign * s.opp.sign = 1 := by cases s <;> simp [Side.opp, Side.sign]
  have hss : s.sign * s.sign = 1 := by cases s <;> simp [Side.sign]
  have hrI : r ∈ I := ⟨hr₀.1.trans hr.1, hr.2⟩
  rcases hr.2.eq_or_lt with h1 | h1
  · refine ⟨0, ?_⟩
    rw [h1, show R.run 1 = pole from hR.finish, N56_9Fin.coverIn_pole hu, N7_3Fin.realPt_zero]
  set q₀ : ℝ := 1 / (s.opp.sign * α) with hq₀
  have hq0 : 0 < q₀ := one_div_pos.2 h.lap.1
  have hqα : s.opp.sign / q₀ = α := by rw [hq₀, one_div, div_inv_eq_mul, ← mul_assoc, hσσ, one_mul]
  have e1 : R.run r₀ = realPt (s.sign * q₀) := by rw [e, wp_ray s hq0, hqα]
  have hr0 : 0 < r₀ := hr₀.1.lt_of_ne fun h' => by
    rw [← h', show R.run 0 = pt 0 from hR.start, ← N7_3Fin.realPt_zero] at e1
    have := Complex.ofReal_injective (OnePoint.coe_injective e1)
    cases s <;> simp [Side.sign] at this <;> linarith
  obtain ⟨y, hy, ey⟩ := hR.inner ⟨hr0.trans_le hr.1, h1⟩
  have hyq : q₀ ≤ s.sign * y := by
    by_contra! h2
    have h3 : s.sign * y < s.sign * (s.sign * q₀) := by rw [← mul_assoc, hss, one_mul]; exact h2
    have := N67_2Fin.dir hR.simple hR.start hR.finish (hR.front.trans frontier_subset_closure) hy h3 hrI hr₀ ey e1
    exact this.not_ge hr.1
  have hy' : y = s.sign * (s.sign * y) := by rw [← mul_assoc, hss, one_mul]
  refine ⟨sh u (2 * u.arg + s.opp.sign / (s.sign * y)), ?_⟩
  rw [ey]
  conv_lhs => rw [hy', wp_ray s hy]
  rw [cover_real, toH_cis]
  have h2 : 1 / (s.sign * y) ≤ s.opp.sign * α := by
    rw [show s.opp.sign * α = 1 / q₀ by rw [hq₀, one_div_one_div]]; exact one_div_le_one_div_of_le hq0 hyq
  have h3 : 0 < 1 / (s.sign * y) := one_div_pos.2 hy
  have h4 := (h.angle hu).1
  have h5 := two_arg hu
  have h6 : s.opp.sign / (s.sign * y) = s.opp.sign * (1 / (s.sign * y)) := by rw [mul_one_div]
  rw [h6]
  generalize 1 / (s.sign * y) = m at h2 h3
  cases s <;> simp only [Side.opp, Side.sign] at h2 ⊢
  · exact ⟨by linarith [h5.1], by linarith [h4.2]⟩
  · exact ⟨by linarith [h4.1], by linarith [h5.2]⟩

/-- **The turn of the rest of the bank.** -/
theorem Foot.turn (hB : Bks u (geometricBanks K w u g) X) (h : Foot K w u g s τ α x) (hp : p ∈ H)
    (hpo : pole ∉ coverIn u '' (geometricBanks K w u g).rim) (hz : pt p ∉ coverIn u '' (geometricBanks K w u g).rim) {a : ℝ → ℝ}
    (ha : Lft (path (geometricBanks K w u g) u s) p τ 1 a) :
    ∃ n : ℕ, s.sign * ((low p (pt 0) - low p (realPt x)) - (a 1 - a τ)) = n * fullTurn := by
  have hu := hB.mem
  have hτI : τ ∈ I := ⟨h.time.1.le, h.time.2.le⟩
  obtain ⟨R, k1, k2, k3, k4⟩ := N64_5Fin.ray_curve s
  have hR : Ray' s R := ⟨k1, k2, k3, k4⟩
  have hσσ : s.opp.sign * s.opp.sign = 1 := by cases s <;> simp [Side.opp, Side.sign]
  obtain ⟨r₀, hr₀, e⟩ : ∃ r₀ ∈ Ioo (0 : ℝ) 1, R.run r₀ = wp α := by
    have h1 : wp α ∈ R.openTrace := by
      rw [k4]
      have hq0 : 0 < 1 / (s.opp.sign * α) := one_div_pos.2 h.lap.1
      refine ⟨s.sign * (1 / (s.opp.sign * α)), ?_, ?_⟩
      · show 0 < s.sign * _
        rw [← mul_assoc, show s.sign * s.sign = 1 by cases s <;> simp [Side.sign], one_mul]; exact hq0
      · rw [wp_ray s hq0, one_div, div_inv_eq_mul, ← mul_assoc, hσσ, one_mul]
    exact h1
  have hr₀I : r₀ ∈ I := ⟨hr₀.1.le, hr₀.2.le⟩
  have hov := fun r hr => h.over hu hR hr₀I e (r := r) hr
  have hrimI : ∀ t ∈ Icc τ 1, (geometricBanks K w u g s).run t ∈ (geometricBanks K w u g).rim := fun t ht =>
    Bks.rim s (run_mem _ ⟨hτI.1.trans ht.1, ht.2⟩)
  set S : Set Sph := half ∪ ((geometricBanks K w u g s).run '' Icc τ 1 ∪ R.run '' Icc r₀ 1) with hS
  have h0S : ∀ y ∈ S, y ≠ pt 0 := by
    rintro y (hy | ⟨t, ht, rfl⟩ | ⟨r, hr, rfl⟩) h0
    · rw [h0, ← N7_3Fin.realPt_zero] at hy; exact N7_3Fin.realPt_not_half 0 hy
    · have := hB.simple s ⟨hτI.1.trans ht.1, ht.2⟩ mem0 (h0.trans (hB.run0 s).symm)
      linarith [ht.1, h.time.1]
    · have := hR.simple ⟨hr₀.1.le.trans hr.1, hr.2⟩ mem0 (h0.trans hR.start.symm)
      linarith [hr.1, hr₀.1]
  have hcont : ContinuousOn (coverIn u) S := fun y hy =>
    ((N59_2Fin.continuous_diskToHalf u hu).continuousAt.comp (N57_2Fin.cov_cont u (h0S y hy))).continuousWithinAt
  have hRc : ContinuousOn (fun r => coverIn u (R.run r)) (Icc r₀ 1) :=
    hcont.comp (N17_2Window.continuous_run R).continuousOn fun r hr => Or.inr (Or.inr ⟨r, hr, rfl⟩)
  have hb := low_lft hp hRc fun r hr => by
    obtain ⟨y, hy⟩ := hov r hr
    rw [hy]; exact ⟨N7_3Fin.realPt_not_half y, N67_2Fin.real_pole y⟩
  obtain ⟨n, hn⟩ := tail_turn (σ := s) (R := R) (c := geometricBanks K w u g s) hR (hB.simple s) (hB.run0 s) (hB.run1 s) (hB.sub s) (Ioo_subset_Ico_self h.time) hr₀I (h.run.trans e.symm)
    (G := coverIn u) (z := p) hcont (by
      rintro y (hy | ⟨t, ht, rfl⟩ | ⟨r, hr, rfl⟩) h0
      · exact N17_2Comp.pole_not_mem_half (h0 ▸ N64_8Fin.P_half hu hy)
      · exact hpo ⟨_, hrimI t ht, h0⟩
      · obtain ⟨y, hy⟩ := hov r hr
        exact N67_2Fin.real_pole y (hy.symm.trans h0))
    (fun v hv => N67_2Fin.coverIn_diff hu hv) (by
      rintro y (⟨t, ht, rfl⟩ | ⟨r, hr, rfl⟩) h0
      · exact hz ⟨_, hrimI t ht, h0⟩
      · obtain ⟨y, hy⟩ := hov r hr
        exact N7_3Fin.realPt_not_half y (hy ▸ h0 ▸ ⟨p, hp, rfl⟩))
    ha.1 ha.2 hb.1 hb.2
  refine ⟨n, ?_⟩
  rw [← hn]
  show _ = s.sign * ((low p (coverIn u (R.run 1)) - low p (coverIn u (R.run r₀))) - _)
  rw [show R.run 1 = pole from hR.finish, N56_9Fin.coverIn_pole hu, e, h.val]

end Ray

end IGBlueprint.Lib.N68_3Fin

