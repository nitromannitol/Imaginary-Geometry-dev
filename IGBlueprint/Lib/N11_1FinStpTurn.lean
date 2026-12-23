import IGBlueprint.Lib.N11_1FinStpBank
import IGBlueprint.Lib.N4_6LaunchLift
import IGBlueprint.Lib.N14_1LiftAgreement

/-! # Node 11.1, `Step`: the arguments of the derivatives after a common trace

A lift of the argument of the derivative of a conformal map as in `Rim` tends at the points of `J` to integer
multiples of the full turn, which are locally constant. The lift of the argument of `F t` which is given by the
chain rule tends to zero at every point of `J`. -/

set_option autoImplicit false
noncomputable section

open Set Metric Filter Topology Complex
open InteractingSLE hiding isMapOut_mapOut
open InteractingSLE.ConformalImage InteractingSLE.Sec7 InteractingSLE.HalfPlaneSep
open QuantumZipper (H Hbar)
open IGBlueprint.Lib.N4_1Chain

namespace IGBlueprint.Lib.N11_1FinStpLeg

open IGBlueprint.Lib.N11_1FinDefs IGBlueprint.Lib.N11_1FinOne IGBlueprint.Lib.N11_1FinStpBase
open IGBlueprint.Lib.N11_1FinStpHull IGBlueprint.Lib.N11_1FinStpRim

variable {k : ℝ} {s : Twin} {P : Set ℂ} {l r : ℝ}

section Turn

variable {f : ℂ → ℂ} {I : Set ℝ} {A : ℂ → ℝ}

theorem turn (h : Rim f I) (hA : Lift H f A) {x : ℝ} (hx : x ∈ I) :
    ∃ n : ℤ, Tendsto A (𝓝[H] (x : ℂ)) (𝓝 (2 * Real.pi * n)) := by
  obtain ⟨r, hr, -, G, hG, -⟩ := h.refl hx
  have hd : ContinuousOn (deriv f) H := (h.diff.deriv N11_1FinStpRim.isOpen_H).continuousOn
  have hc : ContinuousOn (fun z => ((Real.log ‖deriv f z‖ : ℝ) : ℂ) + (A z : ℂ) * Complex.I) H := by
    refine (continuous_ofReal.comp_continuousOn (hd.norm.log fun z hz => ?_)).add
      ((continuous_ofReal.comp_continuousOn hA.1).mul continuousOn_const)
    exact norm_ne_zero_iff.2 (hA.2 z hz).1
  obtain ⟨n, hn⟩ := hG.exists_int_tendsto_im (hc.mono inter_subset_left) fun z hz => by
    obtain ⟨h1, h2⟩ := hA.2 z hz.1
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 h1)]
    exact h2.symm
  refine ⟨n, hn.congr fun z => ?_⟩
  simp

theorem turn_near (h : Rim f I) (hA : Lift H f A) {x : ℝ} (hx : x ∈ I) {n : ℤ}
    (hn : Tendsto A (𝓝[H] (x : ℂ)) (𝓝 (2 * Real.pi * n))) :
    ∀ᶠ y : ℝ in 𝓝 x, Tendsto A (𝓝[H] (y : ℂ)) (𝓝 (2 * Real.pi * n)) := by
  obtain ⟨ε, hε, h1⟩ := Metric.mem_nhdsWithin_iff.1 (hn (ball_mem_nhds _ one_pos))
  filter_upwards [ball_mem_nhds x hε, h.op.mem_nhds hx] with y hy hyI
  obtain ⟨m, hm⟩ := turn h hA hyI
  have hne : (𝓝[H] (y : ℂ)).NeBot := neBot y
  have hyb : (y : ℂ) ∈ ball (x : ℂ) ε := by
    rw [mem_ball, Complex.dist_of_im_eq (by simp)]; simpa using hy
  have h2 : ∀ᶠ z in 𝓝[H] (y : ℂ), A z ∈ closedBall (2 * Real.pi * n) 1 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hyb), self_mem_nhdsWithin] with z hz hzH
    exact ball_subset_closedBall (h1 ⟨hz, hzH⟩)
  have h3 := isClosed_closedBall.mem_of_tendsto hm h2
  rw [mem_closedBall, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos Real.two_pi_pos] at h3
  have h4 : |((m - n : ℤ) : ℝ)| < 1 := by
    push_cast
    by_contra hh
    have := mul_le_mul_of_nonneg_left (not_lt.1 hh) Real.two_pi_pos.le
    nlinarith [Real.pi_gt_three]
  have h5 : m = n := by
    have : |m - n| < 1 := by exact_mod_cast h4
    have := Int.abs_lt_one_iff.1 this
    omega
  rwa [h5] at hm

theorem turn_const (h : Rim f I) (hA : Lift H f A) {S : Set ℝ} (hS : IsPreconnected S) (hSI : S ⊆ I) :
    ∃ n : ℤ, ∀ x ∈ S, Tendsto A (𝓝[H] (x : ℂ)) (𝓝 (2 * Real.pi * n)) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, by simp⟩
  choose! m hm using fun x (hx : x ∈ I) => turn h hA hx
  have hc : ContinuousOn m S := fun x hx => by
    refine ContinuousWithinAt.congr_of_eventuallyEq (f := fun _ => m x) continuousWithinAt_const ?_ rfl
    filter_upwards [mem_nhdsWithin_of_mem_nhds (turn_near h hA (hSI hx) (hm x (hSI hx))), self_mem_nhdsWithin]
      with y hy hyS
    have hne : (𝓝[H] (y : ℂ)).NeBot := neBot y
    have h1 := tendsto_nhds_unique (hm y (hSI hyS)) hy
    exact_mod_cast mul_left_cancel₀ Real.two_pi_pos.ne' h1
  exact ⟨m x₀, fun x hx => hS.constant hc hx hx₀ ▸ hm x (hSI hx)⟩

/-- A lift can be changed by full turns. -/
theorem lift_sub (hA : Lift H f A) (n : ℤ) : Lift H f fun z => A z - 2 * Real.pi * n := by
  refine ⟨hA.1.sub continuousOn_const, fun z hz => ⟨(hA.2 z hz).1, ?_⟩⟩
  have e : cis (A z - 2 * Real.pi * n) = cis (A z) := by
    unfold cis
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨-n, by push_cast; ring⟩
  rw [e]; exact (hA.2 z hz).2

end Turn

theorem rim_inv {K : Set ℂ} (hE : Edge K l r) : Rim (inv K) (Iio (lo K l) ∪ Ioi (hi K r)) where
  diff := differentiableOn_inv hE.hull
  inj := fun w hw w' hw' e => by rw [← (inv_spec hE.hull hw).2, ← (inv_spec hE.hull hw').2, e]
  maps := fun _ hw => (inv_spec hE.hull hw).1.1
  op := isOpen_Iio.union isOpen_Ioi
  im := by
    have h1 : ∀ y, IsFree K y → Tendsto (fun z => (inv K z).im) (𝓝[H] ((bv K y : ℝ) : ℂ)) (𝓝 0) := fun y hy => by
      have := (continuous_im.tendsto (y : ℂ)).comp ((hE.inv_tend hy).mono_right nhdsWithin_le_nhds)
      rw [ofReal_im] at this
      exact this
    rintro v (hv | hv)
    · obtain ⟨y, hy, rfl⟩ := hE.exists_lo hv
      exact h1 y (hE.free y (Or.inl hy))
    · obtain ⟨y, hy, rfl⟩ := hE.exists_hi hv
      exact h1 y (hE.free y (Or.inr hy))

/-- The lift of the inverse map, normalized at the right side. -/
theorem exists_inv_lift {K : Set ℂ} (hE : Edge K l r) : ∃ A : ℂ → ℝ, Lift H (inv K) A ∧
    (∀ v, hi K r < v → Tendsto A (𝓝[H] (v : ℂ)) (𝓝 0)) ∧
    ∃ n : ℤ, ∀ v, v < lo K l → Tendsto A (𝓝[H] (v : ℂ)) (𝓝 (2 * Real.pi * n)) := by
  have h := rim_inv hE
  obtain ⟨A, hA⟩ := N4_6LaunchLift.exists_physical_lift h.diff h.inj
  obtain ⟨n, hn⟩ := turn_const h hA isPreconnected_Ioi subset_union_right
  obtain ⟨m, hm⟩ := turn_const h (lift_sub hA n) isPreconnected_Iio subset_union_left
  refine ⟨_, lift_sub hA n, fun v hv => ?_, m, hm⟩
  simpa using (hn v hv).sub_const (2 * Real.pi * n)

/-- The chain rule for the arguments. -/
def ang (s : Twin) (P : Set ℂ) (t : Bool) (θ A : ℂ → ℝ) (w : ℂ) : ℝ :=
  θ (s.f t (inv (Kc P) w)) + (s.a t (inv (Kc P) w) + A w)

section Leg

variable (h : s.Ok k) (hB : Blob P l r) (hP : P ⊆ s.dom)
include h hB hP

theorem ang_lift (t : Bool) {θ A : ℂ → ℝ} (hθ : Lift (H \ Kt s P t) (mapOut (Kt s P t)) θ)
    (hA : Lift H (inv (Kc P)) A) : Lift H (F s P t) (ang s P t θ A) := by
  have hE' := (blob h hB hP t).edge
  have hm : MapsTo (inv (Kc P)) H (H \ Kc P) := fun _ hw => (inv_spec hB.edge.hull hw).1
  have h1 : Lift H (s.f t ∘ inv (Kc P)) (fun w => s.a t (inv (Kc P) w) + A w) :=
    N14_1.lift_comp_on N11_1FinStpRim.isOpen_H N11_1FinStpRim.isOpen_H (h.diff t)
      (differentiableOn_inv hB.edge.hull) (fun w hw => (hm hw).1) (h.lift t) hA
  exact N14_1.lift_comp_on N11_1FinStpRim.isOpen_H hE'.hull.isOpen (isMapOut_mapOut hE'.hull).1.1
    ((h.diff t).comp (differentiableOn_inv hB.edge.hull) fun w hw => (hm hw).1)
    (fun w hw => maps h hB hP t (hm hw)) hθ h1

variable (hM : Mid s P l r)
include hM

/-- **The normalized argument of `F t` vanishes on `J`.** -/
theorem ang_zero (t : Bool) {θ A : ℂ → ℝ} (hθ : Lift (H \ Kt s P t) (mapOut (Kt s P t)) θ)
    (hθ0 : ∀ q, IsFree (Kt s P t) q → Tendsto θ (𝓝[H] (q : ℂ)) (𝓝 0)) (hA : Lift H (inv (Kc P)) A)
    (hA1 : ∀ v, hi (Kc P) r < v → Tendsto A (𝓝[H] (v : ℂ)) (𝓝 0)) {n : ℤ}
    (hA2 : ∀ v, v < lo (Kc P) l → Tendsto A (𝓝[H] (v : ℂ)) (𝓝 (2 * Real.pi * n))) {v : ℝ}
    (hv : v ∈ J s P l r) : Tendsto (ang s P t θ A) (𝓝[H] (v : ℂ)) (𝓝 0) := by
  have hE := hB.edge
  have hE' := (blob h hB hP t).edge
  have hR := rim h hB hP hM t
  have hL := ang_lift h hB hP t hθ hA
  have hout : ∀ {y : ℝ} {c : ℝ}, y ∈ s.G → Out l r y → Tendsto A (𝓝[H] ((bv (Kc P) y : ℝ) : ℂ)) (𝓝 c) →
      Tendsto (ang s P t θ A) (𝓝[H] ((bv (Kc P) y : ℝ) : ℂ)) (𝓝 c) := fun {y c} hy ho hc => by
    have h1 := hE.inv_tend (hE.free y ho)
    have h2 := (hθ0 _ (hE'.free _ ((out_iff h hB hP t hy).2 ho))).comp ((ext_in h t hy).comp h1)
    have h3 := h2.add (((h.arg t y hy).comp h1).add hc)
    rw [zero_add, zero_add] at h3
    exact h3
  obtain ⟨u, u', hu, hu', huu⟩ := exists_around h hB hP
  obtain ⟨m, hm⟩ := turn_const hR hL isPreconnected_Ioo huu
  -- the constant of the interval is zero
  have hm0 : (2 * Real.pi * m : ℝ) = 0 := by
    obtain ⟨q, hq, hq'⟩ := exists_between hu'
    obtain ⟨y, hy, rfl⟩ := hE.exists_hi hq
    have hqI : bv (Kc P) y ∈ Ioo u u' := ⟨(hu.trans_le hE.lo_le_hi).trans hq, hq'⟩
    have hyG := (mem_J_iff hB (Or.inr hy)).1 (huu hqI)
    have hne : (𝓝[H] ((bv (Kc P) y : ℝ) : ℂ)).NeBot := neBot _
    exact tendsto_nhds_unique (hm _ hqI) (hout hyG (Or.inr hy) (hA1 _ hq))
  have hn0 : (2 * Real.pi * n : ℝ) = 0 := by
    obtain ⟨q, hq, hq'⟩ := exists_between hu
    obtain ⟨y, hy, rfl⟩ := hE.exists_lo hq'
    have hqI : bv (Kc P) y ∈ Ioo u u' := ⟨hq, (hq'.trans_le hE.lo_le_hi).trans hu'⟩
    have hyG := (mem_J_iff hB (Or.inl hy)).1 (huu hqI)
    have hne : (𝓝[H] ((bv (Kc P) y : ℝ) : ℂ)).NeBot := neBot _
    rw [← hm0]
    exact tendsto_nhds_unique (hout hyG (Or.inl hy) (hA2 _ hq')) (hm _ hqI)
  rw [hm0] at hm
  rw [hn0] at hA2
  rcases hv with hv | ⟨y, ⟨hy, ho⟩, rfl⟩
  · exact hm v ⟨hu.trans_le hv.1, hv.2.trans_lt hu'⟩
  · refine hout hy ho ?_
    rcases ho with ho | ho
    · exact hA2 _ (hE.lt_lo ho)
    · exact hA1 _ (hE.hi_lt ho)

end Leg

end IGBlueprint.Lib.N11_1FinStpLeg
