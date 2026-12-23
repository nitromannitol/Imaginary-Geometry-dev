import IGBlueprint.Lib.N68_3FinTrn
import IGBlueprint.Lib.N40_4FinArg
import IGBlueprint.Lib.N68_2FinJmp
import IGBlueprint.Lib.N68_2FinOne
import IGBlueprint.Lib.N67_2FinBnd
import IGBlueprint.Lib.N66_3FinUsdShp
import IGBlueprint.Lib.N51_1FinHar
import IGBlueprint.Lib.N49_3FinCrv

/-!
# Node 68.3: a real point of the rim is on the bank of its side (`side_pt`)

`near_turn`: if a path of a convex region stays away from a boundary point `ζ`, its turn about a point near `ζ` depends only on its ends. If a point `x` of the ray
of the side `s` is on the other bank only, then near `x` the bank `s` turns as the ray of the other side does. So the index of the band
gives the wrong sign for the turn of the other bank against its own ray.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N68_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (mem0 mem1 run_mem)
open IGBlueprint.Lib.N33_1Fin (hd)
open IGBlueprint.Lib.N68_2Fin (Lft exists_lft)
open IGBlueprint.Lib.N49_3Fin (toD pt_toD continuousOn_toD norm_toD toD_inj)

local notation "I" => unitInterval

/-- The argument of `z - q` at an end, for `q` near `ζ`. -/
def endArg (ζ κ q z : ℂ) : ℝ := ((z - ζ) * κ).arg + ((z - q) / (z - ζ)).arg

/-- **The turn about a point near the boundary** depends only on the ends. -/
theorem near_turn {f : ℝ → ℂ} {q ζ κ : ℂ} {a b : ℝ} {A : ℝ → ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hA : Lft f q a b A) (hκ : κ ≠ 0)
    (h1 : ∀ t ∈ Icc a b, (f t - ζ) * κ ∈ Complex.slitPlane) (h2 : ∀ t ∈ Icc a b, (f t - q) / (f t - ζ) ∈ Complex.slitPlane) :
    A b - A a = endArg ζ κ q (f b) - endArg ζ κ q (f a) := by
  have hne : ∀ t ∈ Icc a b, f t - ζ ≠ 0 := fun t ht h => Complex.slitPlane_ne_zero (h1 t ht) (by rw [h, zero_mul])
  have hB : ContinuousOn (fun t => endArg ζ κ q (f t) - κ.arg) (Icc a b) := by
    refine ContinuousOn.sub (ContinuousOn.add (fun t ht => ?_) fun t ht => ?_) continuousOn_const
    · exact ContinuousAt.comp_continuousWithinAt (f := fun t => (f t - ζ) * κ) (g := Complex.arg) (Complex.continuousAt_arg (h1 t ht))
        (((hf t ht).sub continuousWithinAt_const).mul continuousWithinAt_const)
    · exact ContinuousAt.comp_continuousWithinAt (f := fun t => (f t - q) / (f t - ζ)) (g := Complex.arg) (Complex.continuousAt_arg (h2 t ht))
        (((hf t ht).sub continuousWithinAt_const).div ((hf t ht).sub continuousWithinAt_const) (hne t ht))
  have hB' : ∀ t ∈ Icc a b, ArgOf (endArg ζ κ q (f t) - κ.arg) (f t - q) := fun t ht => by
    refine N40_4Fin.argOf_div (x := κ) ?_ (N40_4Fin.argOf_arg hκ)
    have h3 := N4_1.argOf_mul' (N40_4Fin.argOf_arg (Complex.slitPlane_ne_zero (h1 t ht))) (N40_4Fin.argOf_arg (Complex.slitPlane_ne_zero (h2 t ht)))
    have h4 : κ * (f t - q) = (f t - ζ) * κ * ((f t - q) / (f t - ζ)) := by have := hne t ht; field_simp
    rw [h4]; exact h3
  obtain ⟨k, hk⟩ := N29_13Fin.lift_const isPreconnected_Icc ⟨a, le_rfl, hab⟩ hA.1 hB hA.2 hB'
  have h3 := hk b ⟨hab, le_rfl⟩
  have h4 := hk a ⟨le_rfl, hab⟩
  linarith

/-- Off the ball the quotient is near one. -/
theorem quot_slit {z ζ q : ℂ} (h : ‖q - ζ‖ < ‖z - ζ‖) : (z - q) / (z - ζ) ∈ Complex.slitPlane := by
  have h0 : 0 < ‖z - ζ‖ := (norm_nonneg _).trans_lt h
  have h1 : (z - q) / (z - ζ) = 1 - (q - ζ) / (z - ζ) := by
    have : z - ζ ≠ 0 := norm_pos_iff.1 h0
    field_simp; ring
  refine Or.inl ?_
  rw [h1, Complex.sub_re, Complex.one_re]
  have h2 := Complex.re_le_norm ((q - ζ) / (z - ζ))
  rw [norm_div] at h2
  have h3 := (div_lt_one h0).2 h
  linarith

/-- The disc is on one side of the tangent line. -/
theorem disc_slit {z ζ : ℂ} (hz : ‖z‖ ≤ 1) (hζ : ‖ζ‖ = 1) (hne : z ≠ ζ) : (z - ζ) * (-(starRingEnd ℂ) ζ) ∈ Complex.slitPlane := by
  have e1 : ζ * (starRingEnd ℂ) ζ = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ]; norm_num
  have e2 : (z - ζ) * (-(starRingEnd ℂ) ζ) = 1 - z * (starRingEnd ℂ) ζ := by linear_combination e1
  have hn : ‖z * (starRingEnd ℂ) ζ‖ ≤ 1 := by rw [norm_mul, Complex.norm_conj, hζ, mul_one]; exact hz
  refine Or.inl ?_
  rw [e2, Complex.sub_re, Complex.one_re]
  refine sub_pos.2 (lt_of_le_of_ne ((Complex.re_le_norm _).trans hn) fun h => hne ?_)
  have h3 : z * (starRingEnd ℂ) ζ = 1 := by
    have h4 := Complex.sq_norm_sub_sq_re (z * (starRingEnd ℂ) ζ)
    have h5 : (z * (starRingEnd ℂ) ζ).im = 0 := by
      have : ‖z * (starRingEnd ℂ) ζ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (z * (starRingEnd ℂ) ζ)]
      rw [h] at h4
      nlinarith [sq_nonneg (z * (starRingEnd ℂ) ζ).im]
    exact Complex.ext (by rw [h, Complex.one_re]) (by rw [h5, Complex.one_im])
  calc z = z * (ζ * (starRingEnd ℂ) ζ) := by rw [e1, mul_one]
    _ = ζ * (z * (starRingEnd ℂ) ζ) := by ring
    _ = ζ := by rw [h3, mul_one]

theorem Imem : Complex.I ∈ H := show (0 : ℝ) < Complex.I.im by simp

theorem round_diff {v : ℂ} (hv : v ∈ H) : DifferentiableAt ℂ (localCoord (roundIn Complex.I)) v := by
  have h1 : DifferentiableAt ℂ (hd Complex.I) v := by
    unfold hd
    exact (differentiableAt_id.sub_const _).div (differentiableAt_id.sub_const _) (N51_1Fin.sub_star Imem hv)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [QuantumZipper.isOpen_H.mem_nhds hv] with y hy using N51_1Fin.lc_round Imem hy

variable {Z : BankPair} {X : Curve} {s : Side} {x : ℝ}

/-- **A real point of the rim is on the bank of its side.** -/
theorem side_pt (hZ : Z.ordered X) (hX₀ : X.start = pole) (hX₁ : X.finish = pt 0) (hr : Z.rim ⊆ closure half) (hU : ∀ C ∈ Z.disks, C.U ⊆ half)
    (hx : 0 < s.sign * x) (h : realPt x ∈ Z.rim) : realPt x ∈ (Z s).trace := by
  by_contra hn
  have hw := N64_5Fin.weak_of hZ
  have hsub : ∀ r, (Z r).trace ⊆ Z.rim := fun r => by cases r; exacts [subset_union_left, subset_union_right]
  have b0 : ∀ r, (Z r).start = pt 0 := fun r => (hZ.1 r).2.1.trans hX₁
  have b1 : ∀ r, (Z r).finish = pole := fun r => (hZ.1 r).2.2.trans hX₀
  have hocc : Z.occupied ⊆ half := iUnion₂_subset hU
  have hcl : Z.closed ⊆ closure half := union_subset (hocc.trans subset_closure) hr
  obtain ⟨R, k1, k2, k3, k4⟩ := N64_5Fin.ray_curve s.opp
  have hR : Ray' s.opp R := ⟨k1, k2, k3, k4⟩
  have hRh : R.trace ⊆ closure half := hR.front.trans frontier_subset_closure
  -- the point is not on the ray of the other side
  have hxR : realPt x ∉ R.trace := by
    rintro ⟨r, hr', e⟩
    have hx0 : x ≠ 0 := fun h0 => by rw [h0, mul_zero] at hx; exact lt_irrefl _ hx
    rcases hr'.1.eq_or_lt with h1 | h1
    · rw [← h1, show R.run 0 = pt 0 from k2, ← N7_3Fin.realPt_zero] at e
      exact hx0 (Complex.ofReal_injective (OnePoint.coe_injective e)).symm
    rcases hr'.2.eq_or_lt with h2 | h2
    · rw [h2, show R.run 1 = pole from k3] at e; exact N67_2Fin.real_pole x e.symm
    · obtain ⟨y, hy, ey⟩ := hR.inner ⟨h1, h2⟩
      have := Complex.ofReal_injective (OnePoint.coe_injective (ey.symm.trans e))
      rw [this] at hy
      cases s <;> simp only [Side.opp, Side.sign] at hx hy <;> linarith
  have hxc : realPt x ∈ closure half := N9_8.realPt_mem_closure_half x
  set ζ := toD Complex.I (realPt x) with hζd
  have hζ : ‖ζ‖ = 1 := N49_3Fin.norm_toD_frontier Imem (N47_2Fin.realPt_front x)
  set M : Set ℂ := toD Complex.I '' ((Z s).trace ∪ R.trace) with hM
  have hMh : (Z s).trace ∪ R.trace ⊆ closure half := union_subset ((hsub s).trans hr) hRh
  have hMc : IsClosed M := (((N4_1.isCompact_trace (Z s)).union (N4_1.isCompact_trace R)).image_of_continuousOn
    ((continuousOn_toD Imem).mono hMh)).isClosed
  have hζM : ζ ∉ M := by
    rintro ⟨y, hy, e⟩
    rw [toD_inj Imem (hMh hy) hxc e] at hy
    exact hy.elim hn hxR
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hMc.isOpen_compl ζ hζM
  -- a point of the band near `x`
  obtain ⟨y, hyO, hyρ⟩ : ∃ y ∈ Z.occupied, ‖toD Complex.I y - ζ‖ < ρ := by
    have h1 := (continuousOn_toD Imem).continuousWithinAt hxc
    have h2 := Metric.continuousWithinAt_iff'.1 h1 ρ hρ
    have h3 : (𝓝[Z.occupied] (realPt x)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (N66_3Fin.rim_occ hw h)
    obtain ⟨y, h4, h5⟩ := ((h2.filter_mono (nhdsWithin_mono _ (hocc.trans subset_closure))).and self_mem_nhdsWithin).exists
    exact ⟨y, h5, by rwa [dist_eq_norm] at h4⟩
  set q := toD Complex.I y with hq
  have hyc := hcl (Or.inl hyO)
  have hval : ∀ {f : ℝ → Sph} {t : ℝ}, value (roundIn Complex.I (f t)) = toD Complex.I (f t) := rfl
  -- the arguments
  have hlift : ∀ c : Curve, c.trace ⊆ closure half → y ∉ c.trace → ∃ A, Lft (fun t => toD Complex.I (c.run t)) q 0 1 A := fun c hc hyc' =>
    exists_lft ((continuousOn_toD Imem).comp (N17_2Window.continuous_run c).continuousOn fun t ht => hc (run_mem c ht)) fun t ht e =>
      hyc' (toD_inj Imem (hc (run_mem c ht)) hyc e ▸ run_mem c ht)
  have hyr : y ∉ Z.rim := fun h' => by
    obtain ⟨C, hC, h2⟩ := mem_iUnion₂.1 hyO
    exact hw.off_rim hC h' h2
  have hyR : y ∉ R.trace := fun h' => by
    have := hR.front h'
    rw [N1_1.isOpen_half.frontier_eq] at this; exact this.2 (hocc hyO)
  choose A hA using fun r => hlift (Z r) ((hsub r).trans hr) fun h' => hyr (hsub r h')
  obtain ⟨B, hB⟩ := hlift R hRh hyR
  have hy2 : pt q = roundIn Complex.I y := pt_toD Imem hyc
  -- the band
  have hband := N67_2Fin.band_index (Z := Z) (F := roundIn Complex.I) (z := q) (a := A) hw ((N47_2Fin.continuousOn_roundIn Imem).mono hcl)
    (fun v hv => by rw [← pt_toD Imem (hcl hv)]; exact OnePoint.coe_ne_infty _)
    (fun v hv => by obtain ⟨v', h1, h2⟩ := hocc hv; rw [← OnePoint.coe_injective h2]; exact round_diff h1)
    (fun h' => N17_2Comp.pole_not_mem_half (hocc h')) ((N47_2Fin.injOn_roundIn Imem).mono (hocc.trans subset_closure))
    (fun ⟨v, hv, e⟩ => hyr (N47_2Fin.injOn_roundIn Imem (hr hv) hyc (e.trans hy2) ▸ hv)) fun r => hA r
  rw [ite_eq_left ⟨y, hyO, hy2.symm⟩] at hband
  -- the bank against its ray
  obtain ⟨n, hn'⟩ := tail_turn (σ := s.opp) (R := R) (c := Z s.opp) (τ := 0) (r₀ := 0) (G := roundIn Complex.I) (z := q) (a := A s.opp) (b := B) hR (hZ.1 s.opp).1
    (b0 _) (b1 _) ((hsub _).trans hr) ⟨le_rfl, zero_lt_one⟩ mem0 ((b0 _).trans k2.symm)
    ((N47_2Fin.continuousOn_roundIn Imem).mono (union_subset subset_closure (union_subset ((hsub _).trans hr) hRh)))
    (fun v hv => by
      rw [← pt_toD Imem ((union_subset subset_closure (union_subset ((hsub s.opp).trans hr) hRh)) hv)]; exact OnePoint.coe_ne_infty _)
    (fun v hv => round_diff hv) (by
      rintro v hv e
      have hvc : v ∈ closure half := (union_subset ((hsub s.opp).trans hr) hRh) hv
      have := N47_2Fin.injOn_roundIn Imem hvc hyc (e.trans hy2)
      rw [this] at hv
      exact hv.elim (fun h' => hyr (hsub _ h')) hyR) (hA s.opp).1 (hA s.opp).2 hB.1 hB.2
  -- near the point the other two turns agree
  have hturn : ∀ (c : Curve), c.trace ⊆ (Z s).trace ∪ R.trace → c.start = pt 0 → c.finish = pole → ∀ T : ℝ → ℝ, Lft (fun t => toD Complex.I (c.run t)) q 0 1 T →
      T 1 - T 0 = endArg ζ (-(starRingEnd ℂ) ζ) q (toD Complex.I pole) - endArg ζ (-(starRingEnd ℂ) ζ) q (toD Complex.I (pt 0)) := fun c hc c0 c1 T hT => by
    have h1 : ∀ t ∈ Icc (0 : ℝ) 1, toD Complex.I (c.run t) ∈ M := fun t ht => ⟨_, hc (run_mem c ht), rfl⟩
    have h2 := near_turn (ζ := ζ) (κ := -(starRingEnd ℂ) ζ) zero_le_one
      ((continuousOn_toD Imem).comp (N17_2Window.continuous_run c).continuousOn fun t ht => hMh (hc (run_mem c ht))) hT
      (neg_ne_zero.2 ((map_ne_zero _).2 (norm_pos_iff.1 (by rw [hζ]; exact zero_lt_one))))
      (fun t ht => disc_slit (norm_toD Imem (hMh (hc (run_mem c ht)))) hζ fun e => hζM (e ▸ h1 t ht))
      fun t ht => quot_slit (hyρ.trans_le (by
        by_contra! h3
        exact hball (mem_ball_iff_norm.2 h3) (h1 t ht)))
    rw [h2]
    simp only [Function.comp_apply]
    rw [show c.run 1 = pole from c1, show c.run 0 = pt 0 from c0]
  have t1 := hturn (Z s) subset_union_left (b0 s) (b1 s) _ (hA s)
  have t2 := hturn R subset_union_right k2 k3 _ hB
  have hpi : (0 : ℝ) < fullTurn := by unfold fullTurn; positivity
  have hnn : (0 : ℝ) ≤ n * fullTurn := by positivity
  cases s <;> simp only [Side.opp, Side.sign] at hn' <;> linarith

end IGBlueprint.Lib.N68_3Fin
