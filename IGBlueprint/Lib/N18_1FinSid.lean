import IGBlueprint.Lib.N18_1FinStb
import IGBlueprint.Lib.N9_5FinGeo
import IGBlueprint.Lib.N5_3FinGap
import IGBlueprint.Lib.N9_8U
import InteractingSLE.Foundations.OrientationCrosscut

/-!
# Node 18.1: the winding side of a simple middle chord is its left pocket

In round coordinates the chord runs from `-1` to `1` and the left ray is the upper semicircle, so the
closed chord is, up to the clock on the semicircle, the reference loop `crossLoop`. It winds once about
the pocket with `-1` in its base and not at all about the pocket with `1` in its base. These two
pockets cover the half-plane off the chord. This gives the step `SideIndex`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N18_1Fin

open IGBlueprint
open InteractingSLE.Orientation
open InteractingSLE.WangWu (crossRange semiArc)

attribute [local instance] CurveBorel.sphMetric

/-- Two loops which agree on the first half and run in the upper semicircle on the second half wind
equally. -/
theorem wind_arc {γ δ : ℝ → ℂ} (hγ : ContinuousOn γ (Icc 0 1)) (hδ : ContinuousOn δ (Icc 0 1))
    (hγl : γ 0 = γ 1) (hδl : δ 0 = δ 1) (he : ∀ t ∈ Icc (0 : ℝ) (1 / 2), γ t = δ t)
    (hγA : MapsTo γ (Icc (1 / 2) 1) (semiArc 1)) (hδA : MapsTo δ (Icc (1 / 2) 1) (semiArc 1)) {w : ℂ}
    (hw : w ∉ semiArc 1) (hγw : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ w) : windNum γ w = windNum δ w := by
  have hI1 : Icc (0 : ℝ) (1 / 2) ⊆ Icc 0 1 := Icc_subset_Icc le_rfl (by norm_num)
  have hI2 : Icc (1 / 2 : ℝ) 1 ⊆ Icc 0 1 := Icc_subset_Icc (by norm_num) le_rfl
  have hδw : ∀ t ∈ Icc (0 : ℝ) 1, δ t ≠ w := fun t ht => by
    rcases le_total t (1 / 2) with h | h
    · rw [← he t ⟨ht.1, h⟩]; exact hγw t ht
    · exact fun hh => hw (hh ▸ hδA ⟨h, ht.2⟩)
  obtain ⟨L, hL, hLe⟩ := exists_lift hγ hγw
  obtain ⟨M, hM, hMe⟩ := exists_lift hδ hδw
  obtain ⟨ℓ, hℓ, hℓe⟩ := hasLogOn_semiArc hw
  have e1 := windNum_spec hγ hγw hγl hL hLe
  have e2 := windNum_spec hδ hδw hδl hM hMe
  have a1 := sub_eq_of_exp_eq (φ := fun z => z - w) (by norm_num : (1 / 2 : ℝ) ≤ 1) (hγ.mono hI2)
    (hL.mono hI2) hℓ hγA (fun t ht => hLe t (hI2 ht)) hℓe
  have a2 := sub_eq_of_exp_eq (φ := fun z => z - w) (by norm_num : (1 / 2 : ℝ) ≤ 1) (hδ.mono hI2)
    (hM.mono hI2) hℓ hδA (fun t ht => hMe t (hI2 ht)) hℓe
  have a3 := QuantumZipper.FieldLawler.flts_sub_const isPreconnected_Icc (hL.mono hI1) (hM.mono hI1)
    (fun t ht => by rw [hLe t (hI1 ht), hMe t (hI1 ht), he t ht])
    (right_mem_Icc.2 (by norm_num : (0 : ℝ) ≤ 1 / 2)) (left_mem_Icc.2 (by norm_num : (0 : ℝ) ≤ 1 / 2))
  have h0 := he 0 (left_mem_Icc.2 (by norm_num))
  have hh := he (1 / 2) (right_mem_Icc.2 (by norm_num))
  rw [hh, ← hγl, h0, hδl, ← a2] at a1
  have key : (windNum γ w : ℂ) * (2 * π * Complex.I) = windNum δ w * (2 * π * Complex.I) := by
    rw [← e1, ← e2]; linear_combination a1 + a3
  exact_mod_cast mul_right_cancel₀ QuantumZipper.CA.Topo.two_pi_I_ne_zero' key

/-- **The reference loop does not wind about a set on the right**: a preconnected set of the open disc
off the path whose closure contains a point of the open lower semicircle off the path. -/
theorem wind_right {α : ℝ → ℂ} (hαc : ContinuousOn α (Icc 0 1)) (hα0 : α 0 = -1) (hα1 : α 1 = 1)
    (hαD : crossRange α ⊆ closedBall 0 1) {K : Set ℂ} (hK : IsPreconnected K) (hKD : K ⊆ ball 0 1)
    (hKα : Disjoint K (crossRange α)) {u : ℂ} (hu : u ∈ closure K) (hun : ‖u‖ = 1) (hui : u.im < 0)
    (huα : u ∉ crossRange α) {w : ℂ} (hw : w ∈ K) : windNum (crossLoop α) w = 0 := by
  have hγ := continuousOn_crossLoop hαc hα1
  have hγl := crossLoop_loop hα0 hα1
  have hup : u ∉ crossLoop α '' Icc 0 1 := fun h => by
    rcases image_crossLoop_subset hα1 h with h | h
    · exact huα h
    · have := h.2; linarith
  obtain ⟨r, hr, hrK⟩ := exists_ball_disjoint (isCompact_image_Icc hγ).isClosed hup
  have near : ∀ v, dist v u < r → windNum (crossLoop α) v = windNum (crossLoop α) u := fun v hv =>
    windNum_eq_of_norm_sub_lt hγ hγl fun t ht => by
      rw [← dist_eq_norm, dist_comm]; exact hv.trans_le (hrK _ ⟨t, ht, rfl⟩)
  obtain ⟨v, hvK, hv⟩ := Metric.mem_closure_iff.1 hu r hr
  have hd : Disjoint K (crossLoop α '' Icc 0 1) := Set.disjoint_left.2 fun z hz hzγ => by
    rcases image_crossLoop_subset hα1 hzγ with h | h
    · exact Set.disjoint_left.1 hKα hz h
    · have := hKD hz; rw [mem_ball, dist_zero_right, h.1] at this; exact lt_irrefl _ this
  rw [windNum_eq_of_isPreconnected hγ hγl hK hd hw hvK, near v (by rwa [dist_comm])]
  set x : ℂ := ((1 + r / 2 : ℝ) : ℂ) * u
  have hx : dist x u < r := by
    rw [dist_eq_norm, show x - u = ((r / 2 : ℝ) : ℂ) * u by simp only [x]; push_cast; ring, norm_mul, hun,
      mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  rw [← near x hx]
  refine windNum_eq_zero_of_norm_lt hγ hγl fun t ht => ?_
  have hxn : ‖x‖ = 1 + r / 2 := by
    simp only [x, norm_mul, hun, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_pos (by positivity)
  have h1 : ‖crossLoop α t‖ ≤ 1 := by
    rcases image_crossLoop_subset hα1 ⟨t, ht, rfl⟩ with h | h
    · exact mem_closedBall_zero_iff.1 (hαD h)
    · exact h.1.le
  rw [hxn]; linarith

/-! ### The chord in round coordinates -/

/-- The chord in round coordinates. -/
def rch (y : Curve) (t : ℝ) : ℂ := IGBlueprint.cayley (y.run t)

theorem run_mem' (y : Curve) (t : ℝ) : y.run t ∈ y.trace := N9_8.run_mem_trace y t

theorem rch_cont {y : Curve} (hy : halfChord y) : Continuous (rch y) :=
  N5_3Fin.continuousOn_toRound.comp_continuous (N17_2Window.continuous_run y) fun t => hy.2.2 (run_mem' y t)

theorem rch_zero {y : Curve} (hy : halfChord y) : rch y 0 = -1 := by
  have h : y.run 0 = pt 0 := hy.1
  rw [rch, h]
  show (0 - Complex.I) / (0 + Complex.I) = -1
  rw [zero_sub, zero_add, neg_div, div_self Complex.I_ne_zero]

theorem rch_one {y : Curve} (hy : halfChord y) : rch y 1 = 1 := by
  have h : y.run 1 = pole := hy.2.1
  rw [rch, h]; rfl

theorem range_rch (y : Curve) : crossRange (rch y) = IGBlueprint.cayley '' y.trace := by
  show rch y '' Icc 0 1 = _
  rw [Curve.trace, image_image]; rfl

theorem range_ball {y : Curve} (hy : halfChord y) : crossRange (rch y) ⊆ closedBall 0 1 := by
  rw [range_rch]
  rintro _ ⟨p, hp, rfl⟩
  exact mem_closedBall_zero_iff.2 (N5_3Fin.norm_toRound (hy.2.2 hp))

theorem not_range {y : Curve} (hy : halfChord y) {p : Sph} (hp : p ∈ closure half) (hn : p ∉ y.trace) :
    IGBlueprint.cayley p ∉ crossRange (rch y) := by
  rw [range_rch]
  rintro ⟨q, hq, he⟩
  exact hn (N5_3Fin.injOn_toRound (hy.2.2 hq) hp he ▸ hq)

theorem im_real (x : ℝ) : (IGBlueprint.cayley (realPt x)).im = -(2 * x) / (x ^ 2 + 1) := by
  have h0 : (x : ℂ) + Complex.I ≠ 0 := fun h => by simpa using congrArg Complex.im h
  show (((x : ℂ) - Complex.I) / ((x : ℂ) + Complex.I)).im = _
  rw [Complex.div_im, Complex.normSq_apply]
  simp
  have : x * x + 1 ≠ 0 := by nlinarith [mul_self_nonneg x]
  field_simp
  ring

theorem ray_arc {p : Sph} (hp : p ∈ (alongRay .left).trace) : IGBlueprint.cayley p ∈ semiArc 1 := by
  rw [N7_3Fin.alongRay_trace] at hp
  rcases hp with rfl | ⟨x, hx, rfl⟩
  · show (1 : ℂ) ∈ _
    exact ⟨by simp, by simp⟩
  · refine ⟨N5_3Fin.norm_real_round x, ?_⟩
    have hx' : 0 ≤ (-1 : ℝ) * x := hx
    rw [im_real, one_mul]
    exact div_nonneg (by linarith) (by positivity)

/-- The closed chord winds as the reference loop of the round chord. -/
theorem wind_shut {y : Curve} (hy : halfChord y) {z : ℂ} (hz : z ∈ IGBlueprint.H) (hn : pt z ∉ y.trace) :
    windNum (rnd (shut y).rep) (IGBlueprint.cayley (pt z)) =
      windNum (crossLoop (rch y)) (IGBlueprint.cayley (pt z)) := by
  have hf := shut_fit hy
  have hm := shut_miss hy hz hn
  have h0 : matchCost (shut y).rep (WindSwap.pj hf) = 0 := by
    have h : shut y = Curve.ofRaw (WindSwap.pj hf) := WindSwap.join_eq hf
    rw [h]; exact N17_2Rev.matchCost_rep_ofRaw _
  obtain ⟨δ, hδ, hw⟩ := wind_near (shut_half hy) (shut_loop hy) hm
  have hlow : ∀ t ∈ Icc (0 : ℝ) (1 / 2), rnd (WindSwap.pj hf) t = rch y (2 * t) := fun t ht => by
    rw [rnd, projIcc_of_mem zero_le_one ⟨ht.1, ht.2.trans (by norm_num)⟩]
    show IGBlueprint.cayley (WindSwap.gj _ _ t) = _
    rw [WindSwap.gj, ite_eq_left ht.2]; rfl
  have hhigh : ∀ t ∈ Icc (1 / 2 : ℝ) 1, rnd (WindSwap.pj hf) t =
      IGBlueprint.cayley ((alongRay .left).rev.run (2 * t - 1)) := fun t ht => by
    rw [rnd, projIcc_of_mem zero_le_one ⟨le_trans (by norm_num) ht.1, ht.2⟩]
    show IGBlueprint.cayley (WindSwap.gj _ _ t) = _
    rw [CurveMeas.gj_high hf ht.1]
  have hq : ∀ u, WindSwap.pj hf u ∈ closure half := fun u => by
    show WindSwap.gj _ _ _ ∈ _
    unfold WindSwap.gj
    split_ifs
    · exact hy.2.2 (run_mem' y _)
    · exact ray_half (run_mem' _ _)
  have hql : WindSwap.pj hf 0 = WindSwap.pj hf 1 := by
    have e0 := N1_2.eq_at_of_match h0 0 N1_2.orderIso_zero
    have e1 := N1_2.eq_at_of_match h0 1 N1_2.orderIso_one
    rw [← e0, ← e1]; exact shut_loop hy
  obtain ⟨h1, h2⟩ := hw _ hq hql (by rw [h0]; exact hδ)
  rw [h2]
  have hα1 := rch_one hy
  refine wind_arc (continuous_rnd hq).continuousOn (continuousOn_crossLoop (rch_cont hy).continuousOn hα1)
    (rnd_loop hql) (crossLoop_loop (rch_zero hy) hα1)
    (fun t ht => by rw [hlow t ht, crossLoop_of_le ht.2]) (fun t ht => ?_)
    (fun t ht => crossLoop_mem_semiArc hα1 ht) (fun h => ?_) fun t _ => h1 _
  · rw [hhigh t ht]
    exact ray_arc (ray_rev_trace ▸ run_mem' _ _)
  · have h3 := N5_3Fin.toRound_mem_ball (N4_5.pt_mem_half hz)
    rw [mem_ball_zero_iff] at h3
    exact h3.ne h.1

/-! ### The two pockets -/

theorem fine_middle {y : Curve} (hy : Middle y) : N9_5Fin.Fine y :=
  ⟨⟨hy.2.1, hy.1⟩, fun s => Set.disjoint_left.2 fun x hx hs => by
    have hx0 : x ≠ 0 := fun h => by
      subst h
      have : 0 < s.sign * 0 := hs
      simp at this
    exact PocketExist.realPt_not_trace hy.1.1 hy.1.2.1 hy.2.2 hx0 hx⟩

/-- The pocket of a middle on one side, in round coordinates. -/
theorem round_dom {y : Curve} (hy : Middle y) (s : Side) :
    let K := (fun z : ℂ => IGBlueprint.cayley (pt z)) '' points (incident y s.sign).dom
    IsPreconnected K ∧ K ⊆ ball 0 1 ∧ Disjoint K (crossRange (rch y)) ∧
      IGBlueprint.cayley (realPt s.sign) ∈ closure K ∧
      IGBlueprint.cayley (realPt s.sign) ∉ crossRange (rch y) := by
  intro K
  have hsp : N9_8.ispec y s.sign (incident y s.sign) := (fine_middle hy).spec s
  have hsub := N9_8.dom_subset hsp.1
  have hc : ContinuousOn (fun z : ℂ => IGBlueprint.cayley (pt z)) {z : ℂ | 0 ≤ z.im} :=
    N5_3Fin.continuousOn_toRound.comp OnePoint.continuous_coe.continuousOn fun z hz =>
      N6_1.pt_mem_closure_half' hz
  have hsc : points (incident y s.sign).dom ⊆ {z : ℂ | 0 ≤ z.im} := fun z hz =>
    le_of_lt (show 0 < z.im from (hsub hz).1)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine IsPreconnected.image ?_ _ (hc.mono hsc)
    obtain ⟨z0, -, hz0⟩ := hsp.1.2.2.2.1
    rw [hz0]; exact isPreconnected_connectedComponentIn
  · rintro _ ⟨z, hz, rfl⟩
    exact N5_3Fin.toRound_mem_ball (N4_5.pt_mem_half (hsub hz).1)
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩
    exact not_range hy.1 (subset_closure (N4_5.pt_mem_half (hsub hz).1)) (hsub hz).2
  · have h1 : ContinuousWithinAt (fun z : ℂ => IGBlueprint.cayley (pt z))
        (points (incident y s.sign).dom) (s.sign : ℂ) :=
      (hc _ (show 0 ≤ ((s.sign : ℝ) : ℂ).im by simp)).mono hsc
    exact h1.mem_closure_image (N9_8.mem_closure_points hsp)
  · exact not_range hy.1 (N9_8.realPt_mem_closure_half _) (N9_8.not_mem_finiteTrace hsp)

/-- **The step `SideIndex`.** -/
theorem sideIndex : SideIndex := by
  intro y hy z hz hn
  have hH := N9_5Fin.toH_mem hz
  rw [onLeft_iff hy.1 hz hn, wind_shut hy.1 hH hn]
  have hα := (rch_cont hy.1).continuousOn (s := Icc 0 1)
  have hα0 := rch_zero hy.1
  have hα1 := rch_one hy.1
  have hαD := range_ball hy.1
  constructor
  · intro h
    refine ⟨hz, ?_⟩
    obtain ⟨p, hp, w, hw, he⟩ := N5_3Fin.exists_pocket_at (fine_middle hy).1 ⟨N4_5.pt_mem_half hH, hn⟩
    obtain rfl : w = stripToH z := OnePoint.coe_injective he
    obtain ⟨s, hs⟩ := N9_5Fin.cover (fine_middle hy) hp hw
    cases s with
    | left => exact hs
    | right =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := round_dom hy .right
      have h6 := wind_right hα hα0 hα1 hαD h1 h2 h3 h4 (N5_3Fin.norm_real_round _)
        (by rw [im_real]; norm_num [Side.sign]) h5 ⟨_, hs, rfl⟩
      exact absurd (h.symm.trans h6) one_ne_zero
  · intro h
    obtain ⟨h1, h2, h3, h4, h5⟩ := round_dom hy .left
    exact windNum_crossLoop_eq_one_of_mem_closure hα hα0 hα1 hαD h1 h2 h3 h4 (N5_3Fin.norm_real_round _)
      (by rw [im_real]; norm_num [Side.sign]) h5 ⟨_, h.2, rfl⟩

end IGBlueprint.Lib.N18_1Fin
