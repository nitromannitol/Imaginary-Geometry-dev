import IGBlueprint.Lib.N72_8FinGorCrnC
import IGBlueprint.Lib.N72_8FinGorCrnD
import IGBlueprint.Lib.N27_1FinRdB

/-!
# Node 72.8, `GoCorner`: the map between the planes of two corners

`tw f f' = f⁻¹ ∘ f'`. `tw_ext`: near `-1` it is the restriction of a conformal map `φ`, real and increasing on the line, with `φ (-1) = -1` and without turn.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real ComplexConjugate

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_8Fin (Sample)
open IGBlueprint.Lib.N72_7Fin (real_inj)

/-- The map between the planes. -/
def tw (f f' : SphereMap) (z : ℂ) : ℂ := value (bk f (f' (pt z)))

variable {C : Set Sample} {p : ConeProfile} {x : DiskPair} {X : Curve} {t t₀ h : ℝ} {f : SphereMap} {a : ℂ → ℝ} {A : Curve} {G : HField} {l v₀ w r : ℝ}
  {y : DiskPair} {Y : Curve} {v h' : ℝ} {f' : SphereMap} {a' : ℂ → ℝ} {A' : Curve} {G' : HField} {l' v₁ w' r' : ℝ}

/-- What the map does at one point. -/
structure TwAt (f f' : SphereMap) (η : ℝ) (z : ℂ) : Prop where
  near : tw f f' z ∈ ball ((-1 : ℝ) : ℂ) η
  im : 0 ≤ (tw f f' z).im
  eq : f (pt (tw f f' z)) = f' (pt z)
  bk : bk f (f' (pt z)) = pt (tw f f' z)
  up : z ∈ H → tw f f' z ∈ H
  re : z.im = 0 → (tw f f' z).im = 0

namespace Edge

theorem tw_near (E : Edge C p x X t t₀ h f a A G l v₀ w r) (E' : Edge C p y Y v t₀ h' f' a' A' G' l' v₁ w' r') (hX : X.Simple) (hY : Y.Simple) (ht : t < 1) (hv : v < 1)
    (hm : X.part 0 t = Y.part 0 v) {η : ℝ} (hη : 0 < η) : ∃ ρ > 0, ∀ z ∈ ball ((-1 : ℝ) : ℂ) ρ, 0 ≤ z.im → TwAt f f' η z := by
  obtain ⟨ρ₁, h1, k1⟩ := E.near_img E' hX hY ht hv hm
  have hc : Tendsto (fun z : ℂ => f' (pt z)) (𝓝[{z | 0 ≤ z.im}] ((-1 : ℝ) : ℂ)) (𝓝 (realPt t₀)) := by
    have h1 : f' (pt ((-1 : ℝ) : ℂ)) = realPt t₀ := E'.at_
    rw [← h1]
    exact (E'.cont (pt ((-1 : ℝ) : ℂ)) (cl_real (-1))).comp (f := fun z : ℂ => pt z) OnePoint.continuous_coe.continuousWithinAt fun _ hw => cl_up hw
  obtain ⟨ρ₂, h2, k2⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 (hc.eventually (E.near_real hη)))
  refine ⟨min ρ₁ ρ₂, lt_min h1 h2, fun z hz h0 => ?_⟩
  obtain ⟨k, hk, e, hkH, hkr⟩ := k1 z (ball_subset_ball (min_le_left _ _) hz) h0
  obtain ⟨s, hs, rfl, hs0⟩ := k2 z (ball_subset_ball (min_le_right _ _) hz) h0 k hk e
  have e1 : IGBlueprint.Lib.N72_8Fin.bk f (f' (pt z)) = pt s := by rw [← e]; exact E.bk_of hk
  have e2 : tw f f' z = s := by unfold tw; rw [e1]; rfl
  refine ⟨by rw [e2]; exact hs, by rw [e2]; exact hs0, by rw [e2]; exact e, by rw [e1, e2], fun hz => ?_, fun hz => ?_⟩
  · obtain ⟨s', h3, h4⟩ := hkH hz
    rw [e2, ← OnePoint.coe_injective h4]; exact h3
  · obtain ⟨u, hu⟩ := hkr hz
    rw [e2, OnePoint.coe_injective (show pt s = pt ((u : ℝ) : ℂ) from hu)]; exact Complex.ofReal_im u

/-- **The map between the planes near the corner.** -/
theorem tw_ext (E : Edge C p x X t t₀ h f a A G l v₀ w r) (E' : Edge C p y Y v t₀ h' f' a' A' G' l' v₁ w' r') (hX : X.Simple) (hY : Y.Simple) (ht : t < 1) (hv : v < 1)
    (hm : X.part 0 t = Y.part 0 v) {η : ℝ} (hη : 0 < η) : ∃ ρ φ, ρ ≤ η ∧ Ext (lft (tw f f')) (fun z => a' z - a (tw f f' z)) (-1) ρ φ 0 ∧ φ ((-1 : ℝ) : ℂ) = ((-1 : ℝ) : ℂ) ∧
      ∀ z ∈ ball ((-1 : ℝ) : ℂ) ρ, 0 ≤ z.im → TwAt f f' η z := by
  obtain ⟨ρ₀, hρ₀, key⟩ := E.tw_near E' hX hY ht hv hm hη
  have hr : 0 < min ρ₀ η := lt_min hρ₀ hη
  set R := min ρ₀ η
  have hRr : ball ((-1 : ℝ) : ℂ) R ⊆ ball ((-1 : ℝ) : ℂ) ρ₀ := ball_subset_ball (min_le_left _ _)
  have kH : ∀ z ∈ ball ((-1 : ℝ) : ℂ) R ∩ H, TwAt f f' η z := fun z hz => key z (hRr hz.1) (le_of_lt hz.2)
  have hc : ∀ z ∈ ball ((-1 : ℝ) : ℂ) R, 0 ≤ z.im → ContinuousWithinAt (tw f f') {z | 0 ≤ z.im} z := fun z hz h0 => by
    have k := key z (hRr hz) h0
    have h1 : ContinuousWithinAt (fun z : ℂ => bk f (f' (pt z))) ({z | 0 ≤ z.im} ∩ ball ((-1 : ℝ) : ℂ) R) z := by
      refine (E.bk_cont _ ⟨_, cl_up k.im, k.eq⟩).comp (f := fun z : ℂ => f' (pt z)) (((E'.cont _ (cl_up h0)).comp (f := fun z : ℂ => pt z)
        OnePoint.continuous_coe.continuousWithinAt fun _ hw => cl_up hw).mono inter_subset_left) fun s hs => ?_
      have k := key s (hRr hs.2) hs.1
      exact ⟨_, cl_up k.im, k.eq⟩
    refine (continuousWithinAt_inter (isOpen_ball.mem_nhds hz)).1 ?_
    exact (N59_2Fin.continuousAt_value' (by rw [k.bk]; exact OnePoint.coe_ne_infty _)).comp_continuousWithinAt h1
  have hE : ∀ z ∈ ball ((-1 : ℝ) : ℂ) R ∩ H, HasDerivAt (tw f f') (deriv (localCoord f') z / deriv (localCoord f) (tw f f' z)) z := fun z hz => by
    have k := kH z hz
    have hO : IsOpen (ball ((-1 : ℝ) : ℂ) R ∩ H) := isOpen_ball.inter N47_2FinLaw.isOpen_H
    have hct : ContinuousAt (tw f f') z := (hc z hz.1 (le_of_lt hz.2)).continuousAt (mem_of_superset (hO.mem_nhds hz) fun s hs => by exact le_of_lt (show (0 : ℝ) < s.im from hs.2))
    have hn : deriv (localCoord f) (tw f f' z) ≠ 0 := (E.lift.2 _ (k.up hz.2)).1
    have hs : HasStrictDerivAt (localCoord f) (deriv (localCoord f) (tw f f' z)) (tw f f' z) :=
      (E.diff.analyticAt (N47_2FinLaw.isOpen_H.mem_nhds (k.up hz.2))).hasStrictDerivAt
    have h1 := (hs.hasStrictFDerivAt_equiv hn).eventually_left_inverse
    have e0 : ∀ s ∈ ball ((-1 : ℝ) : ℂ) R ∩ H, localCoord f (tw f f' s) = localCoord f' s := fun s hs => congrArg value (kH s hs).eq
    have h2 : HasDerivAt (localCoord f') (deriv (localCoord f') z) z := (E'.diff.differentiableAt (N47_2FinLaw.isOpen_H.mem_nhds hz.2)).hasDerivAt
    have h3 := (hs.to_localInverse hn).hasDerivAt
    rw [e0 z hz] at h3
    have h4 := h3.comp z h2
    rw [div_eq_inv_mul]
    refine h4.congr_of_eventuallyEq ?_
    filter_upwards [hct.eventually h1, hO.mem_nhds hz] with s h5 h6
    rw [e0 s h6] at h5
    exact h5.symm
  have hre : ∀ u : ℝ, (u : ℂ) ∈ ball ((-1 : ℝ) : ℂ) R → (tw f f' u).im = 0 := fun u hu => (key u (hRr hu) (by simp)).re (Complex.ofReal_im u)
  obtain ⟨ρ, φ, n, h1, e⟩ := ext_loc (y := -1) (α := fun z => a' z - a (tw f f' z)) hr (fun z hz => (hE z hz).differentiableAt.differentiableWithinAt)
    (fun z hz z' hz' h => OnePoint.coe_injective (E'.inj (cl_up (le_of_lt hz.2)) (cl_up (le_of_lt hz'.2)) ((kH z hz).eq.symm.trans ((congrArg (fun s => f (pt s)) h).trans (kH z' hz').eq))))
    (fun z hz => (kH z hz).up hz.2)
    ⟨(E'.lift.1.mono inter_subset_right).sub (E.lift.1.comp (fun z hz => ((hc z hz.1 (le_of_lt hz.2)).mono fun s hs => by exact le_of_lt (show (0 : ℝ) < s.im from hs.2))) fun z hz => (kH z hz).up hz.2),
      fun z hz => by rw [(hE z hz).deriv]; exact N27_1Fin.argOf_div' (E'.lift.2 z hz.2) (E.lift.2 _ ((kH z hz).up hz.2))⟩ hc hre
  have hb : ball ((-1 : ℝ) : ℂ) ρ ⊆ ball ((-1 : ℝ) : ℂ) R := ball_subset_ball h1
  have key' : ∀ z ∈ ball ((-1 : ℝ) : ℂ) ρ, 0 ≤ z.im → TwAt f f' η z := fun z hz h0 => key z (hRr (hb hz)) h0
  have hn : n = 0 := by
    have hp := e.pos
    set u : ℝ := -1 - ρ / 2 with hu
    have hub : (u : ℂ) ∈ ball ((-1 : ℝ) : ℂ) ρ := by
      rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]; constructor <;> linarith
    have k := key' u hub (by simp)
    have ht : tw f f' u = (((tw f f' u).re : ℝ) : ℂ) := Complex.ext rfl (by rw [k.re (Complex.ofReal_im u)]; simp)
    set s := (tw f f' u).re
    obtain ⟨q, hq, -⟩ := E'.arc u (by linarith)
    have e1 : f (realPt s) = f' (realPt u) := by rw [← show f (pt (tw f f' u)) = f' (realPt u) from k.eq, ht]; rfl
    have hs : s < -1 := by
      rcases lt_trichotomy s (-1) with h | h | h
      · exact h
      · rw [h, E.at_, ← E'.at_] at e1
        have := real_inj (E'.inj (cl_real _) (cl_real _) e1)
        linarith
      · exact absurd ⟨q, (e1.trans hq).symm⟩ (E.wall s h)
    have hne : (𝓝[H] (u : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (N47_2FinLaw.cl_iff.2 (by simp))
    have t1 := e.lim u hub
    have t2 : Tendsto (tw f f') (𝓝[H] (u : ℂ)) (𝓝[H] (s : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · rw [← ht]; exact ((hc u (hb hub) (by simp)).mono fun s hs => by exact le_of_lt (show (0 : ℝ) < s.im from hs)).tendsto
      · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ball.mem_nhds hub)] with z hz hz' using (key' z hz' (le_of_lt hz)).up hz
    have t3 := (E'.flat u (by linarith)).sub ((E.flat s hs).comp t2)
    have := tendsto_nhds_unique t1 t3
    rw [sub_zero] at this
    have hπ := Real.two_pi_pos
    exact_mod_cast (mul_eq_zero.1 this).resolve_right hπ.ne'
  subst hn
  refine ⟨ρ, φ, h1.trans (min_le_right _ _), e, ?_, key'⟩
  rw [e.eq _ (mem_ball_self e.pos) (by simp)]
  show tw f f' ((-1 : ℝ) : ℂ) = _
  have k := key' _ (mem_ball_self e.pos) (by simp)
  have e2 : f (pt (tw f f' ((-1 : ℝ) : ℂ))) = f (realPt (-1)) := by rw [k.eq, E.at_]; exact E'.at_
  exact OnePoint.coe_injective (E.inj (cl_up k.im) (cl_real _) e2)

/-- **The data are the same.** -/
theorem data_eq (E : Edge C p x X t t₀ h f a A G l v₀ w r) (E' : Edge C p y Y v t₀ h' f' a' A' G' l' v₁ w' r') : h = h' := by
  obtain ⟨q₀, hq₀, on, -⟩ := E.arc_onto (y := -2) (by norm_num)
  obtain ⟨q₁, hq₁, on', -⟩ := E'.arc_onto (y := -2) (by norm_num)
  obtain ⟨q, h1, h2⟩ := exists_between (max_lt hq₀ hq₁)
  obtain ⟨u, hu, e⟩ := on q ⟨(le_max_left _ _).trans_lt h1, h2⟩
  obtain ⟨u', hu', e'⟩ := on' q ⟨(le_max_right _ _).trans_lt h1, h2⟩
  obtain ⟨s, e1, e2⟩ := E.arc u hu.2
  obtain ⟨s', e3, e4⟩ := E'.arc u' hu'.2
  rw [← e2, ← e4, ← real_inj (e.symm.trans e1), ← real_inj (e'.symm.trans e3)]

end Edge

end IGBlueprint.Lib.N72_8Fin
