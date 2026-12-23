import IGBlueprint.Lib.N65_1FinArmLoc
import IGBlueprint.Lib.N65_1FinFol
import IGBlueprint.Lib.N63_3FinFld

/-!
# Node 65.1, `ArmStep`: a conformal map at a flat real point

`exists_chart`: a conformal map of the half-plane which is real on an interval is there, up to translations, a real symmetric chart. `chart_field`:
the field read through the map, seen from the two real points. `chart_follow`: the line from `x` of the field which is read through the map runs along the line
from the image of `x`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric Complex
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N65_1Fin.ArmS

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N63_6Fin (Sym Follow lft hd scale_sym)
open IGBlueprint.Lib.N63_3Fin (Rdg)

variable {Φ : SphereMap} {x ρ ξ : ℝ}

theorem up_aff (hρ : 0 < ρ) {z : ℂ} (hz : z ∈ H) : (x:ℂ) + ρ*z ∈ H := by
  show 0 < ((x:ℂ) + ρ*z).im
  rw [add_im, ofReal_im, zero_add, im_ofReal_mul]; exact mul_pos hρ hz

theorem bar_aff (hρ : 0 < ρ) {z : ℂ} (hz : 0 ≤ z.im) : pt ((x:ℂ) + ρ*z) ∈ closure half := by
  refine N4_5.pt_mem_closure_half ?_
  rw [add_im, ofReal_im, zero_add, im_ofReal_mul]; exact mul_nonneg hρ.le hz

theorem Inc_pt (hΦ : N63_1Fin.Inc Φ) {z : ℂ} (hz : z ∈ H) : Φ (pt z) = pt (localCoord Φ z) ∧ localCoord Φ z ∈ H := by
  obtain ⟨w, hw, e⟩ := hΦ.up ⟨z, hz, rfl⟩
  have e1 : localCoord Φ z = w := by show value (Φ (pt z)) = w; rw [← e]; rfl
  rw [e1]; exact ⟨e.symm, hw⟩

/-- **A map which is real on an interval** is a real symmetric chart there. -/
theorem exists_chart (hΦ : N63_1Fin.Inc Φ) (hρ : 0 < ρ) (hr : ∀ y : ℝ, |y - x| < ρ → ∃ y' : ℝ, Φ (realPt y) = realPt y')
    (h0 : Φ (realPt x) = realPt ξ) : ∃ L θ, Sym L θ ∧ ∀ z ∈ ball (0:ℂ) 1, 0 ≤ z.im → Φ (pt (x + ρ*z)) = pt (ξ + L z) := by
  have hρC : (ρ:ℂ) ≠ 0 := ofReal_ne_zero.2 hρ.ne'
  have hreal : ∀ t : ℝ, (t:ℂ) ∈ ball ((0:ℝ):ℂ) 1 → ∃ y' : ℝ, Φ (pt ((x:ℂ) + ρ*t)) = realPt y' := fun t ht => by
    rw [ofReal_zero, mem_ball_zero_iff, norm_real, Real.norm_eq_abs] at ht
    have h1 := hr (x + ρ*t) (by
      rw [show x + ρ*t - x = ρ*t by ring, abs_mul, abs_of_pos hρ]; nlinarith)
    have e : realPt (x + ρ*t) = pt ((x:ℂ) + ρ*t) := by unfold realPt; push_cast; rfl
    rwa [e] at h1
  -- the limit at a real point
  have hlim : ∀ t : ℝ, (t:ℂ) ∈ ball ((0:ℝ):ℂ) 1 → Tendsto (fun z : ℂ => value (Φ (pt ((x:ℂ) + ρ*z)))) (𝓝[ball ((0:ℝ):ℂ) 1 ∩ H] (t:ℂ)) (𝓝 (value (Φ (pt ((x:ℂ) + ρ*t))))) := by
    intro t ht
    obtain ⟨y', hy'⟩ := hreal t ht
    have a1 : Tendsto (fun z : ℂ => pt ((x:ℂ) + ρ*z)) (𝓝[ball ((0:ℝ):ℂ) 1 ∩ H] (t:ℂ)) (𝓝[closure half] (pt ((x:ℂ) + ρ*t))) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun z hz => bar_aff hρ (le_of_lt hz.2)⟩
      have : Continuous fun z : ℂ => pt ((x:ℂ) + ρ*z) := OnePoint.continuous_coe.comp (by fun_prop)
      exact (this.tendsto _).mono_left nhdsWithin_le_nhds
    have a2 := (hΦ.cont _ (bar_aff hρ (by simp))).tendsto.comp a1
    have a3 : ContinuousAt value (Φ (pt ((x:ℂ) + ρ*t))) := by rw [hy']; exact N1_1.continuousAt_value (y':ℂ)
    exact a3.tendsto.comp a2
  have hdiff : DifferentiableOn ℂ (fun z : ℂ => value (Φ (pt ((x:ℂ) + ρ*z))) - ξ) (H ∩ ball ((0:ℝ):ℂ) 1) := by
    have : DifferentiableOn ℂ (localCoord Φ ∘ fun z : ℂ => (x:ℂ) + ρ*z) (H ∩ ball ((0:ℝ):ℂ) 1) :=
      hΦ.diff.comp (by fun_prop) fun z hz => up_aff hρ hz.1
    exact this.sub_const _
  obtain ⟨G, S, he⟩ := N27_1Fin.exists_flat_ext (φ := fun z : ℂ => value (Φ (pt ((x:ℂ) + ρ*z))) - ξ) (x := 0) one_pos hdiff
    (fun z hz w hw h => by
      have h1 : localCoord Φ ((x:ℂ) + ρ*z) = localCoord Φ ((x:ℂ) + ρ*w) := sub_left_injective h
      have h2 : Φ (pt ((x:ℂ) + ρ*z)) = Φ (pt ((x:ℂ) + ρ*w)) := by rw [(Inc_pt hΦ (up_aff hρ hz.1)).1, (Inc_pt hΦ (up_aff hρ hw.1)).1, h1]
      exact mul_left_cancel₀ hρC (add_left_cancel (OnePoint.coe_injective (hΦ.inj ⟨_, up_aff hρ hz.1, rfl⟩ ⟨_, up_aff hρ hw.1, rfl⟩ h2))))
    (fun z hz => by
      have h1 : 0 < (localCoord Φ ((x:ℂ) + ρ*z)).im := (Inc_pt hΦ (up_aff hρ hz.1)).2
      show 0 < (localCoord Φ ((x:ℂ) + ρ*z) - ξ).im
      rw [sub_im, ofReal_im, sub_zero]; exact h1)
    (fun t ht => by
      obtain ⟨y', hy'⟩ := hreal t ht
      have h1 := (continuous_im.tendsto _).comp ((hlim t ht).sub_const (ξ:ℂ))
      rw [hy'] at h1
      have e : (value (realPt y') - (ξ:ℂ)).im = 0 := by show ((y':ℂ) - (ξ:ℂ)).im = 0; simp
      rwa [e] at h1)
  have key : ∀ z ∈ ball (0:ℂ) 1, 0 ≤ z.im → Φ (pt (x + ρ*z)) = pt (ξ + G z) := by
    intro z hz hz0
    have hz' : z ∈ ball ((0:ℝ):ℂ) 1 := by rwa [ofReal_zero]
    rcases hz0.lt_or_eq with h | h
    · rw [he ⟨h, hz'⟩, (Inc_pt hΦ (up_aff hρ h)).1]
      congr 1
      show _ = (ξ:ℂ) + (localCoord Φ ((x:ℂ) + ρ*z) - ξ)
      ring
    · obtain ⟨t, rfl⟩ : ∃ t : ℝ, z = t := ⟨z.re, Complex.ext rfl (by simp [← h])⟩
      obtain ⟨y', hy'⟩ := hreal t hz'
      have hne : (𝓝[ball ((0:ℝ):ℂ) 1 ∩ H] (t:ℂ)).NeBot := by
        have := N65_1Fin.disk_bot hz
        rwa [inter_comm, show H ∩ ball ((0:ℝ):ℂ) 1 = halfDisk 1 by rw [ofReal_zero]; rfl]
      have a1 : Tendsto G (𝓝[ball ((0:ℝ):ℂ) 1 ∩ H] (t:ℂ)) (𝓝 (G t)) :=
        ((S.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds hz')).tendsto).mono_left nhdsWithin_le_nhds
      have a2 := (hlim t hz').sub_const (ξ:ℂ)
      have a3 : G t = value (Φ (pt ((x:ℂ) + ρ*t))) - ξ := tendsto_nhds_unique a1 (a2.congr' (eventually_nhdsWithin_of_forall fun w hw => (he ⟨hw.2, hw.1⟩).symm))
      rw [a3, hy']
      show pt (y':ℂ) = pt ((ξ:ℂ) + ((y':ℂ) - ξ))
      congr 1; ring
  have hG0 : G 0 = 0 := by
    have h1 := key 0 (mem_ball_self one_pos) (by simp)
    rw [mul_zero, add_zero] at h1
    have h2 : pt (ξ:ℂ) = pt ((ξ:ℂ) + G 0) := h0.symm.trans h1
    have h3 := OnePoint.coe_injective h2
    simpa using h3
  have hb : ball ((0:ℝ):ℂ) 1 = ball (0:ℂ) 1 := by rw [ofReal_zero]
  obtain ⟨θ, hθ⟩ := N63_6Fin.to_sym (Q := G) ⟨one_pos, hb ▸ S.diff, hb ▸ S.inj, fun t ht => S.real _ (by
    rw [hb, mem_ball_zero_iff, norm_real, Real.norm_eq_abs]; exact ht) (ofReal_im t), fun z hz h => S.up z (hb ▸ hz) h, hG0⟩
  exact ⟨G, θ, hθ, key⟩

/-- **The field read through the map**, from the two real points. -/
theorem chart_field {χ φ : ℝ} {F H₀ : HField} (R : Rdg χ φ (localCoord Φ) F H₀) (hρ : 0 < ρ) {L θ : ℂ → ℂ} (S : Sym L θ)
    (hL : ∀ z ∈ ball (0:ℂ) 1, 0 ≤ z.im → Φ (pt (x + ρ*z)) = pt (ξ + L z)) (e : ℝ) :
    ∃ c : ℝ, coordField (hCap 1) (fun u => (ρ:ℂ)*u) (fun _ => ((Real.log ρ : ℝ):ℂ).im) χ (moveField hWin (x:ℂ) 0 F) =
      coordField (hCap 1) L (fun u => (θ u).im) χ (shift (moveField hWin (ξ:ℂ) 0 (shift H₀ e)) c) := by
  obtain ⟨A, hA, eF⟩ := R.ex
  have hρC : (ρ:ℂ) ≠ 0 := ofReal_ne_zero.2 hρ.ne'
  have hcap : points (hCap 1) = halfDisk 1 := N63_6Fin.cap_points 1
  have hs : halfDisk 1 ⊆ ball (0:ℂ) 1 := inter_subset_right
  have hjm : MapsTo (fun z : ℂ => (x:ℂ) + ρ*z) (points (hCap 1)) (points hWin) := by rw [hcap]; exact fun z hz => up_aff hρ hz.1
  have mv : ∀ (y : ℝ) (g : HField), moveField hWin (y:ℂ) 0 g = coordField hWin (fun z : ℂ => z + (y:ℂ)) (fun _ => 0) χ g := fun y g => by
    unfold moveField coordField; simp only [mul_zero]
  have hmv : ∀ y : ℝ, MapsTo (fun z : ℂ => z + (y:ℂ)) (points hWin) (points hWin) := fun y z hz => by
    have hz' : 0 < z.im := hz
    show 0 < (z + (y:ℂ)).im
    simpa using hz'
  -- the left side
  have e1 : coordField (hCap 1) (fun u => (ρ:ℂ)*u) (fun _ => ((Real.log ρ : ℝ):ℂ).im) χ (moveField hWin (x:ℂ) 0 F) =
      coordField (hCap 1) (fun z => localCoord Φ ((x:ℂ) + ρ*z)) (fun z => A ((x:ℂ) + ρ*z)) χ (shift H₀ (φ * χ)) := by
    rw [mv, N14_1.coordField_comp_on (U := hWin) (V := hWin) (W := hCap 1) χ (f := fun z : ℂ => z + (x:ℂ)) (a := fun _ => 0) (g := fun u : ℂ => (ρ:ℂ)*u)
      (b := fun _ => ((Real.log ρ : ℝ):ℂ).im) (j := fun z => (x:ℂ) + ρ*z) (c := fun _ => 0) (by fun_prop) (fun _ _ _ _ h => add_right_cancel h) (hmv x)
      continuousOn_const (by fun_prop) (fun _ _ _ _ h => mul_left_cancel₀ hρC h) (by rw [hcap]; exact (scale_sym hρ).maps) continuousOn_const
      (fun z _ => add_comm _ _) (fun z _ => by simp), eF]
    exact N14_1.coordField_comp_on (U := hWin) (V := hWin) (W := hCap 1) χ R.hol R.inj R.maps hA.1 (by fun_prop)
      (fun _ _ _ _ h => mul_left_cancel₀ hρC (add_left_cancel h)) hjm continuousOn_const (fun _ _ => rfl) (fun z _ => add_zero _) _
  -- the common map
  have hEq : EqOn (fun z => localCoord Φ ((x:ℂ) + ρ*z)) (fun z => L z + ξ) (points (hCap 1)) := by
    rw [hcap]; intro z hz
    show value (Φ (pt _)) = _
    rw [hL z (hs hz) (le_of_lt hz.1)]; exact add_comm _ _
  have e2 : ∀ c : ℝ, coordField (hCap 1) L (fun u => (θ u).im) χ (shift (moveField hWin (ξ:ℂ) 0 (shift H₀ e)) c) =
      coordField (hCap 1) (fun z => localCoord Φ ((x:ℂ) + ρ*z)) (fun u => (θ u).im) χ (shift H₀ (e + c)) := fun c => by
    rw [← N65_1Fin.move_shift, N63_1Fin.sh_sh, mv]
    exact N14_1.coordField_comp_on (U := hWin) (V := hWin) (W := hCap 1) χ (f := fun z : ℂ => z + (ξ:ℂ)) (a := fun _ => 0) (b := fun u => (θ u).im)
      (c := fun u => (θ u).im) (by fun_prop) (fun _ _ _ _ h => add_right_cancel h) (hmv ξ) continuousOn_const (by rw [hcap]; exact S.hol.mono hs) (by rw [hcap]; exact S.inj.mono hs)
      (by rw [hcap]; exact S.maps) (by rw [hcap]; exact continuous_im.comp_continuousOn (S.thol.continuousOn.mono hs))
      (fun z hz => (hEq hz).symm) (fun z _ => zero_add _) _
  -- two lifts
  have hV : IsPreconnected (points (hCap 1)) := by
    rw [hcap]
    exact (((convex_halfSpace_gt Complex.imLm.isLinear 0)).inter (convex_ball (0:ℂ) 1)).isPreconnected
  have hne : (points (hCap 1)).Nonempty := by
    rw [hcap]; exact ⟨(1/2:ℝ) * I, by show 0 < ((1/2:ℝ) * I : ℂ).im; simp, by simp; norm_num⟩
  have hd : DifferentiableOn ℂ (fun z => localCoord Φ ((x:ℂ) + ρ*z)) (points (hCap 1)) := R.hol.comp (by fun_prop) hjm
  have hi : InjOn (fun z => localCoord Φ ((x:ℂ) + ρ*z)) (points (hCap 1)) := fun z hz w hw h =>
    mul_left_cancel₀ hρC (add_left_cancel (R.inj (hjm hz) (hjm hw) h))
  have hm : MapsTo (fun z => localCoord Φ ((x:ℂ) + ρ*z)) (points (hCap 1)) (points hWin) := fun z hz => R.maps (hjm hz)
  have hO : IsOpen (points (hCap 1)) := (hCap 1).2
  have l0 : Lift (points (hCap 1)) (fun z : ℂ => (x:ℂ) + ρ*z) fun _ => 0 := ⟨continuousOn_const, fun z _ => by
    have h1 : HasDerivAt (fun z : ℂ => (x:ℂ) + ρ*z) ((ρ:ℂ)*1) z := ((hasDerivAt_id z).const_mul (ρ:ℂ)).const_add (x:ℂ)
    rw [h1.deriv, mul_one]
    exact ⟨hρC, by simp [cis, abs_of_pos hρ]⟩⟩
  have l1 : Lift (points (hCap 1)) (fun z => localCoord Φ ((x:ℂ) + ρ*z)) fun z => A ((x:ℂ) + ρ*z) :=
    ((funext fun z => add_zero (A ((x:ℂ) + ρ*z))) : (fun z => A ((x:ℂ) + ρ*z) + 0) = fun z => A ((x:ℂ) + ρ*z)) ▸
      N14_1.lift_comp_on hO N29_7Fin.H_open R.hol (by fun_prop) hjm hA l0
  have l2 : Lift (points (hCap 1)) (fun z => localCoord Φ ((x:ℂ) + ρ*z)) fun u => (θ u).im := by
    have h1 : Lift (points (hCap 1)) (fun z => L z + ξ) fun u => (θ u).im := by
      rw [hcap]
      exact ⟨(N63_6Fin.Sym.lift S).1, fun z hz => by rw [deriv_add_const]; exact (N63_6Fin.Sym.lift S).2 z hz⟩
    exact ⟨h1.1, fun z hz => by rw [hEq.deriv hO hz]; exact h1.2 z hz⟩
  obtain ⟨κ, hκ⟩ := two_lift hV hne hd hi hm l1 l2 χ
  obtain ⟨κ', hκ'⟩ := two_lift hV hne hd hi hm l2 l2 χ
  refine ⟨φ * χ - κ + κ' - e, ?_⟩
  rw [e1, e2, hκ, hκ']
  congr 1; ring

end IGBlueprint.Lib.N65_1Fin.ArmS
