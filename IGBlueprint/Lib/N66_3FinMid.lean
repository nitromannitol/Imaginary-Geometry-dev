import IGBlueprint.Lib.N66_3FinInn
import IGBlueprint.Lib.N66_3FinTst
import IGBlueprint.Lib.N43_5FinPie
import IGBlueprint.Lib.N51_1FinKrnCut

/-!
# Node 66.3: the values of the mean between the edges, from the radial mean

`mid_ex`, `mid_tr`: between the edges the mean given the banks and the past has the same value as the mean given the past only, because their difference is odd
across every bank of the past. The mean given the past is the mean of the circular word in the disc.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N66_3Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N33_1Fin (dh hd dh_mem hd_dh one_sub_ne hasDerivAt_dh injOn_dh)
open IGBlueprint.Lib.N49_1Fin (argOf_dh argOf_exp)
open IGBlueprint.Lib.N51_1Fin.Tre (Ck)
open IGBlueprint.Lib.N51_1Fin.Krn (ldW ld_spec)
open IGBlueprint.Lib.N43_5Fin (word same_bank)
open SupercriticalConformalCovariance (IsConformalBijection)

variable {K : ℝ} {u : ℂ} {Θ : Angle} {s : ℝ≥0} {F G : ℂ → ℂ} {α : ℂ → ℝ}

/-- The part of the half-plane which the past of the radial path leaves open. -/
def Od (u : ℂ) (Θ : Angle) (s : ℝ≥0) : Set ℂ := dh u '' radialDomain Θ s

/-- The angle of the map from the disc behind the past to the half-plane. -/
def dA (Θ : Angle) (s : ℝ≥0) (p : ℂ) : ℝ := (ldW Θ s p).im + (π / 2 - 2 * (1 - radialInv Θ s p).arg)

theorem dA_arg (h : Ck u Θ s) {p : ℂ} (hp : p ∈ D) :
    DifferentiableAt ℂ (fun p => dh u (radialInv Θ s p)) p ∧ ArgOf (dA Θ s p) (deriv (fun p => dh u (radialInv Θ s p)) p) := by
  have h1 := h.inv_lt (mem_ball_zero_iff.1 hp)
  have d1 := hasDerivAt_dh (u := u) (one_sub_ne h1)
  have d2 := (h.inv_diff _ hp).differentiableAt (RadGen.isOpen_D.mem_nhds hp)
  have d3 := d1.comp p d2.hasDerivAt
  refine ⟨d3.differentiableAt, ?_⟩
  have e : deriv (fun p => dh u (radialInv Θ s p)) p = _ := d3.deriv
  rw [e, ← (ld_spec h).2.2 _ hp]
  unfold dA
  rw [add_comm]
  exact N49_1Fin.ArgOf.mul' (argOf_dh h.u (one_sub_ne h1)) (argOf_exp _)

theorem dA_cont (h : Ck u Θ s) : ContinuousOn (dA Θ s) D := by
  refine (Complex.continuous_im.comp_continuousOn (ld_spec h).1.continuousOn).add (continuousOn_const.sub (ContinuousOn.const_smul (c := (2:ℝ)) ?_))
  intro p hp
  have h1 := h.inv_lt (mem_ball_zero_iff.1 hp)
  exact (Complex.continuousAt_arg (N49_1Fin.slit (mem_ball_zero_iff.1 h1))).comp_continuousWithinAt (f := fun p => 1 - radialInv Θ s p)
    (continuousWithinAt_const.sub (h.inv_diff.continuousOn p hp))

/-- The angle of the inclusion. -/
theorem lift_G (h : Ck u Θ s) (hα : Lift H F α) (hd : DifferentiableOn ℂ G H) (hm : MapsTo G H D) (hFG : ∀ y ∈ H, F y = dh u (radialInv Θ s (G y))) :
    Lift H G fun y => α y - dA Θ s (G y) := by
  refine ⟨hα.1.sub ((dA_cont h).comp hd.continuousOn hm), fun y hy => ?_⟩
  obtain ⟨d1, a1⟩ := dA_arg h (hm hy)
  have d2 := (hd y hy).differentiableAt (QuantumZipper.isOpen_H.mem_nhds hy)
  have e1 : deriv F y = deriv (fun p => dh u (radialInv Θ s p)) (G y) * deriv G y := by
    have e2 : F =ᶠ[𝓝 y] (fun p => dh u (radialInv Θ s p)) ∘ G := by
      filter_upwards [QuantumZipper.isOpen_H.mem_nhds hy] with z hz using hFG z hz
    rw [e2.deriv_eq]; exact (d1.hasDerivAt.comp y d2.hasDerivAt).deriv
  have a2 := N5_3LiftDivide.argOf_quotient (hα.2 y hy) a1
  rwa [e1, mul_div_cancel_left₀ _ a1.1] at a2

/-- The chart is a bank chart of the open part of the past at the points which the inclusion takes to the circle. -/
theorem bank_mid (h : Ck u Θ s) {O : Set ℂ} (hO : IsOpen O) (hOd : IsComp O (Od u Θ s)) (hF : DifferentiableOn ℂ F H) (hFi : InjOn F H) (hc : ContinuousOn G {z | 0 ≤ z.im}) (hm : MapsTo G H D)
    (hFG : ∀ y ∈ H, F y = dh u (radialInv Θ s (G y))) {L R : ℝ} (hC : ∀ y ∈ Ioo L R, G y ∈ circle) {y r : ℝ} (hr : 0 < r) (hy : Ioo (y - r) (y + r) ⊆ Ioo L R) :
    bankChart O r fun w => F (w + y) := by
  have hsh : ∀ w ∈ H, w + (y : ℂ) ∈ H := fun w hw => by
    show 0 < (w + (y : ℂ)).im
    rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hw
  have hi := RadGen.invOn_radial (RadSew.contW h.cW s)
  refine ⟨hr, hF.comp ((differentiable_id.add_const _).differentiableOn) fun w hw => hsh w hw.1, fun w hw w' hw' e => ?_, fun w hw => ?_, fun x hx L' hL hLc => ?_⟩
  · exact add_right_cancel (hFi (hsh w hw.1) (hsh w' hw'.1) e)
  · refine SphereTopology.isComp_subset hOd ?_
    show F (w + y) ∈ _
    rw [hFG _ (hsh w hw.1)]; exact ⟨_, h.inv_bij.mapsTo (hm (hsh w hw.1)), rfl⟩
  · -- the part of the compact set in the component
    have hcl : closure (Od u Θ s) ∩ O ⊆ Od u Θ s := fun y hy => by
      by_contra h
      exact SphereTopology.frontier_subset_compl_of_isComp hO hOd ⟨hy.1, fun h' => h (interior_subset h')⟩ hy.2
    have hLc : IsCompact (L' ∩ closure (Od u Θ s)) := hLc.inter_right isClosed_closure
    have hL : L' ∩ closure (Od u Θ s) ⊆ Od u Θ s := fun y hy => hcl ⟨hy.2, hL hy.1⟩
    have hL2 : L' ∩ Od u Θ s ⊆ L' ∩ closure (Od u Θ s) := inter_subset_inter_right _ subset_closure
    -- it stays away from the circle in the disc behind the past
    set Q : ℂ → ℂ := fun z => radialMap Θ s (hd u z) with hQ
    have hdd : ∀ z ∈ Od u Θ s, hd u z ∈ radialDomain Θ s := by
      rintro _ ⟨p, hp, rfl⟩
      rw [hd_dh h.u (one_sub_ne (RadSew.radialDomain_subset_D hp))]; exact hp
    have hsubH : Od u Θ s ⊆ H := by rintro _ ⟨p, hp, rfl⟩; exact dh_mem h.u (RadSew.radialDomain_subset_D hp)
    have hQc : ContinuousOn Q (L' ∩ closure (Od u Θ s)) := by
      have c1 : ContinuousOn (radialMap Θ s) (radialDomain Θ s) := fun z hz =>
        (N21_1Pair.radialMap_deriv_inverse (RadSew.contW h.cW s) hz).differentiableAt.continuousAt.continuousWithinAt
      have c2 : ContinuousOn (hd u) H := (continuousOn_id.sub continuousOn_const).div (continuousOn_id.sub continuousOn_const) fun z hz =>
        N33_1Fin.sub_star_ne' h.u (subset_closure hz)
      exact c1.comp (c2.mono (hL.trans hsubH)) fun z hz => hdd z (hL hz)
    have hK2 : IsCompact (Q '' (L' ∩ closure (Od u Θ s))) := hLc.image_of_continuousOn hQc
    have hKD : Q '' (L' ∩ closure (Od u Θ s)) ⊆ D := by rintro _ ⟨z, hz, rfl⟩; exact radialMap_mem (hdd z (hL hz))
    have hx' : x + y ∈ Ioo L R := hy ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h1 : G ((x + y : ℝ) : ℂ) ∉ Q '' (L' ∩ closure (Od u Θ s)) := fun h2 => by
      have h3 := mem_ball_zero_iff.1 (hKD h2)
      rw [mem_sphere_zero_iff_norm.1 (hC _ hx')] at h3
      exact lt_irrefl _ h3
    have h4 : Tendsto (fun w : ℂ => G (w + y)) (𝓝[halfDisk r] (x : ℂ)) (𝓝 (G ((x + y : ℝ) : ℂ))) := by
      refine (hc ((x + y : ℝ) : ℂ) (by simp)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · have h5 : Tendsto (fun w : ℂ => w + (y : ℂ)) (𝓝 (x : ℂ)) (𝓝 (x + y)) := (continuous_add_const _).tendsto _
        rw [show ((x + y : ℝ) : ℂ) = x + y by push_cast; ring]
        exact h5.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with w hw using le_of_lt (hsh w hw.1)
    filter_upwards [h4 (hK2.isClosed.isOpen_compl.mem_nhds h1), self_mem_nhdsWithin] with w hw hw2 h6
    have hG := hm (hsh w hw2.1)
    have h7 : F (w + y) ∈ Od u Θ s := by rw [hFG _ (hsh w hw2.1)]; exact ⟨_, h.inv_bij.mapsTo hG, rfl⟩
    refine hw ⟨_, hL2 ⟨h6, h7⟩, ?_⟩
    show radialMap Θ s (hd u (F (w + y))) = G (w + y)
    rw [hFG _ (hsh w hw2.1), hd_dh h.u (one_sub_ne (RadSew.radialDomain_subset_D (h.inv_bij.mapsTo hG)))]
    exact hi.1 hG

/-- The boundary values between the edges, with an integer times `(K - 4) λ`. -/
def Lm (K : ℝ) (f : ℂ → ℝ) (L R W : ℝ) (n : ℤ) : Prop :=
  ∀ y ∈ Ioo L R, y ≠ W → Tendsto f (𝓝[H] (y : ℂ)) (𝓝 ((if y < W then -lam K else lam K) + n * ((K - 4) * lam K)))

theorem Lm.congr {f f' : ℂ → ℝ} {L R W : ℝ} {n : ℤ} (h : Lm K f L R W n) (e : ∀ z ∈ H, f z = f' z) : Lm K f' L R W n := fun y hy hyW =>
  (h y hy hyW).congr' (by filter_upwards [self_mem_nhdsWithin] with z hz using e z hz)

/-- **The values given the past.** -/
theorem mid_ex (hK : 0 < K) {w : Word} (hw : w.ordered) {d : CircleWord} (ht : d.total = K - 6) (hne : Nonempty d.Idx)
    (hv : ∀ i, d.v i ∈ Ioo d.w (d.w + 2 * π)) (h : Ck u Θ s) {R : HField} {L Rr W : ℝ} (hα : Lift H F α)
    (hR : ∀ p ∈ D, hvalue R (dh u (radialInv Θ s p)) = d.harmonic K (w.diskConstant K u) p + chi K * dA Θ s p)
    (hc : ContinuousOn G {z | 0 ≤ z.im}) (hd : DifferentiableOn ℂ G H) (hm : MapsTo G H D) (hFG : ∀ y ∈ H, F y = dh u (radialInv Θ s (G y)))
    (hC : ∀ y ∈ Ioo L Rr, G y ∈ circle) (hW : W ∈ Icc L Rr) (hWω : G W = cis d.w) (hn : ∀ i, ∀ y ∈ Ioo L Rr, G y ≠ cis (d.v i)) :
    ∃ n : ℤ, Lm K (word F α (chi K) R) L Rr W n :=
  inner_lim (f := word F α (chi K) R) (k := 0) hK hw h.u ht hne hv hc hd hm (lift_G h hα hd hm hFG) (fun y hy => by
    show hvalue R (F y) - chi K * α y = _
    rw [hFG y hy, hR _ (hm hy)]; push_cast; ring) hC hW hWω hn

/-- **The values given the banks and the past** are the values given the past. -/
theorem mid_tr (h : Ck u Θ s) {O B V' : Set ℂ} {M R : HField} {L Rr W : ℝ}
    (hO : IsOpen O) (hOH : O ⊆ H) (hOd : IsComp O (Od u Θ s)) (hB : IsOpen B) (hBA : B ⊆ O) (hRh : HarmonicDist R O) (hM : HarmonicDist M B)
    (ho : inheritsOn O B R M) (hV' : V' ⊆ B) (hF : IsConformalBijection F H V')
    (hc : ContinuousOn G {z | 0 ≤ z.im}) (hm : MapsTo G H D) (hFG : ∀ y ∈ H, F y = dh u (radialInv Θ s (G y)))
    (hC : ∀ y ∈ Ioo L Rr, G y ∈ circle) {n : ℤ} (h1 : Lm K (word F α (chi K) R) L Rr W n) : Lm K (word F α (chi K) M) L Rr W n := by
  intro y hy hyW
  have hr : 0 < min (y - L) (Rr - y) := lt_min (sub_pos.2 hy.1) (sub_pos.2 hy.2)
  have h2 := same_bank hOH hB hBA hRh hM ho hV' hF (bank_mid h hO hOd hF.1 hF.2.injOn hc hm hFG hC hr (y := y) fun x hx =>
    ⟨by linarith [hx.1, min_le_left (y - L) (Rr - y)], by linarith [hx.2, min_le_right (y - L) (Rr - y)]⟩)
  have h3 := h2.add (h1 y hy hyW)
  rw [zero_add] at h3
  refine h3.congr fun z => ?_
  unfold word; ring

end IGBlueprint.Lib.N66_3Fin
