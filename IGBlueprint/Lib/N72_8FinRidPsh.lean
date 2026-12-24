import IGBlueprint.Lib.N72_8FinRidDefs
import IGBlueprint.Lib.N72_8FinGoiSee

/-!
# Node 72.8: rides go with conformal maps

`rides_push`: a ride of `A` in the field `g₀` goes with a conformal map `F` to a ride of the image of `A`, in a field `g` which `F` carries to `g₀`.
`rides_mono`: a ride in a window is a ride in each smaller window about the point.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Goi

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_8Fin (Sample)

variable {C : Set Sample} {k θ : ℝ} {W₀ W : Window} {g₀ : Fld W₀} {g : Fld W} {A B : Curve} {t₀ : ℝ}

/-- **A ride goes with a conformal map.** The map `F` is conformal on an open set `D` about the point of `A`, and there the field `g₀` is the field `g` in the map `F`. Near the time
`t₀` the curve `B` is the image of `A`, on the clock `κ`. -/
theorem rides_push (hr : Rides C k θ g₀ A t₀) {D : Set ℂ} {F : ℂ → ℂ} {α : ℂ → ℝ} (hD : IsOpen D) (hDW : D ⊆ points W₀) (hF : DifferentiableOn ℂ F D)
    (hi : InjOn F D) (hm : MapsTo F D (points W)) (hα : Lift D F α) (hg : restrictField (win D) g₀ = coordField (win D) F α (chi k) g)
    (hP : ∀ z, A.run t₀ = pt z → z ∈ D) {κ : ℝ → ℝ} {q w : ℝ} (ht₀ : t₀ ∈ Ioo q w) (k1 : ContinuousOn κ (Icc q w)) (k2 : MonotoneOn κ (Icc q w))
    (k3 : MapsTo κ (Icc q w) (Ioo 0 1)) (k4 : ∀ v ∈ Icc q w, ∀ z ∈ D, A.run v = pt z → B.run (κ v) = pt (F z)) : Rides C k θ g B (κ t₀) := by
  obtain ⟨v, X, h, φ, a, s₀, ρ, ε, κ', r⟩ := hr
  set z₀ := X.η s₀.toNNReal with hz₀
  have hεs : s₀ ∈ Icc (s₀ - ε) (s₀ + ε) := ⟨by linarith [r.eps], by linarith [r.eps]⟩
  have hzb : z₀ ∈ ball z₀ ρ := mem_ball_self r.rad
  -- the smaller disc
  have m1 : φ z₀ ∈ D := hP (φ z₀) (by rw [← r.at_]; exact (r.run s₀ hεs).2)
  have c1 : ContinuousAt φ z₀ := (r.diff.differentiableAt (isOpen_ball.mem_nhds hzb)).continuousAt
  obtain ⟨ρ₁, hρ₁, e2⟩ := Metric.eventually_nhds_iff_ball.1 (c1.eventually (hD.mem_nhds m1))
  set ρ' := min ρ ρ₁ with hρ'
  have hρ0 : 0 < ρ' := lt_min r.rad hρ₁
  have hsub : ball z₀ ρ' ⊆ ball z₀ ρ := ball_subset_ball (min_le_left _ _)
  have e3 : ∀ z ∈ ball z₀ ρ', φ z ∈ D := fun z hz => e2 z (ball_subset_ball (min_le_right _ _) hz)
  -- the shorter piece
  have hηc : ContinuousAt (fun s : ℝ => X.η s.toNNReal) s₀ := (r.reg.cont.comp continuous_real_toNNReal).continuousAt
  have hκc : ContinuousAt κ' s₀ := r.cont.continuousAt (Icc_mem_nhds (by linarith [r.eps]) (by linarith [r.eps]))
  have e4 : ∀ᶠ s in 𝓝 s₀, X.η s.toNNReal ∈ ball z₀ ρ' ∧ κ' s ∈ Ioo q w :=
    (hηc.eventually (isOpen_ball.mem_nhds (mem_ball_self hρ0))).and (hκc.eventually (by rw [r.at_]; exact Ioo_mem_nhds ht₀.1 ht₀.2))
  obtain ⟨δ, hδ, e5⟩ := Metric.eventually_nhds_iff_ball.1 e4
  set ε' := min ε (δ / 2) with hε'
  have hε0 : 0 < ε' := lt_min r.eps (half_pos hδ)
  have hεε : ε' ≤ ε := min_le_left _ _
  have hεδ : ε' ≤ δ / 2 := min_le_right _ _
  have hI : Icc (s₀ - ε') (s₀ + ε') ⊆ Icc (s₀ - ε) (s₀ + ε) := Icc_subset_Icc (by linarith) (by linarith)
  have e6 : ∀ s ∈ Icc (s₀ - ε') (s₀ + ε'), X.η s.toNNReal ∈ ball z₀ ρ' ∧ κ' s ∈ Ioo q w := fun s hs =>
    e5 s (by rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  have hκI : MapsTo κ' (Icc (s₀ - ε') (s₀ + ε')) (Icc q w) := fun s hs => Ioo_subset_Icc_self (e6 s hs).2
  have hrun : ∀ s ∈ Icc (s₀ - ε') (s₀ + ε'), B.run (κ (κ' s)) = pt (F (φ (X.η s.toNNReal))) := fun s hs =>
    k4 _ (hκI hs) _ (e3 _ (e6 s hs).1) (r.run s (hI hs)).2
  -- the field
  have hpts : points (win (ball z₀ ρ')) = ball z₀ ρ' := isOpen_ball.interior_eq
  have hpts0 : points (win (ball z₀ ρ)) = ball z₀ ρ := isOpen_ball.interior_eq
  have hptsD : points (win D) = D := hD.interior_eq
  have hle : win (ball z₀ ρ') ≤ win (ball z₀ ρ) := by
    show points (win (ball z₀ ρ')) ⊆ points (win (ball z₀ ρ)); rw [hpts, hpts0]; exact hsub
  have hup : win (ball z₀ ρ) ≤ hWin := by
    show points (win (ball z₀ ρ)) ⊆ points hWin; rw [hpts0]; exact r.up
  have hDle : win D ≤ W₀ := by show points (win D) ⊆ points W₀; rw [hptsD]; exact hDW
  have hd' : DifferentiableOn ℂ φ (points (win (ball z₀ ρ'))) := by rw [hpts]; exact r.diff.mono hsub
  have hi' : InjOn φ (points (win (ball z₀ ρ'))) := by rw [hpts]; exact r.inj.mono hsub
  have ha' : ContinuousOn a (points (win (ball z₀ ρ'))) := by rw [hpts]; exact r.lift.1.mono hsub
  have hχa : ContinuousOn (fun z => -chi k * a z) (points (win (ball z₀ ρ'))) := continuousOn_const.mul ha'
  have hmD : MapsTo φ (points (win (ball z₀ ρ'))) (points (win D)) := by rw [hpts, hptsD]; exact e3
  have hmD' : MapsTo φ (ball z₀ ρ') D := e3
  have hdc : DifferentiableOn ℂ (F ∘ φ) (ball z₀ ρ') := hF.comp (r.diff.mono hsub) hmD'
  have hic : InjOn (F ∘ φ) (ball z₀ ρ') := hi.comp (r.inj.mono hsub) hmD'
  have key : coordField (win (ball z₀ ρ')) φ a (chi k) g₀ = coordField (win (ball z₀ ρ')) (F ∘ φ) (fun z => α (φ z) + a z) (chi k) g := by
    show pullAdd _ φ (fun z => -chi k * a z) g₀ = _
    rw [← N25_6Fin.pullAdd_restr hd' hi' hmD hDle hχa g₀, hg]
    refine (N4_6FieldCompose.pullAdd_comp (by rw [hptsD]; exact hF) (by rw [hptsD]; exact hi) (by rw [hptsD]; exact hm)
      (by rw [hptsD]; exact continuousOn_const.mul hα.1) hd' hi' hmD hχa g).trans ?_
    refine N21_2Fin.pullAdd_congr_window _ (fun z _ => rfl) fun z _ => ?_
    simp only []
    ring
  have hfld : restrictField (win (ball z₀ ρ')) h = shift (coordField (win (ball z₀ ρ')) (F ∘ φ) (fun z => α (φ z) + a z) (chi k) g) (θ * chi k) := by
    rw [← key, ← N21_2.restrictField_trans hle hup h, r.fld, N29_12Fin.restrict_shift hle]
    congr 1
    exact N21_2.restrictField_pullAdd hle (by rw [hpts0]; exact r.diff) (by rw [hpts0]; exact r.inj) (by rw [hpts0]; exact r.maps)
      (by rw [hpts0]; exact continuousOn_const.mul r.lift.1) g₀
  refine ⟨v, X, h, F ∘ φ, fun z => α (φ z) + a z, s₀, ρ', ε', κ ∘ κ',
    { ready := r.ready, reg := r.reg, rad := hρ0, eps := hε0, low := hεε.trans_lt r.low
      high := (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt r.high
      good := r.good.mono fun s hs hs' => hs ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
      up := hsub.trans r.up
      diff := hdc
      inj := hic
      maps := hm.comp hmD'
      lift := N14_1.lift_comp_on isOpen_ball hD hF (r.diff.mono hsub) hmD' hα ⟨r.lift.1.mono hsub, fun z hz => r.lift.2 z (hsub hz)⟩
      fld := hfld
      cont := k1.comp (r.cont.mono hI) hκI
      mono := fun s hs s' hs' hss => ?_
      mem := fun s hs => k3 (hκI hs)
      at_ := congrArg κ r.at_
      run := fun s hs => ⟨(e6 s hs).1, hrun s hs⟩ }⟩
  refine lt_of_le_of_ne (k2 (hκI hs) (hκI hs') (r.mono.monotoneOn (hI hs) (hI hs') hss.le)) fun e => ?_
  have h1 : pt (F (φ (X.η s.toNNReal))) = pt (F (φ (X.η s'.toNNReal))) := by rw [← hrun s hs, ← hrun s' hs']; exact congrArg B.run e
  have h2 := hic (e6 s hs).1 (e6 s' hs').1 (OnePoint.coe_injective h1)
  have hl : ∀ o ∈ Icc (s₀ - ε') (s₀ + ε'), ((o.toNNReal : ℝ≥0) : ℝ≥0∞) ≤ X.life := fun o ho =>
    ((ENNReal.ofReal_le_ofReal (hI ho).2).trans_lt r.high).le
  have h3 := r.reg.inj (hl s hs) (hl s' hs') h2
  have h4 : (0 : ℝ) ≤ s := by linarith [(hI hs).1, r.low]
  have h5 : (0 : ℝ) ≤ s' := by linarith [(hI hs').1, r.low]
  exact hss.ne ((Real.toNNReal_eq_toNNReal_iff h4 h5).1 h3)

/-- The identity has the lift `0`. -/
theorem lift_id (D : Set ℂ) : Lift D (fun z => z) fun _ => 0 := by
  refine ⟨continuousOn_const, fun z _ => ?_⟩
  have h : deriv (fun z : ℂ => z) z = 1 := deriv_id z
  rw [h]
  refine ⟨one_ne_zero, ?_⟩
  simp [cis]

/-- **A ride in a window is a ride in a smaller window** about the point of the curve. -/
theorem rides_mono (hr : Rides C k θ g₀ A t₀) (hW : W ≤ W₀) (hP : ∀ z, A.run t₀ = pt z → z ∈ points W) (ht : t₀ ∈ Ioo (0 : ℝ) 1) :
    Rides C k θ (restrictField W g₀) A t₀ := by
  have hw : win (points W) ≤ W := by show points (win (points W)) ⊆ points W; exact interior_subset
  have h2 : t₀ ∈ Ioo (t₀ / 2) ((t₀ + 1) / 2) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine rides_push (F := fun z => z) (α := fun _ => 0) (κ := fun v => v) hr W.isOpen hW differentiableOn_id (injOn_id _) (mapsTo_id _) (lift_id _) ?_ hP h2 continuousOn_id
    (fun _ _ _ _ h => h) (fun v hv => ⟨by linarith [hv.1, ht.1], by linarith [hv.2, ht.2]⟩) fun v _ z _ h => h
  show _ = pullAdd _ (fun z => z) (fun _ => -chi k * 0) (restrictField W g₀)
  rw [show (fun _ : ℂ => -chi k * (0 : ℝ)) = fun _ => 0 from funext fun _ => mul_zero _]
  exact ((N27_3Fin.pullAdd_self hw _).trans (N21_2.restrictField_trans hw hW g₀)).symm

end IGBlueprint.Lib.N72_8Fin.Goi
