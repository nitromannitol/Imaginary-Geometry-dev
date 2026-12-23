import IGBlueprint.Lib.N72_8FinGorCrnE
import IGBlueprint.Lib.N72_8FinGorLkD

/-!
# Node 72.8, `GoCorner`: the fields in the planes of two corners

`fld_in`: the field of a walk is the field of the plane of the banks, in the chart (`look_fld` without an extension of the chart). `tw_fld`: the field of the second edge walk is the
field of the first in the map between the planes, if the fields of the banks agree near the corner.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real ComplexConjugate

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_5Fin (passageField)
open IGBlueprint.Lib.N46_3Fin (dpts)
open IGBlueprint.Lib.N61_3Fin (pts win_sub)
open IGBlueprint.Lib.N72_6Fin.Car (padd passage_eq proj_val turn_neg padd_cont)
open IGBlueprint.Lib.N72_6Fin (cone_pt)

/-- **The field of the walk in its chart.** -/
theorem fld_in {p : ConeProfile} {x : DiskPair} {f : SphereMap} {a : ℂ → ℝ} {U : Region} {y ρ z δ : ℝ} {V : Window} {G : HField}
    (h3 : ∀ w ∈ H, f (pt w) = pt (localCoord f w)) (hd : DifferentiableOn ℂ (localCoord f) H) (hm : MapsTo (localCoord f) H H)
    (hi : InjOn (localCoord f) H) (hfU : ∀ w ∈ H, f (pt w) ∈ U) (hUi : InjOn coneProjection U) (ha : ContinuousOn a H)
    (hVH : V ≤ hWin) (hV : H ∩ ball (y : ℂ) ρ ⊆ points V) (hG : restrictField V G = restrictField V (passageField p x f a))
    (hφ : ∀ w ∈ ball (y : ℂ) ρ, w ∈ H → localCoord f w ∈ ball (z : ℂ) δ) (hδ : InjOn (localCoord coneProjection) (H ∩ ball (z : ℂ) δ)) :
    restrictField (win (H ∩ ball (y : ℂ) ρ)) G =
      coordField (win (H ∩ ball (y : ℂ) ρ)) (localCoord f) a (chi (dual p.K)) (base p x (win (H ∩ ball (z : ℂ) δ))) := by
  set W' := win (H ∩ ball (y : ℂ) ρ) with hW'
  set W := win (H ∩ ball (z : ℂ) δ) with hW
  have pW' : points W' = H ∩ ball (y : ℂ) ρ := pts isOpen_ball
  have pW : points W = H ∩ ball (z : ℂ) δ := pts isOpen_ball
  have sW' : points W' ⊆ H := by rw [pW']; exact inter_subset_left
  have sV : W' ≤ V := fun w hw => by
    have h1 : w ∈ points W' := hw
    rw [pW'] at h1; exact hV h1
  have q2 : DifferentiableOn ℂ (localCoord (coneProjection ∘ f)) (points hWin) :=
    (((differentiableOn_const _).div hd fun y hy => h_ne (hm hy)).cexp).congr fun z hz => proj_val h3 hm hz
  have q3 : MapsTo (localCoord (coneProjection ∘ f)) (points hWin) (points dWin) := fun w hw => by
    rw [proj_val h3 hm hw]; exact cone_disk (hm hw)
  have q4 : InjOn (localCoord (coneProjection ∘ f)) (points hWin) := fun w hw w' hw' e => by
    rw [proj_val h3 hm hw, proj_val h3 hm hw'] at e
    refine hi hw hw' (OnePoint.coe_injective ((h3 w hw).symm.trans ((hUi (hfU w hw) (hfU w' hw') ?_).trans (h3 w' hw'))))
    rw [h3 w hw, h3 w' hw', cone_pt (h_ne (hm hw)), cone_pt (h_ne (hm hw')), e]
  have hsub : W' ≤ hWin := win_sub isOpen_ball
  have e1 : restrictField W' G = pullAdd W' (localCoord (coneProjection ∘ f)) (padd p f a) (-x.2) := by
    rw [← N21_2.restrictField_trans sV hVH, hG, N21_2.restrictField_trans sV hVH, passage_eq]
    exact N21_2.restrictField_pullAdd hsub q2 q4 q3 (padd_cont hd hm ha) _
  have c1 : ∀ w ∈ H, DifferentiableAt ℂ coverTurn w := fun w hw => (differentiableAt_const _).div differentiableAt_id (h_ne hw)
  have c2 : DifferentiableOn ℂ (localCoord coneProjection) (points W) := by
    rw [pW]
    exact DifferentiableOn.congr (fun w hw => (c1 w hw.1).cexp.differentiableWithinAt) fun w hw => cone_loc hw.1
  have c3 : MapsTo (localCoord coneProjection) (points W) (points dWin) := fun w hw => by
    rw [pW] at hw; rw [cone_loc hw.1]; exact cone_disk hw.1
  have c4 : ContinuousOn (fun z : ℂ => period (dual p.K) / 2 - chi (dual p.K) * (π / 2 - 2 * z.arg + (coverTurn z).im) - p.circular.strength p.K * (coverTurn z).im
      + p.b * (coverTurn z).re) (points W) := by
    have d1 : ContinuousOn coverTurn (points W) := fun w hw => (c1 w (by rw [pW] at hw; exact hw.1)).continuousAt.continuousWithinAt
    have d2 : ContinuousOn (fun z : ℂ => z.arg) (points W) := N57_2Fin.arg_contH.mono (by rw [pW]; exact inter_subset_left)
    exact ((continuousOn_const.sub (continuousOn_const.mul ((continuousOn_const.sub (continuousOn_const.mul d2)).add (Complex.continuous_im.comp_continuousOn d1)))).sub
      (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn d1))).add (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn d1))
  have mφ : MapsTo (localCoord f) (points W') (points W) := fun w hw => by
    rw [pW' ] at hw; rw [pW]; exact ⟨hm hw.1, hφ w hw.2 hw.1⟩
  rw [e1]
  show _ = pullAdd W' (localCoord f) (fun z => -chi (dual p.K) * a z) (pullAdd W (localCoord coneProjection) _ (-x.2))
  have c5 : ContinuousOn (fun w => -chi (dual p.K) * a w) (points W') := continuousOn_const.mul (ha.mono sW')
  rw [N4_6FieldCompose.pullAdd_comp c2 (by rw [pW]; exact hδ) c3 c4 (hd.mono sW') (hi.mono sW') mφ c5]
  refine N21_2Fin.pullAdd_congr_window _ (fun w hw => ?_) fun w hw => ?_
  · show _ = localCoord coneProjection (localCoord f w)
    rw [proj_val h3 hm (sW' hw), cone_loc (hm (sW' hw))]
  · unfold padd
    dsimp only
    ring

variable {C : Set N62_8Fin.Sample} {p : ConeProfile} {x : DiskPair} {X : Curve} {t t₀ h : ℝ} {f : SphereMap} {a : ℂ → ℝ} {A : Curve} {G : HField} {l v₀ w r : ℝ}
  {y : DiskPair} {Y : Curve} {v h' : ℝ} {f' : SphereMap} {a' : ℂ → ℝ} {A' : Curve} {G' : HField} {l' v₁ w' r' : ℝ}

namespace Edge

/-- The field of an edge walk near the corner. -/
theorem fld_corner (E : Edge C p x X t t₀ h f a A G l v₀ w r) {ρ δ : ℝ} (hρ : ρ ≤ 2) (hφ : ∀ w ∈ ball ((-1 : ℝ) : ℂ) ρ, w ∈ H → localCoord f w ∈ ball (t₀ : ℂ) δ)
    (hδ : InjOn (localCoord coneProjection) (H ∩ ball (t₀ : ℂ) δ)) : restrictField (win (H ∩ ball ((-1 : ℝ) : ℂ) ρ)) G =
      coordField (win (H ∩ ball ((-1 : ℝ) : ℂ) ρ)) (localCoord f) a (chi (dual p.K)) (base p x (win (H ∩ ball (t₀ : ℂ) δ))) :=
  fld_in (U := f '' half) (fun w hw => E.fin_pt (le_of_lt hw)) E.diff (fun w hw => E.maps hw) (E.lc_inj.mono fun z (hz : 0 < z.im) => hz.le) (fun w hw => ⟨pt w, ⟨w, hw, rfl⟩, rfl⟩) E.cone
    E.lift.1 N72_7Fin.wall_le (fun w hw => ⟨by have := ball_subset_ball hρ hw.2; simpa using this, hw.1⟩) E.fld hφ hδ

/-- **The two fields.** -/
theorem tw_fld (E : Edge C p x X t t₀ h f a A G l v₀ w r) (E' : Edge C p y Y v t₀ h' f' a' A' G' l' v₁ w' r') {η δ ρ : ℝ} (hη : η ≤ 2) (hρ : ρ ≤ η) {φ : ℂ → ℂ}
    (hφ : ∀ w ∈ ball ((-1 : ℝ) : ℂ) η, w ∈ H → localCoord f w ∈ ball (t₀ : ℂ) δ) (hδ : InjOn (localCoord coneProjection) (H ∩ ball (t₀ : ℂ) δ))
    (hB : base p x (win (H ∩ ball (t₀ : ℂ) δ)) = base p y (win (H ∩ ball (t₀ : ℂ) δ)))
    (e : Ext (lft (tw f f')) (fun z => a' z - a (tw f f' z)) (-1) ρ φ 0) (key : ∀ z ∈ ball ((-1 : ℝ) : ℂ) ρ, 0 ≤ z.im → TwAt f f' η z) :
    restrictField (win (H ∩ ball ((-1 : ℝ) : ℂ) ρ)) G' = coordField (win (H ∩ ball ((-1 : ℝ) : ℂ) ρ)) φ (fun z => a' z - a (tw f f' z)) (chi (dual p.K))
      (restrictField (win (H ∩ ball ((-1 : ℝ) : ℂ) η)) G) := by
  have p1 : points (win (H ∩ ball ((-1 : ℝ) : ℂ) η)) = H ∩ ball ((-1 : ℝ) : ℂ) η := pts isOpen_ball
  have p2 : points (win (H ∩ ball ((-1 : ℝ) : ℂ) ρ)) = H ∩ ball ((-1 : ℝ) : ℂ) ρ := pts isOpen_ball
  have p3 : points (win (H ∩ ball (t₀ : ℂ) δ)) = H ∩ ball (t₀ : ℂ) δ := pts isOpen_ball
  have eφ : ∀ z ∈ H ∩ ball ((-1 : ℝ) : ℂ) ρ, φ z = tw f f' z := fun z hz => e.eq z hz.2 (le_of_lt hz.1)
  have ek : ∀ z ∈ H ∩ ball ((-1 : ℝ) : ℂ) ρ, localCoord f (tw f f' z) = localCoord f' z := fun z hz => congrArg value (key z hz.2 (le_of_lt hz.1)).eq
  have em : ∀ z ∈ H ∩ ball ((-1 : ℝ) : ℂ) ρ, φ z ∈ H ∩ ball ((-1 : ℝ) : ℂ) η := fun z hz => by
    rw [eφ z hz]; exact ⟨(key z hz.2 (le_of_lt hz.1)).up hz.1, (key z hz.2 (le_of_lt hz.1)).near⟩
  rw [E.fld_corner hη hφ hδ, E'.fld_corner (hρ.trans hη) (fun z hz hzH => by
    rw [← ek z ⟨hzH, hz⟩, ← eφ z ⟨hzH, hz⟩]; exact hφ _ (em z ⟨hzH, hz⟩).2 (em z ⟨hzH, hz⟩).1) hδ, ← hB]
  unfold coordField
  have i2 : H ∩ ball ((-1 : ℝ) : ℂ) ρ ⊆ ball ((-1 : ℝ) : ℂ) ρ := inter_subset_right
  have c1 : ContinuousOn (fun z => -chi (dual p.K) * a z) (points (win (H ∩ ball ((-1 : ℝ) : ℂ) η))) :=
    continuousOn_const.mul (E.lift.1.mono (by rw [p1]; exact inter_subset_left))
  have c2 : ContinuousOn (fun z => -chi (dual p.K) * (fun z => a' z - a (tw f f' z)) z) (points (win (H ∩ ball ((-1 : ℝ) : ℂ) ρ))) :=
    continuousOn_const.mul (e.lift.1.mono (by rw [p2]; exact fun z hz => ⟨hz.2, hz.1⟩))
  rw [N4_6FieldCompose.pullAdd_comp (E.diff.mono (by rw [p1]; exact inter_subset_left)) (E.lc_inj.mono (by rw [p1]; exact fun z hz => le_of_lt (show (0 : ℝ) < z.im from hz.1)))
    (fun z hz => by rw [p1] at hz; rw [p3]; exact ⟨E.maps hz.1, hφ z hz.2 hz.1⟩) c1
    (e.diff.mono (by rw [p2]; exact i2)) (e.inj.mono (by rw [p2]; exact i2)) (fun z hz => by rw [p2] at hz; rw [p1]; exact em z hz) c2]
  refine N21_2Fin.pullAdd_congr_window _ (fun z hz => ?_) fun z hz => ?_ <;> rw [p2] at hz
  · show _ = localCoord f (φ z)
    rw [eφ z hz, ek z hz]
  · dsimp only
    rw [eφ z hz]; ring

end Edge

end IGBlueprint.Lib.N72_8Fin
