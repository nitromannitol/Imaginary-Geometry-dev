import IGBlueprint.Lib.N72_8FinGmxSid
import IGBlueprint.Lib.N72_8FinGorTwG
import IGBlueprint.Lib.N72_8FinGorLkD

/-!
# Node 72.8, `GoMixed`: from the plane of the corner to the plane of the seen walk

`X` is at a corner, `Y` is seen as the walk `A'`, and both have the same past. `Cnr`: the map `ψ = φ'⁻¹ ∘ Φ` from the plane of the walk of the corner (corner at `-1`) to the plane of
`A'`. The line left of `-1` goes to free real points left of `y'`, the wall goes to the past of `A'`. `cnr_of`: it exists.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real ComplexConjugate

namespace IGBlueprint.Lib.N72_8Fin.Gmx

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_1Fin (seen seen_iff arc_run real_of real_mem H_sub)
open IGBlueprint.Lib.N59_2Fin (RH isOpen_uh)
open IGBlueprint.Lib.N62_8Fin (Sample)
open IGBlueprint.Lib.N72_5Fin (WalkTests passageField)
open IGBlueprint.Lib.N72_6Fin.Car (padd passage_eq proj_val padd_cont)
open IGBlueprint.Lib.N72_7Fin
open QuantumZipper (Hbar)

/-- **The passage field in the plane of the banks**, on a window on which the chart stays in a disc where the projection is one to one. -/
theorem pass_fld {p : ConeProfile} {x : DiskPair} {f : SphereMap} {a : ℂ → ℝ} {U : Region} {z δ : ℝ} {V W' : Window} {G : HField}
    (h3 : ∀ w ∈ H, f (pt w) = pt (localCoord f w)) (hd : DifferentiableOn ℂ (localCoord f) H) (hm : MapsTo (localCoord f) H H)
    (hi : InjOn (localCoord f) H) (hfU : ∀ w ∈ H, f (pt w) ∈ U) (hUi : InjOn coneProjection U) (ha : ContinuousOn a H)
    (hVH : V ≤ hWin) (sV : W' ≤ V) (hG : restrictField V G = restrictField V (passageField p x f a))
    (hφ : ∀ w ∈ points W', localCoord f w ∈ ball (z : ℂ) δ) (hδ : InjOn (localCoord coneProjection) (H ∩ ball (z : ℂ) δ)) :
    restrictField W' G = coordField W' (localCoord f) a (chi (dual p.K)) (base p x (win (H ∩ ball (z : ℂ) δ))) := by
  set W := win (H ∩ ball (z : ℂ) δ) with hW
  have pW : points W = H ∩ ball (z : ℂ) δ := N61_3Fin.pts isOpen_ball
  have hsub : W' ≤ hWin := sV.trans hVH
  have sW' : points W' ⊆ H := fun w hw => hsub hw
  have q2 : DifferentiableOn ℂ (localCoord (coneProjection ∘ f)) (points hWin) :=
    (((differentiableOn_const _).div hd fun y hy => h_ne (hm hy)).cexp).congr fun z hz => proj_val h3 hm hz
  have q3 : MapsTo (localCoord (coneProjection ∘ f)) (points hWin) (points dWin) := fun w hw => by
    rw [proj_val h3 hm hw]; exact cone_disk (hm hw)
  have q4 : InjOn (localCoord (coneProjection ∘ f)) (points hWin) := fun w hw w' hw' e => by
    rw [proj_val h3 hm hw, proj_val h3 hm hw'] at e
    refine hi hw hw' (OnePoint.coe_injective ((h3 w hw).symm.trans ((hUi (hfU w hw) (hfU w' hw') ?_).trans (h3 w' hw'))))
    rw [h3 w hw, h3 w' hw', N72_6Fin.cone_pt (h_ne (hm hw)), N72_6Fin.cone_pt (h_ne (hm hw')), e]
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
    rw [pW]; exact ⟨hm (sW' hw), hφ w hw⟩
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

/-- **The map from the plane of the corner** to the plane of a walk with the past `T` and the tip `y`. -/
structure Cnr (ψ : ℂ → ℂ) (α : ℂ → ℝ) (r : ℝ) (T : Set ℂ) (y : ℝ) : Prop where
  pos : 0 < r
  one : r ≤ 1
  cont : ContinuousOn ψ (ball (-1 : ℂ) r ∩ Hbar)
  diff : DifferentiableOn ℂ ψ (ball (-1 : ℂ) r ∩ H)
  inj : InjOn ψ (ball (-1 : ℂ) r ∩ H)
  up : ∀ w ∈ ball (-1 : ℂ) r, w ∈ H → ψ w ∈ H ∧ ψ w ∉ T
  lift : Lift (ball (-1 : ℂ) r ∩ H) ψ α
  neg : ∀ u : ℝ, (u : ℂ) ∈ ball (-1 : ℂ) r → u < -1 → (ψ u).im = 0 ∧ ψ u ∉ T ∧ (ψ u).re < 0 ∧ (ψ u).re < y ∧ Tendsto α (𝓝[H] (u : ℂ)) (𝓝 0)
  wall : ∀ u : ℝ, (u : ℂ) ∈ ball (-1 : ℂ) r → -1 ≤ u → ψ u ∈ T
  at_ : ψ (-1) = y

variable {C : Set Sample} {k θ : ℝ} {ht : ℝ → ℝ} {W : Window} {g : Fld W} {X Y : Curve} {σ : Side} {t v t₀ : ℝ}
  {A' : Curve} {b' : Steps} {G₂ : HField} {φ' : ℂ → ℂ} {a' : ℂ → ℝ} {o' y' ρ' ε' : ℝ} {κ' : ℝ → ℝ}

/-- A point goes to the half-plane, or to the line, only from there. -/
theorem _root_.IGBlueprint.Lib.N72_8Fin.Look.im_back (L : Look C k θ ht g Y σ v t₀ A' b' G₂ φ' a' o' y' ρ' ε' κ') {w : ℂ} (hw : w ∈ ball (y' : ℂ) ρ') :
    (φ' w ∈ H → w ∈ H) ∧ ((φ' w).im = 0 → w.im = 0) := by
  have low : w.im < 0 → (φ' w).im < 0 := fun h => by
    have h5 : 0 < (φ' (conj w)).im := (L.up _ (conj_ball hw) (show 0 < (conj w).im by rw [Complex.conj_im]; linarith)).1
    rw [L.cj _ hw, Complex.conj_im] at h5; linarith
  have mid : w.im = 0 → (φ' w).im = 0 := fun h => by
    have h5 := L.cj _ hw
    rw [Complex.conj_eq_iff_im.2 h] at h5
    exact Complex.conj_eq_iff_im.1 h5.symm
  constructor <;> intro h
  · have h' : 0 < (φ' w).im := h
    rcases lt_trichotomy w.im 0 with h1 | h1 | h1
    · linarith [low h1]
    · linarith [mid h1]
    · exact h1
  · rcases lt_trichotomy w.im 0 with h1 | h1 | h1
    · linarith [low h1]
    · exact h1
    · have h2 : 0 < (φ' w).im := (L.up w hw h1).1
      linarith

variable {p : ConeProfile} {S : WalkTests} {x : DiskPair} {h : ℝ} {Φ : SphereMap} {U : Region} {a : ℂ → ℝ} {G : HField}

/-- **The map from the plane of the corner exists.** -/
theorem cnr_of (hC : Corner p S x X t t₀ Φ U a h G) (hX : X.Simple) (hXh : halfChord X) (hY : Y.Simple) (ht1 : t ∈ Ioo (0 : ℝ) 1) (et : X.run t = realPt t₀)
    (h0 : t₀ < 0) (hm : X.part 0 t = Y.part 0 v) (L : Look C k θ ht g Y .left v t₀ A' b' G₂ φ' a' o' y' ρ' ε' κ') :
    ∃ ψ r, Cnr ψ (fun w => a (w + 1) - a' (ψ w)) r (seen stem0 A' o') y' ∧
      ∀ w ∈ ball (-1 : ℂ) r, w ∈ Hbar → ψ w ∈ ball (y' : ℂ) ρ' ∧ φ' (ψ w) = localCoord Φ (w + 1) := by
  have hF := corner_flat hC
  have hv1 := L.tt
  have hyρ : (y' : ℂ) ∈ ball (y' : ℂ) ρ' := mem_ball_self L.pos
  have hy0 : y' < 0 := by have := L.side; simp only [Side.sign] at this; linarith
  obtain ⟨ε, hε, hoff⟩ := corner_off hC hX hXh ht1 et
  have hXY : X.run '' Icc 0 t = Y.run '' Icc 0 v := by
    rw [← N47_3Fin.trace_part X le_rfl ht1.1.le ht1.2.le, hm, N47_3Fin.trace_part Y le_rfl hv1.1.le hv1.2.le]
  have eY : Y.run v = pt (φ' y') := by rw [← (arc_run hm).2, et, L.at_]; rfl
  -- a small disc in the plane of the walk
  have ko : κ' (o' - ε') < v := by rw [← L.mid]; exact L.incr L.ends.1 L.ends.2 (by linarith [L.tpos])
  have cφ : ContinuousAt φ' (y' : ℂ) := L.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds hyρ)
  have f1 : ∀ᶠ w in 𝓝 (y' : ℂ), pt w ∉ A'.run '' Icc 0 (o' - ε') := by
    have h1 : IsClosed (A'.run '' Icc 0 (o' - ε')) := (isCompact_Icc.image (N17_2Window.continuous_run A')).isClosed
    refine OnePoint.continuous_coe.continuousAt.eventually (h1.isOpen_compl.mem_nhds ?_)
    rintro ⟨s, hs, h3⟩
    have := L.simple ⟨hs.1, hs.2.trans (L.time L.ends.1).2.le⟩ ⟨L.oI.1.le, L.oI.2.le⟩ (h3.trans L.real.symm)
    linarith [hs.2, L.tpos]
  have f2 : ∀ᶠ w in 𝓝 (y' : ℂ), pt (φ' w) ∉ Y.run '' Icc 0 (κ' (o' - ε')) := by
    have h1 : IsClosed (Y.run '' Icc 0 (κ' (o' - ε'))) := (isCompact_Icc.image (N17_2Window.continuous_run Y)).isClosed
    refine (OnePoint.continuous_coe.continuousAt.comp cφ).eventually (h1.isOpen_compl.mem_nhds ?_)
    rintro ⟨s, hs, h3⟩
    have := hY ⟨hs.1, hs.2.trans (L.maps L.ends.1).2.le⟩ ⟨hv1.1.le, hv1.2.le⟩ (h3.trans eY.symm)
    linarith [hs.2]
  have f3 : ∀ᶠ w : ℂ in 𝓝 (y' : ℂ), w.re < 0 := Complex.continuous_re.continuousAt.eventually (gt_mem_nhds (by rw [Complex.ofReal_re]; exact hy0))
  have rR : ∀ w : ℝ, (w : ℂ) ∈ ball (y' : ℂ) ρ' → (φ' w).im = 0 := fun w hw => by rw [L.rl (Look.of_ball hw)]; exact Complex.ofReal_im _
  have d0 := deriv_pos_of L.pos ⟨L.diff, rR⟩ L.inj fun u w hu hw huw => L.mono (Look.of_ball hu) (Look.of_ball hw) huw
  have f4 : ∀ᶠ w in 𝓝 (y' : ℂ), 0 < (deriv φ' w).re :=
    (Complex.continuous_re.continuousAt.comp (((L.diff.deriv isOpen_ball).continuousOn).continuousAt (isOpen_ball.mem_nhds hyρ))).eventually (lt_mem_nhds d0)
  obtain ⟨ρ₂, hρ₂, all⟩ := Metric.eventually_nhds_iff_ball.1 ((f1.and f2).and ((f3.and f4).and (isOpen_ball.mem_nhds hyρ)))
  set B := ball (y' : ℂ) ρ₂ with hB
  have hyB : (y' : ℂ) ∈ B := mem_ball_self hρ₂
  have sB : B ⊆ ball (y' : ℂ) ρ' := fun w hw => (all w hw).2.2
  have fl := lift_flat hρ₂ ⟨L.diff.mono sB, fun w hw => rR w (sB hw)⟩ (fun w hw => (all w hw).2.1.2)
    ⟨L.lift.1.mono (inter_subset_inter_left _ sB), fun w hw => L.lift.2 w ⟨sB hw.1, hw.2⟩⟩ L.flat
  -- the inverse
  have hN : IsOpen (φ' '' B) := N24_3Fin.isOpen_image isOpen_ball (L.diff.mono sB) (L.inj.mono sB)
  set j := Function.invFunOn φ' B with hj
  have j1 : ∀ w ∈ φ' '' B, j w ∈ B ∧ φ' (j w) = w := fun w hw => ⟨Function.invFunOn_mem hw, Function.invFunOn_eq hw⟩
  have jd : DifferentiableOn ℂ j (φ' '' B) := N11_1FinGeo.inv_diff isOpen_ball (L.diff.mono sB) (L.inj.mono sB)
  set F₁ : ℂ → ℂ := fun w => localCoord Φ (w + 1) with hF₁
  have bar1 : ∀ {w : ℂ}, w ∈ Hbar → w + 1 ∈ Hbar := fun {w} hw => by
    show (0 : ℝ) ≤ (w + 1).im; rw [Complex.add_im, Complex.one_im, add_zero]; exact hw
  have Fc : ContinuousOn F₁ Hbar := hF.cont.comp (by fun_prop) fun w hw => bar1 hw
  have m1 : (-1 : ℂ) ∈ Hbar := by show (0 : ℝ) ≤ (-1 : ℂ).im; simp
  have F0 : F₁ (-1) = φ' y' := by
    show localCoord Φ (-1 + 1) = _
    rw [neg_add_cancel, L.at_]; show value (Φ (pt 0)) = _
    have := hC.at_zero; unfold realPt at this; rw [Complex.ofReal_zero] at this; rw [this]; rfl
  obtain ⟨r₁, hr₁, h1⟩ := Metric.mem_nhdsWithin_iff.1 ((Fc _ m1).eventually (hN.mem_nhds (by rw [F0]; exact mem_image_of_mem _ hyB)))
  set r := min r₁ (min ε 1) with hr
  have hr0 : 0 < r := lt_min hr₁ (lt_min hε one_pos)
  have rε : r ≤ ε := (min_le_right _ _).trans (min_le_left _ _)
  have r1 : r ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  set ψ : ℂ → ℂ := fun w => j (F₁ w) with hψ
  have inN : ∀ w ∈ ball (-1 : ℂ) r, w ∈ Hbar → F₁ w ∈ φ' '' B := fun w hw hb => h1 ⟨ball_subset_ball (min_le_left _ _) hw, hb⟩
  have val : ∀ w ∈ ball (-1 : ℂ) r, w ∈ Hbar → ψ w ∈ B ∧ φ' (ψ w) = F₁ w := fun w hw hb => j1 _ (inN w hw hb)
  have sh : ∀ {w : ℂ}, w ∈ ball (-1 : ℂ) r → w + 1 ∈ ball (0 : ℂ) ε := fun {w} hw => by
    rw [mem_ball, dist_eq_norm, sub_neg_eq_add] at hw; rw [mem_ball_zero_iff]; exact hw.trans_le rε
  -- off the past
  have off : ∀ w ∈ ball (-1 : ℂ) r, w + 1 ∈ lid ε → w ∈ Hbar → ψ w ∉ seen stem0 A' o' := fun w hw hl hb hs => by
    obtain ⟨n1, n2⟩ := val w hw hb
    obtain ⟨⟨g1, -⟩, ⟨g3, -⟩, -⟩ := all _ n1
    rcases (seen_iff L.oI.1.le L.oI.2.le).1 hs with h2 | ⟨s, hs, h2⟩
    · rw [stem_zero h2] at g3; simp at g3
    · have s1 : o' - ε' < s := by
        by_contra hn; exact g1 ⟨s, ⟨hs.1, not_lt.1 hn⟩, h2⟩
      have ms : s ∈ Icc (o' - ε') (o' + ε') := ⟨s1.le, hs.2.trans L.ends.2.2⟩
      have h3 := (L.push ms h2).2
      have h4 : Y.run (κ' s) ∈ X.run '' Icc 0 t := by
        rw [hXY]; exact mem_image_of_mem _ ⟨(L.maps ms).1.le, by rw [← L.mid]; exact L.incr.monotoneOn ms L.ends.2 hs.2⟩
      obtain ⟨u, hu, h5⟩ := h4
      refine hoff _ hl u hu ?_
      rw [h5, h3, n2]; rfl
  have hUp : ∀ w ∈ ball (-1 : ℂ) r, w ∈ H → ψ w ∈ H := fun w hw hH => by
    obtain ⟨n1, n2⟩ := val w hw (H_sub hH)
    exact (L.im_back (sB n1)).1 (by rw [n2]; exact hF.up (up_one hH))
  have hdF : DifferentiableOn ℂ F₁ H := hF.hol.comp (by fun_prop) fun w hw => up_one hw
  have hd : DifferentiableOn ℂ ψ (ball (-1 : ℂ) r ∩ H) := jd.comp (hdF.mono inter_subset_right) fun w hw => inN w hw.1 (H_sub hw.2)
  have lF : Lift H F₁ (fun w => a (w + 1)) := by
    have := shift_lift hC
    rwa [show localCoord (Φ ∘ tr1) = F₁ from funext shift_coord] at this
  have lmaps : MapsTo ψ (ball (-1 : ℂ) r ∩ H) (ball (y' : ℂ) ρ' ∩ H) := fun w hw => ⟨sB (val w hw.1 (H_sub hw.2)).1, hUp w hw.1 hw.2⟩
  have oH : IsOpen (ball (-1 : ℂ) r ∩ H) := isOpen_ball.inter isOpen_uh
  refine ⟨ψ, r, ⟨hr0, r1, ?_, hd, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun w hw hb => ⟨sB (val w hw hb).1, (val w hw hb).2⟩⟩
  · exact jd.continuousOn.comp (Fc.mono inter_subset_right) fun w hw => inN w hw.1 hw.2
  · intro w hw w' hw' e
    have e1 : F₁ w = F₁ w' := by rw [← (val w hw.1 (H_sub hw.2)).2, ← (val w' hw'.1 (H_sub hw'.2)).2]; exact congrArg φ' e
    exact add_right_cancel (hF.inj (bar1 (H_sub hw.2)) (bar1 (H_sub hw'.2)) e1)
  · exact fun w hw hH => ⟨hUp w hw hH, off w hw ⟨sh hw, Or.inl (up_one hH)⟩ (H_sub hH)⟩
  · refine ⟨(lF.1.mono inter_subset_right).sub (L.lift.1.comp hd.continuousOn lmaps), fun w hw => ?_⟩
    have e1 : φ' ∘ ψ =ᶠ[𝓝 w] F₁ := by filter_upwards [oH.mem_nhds hw] with u hu using (val u hu.1 (H_sub hu.2)).2
    have e2 : deriv F₁ w = deriv φ' (ψ w) * deriv ψ w := by
      rw [← e1.deriv_eq]
      exact deriv_comp w (L.diff.differentiableAt (isOpen_ball.mem_nhds (lmaps hw).1)) (hd.differentiableAt (oH.mem_nhds hw))
    have a2 := L.lift.2 _ (lmaps hw)
    have a3 := N27_1Fin.argOf_div' (lF.2 w hw.2) a2
    rwa [e2, mul_div_cancel_left₀ _ a2.1] at a3
  · intro u hu hu1
    obtain ⟨n1, n2⟩ := val u hu (real_mem u)
    have hu2 : u + 1 < 0 := by linarith
    have eu : (u : ℂ) + 1 = ((u + 1 : ℝ) : ℂ) := by push_cast; ring
    have n3 : (F₁ u).im = 0 := by show (localCoord Φ ((u : ℂ) + 1)).im = 0; rw [eu]; exact hF.real _ hu2.le
    have n4 : (ψ u).im = 0 := (L.im_back (sB n1)).2 (by rw [n2]; exact n3)
    have n5 := real_of n4
    refine ⟨n4, off u hu ⟨sh hu, Or.inr ⟨by rw [eu, Complex.ofReal_im], by rw [eu, Complex.ofReal_re]; exact hu2⟩⟩ (real_mem u), (all _ n1).2.1.1, ?_, ?_⟩
    · by_contra hn
      have n6 := L.mono.monotoneOn L.my (Look.of_ball (by rw [← n5]; exact sB n1)) (not_lt.1 hn)
      rw [← n5, n2, ← F0] at n6
      have n7 := corner_mono hC (show u + 1 ∈ Iic 0 from hu2.le) (show (0 : ℝ) ∈ Iic 0 from le_refl (0 : ℝ)) hu2
      dsimp only at n7
      have n8 : F₁ (-1) = localCoord Φ ((0 : ℝ) : ℂ) := by show localCoord Φ (-1 + 1) = _; rw [neg_add_cancel, Complex.ofReal_zero]
      rw [n8, show F₁ u = localCoord Φ ((u + 1 : ℝ) : ℂ) from congrArg (localCoord Φ) eu] at n6
      linarith
    · have q1 : Tendsto (fun w : ℂ => a (w + 1)) (𝓝[H] (u : ℂ)) (𝓝 0) := by
        refine (hF.flat _ hu2).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
        · rw [← eu]; exact ((continuous_id.add continuous_const).tendsto (u : ℂ)).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with w hw using up_one hw
      have q2 : ∀ᶠ w in 𝓝[H] (u : ℂ), w ∈ ball (-1 : ℂ) r ∩ H := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ball.mem_nhds hu)] with w hw hw' using ⟨hw', hw⟩
      have q3 : Tendsto ψ (𝓝[H] (u : ℂ)) (𝓝[H] ((ψ u).re : ℂ)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, q2.mono fun w hw => hUp w hw.1 hw.2⟩
        rw [← n5]
        have q4 : ContinuousWithinAt ψ (ball (-1 : ℂ) r ∩ Hbar) u :=
          (jd.continuousOn.comp (Fc.mono inter_subset_right) fun w hw => inN w hw.1 hw.2) u ⟨hu, real_mem u⟩
        exact q4.tendsto.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.2 (q2.mono fun w hw => ⟨hw.1, H_sub hw.2⟩)))
      have := q1.sub ((fl _ (by rw [← n5]; exact n1)).comp q3)
      rwa [sub_zero] at this
  · intro u hu hu1
    obtain ⟨n1, n2⟩ := val u hu (real_mem u)
    obtain ⟨l, hl, hd⟩ := hC.down
    have hu2 : u + 1 ∈ Icc (0 : ℝ) 1 := by
      have : |u + 1| < r := by
        rw [mem_ball, dist_eq_norm, sub_neg_eq_add, show (u : ℂ) + 1 = ((u + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs] at hu; exact hu
      exact ⟨by linarith, by linarith [(abs_lt.1 this).2]⟩
    have h4 : (linePiece 1 0).trace ⊆ closure half := by
      rw [N62_7Fin.Slit.line_trace]; rintro _ ⟨y, -, rfl⟩; exact cl_pt (real_mem y)
    have h5 : Φ (realPt (u + 1)) ∈ X.run '' Icc 0 t := by
      have h6 : Φ (realPt (u + 1)) ∈ ((linePiece 1 0).map Φ).trace := by
        rw [N67_1Fin.trace_map' (hC.cont.mono h4), N62_7Fin.Slit.line_trace, uIcc_of_ge zero_le_one]
        exact mem_image_of_mem _ (mem_image_of_mem _ hu2)
      rw [hd, N15_1.trace_part X hl.1.le hl.2.le ht1.2.le] at h6
      exact image_mono (Icc_subset_Icc hl.1.le le_rfl) h6
    have h7 : Φ (realPt (u + 1)) = pt (F₁ u) := by
      have := hC.fin_pt (real_mem (u + 1))
      rw [show realPt (u + 1) = pt ((u + 1 : ℝ) : ℂ) from rfl, this]
      show _ = pt (localCoord Φ ((u : ℂ) + 1)); push_cast; rfl
    rw [hXY, h7] at h5
    obtain ⟨m, hm, h8⟩ := h5
    have h9 : κ' (o' - ε') ≤ m := by
      by_contra hn; exact (all _ n1).1.2 ⟨m, ⟨hm.1, (not_le.1 hn).le⟩, by rw [n2]; exact h8⟩
    obtain ⟨s, hs, rfl⟩ := L.find L.ends.1 L.ends.2 L.ends.2.1 (p := m) ⟨h9, by rw [L.mid]; exact hm.2⟩
    exact (seen_iff L.oI.1.le L.oI.2.le).2 (Or.inr ⟨s, ⟨(L.time L.ends.1).1.le.trans hs.1, hs.2⟩, L.pull ⟨hs.1, hs.2.trans L.ends.2.2⟩ (sB n1) (by rw [n2]; exact h8)⟩)
  · obtain ⟨n1, n2⟩ := val (-1) (mem_ball_self hr0) m1
    exact L.inj (sB n1) hyρ (n2.trans F0)

end IGBlueprint.Lib.N72_8Fin.Gmx
