import IGBlueprint.Lib.N79_1RulMovInn
import IGBlueprint.Lib.N79_1PosShoFld

/-!
# Step 1b of 79.1, `BankStep` and `EnterFirst`: the field of a disk in a half disc at the inner edge

`Site`: the half disc of radius `4 s` around the height `y` of the inner edge lies in the disk `D`, and `x₀` is the place of `y` in the chart of `D`.
`site_flat`: the common coordinate. `site_argument`: the argument of the chart there. `site_field`: the field of the disk, seen from `x₀`, is the field of
the edge.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1RulBnk

open IGBlueprint IGBlueprint.Lib IGBlueprint.AnnularCut N79_1Rul
open IGBlueprint.Lib.N6_3Nest (semiNest)
open IGBlueprint.Lib.N79_1PosSta
open IGBlueprint.Lib.N79_1PosSho (seen chord_move lift_move inv_seen)
open IGBlueprint.Lib.N79_1Pos (turn stripRead)
open IGBlueprint.Lib.N79_1Edge (halfBall)
open IGBlueprint.Lib.N79_1RulMov (dwin dwin_strip read_back disk_sub)

variable {I : AnnularCut} {p : PairParameters} {A : Curve} {second : Bool} {D : Chamber} {c ε s y x₀ : ℝ} {G : ℂ → ℂ} {α a : ℂ → ℝ}

/-- The half disc of radius `4 s` around the height `y` lies in `D`, and `x₀` is the place of `y`. -/
structure Site (D : Chamber) (s y x₀ : ℝ) : Prop where
  s0 : 0 < s
  root : D.chart (realPt x₀) = pt (y * Complex.I)
  inside : ∀ z ∈ halfDisk 4, pt (spin s y z) ∈ D.U
  leave : ∀ x : ℝ, |x| < 4 → D.leave ≠ pt (spin s y x)

theorem chart_disk (hD : D ∈ I.disks A second) : ChordChart D.chart (pt '' (pt ⁻¹' D.U)) D.enter D.leave := by
  have h : pt '' (pt ⁻¹' D.U) = D.U := image_preimage_eq_of_subset fun x hx => by
    obtain ⟨w, -, rfl⟩ := disk_sub hD hx; exact ⟨w, rfl⟩
  rw [h]; exact (chart_strip hD.2.1).1

theorem disk_pos (hD : D ∈ I.disks A second) {w : ℂ} (hw : w ∈ pt ⁻¹' D.U) : w ∈ I.openStrip := dwin_strip hD hw

theorem site_chart (hD : D ∈ I.disks A second) (hS : Site D s y x₀) :
    ChordChart (seen D.chart x₀) (pt '' (pt ⁻¹' D.U)) (pt (y * Complex.I)) D.leave := by
  have h := chord_move (chart_disk hD) x₀
  rwa [hS.root] at h

theorem site_flat (hD : D ∈ I.disks A second) (hS : Site D s y x₀) : ∃ G, Flat (seen D.chart x₀) s y G := by
  refine exists_flat (site_chart hD hS) hS.s0 (fun w hw => (disk_pos hD hw).1) hS.inside (fun x _ h => ?_) hS.leave
  have h1 := (disk_pos hD h).1
  rw [spin_re, Complex.ofReal_im, mul_zero] at h1
  exact lt_irrefl _ h1

/-- The argument of the chart in the common coordinate, from its limit at one place of the edge. -/
theorem fit_argument {f : SphereMap} {B : Set ℂ} {y' : Sph} (h : Flat f s y G) (hf : ChordChart f (pt '' B) (pt (y * Complex.I)) y') (hs : 0 < s)
    (hin : ∀ z ∈ halfDisk 4, spin s y z ∈ B) {A α : ℂ → ℝ} (hA : Lift H (localCoord f) A) {x₁ : ℝ} (hx : x₁ ∈ Ioo (-4 : ℝ) 4)
    (hA0 : Tendsto A (𝓝[H] ((G x₁).re : ℂ)) (𝓝 (-(π / 2)))) (hα : Lift (ball 0 4) G α) (hα0 : α x₁ = 0) :
    ∀ z ∈ halfDisk 4, A (G z) + α z = -(π / 2) := by
  have hGc : ContinuousOn G (ball 0 4) := h.diff.continuousOn
  have hsub : halfDisk 4 ⊆ ball 0 4 := inter_subset_right
  have m0 : (x₁ : ℂ) ∈ ball (0 : ℂ) 4 := by rw [mem_ball_zero_iff, Complex.norm_real]; exact abs_lt.2 hx
  have eG : (((G x₁).re : ℝ) : ℂ) = G x₁ := Complex.ext (by simp) (by simpa using (h.real x₁ hx).symm)
  rw [eG] at hA0
  have hc : ContinuousOn (fun z => A (G z) + α z) (halfDisk 4) :=
    (hA.1.comp (hGc.mono hsub) h.maps).add (hα.1.mono hsub)
  have hexp : ∀ z ∈ halfDisk 4, Complex.exp (((A (G z) + α z + π / 2 : ℝ) : ℂ) * Complex.I) = 1 := fun z hz => by
    have hH := h.maps hz
    have d1 := ((chart_diff hf).differentiableAt (QuantumZipper.isOpen_H.mem_nhds hH)).hasDerivAt
    have d2 := (h.diff.differentiableAt (isOpen_ball.mem_nhds (hsub hz))).hasDerivAt
    have d3 : HasDerivAt (localCoord f ∘ G) (-Complex.I * s) z := by
      refine (spin_deriv s y z).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_half4.mem_nhds hz] with u hu
      show localCoord f (G u) = _
      rw [h.eq u hu, (inv_spec hf (hin u hu)).2]
    have d4 := (d1.comp z d2).unique d3
    obtain ⟨n1, e1⟩ := hA.2 _ hH
    obtain ⟨n2, e2⟩ := hα.2 _ (hsub hz)
    have hn : ‖deriv (localCoord f) (G z)‖ * ‖deriv G z‖ = s := by
      rw [← norm_mul, d4, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
    have hcis : cis (A (G z)) * cis (α z) = -Complex.I := by
      have e3 : (s : ℂ) * (cis (A (G z)) * cis (α z)) = s * -Complex.I := by
        rw [mul_comm (s : ℂ) (-Complex.I), ← d4]
        conv_rhs => rw [e1, e2]
        rw [← hn]; push_cast; ring
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hs.ne') e3
    have e4 : ((A (G z) + α z + π / 2 : ℝ) : ℂ) * Complex.I = (A (G z) : ℂ) * Complex.I + (α z : ℂ) * Complex.I + (π / 2 : ℂ) * Complex.I := by
      push_cast; ring
    rw [e4, Complex.exp_add, Complex.exp_add, Complex.exp_pi_div_two_mul_I]
    have e6 : Complex.exp ((A (G z) : ℂ) * Complex.I) * Complex.exp ((α z : ℂ) * Complex.I) = -Complex.I := hcis
    rw [e6, neg_mul, Complex.I_mul_I, neg_neg]
  have hpre : IsPreconnected (halfDisk 4) := ((convex_halfSpace_im_gt 0).inter (convex_ball 0 4)).isPreconnected
  have hconst : ∀ z ∈ halfDisk 4, ∀ w ∈ halfDisk 4, A (G z) + α z = A (G w) + α w := fun z hz w hw => by
    have k := N78_Member.const_of_exp_eq_one isOpen_half4 hpre
      (φ := fun z => ((A (G z) + α z + π / 2 : ℝ) : ℂ) * Complex.I)
      ((Complex.continuous_ofReal.comp_continuousOn (hc.add continuousOn_const)).mul continuousOn_const) hexp hz hw
    have k' := Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero k)
    linarith
  intro z hz
  have hb := near_bot (x := (x₁ : ℂ)) (by simp)
  have hnear : ∀ᶠ u in 𝓝[H] (x₁ : ℂ), u ∈ halfDisk 4 := half4_near m0 ▸ self_mem_nhdsWithin
  have t1 : Tendsto G (𝓝[H] (x₁ : ℂ)) (𝓝[H] (G x₁)) :=
    tendsto_nhdsWithin_iff.2 ⟨(hGc.continuousAt (isOpen_ball.mem_nhds m0)).tendsto.mono_left nhdsWithin_le_nhds, hnear.mono h.maps⟩
  have t2 : Tendsto α (𝓝[H] (x₁ : ℂ)) (𝓝 0) := by
    have := (hα.1.continuousAt (isOpen_ball.mem_nhds m0)).tendsto.mono_left (nhdsWithin_le_nhds (s := H))
    rwa [hα0] at this
  have t3 := (hA0.comp t1).add t2
  rw [add_zero] at t3
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' (hnear.mono fun u hu => hconst z hz u hu)) t3

/-- The two readings of the field of the strip agree in a window of the strip which goes once around at most. -/
theorem window_field (hI : I.marked) (j : Bool) {V : Window} (hV : points V ⊆ I.openStrip) (hi : InjOn (E I) (points V)) (hs : 0 < s)
    (hε' : 2 * ε < min π I.modulus) (hin' : ∀ z ∈ halfDisk 2, spin s y z ∈ points V)
    (hD : ∀ z ∈ halfDisk 2, (s : ℂ) * z + ((-y : ℝ) : ℂ) ∈ points (halfBall (-c) ε)) (h : Fld I.window) :
    bandTo p s y (stripRead p I j V h) = edgeTo p j s y (I.edgeField p h c ε) := by
  have hm : 2 * ε < I.modulus := hε'.trans_le (min_le_right _ _)
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  have hang : ContinuousOn (fun w => -γ p*(I.diskLift w).im-chi p.q*I.diskTurn w) I.openStrip := fun w hw =>
    ((I.angle_of_harmonic p (turn_facts hI).2.1 (turn_facts hI).2.2.1) w hw).1.continuousAt.continuousWithinAt
  have hball : points (halfBall (-c) ε) ⊆ points (halfBall (-c) (2 * ε)) := fun z hz => by
    rw [mem_half] at hz ⊢
    exact ⟨by linarith [hz.1, norm_nonneg (z - ((-c : ℝ) : ℂ))], hz.2⟩
  have hEd := (map_facts hI).1
  have hcoe : points (halfDisc c ε) = points (halfBall (-c) ε) := by rw [halfDisc_eq]
  unfold bandTo edgeTo stripRead angularField edgeField
  rw [show localCoord (I.logPoint ∘ value) = E I from rfl, pull_shift (hEd.mono hV) hi ((maps_window hI).mono_left hV) (hang.mono hV),
    N4_6FieldCompose.pullAdd_comp (a := fun w => -γ p*(I.diskLift w).im-chi p.q*I.diskTurn w + turn p j) (hEd.mono hV) hi ((maps_window hI).mono_left hV)
      ((hang.mono hV).add continuousOn_const) (spin_diff _ _).differentiableOn (spin_inj hs.ne' _).injOn
      (by rw [middle_points]; exact hin') continuousOn_const,
    N4_6FieldCompose.pullAdd_comp (f := fun ζ => E I (-Complex.I*ζ))
      (a := fun ζ => -γ p*(I.diskLift (-Complex.I*ζ)).im-chi p.q*I.diskTurn (-Complex.I*ζ)+π*chi p.q/2)
      (g := fun z => (s : ℂ) * z + ((-y : ℝ) : ℂ)) (by rw [hcoe]; exact (edge_diff hI hm).mono hball) (by rw [hcoe]; exact (edge_inj hI hε').mono hball)
      (by rw [hcoe]; exact fun ζ hζ => maps_window hI (in_strip hm (hball hζ)))
      (by
        rw [hcoe]
        exact (hang.comp (by fun_prop) fun ζ hζ => in_strip hm (hball hζ)).add continuousOn_const)
      ((differentiable_id.const_mul _).add_const _).differentiableOn (fun a _ b _ h => mul_left_cancel₀ hs' (add_right_cancel h))
      (by rw [hcoe, middle_points]; exact hD) continuousOn_const]
  have e : ∀ z : ℂ, -Complex.I * ((s : ℂ) * z + ((-y : ℝ) : ℂ)) = spin s y z := fun z => by unfold spin; push_cast; ring
  refine pull_congr (fun z _ => ?_) (fun z _ => ?_) h
  · show E I (spin s y z) = E I (-Complex.I * ((s : ℂ) * z + ((-y : ℝ) : ℂ)))
    rw [e]
  · simp only [e]; ring

/-- **The field of the disk, seen from `x₀`, in the common coordinate.** -/
theorem site_field (hI : I.marked) (hD : D ∈ I.disks A second) (hi : InjOn (E I) (pt ⁻¹' D.U)) (hS : Site D s y x₀) (hG : Flat (seen D.chart x₀) s y G)
    (ha : Lift H (localCoord D.chart) a) (hα : Lift (ball 0 4) G α) (harg : ∀ z ∈ halfDisk 4, a (G z + x₀) + α z = -(π / 2)) (w : Word)
    (h : Fld I.window) :
    bandTo p s y (stripRead p I second (dwin hD) h) =
      (flatB w G α).localField (semiNest 1) p.q (N79Transfer.shift p.q x₀ 0 (readDisk p I second D a h)) := by
  have h24 : halfDisk 2 ⊆ halfDisk 4 := fun z hz => ⟨hz.1, ball_subset_ball (by norm_num) hz.2⟩
  have hc := chart_disk hD
  have hmaps : MapsTo (inv D.chart) (pt ⁻¹' D.U) H := fun w hw => (inv_spec hc hw).1
  have hGH : MapsTo G (points Dw) (points hWin) := by rw [middle_points]; exact fun z hz => hG.maps (h24 hz)
  have hGd : DifferentiableOn ℂ G (points Dw) := by rw [middle_points]; exact hG.diff.mono fun z hz => (h24 hz).2
  have hGi : InjOn G (points Dw) := by rw [middle_points]; exact hG.inj.mono fun z hz => (h24 hz).2
  have hαc : ContinuousOn (fun z => -chi p.q * α z) (points Dw) := by
    rw [middle_points]; exact continuousOn_const.mul (hα.1.mono fun z hz => (h24 hz).2)
  rw [← read_back hI hD hi ha h]
  show pullAdd Dw (spin s y) (fun _ => π * chi p.q / 2) (pullAdd (dwin hD) (inv D.chart) (fun w => chi p.q * a (inv D.chart w)) _) =
    pullAdd Dw G (fun z => -chi p.q * α z) (pullAdd hWin (fun z => z + (x₀ : ℂ)) (fun _ => 0 * chi p.q) _)
  rw [N4_6FieldCompose.pullAdd_comp (U := hWin) (V := dwin hD) (f := inv D.chart) (a := fun w => chi p.q * a (inv D.chart w)) (inv_diff hc) (inv_inj hc) hmaps
      (continuousOn_const.mul (ha.1.comp (inv_diff hc).continuousOn hmaps))
      (spin_diff _ _).differentiableOn (spin_inj hS.s0.ne' _).injOn (by rw [middle_points]; exact fun z hz => hS.inside z (h24 hz)) continuousOn_const,
    N4_6FieldCompose.pullAdd_comp (f := fun z => z + (x₀ : ℂ)) (g := G) (differentiable_id.add_const _).differentiableOn (add_left_injective _).injOn
      (N79Transfer.mapsTo_shift _) continuousOn_const hGd hGi hGH hαc]
  have key : ∀ z ∈ points Dw, inv D.chart (spin s y z) = G z + x₀ := fun z hz => by
    rw [middle_points] at hz
    rw [hG.eq z (h24 hz)]; exact inv_seen hc x₀ (hS.inside z (h24 hz))
  refine pull_congr (fun z hz => key z hz) (fun z hz => ?_) _
  have e := harg z (h24 (by rwa [middle_points] at hz))
  show chi p.q * a (inv D.chart (spin s y z)) + π * chi p.q / 2 = 0 * chi p.q + -chi p.q * α z
  rw [key z hz]
  have e' : a (G z + x₀) = -(π / 2) - α z := by linarith
  rw [e']; ring

end IGBlueprint.Lib.N79_1RulBnk
