import IGBlueprint.Lib.GaLines79
import IGBlueprint.Lib.N79_1RayMember

/-!
# `follows_edge` of node 79.1: the ray of the disk and the ray of the strip, the fields

`strip_side`, `disk_side`: the two fields which the rays of `TransportStep` read are pullbacks of one field of the disk, moved to the starting point.
Taken from the proof of `GaLines79.ray_transport`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric LQGMetric InteractingSLE.GFF
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fed

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_2 IGBlueprint.Lib.N21_3

/-- The affine chart of a disc. -/
theorem aff_disc : ∀ (a : ℂ) (r : ℝ), 0 < r → BijOn (fun w => a + (r : ℂ) * w) IGBlueprint.D (ball a r) := by
  intro a r hr
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hn : ∀ w : ℂ, ‖(r : ℂ) * w‖ = r * ‖w‖ := fun w => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  refine ⟨fun w hw => ?_, fun u _ v _ e => mul_left_cancel₀ hr' (add_left_cancel e), fun y hy => ?_⟩
  · have h4 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hn]
    exact mul_lt_of_lt_one_right hr h4
  · have h4 : (r : ℂ) * ((y - a) / r) = y - a := mul_div_cancel₀ _ hr'
    refine ⟨(y - a) / r, mem_ball_zero_iff.2 ?_, by simp [h4]⟩
    have h5 := hn ((y - a) / r)
    rw [h4, ← dist_eq_norm] at h5
    have h6 := mem_ball.1 hy
    rw [h5] at h6
    exact (mul_lt_iff_lt_one_right hr).1 h6

/-- **The field of the strip**, moved to `z`, is the field of the disk read in the coordinate of `g`. -/
theorem strip_side {p : PairParameters} {I : AnnularCut} (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I) {x' : ℝ}
    (hx : x' ∈ Ioo 0 I.modulus) {c z w0 : ℂ} {η ε s : ℝ} (h2r : η < ε) (hBS : ball c ε ⊆ strip I.modulus)
    (hLiB : InjOn (fun w => value (I.logPoint w)) (ball c ε)) (hLC : MapsTo (fun w => value (I.logPoint w)) (ball c ε) (points (collar I x')))
    (hs' : s = (refWord p I).strength p.q) {g : ℂ → ℂ} (hg : g = fun u => stubMap I (u + z) - w0) {a B : ℂ → ℝ} {τ : ℂ → ℂ}
    (ha : a = fun u => refTurn I (u + z)) (hτ : τ = fun u => u + w0) (hac0 : ContinuousOn a (ball (c - z) ε)) {E : Window}
    (hBc : ContinuousOn B (points E)) (hBg : ∀ u ∈ ball (c - z) ε, B (g u) = s * refArg I (u + z)) (hgd : DifferentiableOn ℂ g (ball (c - z) ε))
    (hgi : InjOn g (ball (c - z) ε)) (hpE : points E = g '' ball (c - z) η) (hτm : MapsTo τ (points E) (points dWin)) {φ : DiskField}
    {h : Fld I.window} (hh : restrictField (collar I x') h = toCollar p I x' φ) :
    moveField (around (win (ball c η)) z) z (AnnularCut.pathAngle p false * chi p.q)
      (I.angularField p h (win (ball c η))) = coordField (around (win (ball c η)) z) g a (chi p.q) (pullAdd E τ B φ) := by
  have hadd : ∀ (a b u : ℂ) (r : ℝ), u ∈ ball (a - b) r ↔ u + b ∈ ball a r := by
    intro a b u r
    rw [mem_ball, mem_ball, dist_eq_norm, dist_eq_norm, sub_sub_eq_add_sub]
  obtain ⟨hLd, hLpt, hLinj⟩ := cut_chart I hI ht
  have hwin : collar I x' ≤ I.window := (collar_equivalent p I hp hI hs ht x' hx).2.1
  obtain ⟨hcd, hci, hcm, hcc⟩ := ref_chart p I hp hI hs ht x' hx
  set L : ℂ → ℂ := fun w => value (I.logPoint w) with hL
  have hpO : points (around (win (ball c η)) z) = ball (c - z) η := by rw [N79_1.around_disc, N79_1.points_disc]
  have hmO : MapsTo (fun u => u + z) (points (around (win (ball c η)) z)) (ball c ε) := by
    rw [hpO]; exact fun u hu => ball_subset_ball h2r.le ((hadd c z u _).1 hu)
  subst hτ
  have h00 : AnnularCut.pathAngle p false * chi p.q = 0 := by simp [AnnularCut.pathAngle]
  rw [h00]
  have hpO0 : points (win (ball c (η : ℝ))) = ball c η := points_disc _ _
  have hηS : ball c (η : ℝ) ⊆ ball c ε := ball_subset_ball h2r.le
  obtain ⟨⟨hζd, -, -⟩, -, -, hτl, -, -, -⟩ := cut_lift hI
  set g1 : ℂ → ℝ := fun w => -AnnularCut.γ p * (I.diskLift w).im - chi p.q * I.diskTurn w with hg1d
  have hg1c : ContinuousOn g1 (strip I.modulus) :=
    (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hζd.continuousOn)).sub
      (continuousOn_const.mul hτl.1)
  have hLd0 : DifferentiableOn ℂ L (points (win (ball c (η : ℝ)))) := by
    rw [hpO0]; exact hLd.mono (hηS.trans hBS)
  have hLi0 : InjOn L (points (win (ball c (η : ℝ)))) := by rw [hpO0]; exact hLiB.mono hηS
  have hLm0 : MapsTo L (points (win (ball c (η : ℝ)))) (points I.window) := by
    intro u hu
    rw [hpO0] at hu
    exact hwin (hLC (hηS hu))
  have hsh : DifferentiableOn ℂ (fun u => u + z) (points (around (win (ball c η)) z)) :=
    (differentiable_id.add_const z).differentiableOn
  have hshi : InjOn (fun u => u + z) (points (around (win (ball c η)) z)) := fun u _ v _ e =>
    add_right_cancel e
  have hshm : MapsTo (fun u => u + z) (points (around (win (ball c η)) z)) (points (win (ball c (η : ℝ)))) := by
    intro u hu
    rw [hpO] at hu; rw [hpO0]; exact (hadd c z u _).1 hu
  have hmS : MapsTo (fun u => u + z) (points (around (win (ball c η)) z)) (strip I.modulus) :=
    fun u hu => hBS (hmO hu)
  have hLsd : DifferentiableOn ℂ (L ∘ fun u => u + z) (points (around (win (ball c η)) z)) :=
    hLd0.comp hsh hshm
  have hLsi : InjOn (L ∘ fun u => u + z) (points (around (win (ball c η)) z)) := hLi0.comp hshi hshm
  have hLsm : MapsTo (L ∘ fun u => u + z) (points (around (win (ball c η)) z)) (points (collar I x')) :=
    fun u hu => hLC (hmO hu)
  have hg2 : ContinuousOn (fun y => g1 (y + z) + 0) (points (around (win (ball c η)) z)) :=
    (hg1c.comp (continuous_add_const z).continuousOn hmS).add continuousOn_const
  have hx0 : moveField (around (win (ball c η)) z) z 0 (I.angularField p h (win (ball c η))) =
      pullAdd (around (win (ball c η)) z) (diskPoint I ∘ (L ∘ fun u => u + z))
        (fun y => diskShift p I ((L ∘ fun u => u + z) y) + (g1 (y + z) + 0)) φ := by
    have e1 : I.angularField p h (win (ball c η)) = pullAdd (win (ball c (η : ℝ))) L g1 h := rfl
    unfold moveField
    rw [e1, IGBlueprint.Lib.N4_6FieldCompose.pullAdd_comp (f := L) (g := fun w => w + z) (a := g1)
        (b := fun _ => (0 : ℝ)) hLd0 hLi0 hLm0 (hg1c.mono (by rw [hpO0]; exact hηS.trans hBS)) hsh hshi hshm
        continuousOn_const,
      ← IGBlueprint.Lib.N27_5.pullAdd_restrict_left hwin hLsd hLsi hLsm hg2 h, hh]
    unfold toCollar
    exact IGBlueprint.Lib.N4_6FieldCompose.pullAdd_comp hcd hci hcm hcc hLsd hLsi hLsm hg2 φ
  have hgm2 : MapsTo g (points (around (win (ball c η)) z)) (points E) := by
    intro u hu
    rw [hpO] at hu; rw [hpE]
    exact ⟨u, hu, rfl⟩
  have hac : ContinuousOn (fun y => -chi p.q * a y) (points (around (win (ball c η)) z)) :=
    continuousOn_const.mul (hac0.mono (hpO ▸ ball_subset_ball h2r.le))
  rw [hx0]
  unfold coordField
  rw [IGBlueprint.Lib.N4_6FieldCompose.pullAdd_comp (f := fun u => u + w0) (g := g) (a := B)
      (differentiableOn_id.add_const w0) (fun u _ v _ e => add_right_cancel e) hτm hBc
      (hgd.mono (hpO ▸ ball_subset_ball h2r.le)) (hgi.mono (hpO ▸ ball_subset_ball h2r.le)) hgm2 hac φ]
  -- the two pull-backs of the disk field agree on the window
  have hlp : ∀ (w : ℂ) (j : ℤ), I.logPoint (w + (j * (2 * π) : ℝ) * Complex.I) = I.logPoint w := by
    intro w j
    unfold AnnularCut.logPoint
    rw [show w + (j * (2 * π) : ℝ) * Complex.I - (I.modulus : ℂ) =
        (w - (I.modulus : ℂ)) + j * (2 * π * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hsp : ∀ u ∈ strip I.modulus, ∃ j : ℤ, stripPoint I (L u) = u + (j * (2 * π) : ℝ) * Complex.I := by
    intro u hu
    have hex : ∃ w : ℂ, w.re ∈ Ioo 0 I.modulus ∧ w.im ∈ Ico 0 fullTurn ∧ I.logPoint w = pt (L u) := by
      set n := ⌊u.im / (2 * π)⌋ with hn
      set w := u + ((-n : ℤ) * (2 * π) : ℝ) * Complex.I with hw
      have hwre : w.re = u.re := by simp [hw]
      have hwim : w.im = u.im - n * (2 * π) := by
        simp [hw]; ring
      refine ⟨w, hwre ▸ hu, ?_, ?_⟩
      · rw [hwim]
        show _ ∈ Ico 0 (2 * π)
        have h4 := Real.two_pi_pos
        have h5 := Int.floor_le (u.im / (2 * π))
        have h6 := Int.lt_floor_add_one (u.im / (2 * π))
        rw [← hn, le_div_iff₀ h4] at h5
        rw [← hn, div_lt_iff₀ h4] at h6
        exact ⟨by linarith, by linarith⟩
      · rw [hw, hlp]
        exact (hLpt u hu).symm
    have h4 : (stripPoint I (L u)).re ∈ Ioo 0 I.modulus ∧ (stripPoint I (L u)).im ∈ Ico 0 fullTurn ∧
        I.logPoint (stripPoint I (L u)) = pt (L u) := Classical.epsilon_spec hex
    have h5 : L (stripPoint I (L u)) = L u := by
      change value (I.logPoint (stripPoint I (L u))) = L u
      rw [h4.2.2]
      rfl
    have h6 := h4.1
    generalize stripPoint I (L u) = W at h5 h6 ⊢
    obtain ⟨j, hj⟩ := hLinj W h6 u hu h5
    refine ⟨-j, ?_⟩
    rw [hj]; push_cast; ring
  refine IGBlueprint.Lib.N4_6FieldRead.pullAdd_congr_on _ (fun y hy => ?_) (fun y hy => ?_)
  · have huS : y + z ∈ strip I.modulus := hmS hy
    obtain ⟨j, hj⟩ := hsp _ huS
    change stubMap I (stripPoint I (L (y + z))) = g y + w0
    rw [hj]
    simp only [hg, sub_add_cancel]
    change value ((refRay I).j I.time (I.logPoint (y + z + (j * (2 * π) : ℝ) * Complex.I))) = _
    rw [hlp]
    rfl
  · have huS : y + z ∈ strip I.modulus := hmS hy
    have huB : y ∈ ball (c - z) (ε : ℝ) := by
      rw [hpO] at hy; exact ball_subset_ball h2r.le hy
    obtain ⟨j, hj⟩ := hsp _ huS
    have h4 := shift_periodic p I hp hI ht _ huS j
    simp only at h4
    change diskShift p I (L (y + z)) + (g1 (y + z) + 0) = B (g y) + -chi p.q * a y
    unfold diskShift
    rw [hj, h4, hBg y huB]
    simp only [g1, ha, hs']
    ring

/-- **The disk field**, moved to `w0`. -/
theorem disk_side {c' w0 : ℂ} {η' s β : ℝ} {B : ℂ → ℝ} {τ : ℂ → ℂ} {E : Window}
    (hB : B = fun u => s * (β + Complex.arg ((u + w0) * Complex.exp (-(β : ℂ) * Complex.I)))) (hτ : τ = fun u => u + w0)
    (hBc : ContinuousOn B (points E)) (hτm : MapsTo τ (points E) (points dWin)) (hOE : around (win (ball c' η')) w0 ≤ E) (φ : DiskField) :
    moveField (around (win (ball c' η')) w0) w0 0 (diskAngular s β (win (ball c' η')) φ) =
      restrictField (around (win (ball c' η')) w0) (pullAdd E τ B φ) := by
  have hadd : ∀ (a b u : ℂ) (r : ℝ), u ∈ ball (a - b) r ↔ u + b ∈ ball a r := by
    intro a b u r
    rw [mem_ball, mem_ball, dist_eq_norm, dist_eq_norm, sub_sub_eq_add_sub]
  have hpO' : points (around (win (ball c' η')) w0) = ball (c' - w0) η' := by rw [N79_1.around_disc, N79_1.points_disc]
  set α' : ℂ → ℝ := fun ζ => s * (β + Complex.arg (ζ * Complex.exp (-(β : ℂ) * Complex.I))) with hα'
  have hpO0 : points (win (ball c' (η' : ℝ))) = ball c' η' := points_disc _ _
  have hm2 : ∀ y ∈ ball (c' - w0) (η' : ℝ), y ∈ points E := fun y hy => hOE (show y ∈ points _ by rwa [hpO'])
  have hm1 : MapsTo (fun ζ => ζ - w0) (ball c' (η' : ℝ)) (ball (c' - w0) η') := fun ζ hζ =>
    (hadd c' w0 _ _).2 (by rwa [sub_add_cancel])
  have hαc : ContinuousOn α' (ball c' (η' : ℝ)) := by
    refine (hBc.comp (continuous_sub_right w0).continuousOn fun ζ hζ => hm2 _ (hm1 hζ)).congr fun ζ _ => ?_
    simp only [α', hB, Function.comp, sub_add_cancel]
  have hdisk : MapsTo id (points (win (ball c' (η' : ℝ)))) (points dWin) := by
    intro ζ hζ
    rw [hpO0] at hζ
    rw [IGBlueprint.Lib.N21_1Pair.points_diskWin]
    have h4 := hτm (hm2 _ (hm1 hζ))
    rw [IGBlueprint.Lib.N21_1Pair.points_diskWin] at h4
    simpa only [hτ, sub_add_cancel, id] using h4
  have hm3 : MapsTo (fun w => w + w0) (points (around (win (ball c' η')) w0))
      (points (win (ball c' (η' : ℝ)))) := by
    intro y hy
    rw [hpO'] at hy; rw [hpO0]; exact (hadd c' w0 _ _).1 hy
  subst hτ
  unfold moveField diskAngular
  rw [IGBlueprint.Lib.N4_6FieldCompose.pullAdd_comp (f := id) (g := fun w => w + w0) (a := α')
      (b := fun _ => (0 : ℝ)) differentiableOn_id (injOn_id _) hdisk (by rw [hpO0]; exact hαc)
      (differentiable_id.add_const w0).differentiableOn (fun u _ v _ e => add_right_cancel e) hm3
      continuousOn_const,
    ← IGBlueprint.Lib.N21_2.pullAdd_id_restrict hOE,
    IGBlueprint.Lib.N4_6FieldCompose.pullAdd_comp (f := fun u => u + w0) (g := id) (a := B) (b := fun _ => (0 : ℝ))
      (differentiableOn_id.add_const w0) (fun u _ v _ e => add_right_cancel e) hτm hBc
      differentiableOn_id (injOn_id _) hOE continuousOn_const]
  refine IGBlueprint.Lib.N4_6FieldRead.pullAdd_congr_on _ (fun y _ => rfl) (fun y _ => ?_)
  simp only [α', hB, id]

end IGBlueprint.Lib.N79_1Fed
