import IGBlueprint.Lib.N72_6FinMeaE
import IGBlueprint.Lib.N72_6FinFibTrn

/-!
# Node 72.6, `MeanStep`: the chart of a cell of the cone

`eh_pull`: the field in the half-plane is the field of the disc in the chart `-hd I`. `cell_chart`: the field of a cell is the field in the half-plane in the chart
`rh d I` with the added function `aa p d = aL d + ae p d`; `aL d` is a lift of the angle of the chart (`al_lift`), `ae p d` is harmonic (`ae_harm`) and grows at most
logarithmically in each frame (`ae_bd`). `ao_comp`: the cell is a component of the part which the banks leave open.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_6Fin.Mea
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_6Fin.Gra IGBlueprint.Lib.N72_6Fin.Fib
open IGBlueprint.Lib.N66_3Fin (Ed ed_val tcs_push rh rh_conf comp_img)
open IGBlueprint.Lib.N33_1Fin (dh hd dh_hd hd_dh dh_mem trn hasDerivAt_dh one_sub_ne)
open IGBlueprint.Lib.N51_1Fin (hd_conf)
open IGBlueprint.Lib.N36_2Fin.Rad (rot bij_turn)
open IGBlueprint.Lib.N42_1Fin (Conf)
open IGBlueprint.Lib.N49_3Fin (toH)
open SupercriticalConformalCovariance (IsConformalBijection)

/-- The chart of the disc. -/
theorem ed_pull (K : ℝ) (x : DiskField) : Ed K I_H x = pullAdd hWin (hd Complex.I) (fun y => chi K * trn (hd Complex.I y)) x := by
  have hb := hd_conf I_H
  have hc : ContinuousOn (fun y => chi K * trn (hd Complex.I y)) (points hWin) := by
    have h1 : ContinuousOn trn D := fun z hz => (N33_1Fin.trn_harm z hz).1.continuousAt.continuousWithinAt
    exact continuousOn_const.mul (h1.comp hb.1.continuousOn fun z hz => N33_1Fin.points_dWin ▸ hb.2.mapsTo hz)
  refine N25_2.fld_ext fun φ => ?_
  rw [ed_val, tcs_push, N9_5Fin.pull_eq hb hc, ← integral_neg]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun z => by ring)

theorem nhd_maps : MapsTo (fun y => -hd Complex.I y) H D := fun y hy => neg_D.2 (N33_1Fin.points_dWin ▸ (hd_conf I_H).2.mapsTo hy)

theorem trnh_cont : ContinuousOn (fun y => trn (hd Complex.I y)) H := by
  have h1 : ContinuousOn trn D := fun z hz => (N33_1Fin.trn_harm z hz).1.continuousAt.continuousWithinAt
  exact h1.comp (hd_conf I_H).1.continuousOn fun z hz => N33_1Fin.points_dWin ▸ (hd_conf I_H).2.mapsTo hz

theorem trnk_cont (K : ℝ) : ContinuousOn (fun y => chi K * trn (hd Complex.I y)) (points hWin) := continuousOn_const.mul trnh_cont

theorem eh_pull (K : ℝ) (g : DiskField) : Eh K g = pullAdd hWin (fun y => -hd Complex.I y) (fun y => chi K * trn (hd Complex.I y)) g := by
  have hb := hd_conf I_H
  have ht := bij_turn π
  unfold Eh
  rw [ed_pull]
  unfold rot
  rw [N4_6FieldCompose.pullAdd_comp ht.1 ht.2.injOn ht.2.mapsTo continuousOn_const hb.1 hb.2.injOn hb.2.mapsTo (trnk_cont K)]
  refine N14_1.pullAdd_congrOn (fun z _ => ?_) (fun z _ => zero_add _) _
  show cis π * hd Complex.I z = _
  rw [cis_pi, neg_one_mul]

/-! ### The chart -/

variable {p : ConeProfile} {x : DiskPair} {Z : BankPair} {C : Chamber} {d : RoundCell}

theorem rh_ech (h : shape p x Z) (hC : C ∈ Z.disks) (hf : Z.fits C d.f) {y : ℂ} (hy : y ∈ H) : rh d Complex.I y = dh Complex.I (-ech d (-y⁻¹)) := by
  show dh Complex.I (cis (2 * Complex.I.arg) * Complex.exp (Complex.I * -(localCoord d.f (-y⁻¹))⁻¹)) = _
  have e1 : 2 * Complex.I.arg = π := by rw [Complex.arg_I]; ring
  rw [e1, cis_pi, neg_one_mul]
  have e2 : Complex.I * -(localCoord d.f (-y⁻¹))⁻¹ = coverTurn (localCoord d.f (-y⁻¹)) := by unfold coverTurn; rw [div_eq_mul_inv]; ring
  rw [e2]; rfl

theorem hd_rh (h : shape p x Z) (hC : C ∈ Z.disks) (hf : Z.fits C d.f) {y : ℂ} (hy : y ∈ H) : hd Complex.I (rh d Complex.I y) = -ech d (-y⁻¹) := by
  rw [rh_ech h hC hf hy, hd_dh I_H (one_sub_ne (neg_D.2 (ech_D h hC hf (N47_2FinLaw.conf_neginv.maps hy))))]

/-- A lift of the angle of the chart. -/
def aL (d : RoundCell) (y : ℂ) : ℝ :=
  trn (-ech d (-y⁻¹)) + (d.arg (-y⁻¹) + (coverTurn (localCoord d.f (-y⁻¹))).im + π/2 - 2*(localCoord d.f (-y⁻¹)).arg) - 2*y.arg + π

/-- The harmonic part of the added function. -/
def ae (p : ConeProfile) (d : RoundCell) (y : ℂ) : ℝ :=
  -π - (p.circular.strength p.K * (coverTurn (localCoord d.f (-y⁻¹))).im - p.b * (coverTurn (localCoord d.f (-y⁻¹))).re) / chi p.K

/-- The added function. -/
def aa (p : ConeProfile) (d : RoundCell) (y : ℂ) : ℝ := aL d y + ae p d y

theorem inv_lift : Lift H (fun z : ℂ => -z⁻¹) fun z => -(2 * z.arg) := by
  refine ⟨(continuousOn_const.mul N57_2Fin.arg_contH).neg, fun z hz => ?_⟩
  have h0 := N57_2Fin.H_ne hz
  have e : HasDerivAt (fun z : ℂ => -z⁻¹) ((z ^ 2)⁻¹) z := ((hasDerivAt_inv h0).neg).congr_deriv (neg_neg _)
  rw [e.deriv]
  have a1 : ArgOf z.arg z := ⟨h0, (Complex.norm_mul_exp_arg_mul_I z).symm⟩
  have a2 := N4_5X.argOf_mul a1 a1
  have a3 : ArgOf 0 (1 : ℂ) := ⟨one_ne_zero, by unfold cis; simp⟩
  have a4 := N5_3LiftDivide.argOf_quotient a3 a2
  rw [show (1 : ℂ) / (z * z) = (z ^ 2)⁻¹ by rw [pow_two, one_div], zero_sub, ← two_mul] at a4
  exact a4

/-- The lift of the chart in the disc, at the point `-1/y`. -/
theorem ech_inv_lift (h : shape p x Z) (hC : C ∈ Z.disks) (hf : Z.fits C d.f) (hg : Lift H (localCoord d.f) d.arg) :
    Lift H (fun y => ech d (-y⁻¹)) fun y => (d.arg (-y⁻¹) + (coverTurn (localCoord d.f (-y⁻¹))).im + π/2 - 2*(localCoord d.f (-y⁻¹)).arg) + -(2*y.arg) := by
  have hn := N47_2FinLaw.conf_neginv
  exact N6_4Fin.lift_comp QuantumZipper.isOpen_H (ech_diff h hC hf) hn.hol hn.maps (ech_lift h hC hf hg) inv_lift

theorem mob_arg {q : ℂ} (hq : q ∈ D) : ArgOf (trn q) (deriv (dh Complex.I) q) := by
  have h1 := one_sub_ne hq
  rw [(hasDerivAt_dh (u := Complex.I) h1).deriv]
  have a1 : ArgOf (1 - q).arg (1 - q) := N27_1Fin.argOf_arg h1
  have a2 := N4_5X.argOf_mul a1 a1
  have a3 : ArgOf (π/2) (Complex.I - star Complex.I) := by
    have h2 := N27_1Fin.argOf_arg Complex.I_ne_zero
    rw [Complex.arg_I] at h2
    refine ⟨N33_1Fin.sub_star_ne I_H, ?_⟩
    have e : Complex.I - star Complex.I = 2 * Complex.I := by simp; ring
    obtain ⟨-, h3⟩ := h2
    rw [e, norm_mul, Complex.ofReal_mul, mul_assoc, ← h3]; simp
  have a4 := N5_3LiftDivide.argOf_quotient a3 a2
  convert a4 using 1
  · unfold trn; ring
  · ring

theorem al_lift (h : shape p x Z) (hC : C ∈ Z.disks) (hf : Z.fits C d.f) (hg : Lift H (localCoord d.f) d.arg) : Lift H (rh d Complex.I) (aL d) := by
  have hn := N47_2FinLaw.conf_neginv
  have k1 := ech_inv_lift h hC hf hg
  have hd1 : DifferentiableOn ℂ (fun y : ℂ => ech d (-y⁻¹)) H := (ech_diff h hC hf).comp hn.hol hn.maps
  have hm : MapsTo (fun y : ℂ => -ech d (-y⁻¹)) H D := fun y hy => neg_D.2 (ech_D h hC hf (hn.maps hy))
  have k2 : ContinuousOn (fun y : ℂ => trn (-ech d (-y⁻¹))) H := by
    have h1 : ContinuousOn trn D := fun z hz => (N33_1Fin.trn_harm z hz).1.continuousAt.continuousWithinAt
    exact h1.comp hd1.continuousOn.neg hm
  refine ⟨((k2.add k1.1).add (continuousOn_const (c := π))).congr fun y _ => by simp only [Pi.add_apply, aL]; ring, fun y hy => ?_⟩
  have e1 : rh d Complex.I =ᶠ[𝓝 y] fun y => dh Complex.I (-ech d (-y⁻¹)) := by
    filter_upwards [QuantumZipper.isOpen_H.mem_nhds hy] with z hz using rh_ech h hC hf hz
  have h1 : HasDerivAt (fun y : ℂ => ech d (-y⁻¹)) (deriv (fun y : ℂ => ech d (-y⁻¹)) y) y :=
    (hd1.differentiableAt (QuantumZipper.isOpen_H.mem_nhds hy)).hasDerivAt
  have h2 : HasDerivAt (dh Complex.I) (deriv (dh Complex.I) (-ech d (-y⁻¹))) (-ech d (-y⁻¹)) :=
    (hasDerivAt_dh (one_sub_ne (hm hy))).differentiableAt.hasDerivAt
  have h3 : HasDerivAt (fun y : ℂ => dh Complex.I (-ech d (-y⁻¹))) (deriv (dh Complex.I) (-ech d (-y⁻¹)) * -deriv (fun y : ℂ => ech d (-y⁻¹)) y) y :=
    HasDerivAt.comp (h := fun y : ℂ => -ech d (-y⁻¹)) y h2 h1.neg
  rw [e1.deriv_eq, h3.deriv]
  have a1 : ArgOf π (-1 : ℂ) := ⟨by simp, by rw [cis_pi]; simp⟩
  have a2 := N4_5X.argOf_mul (mob_arg (hm hy)) (N4_5X.argOf_mul a1 (k1.2 y hy))
  rw [neg_one_mul] at a2
  convert a2 using 1
  unfold aL; ring

theorem turn_inv_diff (h : shape p x Z) (hC : C ∈ Z.disks) (hf : Z.fits C d.f) : DifferentiableOn ℂ (fun y : ℂ => coverTurn (localCoord d.f (-y⁻¹))) H :=
  (turn_diff h hC hf).comp N47_2FinLaw.conf_neginv.hol N47_2FinLaw.conf_neginv.maps

theorem ae_harm (h : shape p x Z) (hC : C ∈ Z.disks) (hf : Z.fits C d.f) : Harmonic H (ae p d) := by
  have h1 := turn_inv_diff h hC hf
  have h2 := ((harm_cst (-π)).add (harm_mul (harm_im h1) (-p.circular.strength p.K / chi p.K))).add (harm_mul (harm_re h1) (p.b / chi p.K))
  refine (congrArg (Harmonic H) (funext fun y => ?_)).mp h2
  simp only [Pi.add_apply, ae]; ring

/-- **The field of a cell is the field of the half-plane in the chart.** -/
theorem cell_chart (hK : chi p.K ≠ 0) (h : shape p x Z) (hC : C ∈ Z.disks) (hf : Z.fits C d.f) (hg : Lift H (localCoord d.f) d.arg) (y : DiskPair) :
    cellField p d y = coordField hWin (rh d Complex.I) (aa p d) (chi p.K) (Eh p.K y.2) := by
  have hb := hd_conf I_H
  have hr := rh_conf I_H (cell_cht h hC hf)
  have hl := al_lift h hC hf hg
  have hac : ContinuousOn (fun z => -chi p.K * aa p d z) (points hWin) := continuousOn_const.mul (hl.1.add (harm_cont (ae_harm h hC hf)))
  rw [cellField_eq, eh_pull]
  unfold coordField
  rw [N4_6FieldCompose.pullAdd_comp (f := fun y => -hd Complex.I y) hb.1.neg (fun a ha b hb' e => hb.2.injOn ha hb' (neg_injective e)) (fun z hz => by
    rw [N33_1Fin.points_dWin]; exact nhd_maps hz) (trnk_cont p.K) hr.hol hr.inj hr.maps hac]
  refine N14_1.pullAdd_congrOn (fun y hy => ?_) (fun y hy => ?_) _
  · show _ = -hd Complex.I (rh d Complex.I y)
    rw [hd_rh h hC hf hy, neg_neg]; exact ex_ech h hC hf hy
  · show _ = chi p.K * trn (hd Complex.I (rh d Complex.I y)) + -chi p.K * aa p d y
    rw [hd_rh h hC hf hy]
    have e1 : localCoord (d.f ∘ exchange) y = localCoord d.f (-y⁻¹) := by
      show value (d.f (exchange (pt y))) = _
      rw [exch_pt hy]; rfl
    have e2 : localCoord exchange y = -y⁻¹ := by
      show value (exchange (pt y)) = _
      rw [exch_pt hy]; rfl
    simp only [cadd, aa, aL, ae, e1, e2]
    field_simp; ring

/-! ### Growth -/

theorem ae_bd (h : shape p x Z) (hC : C ∈ Z.disks) (hf : Z.fits C d.f) (hg : Lift H (localCoord d.f) d.arg) {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F H)
    (hi : InjOn F H) (hm : MapsTo F H H) {α : ℂ → ℝ} (hα : Lift H F α) : Bd fun y => ae p d (F y) := by
  have hn := N47_2FinLaw.conf_neginv
  have hc := cell_cht h hC hf
  have hg2 : Lift H (fun y : ℂ => localCoord d.f (-y⁻¹)) fun y => d.arg (-y⁻¹) + -(2*y.arg) := N6_4Fin.lift_comp QuantumZipper.isOpen_H hc.diff hn.hol hn.maps hg inv_lift
  have d1 : DifferentiableOn ℂ (fun y : ℂ => ech d (-y⁻¹)) H := (ech_diff h hC hf).comp hn.hol hn.maps
  have d2 : DifferentiableOn ℂ (fun y : ℂ => localCoord d.f (-y⁻¹)) H := hc.diff.comp hn.hol hn.maps
  have i1 : InjOn (fun y => ech d (-(F y)⁻¹)) H := fun y hy z hz e => hi hy hz (hn.inj (hm hy) (hm hz) (ech_inj h hC hf (hn.maps (hm hy)) (hn.maps (hm hz)) e))
  have i2 : InjOn (fun y => localCoord d.f (-(F y)⁻¹)) H := fun y hy z hz e => i1 hy hz (congrArg (fun w => Complex.exp (coverTurn w)) e)
  have b1 := bd_lift (d1.comp hF hm) i1 (N6_4Fin.lift_comp QuantumZipper.isOpen_H d1 hF hm (ech_inv_lift h hC hf hg) hα)
  have b2 := bd_lift (d2.comp hF hm) i2 (N6_4Fin.lift_comp QuantumZipper.isOpen_H d2 hF hm hg2 hα)
  have hD : ∀ y ∈ H, ech d (-(F y)⁻¹) ∈ D := fun y hy => ech_D h hC hf (hn.maps (hm hy))
  have b3 : Bd fun y => Real.log ‖ech d (-(F y)⁻¹)‖ := bd_log (f := fun w => Real.log ‖w‖) (d1.comp hF hm) i1 (fun y hy => ⟨hD y hy, by
    have h1 : ‖ech d (-(F y)⁻¹)‖ < 1 := mem_ball_zero_iff.1 (hD y hy)
    rintro (e | e)
    · exact Complex.exp_ne_zero _ e
    · exact absurd (mem_sphere_zero_iff_norm.1 e) h1.ne⟩) log_norm
  have b4 : Bd fun y => (localCoord d.f (-(F y)⁻¹)).arg := bd_bdd (c := π) fun z _ => abs_arg _
  have b5 : ∀ c : ℝ, Bd fun _ => c := fun c => bd_bdd (c := |c|) fun _ _ => le_rfl
  have b6 : Bd fun y => (coverTurn (localCoord d.f (-(F y)⁻¹))).im :=
    (((b1.add (b2.smul (-1))).add (b4.smul 2)).add (b5 (-(π/2)))).congr fun z _ => by ring
  refine (((b5 (-π)).add (b6.smul (-p.circular.strength p.K / chi p.K))).add (b3.smul (p.b / chi p.K))).congr fun y _ => ?_
  rw [← turn_re]; unfold ae; ring

/-! ### The open part -/

theorem ao_eq : Ao Z = (fun w => dh Complex.I (-w)) '' (D \ ctr Z) := by
  have key : ∀ {q : ℂ}, q ∈ D → (pt (dh Complex.I q) ∈ coverIn Complex.I '' Z.rim ↔ -q ∈ ctr Z) := fun {q} hq' => by
    have e1 : pt (dh Complex.I q) = diskToHalf Complex.I (pt q) := (N66_3Fin.toH_dh I_H hq').symm
    constructor
    · rintro ⟨b, hb, e⟩
      refine ⟨b, hb, ?_⟩
      have h1 : coverDisk Complex.I b = pt q := N36_2Fin.inj_toHalf I_H (e.trans e1)
      rw [N72_3Fin.cone_ng, h1]; exact N72_3Fin.ng_pt q
    · rintro ⟨b, hb, e⟩
      refine ⟨b, hb, ?_⟩
      rw [N72_3Fin.cone_ng] at e
      have h1 : coverDisk Complex.I b = pt q := N72_3Fin.ng.injective (e.trans (by rw [N72_3Fin.ng_pt]))
      rw [e1, ← h1]; rfl
  ext z; constructor
  · rintro ⟨hz, h1⟩
    have hD : hd Complex.I z ∈ D := N33_1Fin.points_dWin ▸ (hd_conf I_H).2.mapsTo hz
    have e : dh Complex.I (hd Complex.I z) = z := (dh_hd I_H (N33_1Fin.sub_star_ne' I_H (subset_closure hz)))
    refine ⟨-hd Complex.I z, ⟨neg_D.2 hD, fun h2 => h1 ?_⟩, by show dh Complex.I (- -hd Complex.I z) = z; rw [neg_neg, e]⟩
    show pt z ∈ coverIn Complex.I '' Z.rim
    rw [← e]; exact (key hD).2 h2
  · rintro ⟨w, ⟨hw, h1⟩, rfl⟩
    refine ⟨dh_mem I_H (neg_D.2 hw), fun h2 => h1 ?_⟩
    have := (key (neg_D.2 hw)).1 h2
    rwa [neg_neg] at this

theorem ao_open (h : shape p x Z) : IsOpen (Ao Z) := by
  have e : (fun w => dh Complex.I (-w)) '' (D \ ctr Z) = dh Complex.I '' ((fun z => -z) ⁻¹' (D \ ctr Z)) := by
    ext z; constructor
    · rintro ⟨w, hw, rfl⟩; exact ⟨-w, by rw [mem_preimage, neg_neg]; exact hw, rfl⟩
    · rintro ⟨w, hw, rfl⟩; exact ⟨-w, hw, by show dh Complex.I (- -w) = _; rw [neg_neg]⟩
  rw [ao_eq, e]
  exact N66_3Fin.ed_open I_H ((ctr_open h).preimage continuous_neg) fun z hz => neg_D.1 hz.1

/-- **The cell is a component off the banks.** -/
theorem ao_comp (h : shape p x Z) (hC : C ∈ Z.disks) (hf : Z.fits C d.f) : IsComp (Ao Z) (rh d Complex.I '' H) := by
  have hn := N47_2FinLaw.conf_neginv
  have e : rh d Complex.I '' H = (fun w => dh Complex.I (-w)) '' (ech d '' H) := by
    ext z; constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨_, ⟨_, hn.maps hy, rfl⟩, (rh_ech h hC hf hy).symm⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨-y⁻¹, hn.maps hy, by rw [rh_ech h hC hf (hn.maps hy), nn]⟩
  rw [ao_eq, e]
  refine comp_img (ech_comp h hC hf) (fun z hz => ?_) (g := fun z => -hd Complex.I z) ((hd_conf I_H).1.continuousOn.neg.mono ?_) fun z hz => ?_
  · exact ((hasDerivAt_dh (one_sub_ne (neg_D.2 hz.1))).continuousAt.comp (f := fun w : ℂ => -w) continuous_neg.continuousAt).continuousWithinAt
  · rintro _ ⟨z, hz, rfl⟩; exact dh_mem I_H (neg_D.2 hz.1)
  · show -hd Complex.I (dh Complex.I (-z)) = z
    rw [hd_dh I_H (one_sub_ne (neg_D.2 hz.1)), neg_neg]

end IGBlueprint.Lib.N72_6Fin.Mea
