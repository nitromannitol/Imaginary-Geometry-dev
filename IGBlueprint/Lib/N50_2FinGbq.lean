import IGBlueprint.Lib.N50_2FinGbp
import IGBlueprint.Lib.N48_2FinCol

/-!
# Node 50.2, `LaterStep`: the map between the two charts near the leaving point

`Pw d`: the map from the chart of the common disk to the chart of the lower disk, on the closed half-plane. Near zero it is continuous, it is real on the
real line, and positive on the right. `Pdt`: its lift, zero at zero; the diagonal of this lift is `Apv d`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Bornology
open scoped Real

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N57_2Fin (clH_half neg_inv_mem neg_inv_inv arg_neg_inv arg_contH H_ne)
open IGBlueprint.Lib.N47_2FinLaw (cl_iff isOpen_H convex_H conf_neginv)
open IGBlueprint.Lib.N42_1Fin (Conf)
open IGBlueprint.Lib.N47_4Fin (dg)
open IGBlueprint.Lib.N59_2Fin (RH)
open IGBlueprint.Lib.N48_4Fin (exch_closure)

/-- The map between the two charts, on the closed half-plane. -/
def Pw (d : Host) (z : ℂ) : ℂ := value (exchange (toV d (exchange (pt z))))

variable {d : Host} {F : SphereMap} {C : Chamber}

theorem toV_line (S : Site d) {z : ℂ} (hz : z ∈ closure H) (h0 : z ≠ 0) :
    toV d (exchange (pt z)) = (cut d).hydroChart (pt (-z⁻¹ + (driver d : ℂ))) := by
  have _ := S; have _ := hz
  show (cut d).hydroChart (translate (driver d) (exchange (pt z))) = _
  rw [N6_3.exchange_pt h0]; rfl

theorem Pw_real (S : Site d) {x : ℝ} (h0 : x ≠ 0) : Pw d x = -(N48_2Fin.Fc (cut d) (((-x⁻¹ + driver d : ℝ)) : ℂ))⁻¹ := by
  unfold Pw
  rw [toV_line S (real_cl' x) (Complex.ofReal_ne_zero.2 h0), show (-(x : ℂ)⁻¹ + (driver d : ℂ)) = ((-x⁻¹ + driver d : ℝ) : ℂ) by push_cast; ring,
    show pt (((-x⁻¹ + driver d : ℝ)) : ℂ) = realPt (-x⁻¹ + driver d) from rfl, S.bdd.f_line]
  by_cases h : N48_2Fin.Fc (cut d) (((-x⁻¹ + driver d : ℝ)) : ℂ) = 0
  · rw [h, N33_1Fin.exchange_zero, inv_zero, neg_zero]; rfl
  · rw [N6_3.exchange_pt h]; rfl

theorem Pw_eq (S : Site d) (R : resolved d) {z : ℂ} (hz : z ∈ H) : Pw d z = Pv d z := by
  have hw' : -z⁻¹ + (driver d : ℂ) ∈ H := by
    show 0 < (-z⁻¹ + (driver d : ℂ)).im
    rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact neg_inv_mem hz
  have e6 : (cut d).hydroChart (pt (-z⁻¹ + (driver d : ℂ))) = pt (N48_2Fin.Fc (cut d) (-z⁻¹ + (driver d : ℂ))) := by
    refine (N14_2Fin.pt_value_eq fun e => ?_).symm
    have h7 := R.2.2.2.2.2.2.2.2.2.1.1.1.2.2.1.mapsTo (show pt (-z⁻¹ + (driver d : ℂ)) ∈ half from ⟨_, hw', rfl⟩)
    rw [e] at h7
    obtain ⟨x, -, h8⟩ := h7
    exact OnePoint.coe_ne_infty x h8
  unfold Pw
  rw [toV_line S (subset_closure hz) (H_ne hz), e6, N6_3.exchange_pt (N43_5Fin.ne_zero_of_H (N48_2Fin.Fc_mem S.bdd hw'))]
  rfl

/-- The chart of the outside of the closing chord keeps infinity. -/
theorem hyd_pole (S : Site d) (R : resolved d) : toV d pole = pole := by
  have hpos : ∀ᶠ y : ℝ in atTop, (y : ℂ) * Complex.I ∈ H := by
    filter_upwards [eventually_gt_atTop 0] with y hy
    show 0 < ((y : ℂ) * Complex.I).im
    simpa using hy
  have hcob : Tendsto (fun y : ℝ => (y : ℂ) * Complex.I) atTop (cobounded ℂ) := far_I.mono_right inf_le_left
  have hpt : ∀ {f : ℝ → ℂ}, Tendsto f atTop (cobounded ℂ) → Tendsto (fun y => pt (f y)) atTop (𝓝 pole) := fun {f} hf => by
    rw [Metric.cobounded_eq_cocompact, ← coclosedCompact_eq_cocompact] at hf
    exact OnePoint.tendsto_coe_infty.comp hf
  have hF : ∀ {w : ℂ}, w ∈ H → (cut d).hydroChart (pt w) = pt (N48_2Fin.Fc (cut d) w) := fun {w} hw => by
    refine (N14_2Fin.pt_value_eq fun e => ?_).symm
    have h7 := R.2.2.2.2.2.2.2.2.2.1.1.1.2.2.1.mapsTo (show pt w ∈ half from ⟨_, hw, rfl⟩)
    rw [e] at h7
    obtain ⟨x, -, h8⟩ := h7
    exact OnePoint.coe_ne_infty x h8
  have h1 : Tendsto (fun y : ℝ => (cut d).hydroChart (pt ((y : ℂ) * Complex.I))) atTop (𝓝 ((cut d).hydroChart pole)) := by
    refine (S.bdd.f_cont pole N1_1.pole_mem_closure_half).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hpt hcob, ?_⟩)
    filter_upwards [hpos] with y hy using subset_closure ⟨_, hy, rfl⟩
  have h2 : Tendsto (fun y : ℝ => (cut d).hydroChart (pt ((y : ℂ) * Complex.I))) atTop (𝓝 pole) := by
    obtain ⟨C, -, hC⟩ := S.bdd.near
    have h3 : Tendsto (fun y : ℝ => N48_2Fin.Fc (cut d) ((y : ℂ) * Complex.I)) atTop (cobounded ℂ) := by
      rw [← tendsto_norm_atTop_iff_cobounded] at hcob ⊢
      refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (-C) hcob)
      filter_upwards [hpos] with y hy
      have h4 := hC _ hy
      have h5 := norm_sub_norm_le ((y : ℂ) * Complex.I) (N48_2Fin.Fc (cut d) ((y : ℂ) * Complex.I))
      rw [norm_sub_rev] at h5
      show ‖(y : ℂ) * Complex.I‖ + -C ≤ _
      linarith
    refine (hpt h3).congr' ?_
    filter_upwards [hpos] with y hy using (hF hy).symm
  exact tendsto_nhds_unique h1 h2

theorem Pw_zero (S : Site d) (R : resolved d) : Pw d 0 = 0 ∧ exchange (toV d (exchange (pt 0))) = pt 0 := by
  have e : exchange (toV d (exchange (pt 0))) = pt 0 := by rw [N33_1Fin.exchange_zero, hyd_pole S R, N33_1Fin.exchange_pole]
  exact ⟨by unfold Pw; rw [e]; rfl, e⟩

/-- The real line near zero. -/
theorem Pw_side (S : Site d) (R : resolved d) : ∃ δ > 0, ∀ x : ℝ, |x| < δ → (Pw d x).im = 0 ∧ ∀ s : Side, 0 < s.sign * x → 0 < s.sign * (Pw d x).re := by
  set M : ℝ := |(cut d).endImage .left| + |(cut d).endImage .right| + |driver d| + 1 with hM
  have hM0 : 0 < M := by positivity
  have hside : ∀ x : ℝ, |x| < M⁻¹ → ∀ s : Side, 0 < s.sign * x → (Pw d x).im = 0 ∧ 0 < s.sign * (Pw d x).re := fun x hx s hs => by
    have hx0 : x ≠ 0 := fun e => by rw [e, mul_zero] at hs; exact lt_irrefl _ hs
    have hsx : s.sign * x = |x| := by rw [← abs_of_pos hs, abs_mul, sg_abs, one_mul]
    have h1 : M < s.sign * x⁻¹ := by
      have h2 : s.sign * x⁻¹ = |x|⁻¹ := by
        rw [← hsx, mul_inv]; congr 1; cases s <;> norm_num [Side.sign]
      rw [h2]; exact (lt_inv_comm₀ (abs_pos.2 hx0) hM0).1 hx
    have hop : s.opp.sign = -s.sign := by cases s <;> norm_num [Side.sign, Side.opp]
    have h3 : s.opp.sign * (cut d).endImage s.opp < s.opp.sign * (-x⁻¹ + driver d) := by
      have h4 : |s.opp.sign * (cut d).endImage s.opp| ≤ |(cut d).endImage .left| + |(cut d).endImage .right| := by
        rw [abs_mul, sg_abs, one_mul]
        cases s
        · exact le_add_of_nonneg_left (abs_nonneg _)
        · exact le_add_of_nonneg_right (abs_nonneg _)
      have h5 : |s.opp.sign * driver d| = |driver d| := by rw [abs_mul, sg_abs, one_mul]
      have h6 : s.opp.sign * (-x⁻¹ + driver d) = s.sign * x⁻¹ + s.opp.sign * driver d := by rw [hop]; ring
      rw [h6]
      linarith [le_abs_self (s.opp.sign * (cut d).endImage s.opp), neg_abs_le (s.opp.sign * driver d)]
    obtain ⟨p, h7, -, h8, -⟩ := N48_2Fin.out_pos S.bdd h3
    rw [Pw_real S hx0, h7, ← Complex.ofReal_inv, ← Complex.ofReal_neg]
    refine ⟨Complex.ofReal_im _, ?_⟩
    rw [Complex.ofReal_re]
    rw [hop] at h8
    have h9 : 0 < -(s.sign * p) := by linarith
    have h10 : p ≠ 0 := fun e => by rw [e, mul_zero, neg_zero] at h9; exact lt_irrefl _ h9
    have h11 : s.sign * -p⁻¹ = -(s.sign * p) * (p⁻¹ * p⁻¹) := by field_simp
    rw [h11]; exact mul_pos h9 (mul_self_pos.2 (inv_ne_zero h10))
  refine ⟨M⁻¹, inv_pos.2 hM0, fun x hx => ⟨?_, fun s hs => (hside x hx s hs).2⟩⟩
  rcases lt_trichotomy x 0 with h | h | h
  · exact (hside x hx .left (by show (0:ℝ) < -1 * x; linarith)).1
  · rw [h, Complex.ofReal_zero, (Pw_zero S R).1]; rfl
  · exact (hside x hx .right (by show (0:ℝ) < 1 * x; linarith)).1

/-- The map between the two charts in the sphere. -/
def Qw (d : Host) (z : ℂ) : Sph := exchange (toV d (exchange (pt z)))

theorem Qw_cont (S : Site d) (R : resolved d) : ContinuousOn (Qw d) (closure H) :=
  N17_2Rev.continuous_exchange.comp_continuousOn ((toV_cont S R).1.comp
    (N17_2Rev.continuous_exchange.comp OnePoint.continuous_coe).continuousOn fun _ hz => exch_closure (clH_half hz))

theorem Qw_mem (S : Site d) (R : resolved d) {z : ℂ} (hz : z ∈ closure H) : Qw d z ∈ closure half :=
  exch_closure ((toV_cont S R).2.1 (exch_closure (clH_half hz)))

theorem Qw_pw {z : ℂ} (h : Qw d z ≠ pole) : Qw d z = pt (Pw d z) := (N57_2Fin.pt_value h).symm

theorem Pw_mem (S : Site d) (R : resolved d) {z : ℂ} (hz : z ∈ H) : Pw d z ∈ H := by rw [Pw_eq S R hz]; exact Pv_mem S hz

theorem Qw_fin (S : Site d) (R : resolved d) {z : ℂ} (hz : z ∈ H) : Qw d z ≠ pole := fun e => by
  have h1 : Pw d z = 0 := by unfold Pw; rw [show exchange (toV d (exchange (pt z))) = pole from e]; rfl
  exact N43_5Fin.ne_zero_of_H (Pw_mem S R hz) h1

/-- Near zero the map is finite and continuous. -/
theorem Pw_cont (S : Site d) (R : resolved d) : ∃ δ > 0, ContinuousOn (Pw d) (ball 0 δ ∩ closure H) ∧ ∀ z ∈ ball 0 δ ∩ closure H, Qw d z ≠ pole := by
  have h0 : Qw d 0 = pt 0 := (Pw_zero S R).2
  have h1 : ∀ᶠ z in 𝓝[closure H] (0:ℂ), Qw d z ≠ pole := by
    refine (Qw_cont S R 0 zero_cl).tendsto.eventually (isOpen_compl_singleton.mem_nhds ?_)
    rw [h0]; exact OnePoint.coe_ne_infty _
  obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
  refine ⟨δ, hδ, fun z hz => ?_, fun z hz => h2 hz⟩
  exact ContinuousAt.comp_continuousWithinAt (g := value) (f := Qw d) (N4_5.continuousAt_value (h2 hz))
    ((Qw_cont S R z hz.2).mono inter_subset_right)

variable {Z : BankPair} {Φ : SphereMap} {ζ : ℂ → ℂ} {j : ℤ}

theorem Lat.com' (hL : Lat d F C Z Φ ζ j) {z : ℂ} (hz : z ∈ closure H) : d.V.chart (Qw d z) = pt (N29_5Fin.pk (unpack (d.V.chart (Qw d z)))) ∧
    ζ (Rch F z) = unpack (d.V.chart (Qw d z)) + j * (2 * π * Complex.I) := (hL.com z hz).2

theorem Lat.comH (hL : Lat d F C Z Φ ζ j) {z : ℂ} (hz : z ∈ closure H) (h : Qw d z ≠ pole) :
    ζ (Rch F z) = d.V.liftMap (Pw d z) + j * (2 * π * Complex.I) := by
  rw [(hL.com' hz).2, Qw_pw h]; rfl

theorem Lat.rmem (hL : Lat d F C Z Φ ζ j) (hF : Fra d F C) {z : ℂ} (hz : z ∈ closure H) : Rch F z ∈ closure H \ {0} :=
  ⟨((hF.rcont _ hz).mono subset_closure).mem_closure hz fun _ hw => hF.rmaps hw, (hL.com z hz).1⟩

/-- The map between the two charts is injective where it is finite. -/
theorem Lat.pinj (hL : Lat d F C Z Φ ζ j) (hF : Fra d F C) {z w : ℂ} (hz : z ∈ closure H) (hw : w ∈ closure H) (h1 : Qw d z ≠ pole) (h2 : Qw d w ≠ pole)
    (e : Pw d z = Pw d w) : z = w := by
  refine hF.rinj hz hw (hL.zet.inj (hL.rmem hF hz) (hL.rmem hF hw) ?_)
  rw [hL.comH hz h1, hL.comH hw h2, e]

theorem Pw_diff (S : Site d) (R : resolved d) : DifferentiableOn ℂ (Pw d) H := by
  have h1 := (N48_2Fin.Jc_conf S.bdd).1
  have h2 : DifferentiableOn ℂ (fun z : ℂ => -z⁻¹ + (driver d : ℂ)) H := conf_neginv.hol.add_const _
  refine (h1.comp h2 fun z hz => ?_).congr fun z hz => Pw_eq S R hz
  show 0 < (-z⁻¹ + (driver d : ℂ)).im
  rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact neg_inv_mem hz

/-- **The explicit argument of the map between the two charts.** -/
theorem Apv_lift (S : Site d) (R : resolved d) : Lift H (Pw d) (Apv d) := by
  have hm : MapsTo (fun z : ℂ => -z⁻¹ + (driver d : ℂ)) H H := fun z hz => by
    show 0 < (-z⁻¹ + (driver d : ℂ)).im
    rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact neg_inv_mem hz
  have h2 : DifferentiableOn ℂ (fun z : ℂ => -z⁻¹ + (driver d : ℂ)) H := conf_neginv.hol.add_const _
  have h3 : Lift H (fun z : ℂ => -z⁻¹ + (driver d : ℂ)) fun z => -2 * z.arg := by
    refine ⟨continuousOn_const.mul arg_contH, fun z hz => ?_⟩
    have h0 := H_ne hz
    have e : deriv (fun z : ℂ => -z⁻¹ + (driver d : ℂ)) z = (z⁻¹ * z⁻¹) := by
      have := ((hasDerivAt_inv h0).neg.add_const (driver d : ℂ)).deriv
      refine this.trans ?_
      rw [neg_neg, sq, mul_inv]
    rw [e]
    show ArgOf (-2 * z.arg) (z⁻¹ * z⁻¹)
    rw [show -2 * z.arg = -z.arg + -z.arg by ring]
    have h4 := N47_2FinLaw.argInv (⟨h0, (Complex.norm_mul_exp_arg_mul_I z).symm⟩ : ArgOf z.arg z)
    exact N47_2FinLaw.argMul h4 h4
  have h4 := N6_4Fin.lift_comp isOpen_H (N48_2Fin.Jc_conf S.bdd).1 h2 hm (N48_2Fin.Jc_lift S.bdd) h3
  refine ⟨(h4.1.add (continuousOn_const (c := 2 * π))).congr fun z hz => ?_, fun z hz => ?_⟩
  all_goals
    have h5 : (Pv d z).arg = π - (N48_2Fin.Fc (cut d) (-z⁻¹ + (driver d : ℂ))).arg := arg_neg_inv (N48_2Fin.Fc_mem S.bdd (hm hz))
  · show Apv d z = N48_2Fin.Ac (cut d) (-z⁻¹ + (driver d : ℂ)) - 2 * (N48_2Fin.Fc (cut d) (-z⁻¹ + (driver d : ℂ))).arg + -2 * z.arg + 2 * π
    unfold Apv; rw [h5]; ring
  · have h6 := N59_2Fin.argOf_add_int (h4.2 z hz) 1
    have h7 : (Pw d) =ᶠ[𝓝 z] N48_2Fin.Jc (cut d) ∘ fun z : ℂ => -z⁻¹ + (driver d : ℂ) := by
      filter_upwards [isOpen_H.mem_nhds hz] with w hw using Pw_eq S R hw
    rw [h7.deriv_eq]
    have h8 : Apv d z = N48_2Fin.Ac (cut d) (-z⁻¹ + (driver d : ℂ)) - 2 * (N48_2Fin.Fc (cut d) (-z⁻¹ + (driver d : ℂ))).arg + -2 * z.arg + ((1:ℤ):ℝ) * (2 * π) := by
      unfold Apv; rw [h5]; push_cast; ring
    rw [h8]; exact h6

end IGBlueprint.Lib.N50_2Fin
