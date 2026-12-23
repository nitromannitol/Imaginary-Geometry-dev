import IGBlueprint.Lib.N51_1FinDefs
import IGBlueprint.Lib.N4_1MeanExpansion
import IGBlueprint.Lib.N35_3Circular
import IGBlueprint.Lib.N9_5FinField
import IGBlueprint.Lib.N47_2FinRnd
import IGBlueprint.Lib.N35_2FinField
import IGBlueprint.Lib.N34_5FinDskLaw
import IGBlueprint.Lib.N40_2RepWord

/-!
# Node 51.1: the mean of the field in the root chart

At the first full fusion all marks are at the driver or a full turn away from it. In the chart of `Fusion.unsigned` the mean of the radial
kernel is then a constant, and `const_val`, `root_harm` compute it: it is minus the height of the rooted word on this side.
`root_law`: hence the unsigned field of the kernel started at a collapsed word has the law `rootLaw`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N51_1Fin
open IGBlueprint IGBlueprint.Lib LQGMetric SupercriticalConformalCovariance
open IGBlueprint.Lib.N33_1Fin (hd)
open IGBlueprint.Lib.N35_3 (loc loc_mem circ_data circ_total)

variable {K : ℝ} {w : Word} {u : ℂ}

theorem list_sum {α : Type} (l : List α) (f : α → ℝ) : ∑ i : Fin l.length, f (l.get i) = (l.map f).sum :=
  Fin.sum_univ_fun_getElem l f

/-- The constant of a target does not depend on the target. -/
theorem const_val (hK : 0 < K) (hw : w.ordered) (hu : u ∈ H) :
    w.diskConstant K u = π * (K - 5) / Real.sqrt K - chi K * (π / 2) := by
  have h1 : (w.circular K u).harmonic K 0 0 = - (loc u 0 + (∑ i, (w.circular K u).ρ i * (w.circular K u).v i) / 2) / Real.sqrt K := by
    unfold CircleWord.harmonic
    simp only [zero_mul, sub_zero, Complex.arg_one, mul_zero, Finset.sum_const_zero, zero_sub]
    rw [neg_div]; rfl
  have h2 : ∑ i, (w.circular K u).ρ i * (w.circular K u).v i =
      (w.right.map fun q => q.2 * loc u q.1).sum + w.balance K * fullTurn + (w.left.map fun q => q.2 * (loc u q.1 + fullTurn)).sum := by
    refine (list_sum (w.circular K u).data fun d => d.2.1 * d.1).trans ?_
    rw [circ_data]
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.map_map, List.map_reverse,
      List.sum_reverse, zero_mul, zero_add, add_zero]
    rfl
  have eL : (w.left.map fun q => q.2 * (loc u q.1 + fullTurn)).sum = (w.left.map fun q => q.2 * loc u q.1).sum + w.total .left * fullTurn := by
    have e : w.total .left = (w.left.map fun q => q.2).sum := list_sum w.left fun q => q.2
    rw [e, ← List.sum_map_mul_right, ← List.sum_map_add]
    simp only [mul_add]
  have hz : u ∈ QuantumZipper.H := hu
  have h3 := N4_1.mean_expansion w K hw hz
  have h4 : ∑ i, w.ρL i * ((u - w.xL i).arg / π) = (w.left.map fun q => q.2 * loc u q.1).sum / (2 * π) := by
    refine (list_sum w.left fun q => q.2 * ((u - q.1).arg / π)).trans ?_
    rw [div_eq_mul_inv, ← List.sum_map_mul_right]
    refine congrArg List.sum (List.map_congr_left fun q _ => ?_)
    unfold loc; field_simp
  have h5 : ∑ i, w.ρR i * (1 - (u - w.xR i).arg / π) = w.total .right - (w.right.map fun q => q.2 * loc u q.1).sum / (2 * π) := by
    refine (list_sum w.right fun q => q.2 * (1 - (u - q.1).arg / π)).trans ?_
    have e : w.total .right = (w.right.map fun q => q.2).sum := list_sum w.right fun q => q.2
    rw [e, div_eq_mul_inv, eq_sub_iff_add_eq, ← List.sum_map_mul_right, ← List.sum_map_add]
    refine congrArg List.sum (List.map_congr_left fun q _ => ?_)
    unfold loc; field_simp; ring
  have hs : 0 < Real.sqrt K := Real.sqrt_pos.2 hK
  unfold Word.diskConstant
  simp only
  rw [h1, h2, eL, h3, h4, h5]
  have hl : lam K = π / Real.sqrt K := rfl
  have hb : w.balance K = K - 6 - w.total .left - w.total .right := rfl
  have h0 : loc u 0 = 2 * u.arg := by unfold loc; simp
  rw [hl, hb, h0]
  unfold fullTurn
  have hpi := Real.pi_ne_zero
  field_simp
  ring

/-- **The mean in the root chart** at a word whose marks are all at the driver or all a full turn away. -/
theorem root_harm (hK : 0 < K) {d : CircleWord} (s : Side) (ho : ∀ i, d.offset i = 0) (ht : d.total = K - 6)
    (hg : ∀ i, d.gap i = s.select fullTurn 0) (z : ℂ) :
    -(d.harmonic K (π * (K - 5) / Real.sqrt K - chi K * (π / 2)) (cis d.w * z) + -chi K * (d.w - fullTurn - π / 2 + 2 * (1 - z).arg)) =
      s.rootHeight K := by
  have hs : 0 < Real.sqrt K := Real.sqrt_pos.2 hK
  have hsq := Real.sq_sqrt hK.le
  have hv : ∀ i, d.v i = d.w + s.select fullTurn 0 := fun i => by
    have h1 := hg i
    unfold CircleWord.gap at h1
    rw [ho i] at h1; linarith
  have hcw : cis (-d.w) * cis d.w = 1 := by rw [← N21_2.cis_add]; simp [cis]
  have hc : ∀ i, cis (-d.v i) = cis (-d.w) := fun i => by
    rw [hv]
    cases s
    · show cis (-(d.w + fullTurn)) = _
      have := N21_2.cis_int (-1)
      rw [show -(d.w + fullTurn) = -d.w + 2 * π * ((-1 : ℤ) : ℝ) by push_cast; unfold fullTurn; ring, N21_2.cis_add, this, mul_one]
    · show cis (-(d.w + 0)) = _
      rw [add_zero]
  have h1 : ∑ i, d.ρ i * d.v i = (K - 6) * (d.w + s.select fullTurn 0) := by
    simp only [hv]; rw [← Finset.sum_mul, ← ht]; rfl
  have hzz : cis d.w * z * cis (-d.w) = z := by linear_combination z * hcw
  have h2 : ∑ i, d.ρ i / Real.sqrt K * (1 - cis d.w * z * cis (-d.v i)).arg = (K - 6) / Real.sqrt K * (1 - z).arg := by
    simp only [hc, hzz]; rw [← Finset.sum_mul, ← Finset.sum_div, ← ht]; rfl
  unfold CircleWord.harmonic
  rw [h1, h2, hzz]
  have hx : chi K = (4 - K) / (2 * Real.sqrt K) := by
    show 2 / Real.sqrt K - Real.sqrt K / 2 = _
    field_simp; rw [hsq]; norm_num
  have hl : lam K = π / Real.sqrt K := rfl
  have hxd : chi (dual K) = -chi K := by
    show 2 / Real.sqrt (16 / K) - Real.sqrt (16 / K) / 2 = -(2 / Real.sqrt K - Real.sqrt K / 2)
    have : Real.sqrt (16 / K) = 4 / Real.sqrt K := by
      rw [Real.sqrt_div (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [this]; field_simp; ring
  cases s
  · show _ = period (dual K) - lam K
    show -(_ - (d.w + (K - 6) * (d.w + fullTurn) / 2) / _ - _ - _ + _) = _
    unfold period
    rw [hxd, hx, hl]; unfold fullTurn; field_simp; ring
  · show _ = lam K
    show -(_ - (d.w + (K - 6) * (d.w + 0) / 2) / _ - _ - _ + _) = _
    rw [hx, hl]; unfold fullTurn; field_simp; ring

/-! ### The chart -/

/-- The chart of the root, from the half-plane to the disc. -/
def rootF (W : ℝ) : ℂ → ℂ := localCoord (atInfinity (fun z => cis W * z) ∘ roundIn Complex.I)

/-- The lift of the argument. -/
def rootA (W : ℝ) (z : ℂ) : ℝ := W - fullTurn - π / 2 + 2 * (1 - localCoord (roundIn Complex.I) z).arg

/-- The unsigned field as a function of the angle of the driver and the field in the disc. -/
def unsg (K W : ℝ) (h : DiskField) : HField := Neg.neg (coordField hWin (rootF W) (rootA W) (chi K) h)

theorem unsigned_eq (d : Fusion) : Fusion.unsigned d =
    unsg d.K (Fusion.W d) ((Fusion.r d).rechart 0 (chi d.K) 0 (Fusion.time d) (diskTargetField d.K d.u d.g)) := rfl

theorem I_mem : Complex.I ∈ H := show (0 : ℝ) < Complex.I.im by simp

theorem lc_round (hu : u ∈ H) {z : ℂ} (hz : z ∈ H) : localCoord (roundIn u) z = hd u z := by
  show value (roundIn u (pt z)) = _
  rw [N47_2Fin.roundIn_pt hu (le_of_lt hz)]; rfl

theorem rootF_eq (W : ℝ) {z : ℂ} (hz : z ∈ H) : rootF W z = cis W * hd Complex.I z := by
  show value (atInfinity (fun z => cis W * z) (roundIn Complex.I (pt z))) = _
  rw [N47_2Fin.roundIn_pt I_mem (le_of_lt hz)]; rfl

theorem sub_star (hu : u ∈ H) {z : ℂ} (hz : z ∈ H) : z - star u ≠ 0 := N33_1Fin.sub_star_ne' hu (subset_closure hz)

theorem hd_lt (hu : u ∈ H) {z : ℂ} (hz : z ∈ H) : ‖hd u z‖ < 1 := N47_2Fin.norm_hd_lt hu hz

theorem hasDerivAt_hd {z : ℂ} (hz : z - star u ≠ 0) : HasDerivAt (hd u) ((u - star u) / (z - star u) ^ 2) z := by
  refine (((hasDerivAt_id z).sub_const u).div ((hasDerivAt_id z).sub_const (star u)) hz).congr_deriv ?_
  simp only [id]; congr 1; ring

theorem isOpen_H : IsOpen H := isOpen_lt continuous_const Complex.continuous_im

theorem rootF_conf (W : ℝ) : IsConformalBijection (rootF W) hWin dWin := by
  have hW : cis W ≠ 0 := by rw [← norm_ne_zero_iff, norm_cis]; exact one_ne_zero
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun a ha b hb h => ?_, fun y hy => ?_⟩
  · have h1 : rootF W =ᶠ[𝓝 z] fun z => cis W * hd Complex.I z := by
      filter_upwards [isOpen_H.mem_nhds hz] with y hy using rootF_eq W hy
    exact (((hasDerivAt_hd (sub_star I_mem hz)).const_mul (cis W)).congr_of_eventuallyEq h1).differentiableAt.differentiableWithinAt
  · rw [rootF_eq W hz]
    show _ ∈ points dWin
    rw [N33_1Fin.points_dWin, N33_1Fin.mem_D, norm_mul, norm_cis, one_mul]
    exact hd_lt I_mem hz
  · rw [rootF_eq W ha, rootF_eq W hb] at h
    have h1 := mul_left_cancel₀ hW h
    rw [← N33_1Fin.dh_hd I_mem (sub_star I_mem ha), h1, N33_1Fin.dh_hd I_mem (sub_star I_mem hb)]
  · have hy : y ∈ points dWin := hy
    rw [N33_1Fin.points_dWin] at hy
    have hy' : cis (-W) * y ∈ D := by rw [N33_1Fin.mem_D, norm_mul, norm_cis, one_mul]; exact N33_1Fin.mem_D.1 hy
    refine ⟨N33_1Fin.dh Complex.I (cis (-W) * y), N33_1Fin.dh_mem I_mem hy', ?_⟩
    rw [rootF_eq W (N33_1Fin.dh_mem I_mem hy'), N33_1Fin.hd_dh I_mem (N33_1Fin.one_sub_ne hy')]
    have : cis W * cis (-W) = 1 := by rw [← N21_2.cis_add]; simp [cis]
    linear_combination y * this

theorem rootA_cont (W : ℝ) : ContinuousOn (rootA W) H := by
  have h1 : ContinuousOn (fun z => (1 - hd Complex.I z).arg) H := fun z hz => by
    have h2 : 1 - hd Complex.I z ∈ Complex.slitPlane := Or.inl (by
      have h3 := (abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt (hd_lt I_mem hz))).2
      simp; exact h3)
    exact ((Complex.continuousAt_arg h2).comp (f := fun z : ℂ => 1 - hd Complex.I z)
      (continuousAt_const.sub (hasDerivAt_hd (sub_star I_mem hz)).continuousAt)).continuousWithinAt
  have h2 : ContinuousOn (fun z => (W - fullTurn - π / 2) + 2 * (1 - hd Complex.I z).arg) H := continuousOn_const.add (continuousOn_const.mul h1)
  exact h2.congr fun z hz => by unfold rootA; rw [lc_round I_mem hz]

theorem unsg_meas (K W : ℝ) : Measurable (unsg K W) :=
  (N25_2.measurable_fld_iff.2 fun φ => (N25_2.measurable_eval φ).neg : Measurable fun T : HField => -T).comp
    (N9_5Fin.meas_pull (rootF_conf W) (continuousOn_const.mul (rootA_cont W)))

theorem root_law (hK : 0 < K) {d : CircleWord} (s : Side) (ho : ∀ i, d.offset i = 0) (ht : d.total = K - 6)
    (hg : ∀ i, d.gap i = s.select fullTurn 0) :
    (gffLaw dWin (d.harmonic K (π * (K - 5) / Real.sqrt K - chi K * (π / 2)))).map (unsg K d.w) = s.rootLaw K := by
  have hV : ZBAdmissible hWin := N7_1F.hWin_adm
  have hU : ZBAdmissible dWin := N31_1Fin.dwin_adm
  have hc : ContinuousOn (d.harmonic K (π * (K - 5) / Real.sqrt K - chi K * (π / 2))) (points dWin) := by
    exact N40_2Rep.contOn_harmonic d K _
  have hA : ContinuousOn (fun z => -chi K * rootA d.w z) (points hWin) := continuousOn_const.mul (rootA_cont d.w)
  have h1 := N9_5Fin.pull_law hU hV (rootF_conf d.w) hc hA
  have h2 : ContinuousOn (fun x => d.harmonic K (π * (K - 5) / Real.sqrt K - chi K * (π / 2)) (rootF d.w x) + -chi K * rootA d.w x) (points hWin) :=
    (hc.comp (rootF_conf d.w).1.continuousOn (rootF_conf d.w).2.mapsTo).add hA
  have hn : Measurable fun T : HField => -T := N25_2.measurable_fld_iff.2 fun φ => (N25_2.measurable_eval φ).neg
  have e : unsg K d.w = (fun T : HField => -T) ∘ pullAdd hWin (rootF d.w) (fun z => -chi K * rootA d.w z) := rfl
  rw [e, ← Measure.map_map hn (N9_5Fin.meas_pull (rootF_conf d.w) hA), h1, N34_5FinDsk.neg_law hV h2]
  refine N15_6.gffLaw_congr fun x hx => ?_
  have := root_harm hK s ho ht hg (hd Complex.I x)
  show -(d.harmonic K _ (rootF d.w x) + -chi K * (d.w - fullTurn - π / 2 + 2 * (1 - localCoord (roundIn Complex.I) x).arg)) = _
  rw [rootF_eq _ hx, lc_round I_mem hx]
  exact this

end IGBlueprint.Lib.N51_1Fin
