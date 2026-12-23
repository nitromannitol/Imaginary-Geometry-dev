import IGBlueprint.Lib.N47_4FinMch
import IGBlueprint.Lib.N54_1FinHit

/-!
# Node 47.4: the change of the chart at the start of the path

`Inv' φ` is the change of the chart in the coordinate `-1/z`, in which the path starts at 0. `lft`: a lift of its derivative read from the lifts of the two charts.
`lft_eq`: it is the principal argument. `lft_lim`: it goes to 0 at the reals.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib

variable {K : ℝ} {w : Word} {u : ℂ} {y : BankPair} {t : Sph} {R Q : RoundCell} {T' : Chamber} {r m : ℝ}

/-- The chart of a cell in the outward half-plane with its lift. -/
structure Crt (R : RoundCell) (u : ℂ) : Prop where
  hol : DifferentiableOn ℂ (localCoord (R.chart u)) H
  inj : InjOn (localCoord (R.chart u)) (closure H)
  turn : PairLift (closure H) (localCoord (R.chart u)) R.turn

theorem Rnd.crt {Z : BankPair} {X : Curve} {t : Sph} (h : Rnd K u Z X t) {C : Chamber} (hC : C ∈ Z.disks) (hR : R.valid K w u Z C) : Crt R u :=
  ⟨h.chart_hol hC hR.1, h.chart_inj hC hR.1, hR.2.2.1.1⟩

theorem Crt.lim (h : Crt R u) : Lift H (localCoord (R.chart u)) R.arg ∧ ∀ z ∈ H, Tendsto (R.turn z) (𝓝[≠] z) (𝓝 (R.arg z)) :=
  lift_dg h.hol (h.inj.mono subset_closure) h.turn

variable (N : Near K w u y t R T' Q r m)
include N

theorem Near.mem_ann {z : ℂ} (hz : z ∈ Ann m) : z ∈ Ann r := ⟨hz.1, N.lt.trans hz.2⟩

/-- **The lifts of the two charts differ by the argument of the derivative.** -/
theorem Near.arg_rel (hR : Crt R u) (hQ : Crt Q u) {z : ℂ} (hz : z ∈ H) (hzm : m < ‖z‖) :
    DifferentiableAt ℂ (chg R.f Q.f) z ∧ ‖deriv (chg R.f Q.f) z - 1‖ ≤ 1 / 2 ∧ R.arg z = Q.arg (chg R.f Q.f z) + (deriv (chg R.f Q.f) z).arg := by
  set φ := chg R.f Q.f with eφ
  have hzA : z ∈ Ann m := ⟨subset_closure hz, hzm⟩
  have hU : IsOpen {w : ℂ | w ∈ H ∧ m < ‖w‖} := QuantumZipper.isOpen_H.inter (isOpen_lt continuous_const continuous_norm)
  have hd : DifferentiableAt ℂ φ z := (N.tail.tr.hol.mono fun w hw => ⟨hw.1, N.lt.trans hw.2⟩).differentiableAt (hU.mem_nhds ⟨hz, hzm⟩)
  have hev : ∀ᶠ w in 𝓝[≠] z, w ∈ H ∧ m < ‖w‖ := nhdsWithin_le_nhds (hU.mem_nhds ⟨hz, hzm⟩)
  have hq : Tendsto (quo φ z) (𝓝[≠] z) (𝓝 (deriv φ z)) := by
    refine (hasDerivAt_iff_tendsto_slope.1 hd.hasDerivAt).congr fun w => ?_
    unfold quo slope
    rw [vsub_eq_sub, smul_eq_mul, div_eq_inv_mul]
  have hn : ‖deriv φ z - 1‖ ≤ 1 / 2 := by
    refine le_of_tendsto (hq.sub_const 1).norm ?_
    filter_upwards [self_mem_nhdsWithin, hev] with w hw hwU
    exact N.near z hzA w ⟨subset_closure hwU.1, hwU.2⟩ (Ne.symm hw)
  refine ⟨hd, hn, ?_⟩
  have hφz : φ z ∈ H := N.tail.tr.up z hz (N.lt.trans hzm)
  have h3 := hR.lim.2 z hz
  have h4 := hQ.lim.2 _ hφz
  have h5 : Tendsto φ (𝓝[≠] z) (𝓝[≠] φ z) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin, hev] with w hw hwU
    exact (N.turn z hzA w ⟨subset_closure hwU.1, hwU.2⟩ (Ne.symm hw)).1.symm
  have h6 : Tendsto (fun w => (quo φ z w).arg) (𝓝[≠] z) (𝓝 (deriv φ z).arg) :=
    (Complex.continuousAt_arg (Or.inl (re_pos_of_near hn))).tendsto.comp hq
  refine tendsto_nhds_unique h3 (((h4.comp h5).add h6).congr' ?_)
  filter_upwards [self_mem_nhdsWithin, hev] with w hw hwU
  exact (N.turn z hzA w ⟨subset_closure hwU.1, hwU.2⟩ (Ne.symm hw)).2.symm

omit N in
/-- A lift of the derivative of the change of the chart in the coordinate `-1/z`. -/
def lft (R Q : RoundCell) (z : ℂ) : ℝ := R.arg (Jn z) - Q.arg (chg R.f Q.f (Jn z)) + (2 * (Jn z).arg - 2 * (chg R.f Q.f (Jn z)).arg)

omit N in
theorem arg_near {a b : ℂ} (ha : a ∈ H) (hb : b ∈ H) (h : ‖b - a‖ ≤ ‖a‖ / 4) : |a.arg - b.arg| ≤ π / 4 := by
  have ha0 : a ≠ 0 := fun e => by rw [e] at ha; exact lt_irrefl (0 : ℝ) ha
  have hb0 : b ≠ 0 := fun e => by rw [e] at hb; exact lt_irrefl (0 : ℝ) hb
  have hna : 0 < ‖a‖ := norm_pos_iff.2 ha0
  set q := b / a with hq
  have h1 : ‖q - 1‖ ≤ 1 / 4 := by
    rw [hq, div_sub_one ha0, norm_div, div_le_iff₀ hna]; linarith
  have hre : 3 / 4 ≤ q.re := by
    have := (abs_le.1 ((Complex.abs_re_le_norm (q - 1)).trans h1)).1
    rw [Complex.sub_re, Complex.one_re] at this; linarith
  have him : |q.im| ≤ 1 / 4 := by
    have := (Complex.abs_im_le_norm (q - 1)).trans h1
    rwa [Complex.sub_im, Complex.one_im, sub_zero] at this
  have hqa : |q.arg| ≤ π / 4 := by
    have hpi := Real.pi_pos
    have hnq : 3 / 4 ≤ ‖q‖ := hre.trans (Complex.re_le_norm q)
    have h2 : |q.im / ‖q‖| ≤ √2 / 2 := by
      rw [abs_div, abs_of_pos (by linarith : 0 < ‖q‖), div_le_iff₀ (by linarith)]
      have h3 : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.2 (by norm_num)
      nlinarith
    rw [Complex.arg_of_re_nonneg (by linarith)]
    have h4 := abs_le.1 h2
    refine abs_le.2 ⟨?_, ?_⟩
    · refine (Real.le_arcsin_iff_sin_le' ⟨by linarith, by linarith⟩).2 ?_
      rw [Real.sin_neg, Real.sin_pi_div_four]; exact h4.1
    · refine (Real.arcsin_le_iff_le_sin' ⟨by linarith, by linarith⟩).2 ?_
      rw [Real.sin_pi_div_four]; exact h4.2
  have hdiff : ∃ k : ℤ, b.arg - a.arg - q.arg = k * fullTurn := by
    refine N27_1Fin.argOf_diff (N27_1Fin.argOf_div' (argOf_arg hb0) (argOf_arg ha0)) (argOf_arg (div_ne_zero hb0 ha0))
  obtain ⟨k, hk⟩ := hdiff
  have a1 := Complex.arg_mem_Ioc a
  have ha1 : 0 ≤ a.arg := Complex.arg_nonneg_iff.2 (show (0 : ℝ) < a.im from ha).le
  have hb1 : 0 ≤ b.arg := Complex.arg_nonneg_iff.2 (show (0 : ℝ) < b.im from hb).le
  have b1 := Complex.arg_mem_Ioc b
  have hk0 : k = 0 := by
    have hpi := Real.pi_pos
    have h2 := abs_le.1 hqa
    unfold fullTurn at hk
    have h3 : -1 < (k : ℝ) := by nlinarith [a1.2, b1.2]
    have h4 : (k : ℝ) < 1 := by nlinarith [a1.2, b1.2]
    have h5 : -1 < k := by exact_mod_cast h3
    have h6 : k < 1 := by exact_mod_cast h4
    omega
  rw [hk0, Int.cast_zero, zero_mul, sub_eq_zero] at hk
  rw [abs_sub_comm, hk]; exact hqa

theorem Near.mpos : 0 < m := N.tail.pos.trans N.lt

theorem Near.big {z : ℂ} (h0 : z ≠ 0) (hz : ‖z‖ < m⁻¹) : m < ‖Jn z‖ := by
  rw [Jn_norm]; exact (lt_inv_comm₀ (norm_pos_iff.2 h0) N.mpos).1 hz

theorem Near.up {z : ℂ} (hz : z ∈ H) (hzm : m < ‖z‖) : chg R.f Q.f z ∈ H := N.tail.tr.up z hz (N.lt.trans hzm)

/-- The change of the chart is injective, also at the reals. -/
theorem Near.injφ : InjOn (chg R.f Q.f) (Ann r) := fun z hz v hv e => by
  have h1 : R.chart u (IGBlueprint.pt z) = R.chart u (IGBlueprint.pt v) := by rw [N.tail.fac z hz, N.tail.fac v hv, e]
  exact OnePoint.coe_injective (N.tail.inj (N47_2FinLaw.pt_cl hz.1) (N47_2FinLaw.pt_cl hv.1) h1)

omit N in
theorem halfDisk_ne {c : ℝ} {z : ℂ} (hz : z ∈ halfDisk c) : z ≠ 0 := fun e => by
  have := hz.1; rw [e] at this; exact lt_irrefl (0 : ℝ) this

omit N in
theorem halfDisk_norm {c : ℝ} {z : ℂ} (hz : z ∈ halfDisk c) : ‖z‖ < c := mem_ball_zero_iff.1 hz.2

theorem Near.disk {z : ℂ} (hz : z ∈ halfDisk m⁻¹) : Jn z ∈ H ∧ m < ‖Jn z‖ := ⟨Jn_H hz.1, N.big (halfDisk_ne hz) (halfDisk_norm hz)⟩

omit N in
theorem inv_eq {φ : ℂ → ℂ} {z : ℂ} (h : z ≠ 0) : Inv' φ z = Jn (φ (Jn z)) := ite_eq_right h

theorem Near.inj_inv : InjOn (Inv' (chg R.f Q.f)) (QuantumZipper.Hbar ∩ Metric.ball (0 : ℂ) m⁻¹) := by
  have hb : ∀ {z : ℂ}, z ∈ QuantumZipper.Hbar ∩ Metric.ball (0 : ℂ) m⁻¹ → z ≠ 0 → Jn z ∈ Ann r := fun hz h0 =>
    N.mem_ann ⟨Jn_cl (clH.2 hz.1), N.big h0 (mem_ball_zero_iff.1 hz.2)⟩
  have hne : ∀ {z : ℂ}, z ∈ QuantumZipper.Hbar ∩ Metric.ball (0 : ℂ) m⁻¹ → z ≠ 0 → Inv' (chg R.f Q.f) z ≠ 0 := fun hz h0 => by
    rw [inv_eq h0]; exact Jn_ne (N.tail.tr.nz _ (hb hz h0))
  have e0 : Inv' (chg R.f Q.f) 0 = 0 := ite_eq_left rfl
  intro z hz v hv e
  by_cases h0 : z = 0
  · by_contra h1
    exact hne hv (fun h => h1 (h0.trans h.symm)) (by rw [← e, h0, e0])
  by_cases h1 : v = 0
  · exact absurd (by rw [e, h1, e0]) (hne hz h0)
  rw [inv_eq h0, inv_eq h1] at e
  have e1 := congrArg Jn e
  rw [Jn_Jn, Jn_Jn] at e1
  have e2 := congrArg Jn (N.injφ (hb hz h0) (hb hv h1) e1)
  rwa [Jn_Jn, Jn_Jn] at e2

omit N in
theorem jn_deriv {z : ℂ} (h : z ≠ 0) : HasDerivAt Jn (z ^ 2)⁻¹ z := by
  have := (hasDerivAt_inv h).neg
  rwa [neg_neg] at this

omit N in
theorem argOf_sq {z : ℂ} (h : z ≠ 0) : ArgOf (2 * z.arg) (z ^ 2) := by
  have := N25_6Fin.argOf_mul (argOf_arg h) (argOf_arg h)
  rwa [← two_mul, ← sq] at this

/-- **The lift is the principal argument of the derivative.** -/
theorem Near.lft_eq (hR : Crt R u) (hQ : Crt Q u) {z : ℂ} (hz : z ∈ halfDisk m⁻¹) :
    ArgOf (lft R Q z) (deriv (Inv' (chg R.f Q.f)) z) ∧ lft R Q z = (deriv (Inv' (chg R.f Q.f)) z).arg := by
  have h0 := halfDisk_ne hz
  obtain ⟨hξ, hξm⟩ := N.disk hz
  obtain ⟨hd, hn, hrel⟩ := N.arg_rel hR hQ hξ hξm
  set φ := chg R.f Q.f with eφ
  set ξ := Jn z with eξ
  have hφ := N.up hξ hξm
  have hne : ∀ {a : ℂ}, a ∈ H → a ≠ 0 := fun ha e => by rw [e] at ha; exact lt_irrefl (0 : ℝ) ha
  have hder : deriv (Inv' φ) z = (φ ξ ^ 2)⁻¹ * (deriv φ ξ * ξ ^ 2) := by
    have h1 : HasDerivAt (fun x => Jn (φ (Jn x))) ((φ ξ ^ 2)⁻¹ * (deriv φ ξ * (z ^ 2)⁻¹)) z :=
      HasDerivAt.comp z (h₂ := Jn) (h := fun x => φ (Jn x)) (jn_deriv (hne hφ)) (HasDerivAt.comp z (h₂ := φ) (h := Jn) hd.hasDerivAt (jn_deriv h0))
    have h2 : Inv' φ =ᶠ[𝓝 z] fun x => Jn (φ (Jn x)) := by
      filter_upwards [isOpen_ne.mem_nhds h0] with x hx using inv_eq hx
    rw [h2.deriv_eq, h1.deriv]
    congr 2
    rw [eξ]; unfold Jn; rw [neg_sq, inv_pow]
  have hre := re_pos_of_near hn
  have hd0 : deriv φ ξ ≠ 0 := fun e => by rw [e] at hre; exact lt_irrefl _ hre
  have harg : ArgOf (lft R Q z) (deriv (Inv' φ) z) := by
    rw [hder]
    have h1 := N25_6Fin.argOf_mul (N25_6Fin.argOf_inv (argOf_sq (hne hφ))) (N25_6Fin.argOf_mul (argOf_arg hd0) (argOf_sq (hne hξ)))
    have e : lft R Q z = -(2 * (φ ξ).arg) + ((deriv φ ξ).arg + 2 * ξ.arg) := by
      unfold lft
      rw [← eφ, ← eξ, hrel]; ring
    rwa [e]
  refine ⟨harg, ?_⟩
  have hb : |lft R Q z| < π := by
    have h1 : |(deriv φ ξ).arg| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre)
    have h2 := arg_near hξ hφ (N.pt ξ ⟨subset_closure hξ, hξm⟩)
    have e : lft R Q z = (deriv φ ξ).arg + 2 * (ξ.arg - (φ ξ).arg) := by
      unfold lft
      rw [← eφ, ← eξ, hrel]; ring
    rw [e]
    have h3 := abs_lt.1 h1
    have h4 := abs_le.1 h2
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  obtain ⟨k, hk⟩ := N27_1Fin.argOf_diff harg (argOf_arg harg.1)
  have h5 := Complex.arg_mem_Ioc (deriv (Inv' φ) z)
  have h6 := abs_lt.1 hb
  have hpi := Real.pi_pos
  unfold fullTurn at hk
  have h3 : -1 < (k : ℝ) := by nlinarith [h5.1, h5.2]
  have h4 : (k : ℝ) < 1 := by nlinarith [h5.1, h5.2]
  have h7 : -1 < k := by exact_mod_cast h3
  have h8 : k < 1 := by exact_mod_cast h4
  have hk0 : k = 0 := by omega
  rw [hk0, Int.cast_zero, zero_mul, sub_eq_zero] at hk
  exact hk

/-- **`lft` is a lift of the derivative.** -/
theorem Near.lft_lift (hR : Crt R u) (hQ : Crt Q u) : Lift (halfDisk m⁻¹) (Inv' (chg R.f Q.f)) (lft R Q) := by
  refine ⟨?_, fun z hz => (N.lft_eq hR hQ hz).1⟩
  have hJ : ContinuousOn Jn (halfDisk m⁻¹) := Jn_cont.mono fun z hz => halfDisk_ne hz
  have h1 : MapsTo Jn (halfDisk m⁻¹) (H ∩ {z | r < ‖z‖}) := fun z hz => ⟨(N.disk hz).1, N.lt.trans (N.disk hz).2⟩
  have h2 : ContinuousOn (fun z => chg R.f Q.f (Jn z)) (halfDisk m⁻¹) := N.tail.tr.hol.continuousOn.comp hJ h1
  have h3 : MapsTo (fun z => chg R.f Q.f (Jn z)) (halfDisk m⁻¹) H := fun z hz => N.up (N.disk hz).1 (N.disk hz).2
  have ha : ContinuousOn Complex.arg H := fun z hz => (Complex.continuousAt_arg (Or.inr (ne_of_gt (show (0 : ℝ) < z.im from hz)))).continuousWithinAt
  exact ((hR.lim.1.1.comp hJ fun z hz => (h1 hz).1).sub (hQ.lim.1.1.comp h2 h3)).add
    ((continuousOn_const.mul (ha.comp hJ fun z hz => (h1 hz).1)).sub (continuousOn_const.mul (ha.comp h2 h3)))

theorem Near.bdry : InteractingSLE.R16.IsRealBoundaryConformal (Inv' (chg R.f Q.f)) 0 m⁻¹ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := N.tail.tr.boundary
  have hs : Metric.ball ((0 : ℝ) : ℂ) m⁻¹ ⊆ Metric.ball ((0 : ℝ) : ℂ) r⁻¹ := Metric.ball_subset_ball (inv_anti₀ N.tail.pos N.lt.le)
  exact ⟨h1.mono (inter_subset_inter_right _ hs), h2.mono (inter_subset_inter_right _ hs), fun z hz => h3 z (hs hz),
    fun z hz => h4 ⟨hz.1, hs hz.2⟩, h5.mono (inter_subset_inter_right _ hs)⟩

/-- **The lift goes to 0 at the reals.** -/
theorem Near.lft_lim (hR : Crt R u) (hQ : Crt Q u) {x : ℝ} (hx : x ∈ Ioo (-m⁻¹) m⁻¹) : Tendsto (lft R Q) (𝓝[halfDisk m⁻¹] (x : ℂ)) (𝓝 0) := by
  set ζ := Inv' (chg R.f Q.f) with eζ
  obtain ⟨h1, h2, h3, h4, -⟩ := N.bdry
  rw [Complex.ofReal_zero] at h1 h2 h3 h4
  set ρ := m⁻¹ - |x| with eρ
  have hρ : 0 < ρ := sub_pos.2 (abs_lt.2 hx)
  have hsh : ∀ {z : ℂ}, z ∈ Metric.ball (0 : ℂ) ρ → z + x ∈ Metric.ball (0 : ℂ) m⁻¹ := fun {z} hz => by
    rw [mem_ball_zero_iff] at hz ⊢
    have h5 := norm_add_le z (x : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs] at h5
    linarith
  have him : ∀ z : ℂ, (z + x).im = z.im := fun z => by simp
  have hx0 : ((x : ℂ)) ∈ Metric.ball (0 : ℂ) m⁻¹ := by
    have := hsh (Metric.mem_ball_self (x := (0 : ℂ)) hρ); rwa [zero_add] at this
  have hreal : (ζ x).im = 0 := h3 _ hx0 (Complex.ofReal_im x)
  obtain ⟨δ, hδ, hδρ, a, ha, hat⟩ := N14_1.exists_calibrated_halfDisk (f := fun z => ζ (z + x) - ζ x) hρ
    ((h1.comp ((differentiableOn_id).add_const _) fun z hz => ⟨by show 0 < (z + x).im; rw [him]; exact hz.1, hsh hz.2⟩).sub_const _)
    (fun z hz => by
      show 0 < (ζ (z + x) - ζ x).im
      rw [Complex.sub_im, hreal, sub_zero]
      exact h4 ⟨by show 0 < (z + x).im; rw [him]; exact hz.1, hsh hz.2⟩)
    ((h2.comp ((continuous_id.add continuous_const).continuousOn) fun z hz => ⟨by show 0 ≤ (z + x).im; rw [him]; exact hz.1, hsh hz.2⟩).sub continuousOn_const)
    (fun z hz v hv e => by
      have e1 : ζ (z + x) = ζ (v + x) := sub_left_injective e
      exact add_right_cancel (N.inj_inv ⟨by show 0 ≤ (z + x).im; rw [him]; exact hz.1, hsh hz.2⟩ ⟨by show 0 ≤ (v + x).im; rw [him]; exact hv.1, hsh hv.2⟩ e1))
    (fun z hz hz' => by rw [Complex.sub_im, hreal, h3 _ (hsh hz) (by rw [him]; exact hz'), sub_zero])
  have h5 := hat 0 ⟨by linarith, hδ⟩
  rw [Complex.ofReal_zero] at h5
  have h6 : Tendsto (fun z : ℂ => z - x) (𝓝[halfDisk m⁻¹] (x : ℂ)) (𝓝[halfDisk δ] 0) := by
    have h7 : Tendsto (fun z : ℂ => z - x) (𝓝 (x : ℂ)) (𝓝 0) := by
      have : Continuous fun z : ℂ => z - x := by fun_prop
      have h := this.tendsto (x : ℂ)
      rwa [sub_self] at h
    refine tendsto_nhdsWithin_iff.2 ⟨h7.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (h7 (Metric.ball_mem_nhds 0 hδ))] with z hz hz'
    exact ⟨by show 0 < (z - x).im; rw [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact hz.1, hz'⟩
  have h8 := h5.comp h6
  refine h8.congr' ?_
  filter_upwards [self_mem_nhdsWithin, h6 self_mem_nhdsWithin, (h8.eventually (Ioo_mem_nhds (neg_lt_zero.2 Real.pi_pos) Real.pi_pos))] with z hz hz' hza
  have e1 : deriv (fun v => ζ (v + x) - ζ x) (z - x) = deriv ζ z := by
    rw [deriv_sub_const, deriv_comp_add_const, sub_add_cancel]
  have h9 := ha.2 _ hz'
  rw [e1] at h9
  rw [(N.lft_eq hR hQ hz).2]
  obtain ⟨k, hk⟩ := N27_1Fin.argOf_diff h9 (argOf_arg h9.1)
  have b1 := Complex.arg_mem_Ioc (deriv ζ z)
  have b2 : a (z - x) ∈ Ioo (-π) π := hza
  have hpi := Real.pi_pos
  unfold fullTurn at hk
  have b3 : -1 < (k : ℝ) := by nlinarith [b1.1, b1.2, b2.1, b2.2]
  have b4 : (k : ℝ) < 1 := by nlinarith [b1.1, b1.2, b2.1, b2.2]
  have b7 : -1 < k := by exact_mod_cast b3
  have b8 : k < 1 := by exact_mod_cast b4
  have hk0 : k = 0 := by omega
  rw [hk0, Int.cast_zero, zero_mul, sub_eq_zero] at hk
  exact hk

end IGBlueprint.Lib.N47_4Fin
