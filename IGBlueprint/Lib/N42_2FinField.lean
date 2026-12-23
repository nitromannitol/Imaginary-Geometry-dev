import IGBlueprint.Lib.N42_2FinTurn
import IGBlueprint.Lib.N42_2FinChart
import IGBlueprint.Lib.N34_5FinDskId
import IGBlueprint.Lib.N43_3FinField
import IGBlueprint.Lib.N5_2FinE
import IGBlueprint.Lib.N5_2FinF
import IGBlueprint.Lib.N72_10Scalar

/-!
# Node 42.2: the two launches read the same local field

`signed_read`: the signed retained field is the signed first field read in the inverted chart, with
an argument `γ` of its derivative that tends to `0` at the positive seen points.
`local_field`: hence, in a common disc coordinate, the local field of the tip chord is the local
field of the old path.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N42_2

open IGBlueprint IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N42_1Fin

variable {k : ℝ} {f : SphereMap} {q : Curve} {h h' : HField}

theorem argOf_period {x : ℝ} {z : ℂ} (h : ArgOf x z) : ArgOf (x + 2 * π) z := by
  refine ⟨h.1, h.2.trans ?_⟩
  congr 1
  unfold cis
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- The argument of the derivative of `-1/z`. -/
theorem lift_jinv : Lift IGBlueprint.H (fun z => -z⁻¹) fun z => -(2 * z.arg) := by
  refine ⟨(continuousOn_const.mul fun z hz => (Complex.continuousAt_arg (Or.inr
    (show (0 : ℝ) < z.im from hz).ne')).continuousWithinAt).neg, fun z hz => ?_⟩
  have h0 := ne_zero_of_H hz
  have hd : deriv (fun z : ℂ => -z⁻¹) z = (z ^ 2)⁻¹ := by
    have := (hasDerivAt_inv h0).neg
    rw [neg_neg] at this
    exact this.deriv
  rw [hd]
  refine ⟨inv_ne_zero (pow_ne_zero 2 h0), ?_⟩
  have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h0
  have hz' : z = (‖z‖ : ℂ) * cis z.arg := (Complex.norm_mul_exp_arg_mul_I z).symm
  have hc : cis (-(2 * z.arg)) * cis z.arg ^ 2 = 1 := by
    unfold cis
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    convert Complex.exp_zero using 2
    push_cast
    ring
  rw [norm_inv, norm_pow]
  have h1 : z ^ 2 = (‖z‖ : ℂ) ^ 2 * cis z.arg ^ 2 := by
    conv_lhs => rw [hz']
    ring
  have h2 : cis z.arg ≠ 0 := Complex.exp_ne_zero _
  rw [h1, mul_inv, eq_comm]
  push_cast
  congr 1
  exact eq_inv_of_mul_eq_one_left hc

theorem tendsto_arg_pos {r : ℝ} (hr : 0 < r) : Tendsto Complex.arg (𝓝[IGBlueprint.H] (r : ℂ)) (𝓝 0) := by
  have h1 : ContinuousAt Complex.arg (r : ℂ) := Complex.continuousAt_arg (Or.inl (by simpa using hr))
  have h2 := h1.tendsto
  rw [Complex.arg_ofReal_of_nonneg hr.le] at h2
  exact h2.mono_left nhdsWithin_le_nhds

theorem tendsto_arg_neg {r : ℝ} (hr : r < 0) : Tendsto Complex.arg (𝓝[IGBlueprint.H] (r : ℂ)) (𝓝 π) := by
  have h1 := Complex.continuousWithinAt_arg_of_re_neg_of_im_zero (z := (r : ℂ)) (by simpa using hr)
    (Complex.ofReal_im r)
  have h2 := h1.tendsto
  rw [Complex.arg_ofReal_of_neg hr] at h2
  exact h2.mono_left (nhdsWithin_mono _ fun z hz => (show (0 : ℝ) < z.im from hz).le)

/-- The chart near a real point with a real value. -/
theorem coord_tendsto (hG : Geo f q) {x y : ℝ} (he : f (realPt x) = realPt y) :
    Tendsto (localCoord f) (𝓝[IGBlueprint.H] (x : ℂ)) (𝓝[IGBlueprint.H] (y : ℂ)) := by
  have h1 : Tendsto pt (𝓝[IGBlueprint.H] (x : ℂ)) (𝓝[closure half] (realPt x)) :=
    tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.tendsto (x : ℂ)).mono_left
      nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun z hz => subset_closure ⟨z, hz, rfl⟩⟩
  have h2 := (hG.cont _ (N7_3Fin.realPt_mem x)).tendsto.comp h1
  rw [he] at h2
  exact tendsto_nhdsWithin_iff.2 ⟨(N4_5.continuousAt_value (OnePoint.coe_ne_infty (y : ℂ))).tendsto.comp h2,
    eventually_nhdsWithin_of_forall fun w hw => (hG.pt_coord hw).1⟩

theorem jinv_tendsto {r : ℝ} (hr : r ≠ 0) :
    Tendsto (fun z : ℂ => -z⁻¹) (𝓝[IGBlueprint.H] (r : ℂ)) (𝓝[IGBlueprint.H] ((-r⁻¹ : ℝ) : ℂ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun w hw => jinv_mem hw⟩
  have h1 : Tendsto (fun z : ℂ => -z⁻¹) (𝓝 (r : ℂ)) (𝓝 (-(r : ℂ)⁻¹)) :=
    (tendsto_inv₀ (Complex.ofReal_ne_zero.2 hr)).neg
  have h2 : ((-r⁻¹ : ℝ) : ℂ) = -(r : ℂ)⁻¹ := by push_cast; rfl
  rw [h2]
  exact h1.mono_left nhdsWithin_le_nhds

/-- **The signed retained field is the signed first field read in the inverted chart.** -/
theorem signed_read (hG : Geo f q) (hf : Hol f) (hR : Read422 k f q h h') :
    ∃ γ : ℂ → ℝ, Lift IGBlueprint.H (localCoord (inv422 f)) γ ∧
      (∀ r : ℝ, 0 < r → Vis422 f q r → Tendsto γ (𝓝[IGBlueprint.H] (r : ℂ)) (𝓝 0)) ∧
      signedIn k h' = pullAdd hWin (localCoord (inv422 f)) (fun z => chi k * γ z) (signedIn k h) := by
  obtain ⟨α, hα, hα0, rfl⟩ := hR
  have hc := hG.conf hf
  have hJ := conf_inv hG hf
  have hO : IsOpen IGBlueprint.H := hWin.isOpen
  have hw : MapsTo (fun z => localCoord f (-z⁻¹)) IGBlueprint.H IGBlueprint.H :=
    fun z hz => hc.maps (jinv_mem hz)
  -- the argument
  have l1 := N14_1.lift_comp_on hO hO hc.hol conf_jinv.hol conf_jinv.maps hα lift_jinv
  have l2 := N14_1.lift_comp_on hO hO conf_jinv.hol (hc.hol.comp conf_jinv.hol conf_jinv.maps) hw
    lift_jinv l1
  have heq : EqOn ((fun z => -z⁻¹) ∘ localCoord f ∘ fun z => -z⁻¹) (localCoord (inv422 f))
      IGBlueprint.H := fun z hz => (inv422_up hG hz).2.1.symm
  have l3 := lift_congr hO l2 heq
  refine ⟨fun z => -(2 * (localCoord f (-z⁻¹)).arg) + (α (-z⁻¹) + -(2 * z.arg)) + 2 * π,
    ⟨l3.1.add continuousOn_const, fun z hz => argOf_period (l3.2 z hz)⟩, fun r hr hv => ?_, ?_⟩
  · obtain ⟨y, hy, h1, h2, -, -⟩ := hv.value hG (side_right hr)
    have hy0 : y < 0 := by
      have : 0 < (-1 : ℝ) * y := hy
      linarith
    have t1 := jinv_tendsto hr.ne'
    have t2 := (tendsto_arg_neg hy0).comp ((coord_tendsto hG h1).comp t1)
    have t3 := (hα0 _ _ (ray_inv (side_right hr)) y h1 h2).comp t1
    have t4 := (((t2.const_mul 2).neg.add (t3.add ((tendsto_arg_pos hr).const_mul 2).neg)).add
      (tendsto_const_nhds (x := 2 * π)))
    have e : -(2 * π) + (0 + -(2 * 0)) + 2 * π = 0 := by ring
    rw [e] at t4
    exact t4
  · have ha : ContinuousOn (fun z => chi k * α z) IGBlueprint.H := continuousOn_const.mul hα.1
    have harg : ContinuousOn Complex.arg IGBlueprint.H := fun z hz =>
      (Complex.continuousAt_arg (Or.inr (show (0 : ℝ) < z.im from hz).ne')).continuousWithinAt
    have hb : ContinuousOn (fun z : ℂ => chi k * (π - 2 * z.arg)) IGBlueprint.H :=
      continuousOn_const.mul (continuousOn_const.sub (continuousOn_const.mul harg))
    have hγ : ContinuousOn (fun z => chi k * (-(2 * (localCoord f (-z⁻¹)).arg) +
        (α (-z⁻¹) + -(2 * z.arg)) + 2 * π)) IGBlueprint.H :=
      continuousOn_const.mul (l3.1.add continuousOn_const)
    have e1 : -(pullAdd hWin (localCoord f) (fun z => -(chi k * α z)) h) =
        pullAdd hWin (localCoord f) (fun z => chi k * α z) (-h) :=
      (N34_5FinDsk.pull_neg hc.hol hc.inj hc.maps ha h).symm
    unfold signedIn
    rw [e1, hc.pullAdd_comp conf_jinv ha hb, conf_jinv.pullAdd_comp hJ hb hγ]
    refine pullAdd_congr (fun z hz => ?_) (fun z hz => ?_) (-h)
    · show localCoord f (-z⁻¹) = -(localCoord (inv422 f) z)⁻¹
      rw [(inv422_up hG hz).2.1, inv_neg, neg_neg, inv_inv]
    · have h1 : (localCoord (inv422 f) z).arg = π - (localCoord f (-z⁻¹)).arg := by
        rw [(inv422_up hG hz).2.1]
        exact N43_3Fin.arg_J (hw hz)
      show chi k * α (-z⁻¹) + chi k * (π - 2 * z.arg) = chi k * (π - 2 * (localCoord (inv422 f) z).arg) +
        chi k * (-(2 * (localCoord f (-z⁻¹)).arg) + (α (-z⁻¹) + -(2 * z.arg)) + 2 * π)
      rw [h1]
      ring

theorem near_real {R x : ℝ} (hx : |x| < R) :
    𝓝[IGBlueprint.H ∩ ball (0 : ℂ) R] (x : ℂ) = 𝓝[IGBlueprint.H] (x : ℂ) :=
  nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (isOpen_ball.mem_nhds (Sym.mem_ball_real.2 hx)))

/-- **The local field of the tip chord is the local field of the old path**, in a common disc
coordinate. -/
theorem local_field {K : ℝ} (hK : 0 < K) (hG : Geo f q) (hf : Hol f)
    (hR : Read422 (dual K) f q h h') {R r : ℝ} (hrR : r ≤ R) {Q E : ℂ → ℂ} (hQ : Sym R Q)
    (hE : Sym R E) {a β : ℂ → ℝ} (ha : Lift (ball 0 R) Q a) (ha0 : ∀ x : ℝ, |x| < R → a x = 0)
    (hβ : Lift (ball 0 R) E β) (hβ0 : ∀ x : ℝ, |x| < R → β x = 0)
    (hrel : ∀ z ∈ ball (0 : ℂ) R, 0 ≤ z.im → inv422 f (pt (E z)) = pt (Q z))
    (hvis : ∀ x : ℝ, |x| < R → x ≠ 0 → Vis422 f q (E x).re) :
    coordField (hCap r) Q a (chi K) (signedIn (dual K) h) =
      coordField (hCap r) E β (chi K) (signedIn (dual K) h') := by
  obtain ⟨γ, hγ, hγ0, e⟩ := signed_read hG hf hR
  have hJ := conf_inv hG hf
  have hO : IsOpen IGBlueprint.H := hWin.isOpen
  set D := IGBlueprint.H ∩ ball (0 : ℂ) R with hD
  have hDo : IsOpen D := isOpen_hball R
  have hEm : MapsTo E D IGBlueprint.H := fun z hz => hE.up z hz.2 hz.1
  have hEd : DifferentiableOn ℂ E D := hE.diff.mono inter_subset_right
  have hrel' : EqOn (localCoord (inv422 f) ∘ E) Q D := fun z hz => by
    show value (inv422 f (pt (E z))) = Q z
    rw [hrel z hz.2 (show (0 : ℝ) < z.im from hz.1).le]
    rfl
  have l1 := lift_congr hDo (N14_1.lift_comp_on hDo hO hJ.hol hEd hEm hγ
    (lift_mono hβ inter_subset_right)) hrel'
  have l2 : Lift D Q a := lift_mono ha inter_subset_right
  -- both arguments vanish at a positive point
  have hx0 : 0 < R / 2 := half_pos hQ.pos
  have hx : |R / 2| < R := by rw [abs_of_pos hx0]; linarith [hQ.pos]
  have hnb : (𝓝[D] ((R / 2 : ℝ) : ℂ)).NeBot := by
    rw [hD, near_real hx]
    exact N6_4Fin.Cut.neBot_H _
  have hcont : ∀ {g : ℂ → ℝ}, ContinuousOn g (ball (0 : ℂ) R) → (∀ x : ℝ, |x| < R → g x = 0) →
      Tendsto g (𝓝[D] ((R / 2 : ℝ) : ℂ)) (𝓝 0) := fun {g} hg hg0 => by
    have h1 := (hg.continuousAt (isOpen_ball.mem_nhds (Sym.mem_ball_real.2 hx))).tendsto
    rw [hg0 _ hx] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have hEx : 0 < (E ((R / 2 : ℝ) : ℂ)).re := by
    have h1 := hE.strictMono (show |(0 : ℝ)| < R by rw [abs_zero]; exact hQ.pos) hx hx0
    simp only [Complex.ofReal_zero, hE.zero, Complex.zero_re] at h1
    exact h1
  have hEt : Tendsto E (𝓝[D] ((R / 2 : ℝ) : ℂ))
      (𝓝[IGBlueprint.H] ((E ((R / 2 : ℝ) : ℂ)).re : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun z hz => hEm hz⟩
    rw [← hE.real_eq hx]
    exact (hE.diff.continuousOn.continuousAt
      (isOpen_ball.mem_nhds (Sym.mem_ball_real.2 hx))).tendsto.mono_left nhdsWithin_le_nhds
  have t1 := ((hγ0 _ hEx (hvis _ hx hx0.ne')).comp hEt).add (hcont hβ.1 hβ0)
  rw [add_zero] at t1
  have hae : EqOn (fun z => γ (E z) + β z) a D :=
    N14_1.lift_eq_of_common_limit (preconnected_hball R) l1 l2 t1 (hcont ha.1 ha0)
  have hsub : points (hCap r) ⊆ D := by
    rw [points_hCap]
    exact halfDisk_sub r hrR
  have hχ : chi (dual K) = -chi K := N72_10.chi_dual_eq_neg hK
  have e2 : signedIn (dual K) h' =
      coordField hWin (localCoord (inv422 f)) γ (chi K) (signedIn (dual K) h) := by
    rw [e, hχ]
    rfl
  rw [e2]
  exact (N14_1.coordField_comp_on (U := hWin) (V := hWin) (W := hCap r) (chi K) hJ.hol hJ.inj hJ.maps
    hγ.1 (hEd.mono hsub) ((hE.inj.mono inter_subset_right).mono hsub) (hEm.mono_left hsub)
    (hβ.1.mono (hsub.trans inter_subset_right)) (hrel'.mono hsub) (hae.mono hsub) _).symm

end IGBlueprint.Lib.N42_2
