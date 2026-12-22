import IGBlueprint.Lib.N34_2_Inverse
import IGBlueprint.Lib.N21_3ExtLog
import IGBlueprint.Lib.N21_2PullRestrict
import IGBlueprint.Lib.N21_2AnchorRestrict
import IGBlueprint.Lib.N21_2ExteriorRechart
import IGBlueprint.Lib.N29_1PullScale

/-! Node 34.2, card 37: the chart of the inverted field at time `s` is the reduced punctured
disk chart of the inward chain. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_2

/-- A holomorphic logarithm of `1` on the punctured disc which tends to `0` at the puncture
vanishes. -/
private theorem punctured_log_zero {u : ℂ → ℂ}
    (hd : DifferentiableOn ℂ u (ball 0 1 \ {0}))
    (he : ∀ z ∈ ball (0:ℂ) 1 \ {0}, Complex.exp (u z) = 1)
    (h0 : Tendsto u (𝓝[≠] 0) (𝓝 0)) : ∀ z ∈ ball (0:ℂ) 1 \ {0}, u z = 0 := by
  have hopen : IsOpen (ball (0:ℂ) 1 \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have hconn : IsPreconnected (ball (0:ℂ) 1 \ {0}) := by
    have him : (fun q : ℝ × ℝ => (q.1 : ℂ) * Complex.exp (q.2 * Complex.I)) ''
        (Ioo 0 1 ×ˢ univ) = ball (0:ℂ) 1 \ {0} := by
      ext z
      constructor
      · rintro ⟨⟨a, t⟩, ⟨ha, -⟩, rfl⟩
        refine ⟨?_, ?_⟩
        · rw [mem_ball_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha.1]
          exact ha.2
        · exact mul_ne_zero (Complex.ofReal_ne_zero.2 ha.1.ne') (Complex.exp_ne_zero _)
      · rintro ⟨hz, hz0⟩
        exact ⟨(‖z‖, z.arg), ⟨⟨norm_pos_iff.2 hz0, mem_ball_zero_iff.1 hz⟩, mem_univ _⟩,
          Complex.norm_mul_exp_arg_mul_I z⟩
    rw [← him]
    exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (by fun_prop)
  have hder : EqOn (deriv u) 0 (ball 0 1 \ {0}) := by
    intro z hz
    have hu := (hd.differentiableAt (hopen.mem_nhds hz)).hasDerivAt
    have h1 : HasDerivAt (fun w => Complex.exp (u w)) 0 z :=
      (hasDerivAt_const z (1:ℂ)).congr_of_eventuallyEq
        (eventuallyEq_of_mem (hopen.mem_nhds hz) he)
    exact (mul_eq_zero.1 (hu.cexp.unique h1)).resolve_left (Complex.exp_ne_zero _)
  intro z hz
  have hev : ∀ᶠ w in 𝓝[≠] (0:ℂ), w ∈ ball (0:ℂ) 1 \ {0} := by
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0:ℂ) one_pos), self_mem_nhdsWithin]
      with w h1 h2
    exact ⟨h1, h2⟩
  have hc : Tendsto u (𝓝[≠] 0) (𝓝 (u z)) :=
    tendsto_const_nhds.congr' (hev.mono fun w hw =>
      hopen.is_const_of_deriv_eq_zero hconn hd hder hz hw)
  exact tendsto_nhds_unique hc h0

/-- Adding a constant to the correction of a chart pullback shifts the field. -/
private theorem pullAdd_add_const {U V : Window} {f : ℂ → ℂ} {b : ℂ → ℝ}
    (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V))
    (hm : MapsTo f (points V) (points U)) (hb : ContinuousOn b (points V)) (c : ℝ)
    (H : Fld U) : pullAdd V f (fun z => b z + c) H = shift (pullAdd V f b H) c := by
  obtain ⟨P, hPs, hP, -, hPj⟩ := N4_6FieldCompose.pullAdd_rule hd hi hm hb
  obtain ⟨Q, hQs, hQ, -, hQj⟩ := N4_6FieldCompose.pullAdd_rule (b := fun z => b z + c) hd hi hm
    (hb.add continuousOn_const)
  apply DFunLike.ext
  intro φ
  have he : Q φ = P φ := by
    ext y
    by_cases hy : y ∈ f '' points V
    · obtain ⟨z, hz, rfl⟩ := hy
      have hne : deriv f z ≠ 0 := QuantumZipper.CA.deriv_ne_zero_of_injOn V.isOpen hd hi hz
      exact mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 hne))
        ((hQj φ z hz).trans (hPj φ z hz).symm)
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hQs φ h)),
        image_eq_zero_of_notMem_tsupport (fun h => hy (hPs φ h))]
  have hint : (∫ z, (b z + c) * φ z) = (∫ z, b z * φ z) + c * mass φ := by
    have h1 := N4_6FieldCompose.integrable_mul_test hb φ
    have h2 := N4_6FieldCompose.integrable_mul_test (U := V) (a := fun _ => c)
      continuousOn_const φ
    simp only [add_mul]
    rw [integral_add h1 h2, integral_const_mul]
    rfl
  rw [N21_2.shift_apply_window, hQ, hP, he, hint]
  ring

theorem InvertedChart (p : Seed) (hp : p.good) (e : Inward) (he : e.chain) (X : PlaneRay)
    (hg : X.generated) (hi : e.inverts X) (s : ℝ) (h : WPField p.r) :
    (reduceField p.r (pullAdd deletedPlane (fun z => z⁻¹) (fun _ => p.σ*π) (-(h).rep))).inChart punctured (localCoord (X.inv s))
        (fun z => -X.chartTerm p s (localCoord (X.inv s) z)) =
      reduceField p.r (restrictField punctured (shift (e.diskField p s h.rep) (-p.P))) := by
  have hr : 0 < p.r := N21_2.seed_r_pos hp
  have hf : reciprocalDisk (X.trace s) s (X.inv s) := ((hg s).2.2.2 s le_rfl).2.1.1
  obtain ⟨hFv, hFd, hFi, hF0, hFder⟩ := disk_chart e s (he.2.2.2.1 s)
  set F := localCoord (e.f s) with hFdef
  set J := localCoord (X.inv s) with hJdef
  have hchart : J = N21_3.chart (X.inv s) := rfl
  have hbij := N21_3.isConformalBijection_chart hf
  rw [← hchart] at hbij
  have hopen : IsOpen (ball (0:ℂ) 1 \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have hFne : ∀ z ∈ ball (0:ℂ) 1 \ {0}, F z ≠ 0 := fun z hz h0 =>
    hz.2 (hFi hz.1 (mem_ball_self one_pos) (h0.trans hF0.symm))
  have hJF : ∀ z ∈ ball (0:ℂ) 1 \ {0}, J z ≠ 0 ∧ (J z)⁻¹ = F z := by
    intro z hz
    have h1 : X.inv s (pt z) = pt (J z) := N21_3.chart_spec hf (w := z) hz
    have h2 : invert (X.inv s (pt z)) = pt (F z) := (hi.2.2 s z hz.1).trans (hFv z hz.1)
    rw [h1] at h2
    change (if J z = 0 then pole else pt (J z)⁻¹) = pt (F z) at h2
    by_cases h0 : J z = 0
    · rw [if_pos h0] at h2
      exact absurd h2.symm (N21_3.pt_ne_pole _)
    · rw [if_neg h0] at h2
      exact ⟨h0, N21_3.pt_injective h2⟩
  -- the two logarithms on the disc
  have hexps : (Real.exp s : ℂ) * (Real.exp (-s) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
  have hes : (Real.exp s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos s).ne'
  have hcs : Complex.exp (((-s : ℝ)) : ℂ) * (Real.exp s : ℂ) = 1 := by
    rw [← Complex.ofReal_exp, mul_comm, hexps]
  have hlog : ∀ (g : ℂ → ℂ), DifferentiableOn ℂ g (ball 0 1) → (∀ w ∈ ball (0:ℂ) 1, g w ≠ 0) →
      g 0 = (Real.exp (-s) : ℂ) → ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 1) ∧
        G 0 = ((-s : ℝ) : ℂ) ∧ ∀ w ∈ ball (0:ℂ) 1, Complex.exp (G w) = g w := by
    intro g hgd hgn hg0
    obtain ⟨L, hLd, hL0, hLe⟩ := N21_3.exists_log_ball (h := fun w => (Real.exp s : ℂ) * g w)
      (hgd.const_mul _) (fun w hw => mul_ne_zero hes (hgn w hw)) (by rw [hg0, hexps])
    refine ⟨fun w => L w + ((-s : ℝ) : ℂ), hLd.add_const _, by simp [hL0], fun w hw => ?_⟩
    rw [Complex.exp_add, hLe w hw, mul_comm, ← mul_assoc, hcs, one_mul]
  have hD : (D : Set ℂ) = ball 0 1 := rfl
  have hl : DifferentiableOn ℂ (logRatio D F (-s)) (ball 0 1) ∧
      logRatio D F (-s) 0 = ((-s : ℝ) : ℂ) ∧ ∀ w ∈ ball (0:ℂ) 1,
        Complex.exp (logRatio D F (-s) w) = if w = 0 then deriv F 0 else F w / w := by
    have heq : (fun w => if w = 0 then deriv F 0 else F w / w) = dslope F 0 := by
      funext w
      by_cases hw : w = 0
      · rw [if_pos hw, hw, dslope_same]
      · rw [if_neg hw, dslope_of_ne _ hw, slope_def_field, hF0, sub_zero, sub_zero]
    have hex := hlog (fun w => if w = 0 then deriv F 0 else F w / w)
      (by rw [heq]; exact (Complex.differentiableOn_dslope (ball_mem_nhds 0 one_pos)).2 hFd)
      (fun w hw => by
        by_cases h0 : w = 0
        · rw [if_pos h0, hFder]
          exact Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
        · rw [if_neg h0]
          exact div_ne_zero (hFne w ⟨hw, h0⟩) h0)
      (by rw [if_pos rfl, hFder])
    exact Classical.epsilon_spec hex
  have hd' : DifferentiableOn ℂ (logDeriv D F (-s)) (ball 0 1) ∧
      logDeriv D F (-s) 0 = ((-s : ℝ) : ℂ) ∧ ∀ w ∈ ball (0:ℂ) 1,
        Complex.exp (logDeriv D F (-s) w) = deriv F w :=
    Classical.epsilon_spec (hlog (deriv F) (hFd.deriv isOpen_ball)
      (fun w hw => QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball hFd hFi hw) hFder)
  set l := logRatio D F (-s) with hldef
  set d := logDeriv D F (-s) with hddef
  -- the two exterior logarithms along the chart
  have hQ := N21_3.extLog_Q_spec hf
  have hL := N21_3.extLog_L_spec hf
  set Q := X.extLog s (fun x => x * X.jCoord s x / Real.exp s) with hQdef
  set L := X.extLog s (fun x => -x^2 * deriv (X.jCoord s) x / Real.exp s) with hLdef
  have hJext : MapsTo J (ball 0 1 \ {0}) (X.exterior s) := by
    intro z hz
    rw [← N21_3.exterior_eq hf]
    exact ⟨z, hz, rfl⟩
  have hJd : DifferentiableOn ℂ J (ball 0 1 \ {0}) := hbij.1
  have hJi : InjOn J (ball 0 1 \ {0}) := hbij.2.injOn
  have hjJ : ∀ z ∈ ball (0:ℂ) 1 \ {0}, X.jCoord s (J z) = z := fun z hz =>
    N21_3.jCoord_chart hf (w := z) hz
  have hJcc : Tendsto J (𝓝[≠] 0) (cocompact ℂ) := by
    have hev : ∀ᶠ w in 𝓝[≠] (0:ℂ), w ∈ ball (0:ℂ) 1 \ {0} := by
      filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0:ℂ) one_pos), self_mem_nhdsWithin]
        with w h1 h2
      exact ⟨h1, h2⟩
    have hF00 : Tendsto F (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, hev.mono fun w hw => hFne w hw⟩
      have hc := (hFd.differentiableAt (ball_mem_nhds 0 one_pos)).continuousAt
      have := hc.tendsto
      rw [hF0] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h1 : Tendsto (fun w => (F w)⁻¹) (𝓝[≠] 0) (cocompact ℂ) := by
      rw [← Metric.cobounded_eq_cocompact]
      exact tendsto_inv₀_nhdsNE_zero.comp hF00
    exact h1.congr' (hev.mono fun w hw => by rw [← (hJF w hw).2, inv_inv])
  have hsub : ball (0:ℂ) 1 \ {0} ⊆ ball 0 1 := sdiff_subset
  have hlim : ∀ (G g : ℂ → ℂ), Tendsto G (cocompact ℂ) (𝓝 0) →
      DifferentiableOn ℂ g (ball 0 1) → g 0 = ((-s : ℝ) : ℂ) →
      Tendsto (fun z => G (J z) + g z + (s : ℂ)) (𝓝[≠] 0) (𝓝 0) := by
    intro G g hG hgd hg0
    have h1 := hG.comp hJcc
    have h2 := ((hgd.differentiableAt (ball_mem_nhds 0 one_pos)).continuousAt.tendsto).mono_left
      (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))
    have := (h1.add h2).add_const (s : ℂ)
    rw [hg0] at this
    simpa using this
  have hQJ : ∀ z ∈ ball (0:ℂ) 1 \ {0}, Q (J z) = -l z - s := by
    intro z hz
    have := punctured_log_zero (u := fun z => Q (J z) + l z + (s : ℂ))
      (((hQ.1.comp hJd hJext).add (hl.1.mono hsub)).add_const _) (fun w hw => by
        have h1 := hQ.2.2 _ (hJext hw)
        have h2 := hl.2.2 w (hsub hw)
        have hw0 : w ≠ 0 := hw.2
        have h3 : J w = (F w)⁻¹ := by rw [← (hJF w hw).2, inv_inv]
        rw [if_neg hw0] at h2
        rw [Complex.exp_add, Complex.exp_add, h1, h2, hjJ w hw, h3, ← Complex.ofReal_exp]
        have := hFne w hw
        field_simp) (hlim Q l hQ.2.1 hl.1 hl.2.1) z hz
    linear_combination this
  have hLJ : ∀ z ∈ ball (0:ℂ) 1 \ {0}, L (J z) = -d z - s := by
    intro z hz
    have := punctured_log_zero (u := fun z => L (J z) + d z + (s : ℂ))
      (((hL.1.comp hJd hJext).add (hd'.1.mono hsub)).add_const _) (fun w hw => by
        have h1 := hL.2.2 _ (hJext hw)
        have h2 := hd'.2.2 w (hsub hw)
        have h3 : J w = (F w)⁻¹ := by rw [← (hJF w hw).2, inv_inv]
        have hFw := hFne w hw
        have hF' : deriv F w ≠ 0 :=
          QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball hFd hFi (hsub hw)
        have hJder : deriv J w = -deriv F w / F w ^ 2 := by
          have h4 : J =ᶠ[𝓝 w] fun v => (F v)⁻¹ :=
            eventuallyEq_of_mem (hopen.mem_nhds hw) fun v hv => by
              rw [← (hJF v hv).2, inv_inv]
          have h5 := (hFd.differentiableAt (isOpen_ball.mem_nhds (hsub hw))).hasDerivAt
          exact ((h5.inv hFw).congr_of_eventuallyEq h4).deriv
        have hjder : deriv (X.jCoord s) (J w) = (deriv J w)⁻¹ := by
          have h4 := (N21_3.hasDerivAt_jCoord hf (hJext hw)).deriv
          rw [hjJ w hw] at h4
          rw [h4]
          rfl
        rw [Complex.exp_add, Complex.exp_add, h1, h2, hjder, hJder, h3, ← Complex.ofReal_exp]
        field_simp) (hlim L d hL.2.1 hd'.1 hd'.2.1) z hz
    linear_combination this
  -- the fields
  set g : ℂ → ℝ := fun u => p.a*(l u).im + p.b*(l u).re - p.σ*(d u).im with hgdef
  have hgc : ContinuousOn g (ball 0 1) := by
    have h1 := hl.1.continuousOn
    have h2 := hd'.1.continuousOn
    exact ((continuousOn_const.mul (Complex.continuous_im.comp_continuousOn h1)).add
      (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn h1))).sub
      (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn h2))
  have hchartTerm : ∀ z ∈ ball (0:ℂ) 1 \ {0}, -X.chartTerm p s (J z) = g z + π * p.σ := by
    intro z hz
    have h1 : X.chartTerm p s (J z) =
        p.a*(Q (J z)).im - p.σ*(L (J z)).im + p.b*(Q (J z)).re + p.b*s - π*p.σ := rfl
    rw [h1, hQJ z hz, hLJ z hz]
    simp only [hgdef, Complex.sub_im, Complex.neg_im, Complex.sub_re, Complex.neg_re,
      Complex.ofReal_im, Complex.ofReal_re]
    ring
  have hP : p.P = -(2 * π * p.σ) := by
    have h4 : Real.sqrt (16 / p.q) = 4 / Real.sqrt p.q := by
      rw [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 16), show (16:ℝ) = 4^2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have h5 : Real.sqrt p.q ≠ 0 := (Real.sqrt_pos.2 hp.1).ne'
    have h6 : chi (dual p.q) = -chi p.q := by
      show QuantumZipper.chiC (16 / p.q) = -QuantumZipper.chiC p.q
      unfold QuantumZipper.chiC
      rw [h4]
      field_simp
      ring
    show 2 * π * chi (dual p.q) = -(2 * π * chi p.q)
    rw [h6]
    ring
  have hpp : points punctured = ball (0:ℂ) 1 \ {0} := N21_2.points_punctured_disk
  have hpd' : points deletedPlane = ({0}ᶜ : Set ℂ) := isOpen_compl_singleton.interior_eq
  have hpw : points dWin = ball (0:ℂ) 1 := isOpen_ball.interior_eq
  have hW : punctured ≤ dWin := by
    change points punctured ⊆ points dWin
    rw [hpp, hpw]
    exact hsub
  have hFd1 : DifferentiableOn ℂ F (points dWin) := by rw [hpw]; exact hFd
  have hFi1 : InjOn F (points dWin) := by rw [hpw]; exact hFi
  have hgc1 : ContinuousOn g (points dWin) := by rw [hpw]; exact hgc
  have hFd2 : DifferentiableOn ℂ F (points punctured) := by rw [hpp]; exact hFd.mono hsub
  have hFi2 : InjOn F (points punctured) := by rw [hpp]; exact hFi.mono hsub
  have hgc2 : ContinuousOn g (points punctured) := by rw [hpp]; exact hgc.mono hsub
  have hJd2 : DifferentiableOn ℂ J (points punctured) := by rw [hpp]; exact hJd
  have hJi2 : InjOn J (points punctured) := by rw [hpp]; exact hJi
  have hJm : MapsTo J (points punctured) (points deletedPlane) := by
    rw [hpp, hpd']
    exact fun z hz => (hJF z hz).1
  have hm1 : MapsTo F (points dWin) (points (⊤ : Window)) := fun _ _ => mem_univ _
  have hm2 : MapsTo F (points punctured) (points (⊤ : Window)) := fun _ _ => mem_univ _
  set G : Fld ⊤ := -(h).rep with hGdef
  set k := pullAdd deletedPlane (fun z => z⁻¹) (fun _ => p.σ*π) G with hkdef
  have hne : (points deletedPlane).Nonempty := by
    rw [hpd']
    exact ⟨1, one_ne_zero⟩
  obtain ⟨φ, hφ⟩ := N25_2Pin.exists_mass_one hne
  obtain ⟨j, hj⟩ := N25_2Pin.reduce_eq_iff.mp
    (N21_2.rep_spec_window hr hφ (reduceField p.r k)).1.symm
  show reduceField p.r (pullAdd punctured J (fun z => -X.chartTerm p s (J z))
      (reduceField p.r k).rep) = _
  have hJc : ContinuousOn (fun z => g z + π * p.σ) (points punctured) := hgc2.add continuousOn_const
  have hleft : pullAdd punctured J (fun z => -X.chartTerm p s (J z)) (reduceField p.r k).rep =
      shift (pullAdd punctured F (fun z => g z + -p.P) G) (j * p.r) := by
    rw [N29_1.pullAdd_eqOn (f' := J) (g' := fun z => g z + π * p.σ) (fun _ _ => rfl)
      (fun z hz => hchartTerm z (hpp ▸ hz)), hj,
      N21_2.pullAdd_shift_window hJd2 hJi2 hJm hJc, hkdef,
      N4_6FieldCompose.pullAdd_comp (U := ⊤) (V := deletedPlane) (W := punctured)
        (by rw [hpd']; exact differentiableOn_inv) inv_injective.injOn
        (fun _ _ => mem_univ _) continuousOn_const hJd2 hJi2 hJm hJc]
    congr 1
    refine N29_1.pullAdd_eqOn (fun z hz => (hJF z (hpp ▸ hz)).2) (fun z hz => ?_) G
    show p.σ * π + (g z + π * p.σ) = g z + -p.P
    rw [hP]
    ring
  have hright : restrictField punctured (shift (e.diskField p s h.rep) (-p.P)) =
      pullAdd punctured F (fun z => g z + -p.P) G := by
    have h1 : e.diskField p s h.rep = pullAdd dWin F g G := rfl
    rw [h1, ← N21_2.pullAdd_shift_window hFd1 hFi1 hm1 hgc1,
      N21_2.restrictField_pullAdd hW hFd1 hFi1 hm1 hgc1,
      N21_2.pullAdd_shift_window hFd2 hFi2 hm2 hgc2,
      pullAdd_add_const hFd2 hFi2 hm2 hgc2]
  rw [hleft, hright]
  exact (Quot.sound ⟨(j:ℤ), rfl⟩).symm

end IGBlueprint.Lib.N34_2
