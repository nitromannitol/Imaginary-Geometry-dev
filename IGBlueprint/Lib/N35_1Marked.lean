import IGBlueprint.Lib.N35_1Defs
import IGBlueprint.Lib.N35_1Swept
import IGBlueprint.Lib.N4_7
import IGBlueprint.Lib.N29_7Components
import LQGMetric.Field.StandardBorelRange

/-! Node 35.1, step 5 (IG.tex lines 16143-16160): two views with the same growth give the same field
on every swept disk. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric LQGMetric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_1

open IGBlueprint IGBlueprint.Lib

variable {Ω : Type} [MeasurableSpace Ω] {a : ℂ} {R m θ : ℝ}
  {P : Measure Ω} {z w : ℕ → ℂ} {A B : View351 a R Ω}

/-- The image of the ball under `v ↦ R/(v-a)`, written through the inverse map. -/
def pushed351 (a : ℂ) (R : ℝ) (o : ℂ) (s : ℝ) : Set ℂ := {z | z ≠ 0 ∧ a + (R:ℂ)/z ∈ ball o s}

theorem isOpen_pushed351 (o : ℂ) (s : ℝ) : IsOpen (pushed351 a R o s) := by
  have hc : ContinuousOn (fun z : ℂ => a + (R:ℂ)/z) {0}ᶜ :=
    continuousOn_const.add (continuousOn_const.div continuousOn_id fun z hz => hz)
  exact hc.isOpen_inter_preimage isOpen_compl_singleton isOpen_ball

theorem isOpen_exterior351 : IsOpen {v : ℂ | R < ‖v-a‖} :=
  isOpen_lt continuous_const (continuous_id.sub continuous_const).norm

theorem isOpen_punct351 : IsOpen (D \ {(0:ℂ)}) := Metric.isOpen_ball.sdiff isClosed_singleton

theorem punct_le351 : punctured ≤ dWin := by
  intro z hz
  have h1 : z ∈ D \ {(0:ℂ)} := by
    rwa [show (z ∈ punctured) = (z ∈ D \ {(0:ℂ)}) from
      congrArg (fun S : Set ℂ => z ∈ S) (N29_7.points_win isOpen_punct351)] at hz
  show z ∈ interior D
  rw [show interior D = D from Metric.isOpen_ball.interior_eq]
  exact h1.1

theorem push_pushed351 (hR : 0 < R) {o : ℂ} {s : ℝ} {z : ℂ} (hz : z ∈ pushed351 a R o s) :
    push351 a R (a + (R:ℂ)/z) = z := by
  have hR' : (R:ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
  unfold push351
  have := hz.1
  field_simp
  rw [add_sub_cancel_left]
  field_simp

theorem inv_norm351 (hR : 0 < R) (z : ℂ) (hz : R < ‖(a + (R:ℂ)/z) - a‖) :
    z ∈ D \ {(0:ℂ)} := by
  rw [add_sub_cancel_left, norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le] at hz
  have h0 : z ≠ 0 := by
    rintro rfl
    simp at hz
    linarith
  have hn : 0 < ‖z‖ := norm_pos_iff.2 h0
  rw [lt_div_iff₀ hn] at hz
  refine ⟨?_, h0⟩
  show z ∈ Metric.ball (0:ℂ) 1
  rw [mem_ball_zero_iff]
  nlinarith

theorem pushed_punct351 (hR : 0 < R) {o : ℂ} {s : ℝ}
    (hs : ball o s ⊆ {v : ℂ | R < ‖v-a‖}) : pushed351 a R o s ⊆ D \ {(0:ℂ)} :=
  fun z hz => inv_norm351 hR z (hs hz.2)

/-- A test on a ball of the sample domain has a test on the pushed ball as its pull back. -/
theorem pull_test351 (hR : 0 < R) {o : ℂ} {s : ℝ} (hs : ball o s ⊆ {v : ℂ | R < ‖v-a‖})
    (ψ : Test (ext351 a R)) (hψ : tsupport ψ ⊆ ball o s) :
    ∃ φ : Test (win (pushed351 a R o s)), ∀ z, φ z =
      if z = 0 then 0 else ψ (a + (R:ℂ)/z) * (R^2 / ‖z‖^4) := by
  obtain ⟨f, hf⟩ : ∃ f : ℂ → ℝ, f = fun z =>
      if z = 0 then 0 else ψ (a + (R:ℂ)/z) * (R^2 / ‖z‖^4) := ⟨_, rfl⟩
  have hR' : (R:ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
  have hK : IsCompact (push351 a R '' tsupport ψ) := by
    refine ψ.hasCompactSupport.image_of_continuousOn ?_
    refine continuousOn_const.div (continuousOn_id.sub continuousOn_const) fun v hv => ?_
    intro h0
    have := hs (hψ hv)
    simp only [mem_setOf_eq] at this
    rw [show v - a = 0 from h0, norm_zero] at this
    linarith
  have hKW : push351 a R '' tsupport ψ ⊆ pushed351 a R o s := by
    rintro _ ⟨v, hv, rfl⟩
    have hva : v - a ≠ 0 := by
      intro h0
      have := hs (hψ hv)
      simp only [mem_setOf_eq] at this
      rw [h0, norm_zero] at this
      linarith
    have e : a + (R:ℂ)/(push351 a R v) = v := by
      unfold push351
      field_simp
      ring
    exact ⟨div_ne_zero hR' hva, e.symm ▸ hψ hv⟩
  have hsup : Function.support f ⊆ push351 a R '' tsupport ψ := by
    intro z hz
    rw [Function.mem_support, hf] at hz
    by_cases h0 : z = 0
    · exact absurd (by simp [h0]) hz
    simp only [if_neg h0] at hz
    refine ⟨a + (R:ℂ)/z, subset_tsupport _ (left_ne_zero_of_mul hz), ?_⟩
    unfold push351
    rw [add_sub_cancel_left]
    field_simp
  have hts : tsupport f ⊆ push351 a R '' tsupport ψ := closure_minimal hsup hK.isClosed
  have hcs : HasCompactSupport f := IsCompact.of_isClosed_subset hK (isClosed_tsupport f) hts
  have h0K : (0:ℂ) ∉ push351 a R '' tsupport ψ := fun h => (hKW h).1 rfl
  have hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f := by
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hx : x = 0
    · have : f =ᶠ[𝓝 x] fun _ => 0 := by
        rw [hx]
        exact (notMem_tsupport_iff_eventuallyEq.1 fun h => h0K (hts h))
      exact contDiffAt_const.congr_of_eventuallyEq this
    have e : f =ᶠ[𝓝 x] fun z => ψ (a + (R:ℂ)/z) * (R^2 / (‖z‖^2)^2) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hx] with z hz
      rw [hf]
      simp only [if_neg (show z ≠ 0 from hz)]
      congr 2
      ring
    refine ContDiffAt.congr_of_eventuallyEq ?_ e
    have h1 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : ℂ => a + (R:ℂ)/z) x := by
      simp only [div_eq_mul_inv]
      exact contDiffAt_const.add (contDiffAt_const.mul (ContDiffAt.inv contDiffAt_id hx))
    refine (ψ.contDiff.contDiffAt.comp x h1).mul (contDiffAt_const.div
      (ContDiffAt.pow (contDiffAt_id.norm_sq ℝ) 2) ?_)
    exact pow_ne_zero _ (pow_ne_zero _ (norm_ne_zero_iff.2 hx))
  have hsupp : tsupport f ⊆ (win (pushed351 a R o s) : Set ℂ) := by
    rw [N29_7.points_win (isOpen_pushed351 o s)]
    exact hts.trans hKW
  refine ⟨⟨f, hsm, hcs, hsupp⟩, fun z => ?_⟩
  exact congrFun hf z

theorem restrict_eq_of_comb351 {U W : Window} (hWU : W ≤ U) (h k : Fld U)
    (hj : ∀ j : CoordJ, h (asTest U (comb W j)) = k (asTest U (comb W j))) :
    ∀ φ : Test W, h (asTest U φ) = k (asTest U φ) := by
  have e : restrictField W h = restrictField W k := by
    apply (measurableEmbedding_pairJ W).injective
    funext j
    show restrictField W h (comb W j) = restrictField W k (comb W j)
    rw [N4_7.restrictField_apply hWU, N4_7.restrictField_apply hWU]
    exact hj j
  intro φ
  have := congrArg (fun T : Fld W => T φ) e
  simpa only [N4_7.restrictField_apply hWU] using this

theorem coe_asTest351 {U W : Window} (hWU : W ≤ U) (φ : Test W) :
    (asTest U φ : ℂ → ℝ) = φ := funext (N4_7.asTest_apply hWU φ)

theorem maximal_spec351 (c : ℝ) :
    (ordinaryInversion 2).good ∧ 0 < (ordinaryInversion 2).r ∧
    Maximal (ordinaryInversion 2) dWin (fun _ => c) (exhauster dWin)
      (maximal (ordinaryInversion 2) dWin (fun _ => c)) := by
  have hq : (ordinaryInversion 2).q = 8 := by norm_num [ordinaryInversion, dual]
  have hρ : (ordinaryInversion 2).ρ = 2 := by norm_num [ordinaryInversion, dual]
  have hp : (ordinaryInversion 2).good := by
    unfold Seed.good
    rw [hq, hρ]
    norm_num
  have hr : 0 < (ordinaryInversion 2).r := by
    unfold Seed.r
    rw [hq, hρ]
    have : 0 < lam 8 := by
      show 0 < π / √8
      positivity
    positivity
  have h22 := n22_1 (ordinaryInversion 2) dWin _ hp (properData_const351 c)
  have hE : Exhausts dWin (exhauster dWin) := Classical.epsilon_spec h22.2.1
  exact ⟨hp, hr, Classical.epsilon_spec (h22.2.2.1 _ hE).exists⟩

/-- IG.tex lines 16146-16156: on equal growth the two disk fields agree on every swept window. -/
theorem disk_eq351 (d : Pair351 P m θ z w A B)
    (h : ∀ᵐ x ∂P, Ray.code dWin (A.growth x) = Ray.code dWin (B.growth x))
    {W : Window} (hW : W ≤ dWin) (n : ℕ) :
    ∀ᵐ x ∂P, points W ⊆ (Ray.code dWin (A.growth x) n).finiteTrace →
      ∀ φ : Test W, A.disk x (asTest dWin φ) = B.disk x (asTest dWin φ) := by
  obtain ⟨hp, hr, hJ⟩ := maximal_spec351 (shift351 θ - m)
  have hm := properData_const351 (shift351 θ - m)
  have h22 := n22_1 (ordinaryInversion 2) dWin _ hp hm
  have hE : Exhausts dWin (exhauster dWin) := Classical.epsilon_spec h22.2.1
  have hdiv := exit_divergent351 (ordinaryInversion 2) hp _ hm hJ
  have one : ∀ j : CoordJ, ∀ᵐ x ∂P, points W ⊆ (Ray.code dWin (A.growth x) n).finiteTrace →
      A.disk x (asTest dWin (comb W j)) = B.disk x (asTest dWin (comb W j)) := by
    intro j
    obtain ⟨G, _, hG⟩ := swept_read351 (ordinaryInversion 2) hp hr dWin _ hm hE hJ hdiv n
      (asTest dWin (comb W j))
    have hsupp : tsupport (asTest dWin (comb W j)) ⊆ points W := by
      rw [coe_asTest351 hW]
      exact (comb W j).tsupport_subset
    have side : ∀ V : View351 a R Ω, Law351 P m θ z w V →
        ∀ᵐ x ∂P, tsupport (asTest dWin (comb W j)) ⊆
          (Ray.code dWin (V.growth x) n).finiteTrace →
          V.disk x (asTest dWin (comb W j)) = G (Ray.code dWin (V.growth x)) := by
      intro V hV
      have hlaw := hV.2.1
      have hG' := hG
      rw [← hlaw.2] at hG'
      exact ae_of_ae_map hlaw.1 hG'
    filter_upwards [side A d.l, side B d.r, h] with x hA hB hc hsub
    have hsA := hsupp.trans hsub
    rw [hA hsA, hB (hc ▸ hsA), hc]
  filter_upwards [ae_all_iff.2 one] with x hx hsub
  exact restrict_eq_of_comb351 hW _ _ fun j => hx j hsub

theorem marked351 (d : Pair351 P m θ z w A B)
    (h : ∀ᵐ x ∂P, Ray.code dWin (A.growth x) = Ray.code dWin (B.growth x)) :
    ∀ᵐ x ∂P, ∀ o s, Swept351 a R (A.growth x) o s →
      Represents (A.sample.field x - B.sample.field x) (Metric.ball o s) (fun _ => 0) := by
  have hR := d.radius
  obtain ⟨T, hTc, hTd⟩ := TopologicalSpace.exists_countable_dense ℂ
  haveI := hTc.to_subtype
  have hpt : points (ext351 a R) = {v : ℂ | R < ‖v-a‖} := N29_7.points_win isOpen_exterior351
  have hsw : ∀ᵐ x ∂P, ∀ q : T, ∀ t : ℚ, ∀ n : ℕ,
      ball (q:ℂ) t ⊆ {v : ℂ | R < ‖v-a‖} →
      pushed351 a R q t ⊆ (Ray.code dWin (A.growth x) n).finiteTrace →
      ∀ φ : Test (win (pushed351 a R q t)),
        A.disk x (asTest dWin φ) = B.disk x (asTest dWin φ) := by
    refine ae_all_iff.2 fun q => ae_all_iff.2 fun t => ae_all_iff.2 fun n => ?_
    by_cases hs : ball (q:ℂ) t ⊆ {v : ℂ | R < ‖v-a‖}
    swap
    · exact ae_of_all _ fun x h1 => absurd h1 hs
    have hW : win (pushed351 a R q t) ≤ dWin := by
      intro y hy
      have hy' : y ∈ pushed351 a R q t := interior_subset hy
      show y ∈ interior D
      rw [show interior D = D from Metric.isOpen_ball.interior_eq]
      exact (pushed_punct351 hR hs hy').1
    filter_upwards [disk_eq351 d h hW n] with x hx _ hsub
    have e : points (win (pushed351 a R q t)) = pushed351 a R q t :=
      N29_7.points_win (isOpen_pushed351 _ _)
    exact hx (by rw [e]; exact hsub)
  filter_upwards [hsw, d.l.2.2, d.r.2.2] with x hx hA hB o s hS ψ hψ
  obtain ⟨hs0, hsext, n, hmaps⟩ := hS
  rw [hpt] at hsext
  -- a rational ball between the support of the test and the swept disk
  obtain ⟨q, t, hψt, hts⟩ : ∃ q : T, ∃ t : ℚ, tsupport ψ ⊆ ball (q:ℂ) t ∧
      ball (q:ℂ) t ⊆ ball o s := by
    obtain ⟨s', hs', hψs⟩ := exists_lt_subset_ball ψ.hasCompactSupport.isClosed hψ
    obtain ⟨ε, hε, hεs⟩ : ∃ ε : ℝ, 0 < ε ∧ ε = (s - max s' 0)/3 :=
      ⟨_, div_pos (sub_pos.2 (max_lt hs' hs0)) (by norm_num), rfl⟩
    obtain ⟨q, hqT, hq⟩ := hTd.exists_dist_lt o hε
    obtain ⟨t, ht1, ht2⟩ := exists_rat_btwn (show max s' 0 + ε < s - ε by rw [hεs]; linarith [max_lt hs' hs0])
    refine ⟨⟨q, hqT⟩, t, hψs.trans (ball_subset_ball' ?_), ball_subset_ball' ?_⟩
    · have := le_max_left s' 0
      linarith
    · rw [dist_comm] at hq
      linarith
  have hsq : ball (q:ℂ) t ⊆ {v : ℂ | R < ‖v-a‖} := hts.trans hsext
  have htr : pushed351 a R q t ⊆ (Ray.code dWin (A.growth x) n).finiteTrace := by
    intro y hy
    have := hmaps (hts hy.2)
    rwa [push_pushed351 hR hy] at this
  obtain ⟨φ, hφ⟩ := pull_test351 hR hsq ψ hψt
  have hW : win (pushed351 a R q t) ≤ punctured := by
    intro y hy
    have hy' : y ∈ pushed351 a R q t := interior_subset hy
    show y ∈ interior (D \ {0})
    rw [isOpen_punct351.interior_eq]
    exact pushed_punct351 hR hsq hy'
  have hsame := hx q t n hsq htr φ
  have hcoe : (asTest punctured φ : ℂ → ℝ) = φ := coe_asTest351 hW φ
  have hside : ∀ (V : View351 a R Ω),
      PullAdd (fun v : ℂ => a + (R : ℂ) / v) (fun _ => shift351 θ)
        (-(V.sample.field x)) (restrictField punctured (V.disk x)) →
      V.disk x (asTest dWin φ) = -(V.sample.field x ψ) + ∫ y, shift351 θ * φ y := by
    intro V hV
    obtain ⟨χ, _, hχ, hk⟩ := hV (asTest punctured φ)
    have hχψ : χ = ψ := by
      refine DFunLike.ext _ _ fun v => ?_
      by_cases hv : R < ‖v-a‖
      swap
      · have h1 : v ∉ points (ext351 a R) := by rw [hpt]; exact hv
        rw [image_eq_zero_of_notMem_tsupport fun c => h1 (χ.tsupport_subset c),
          image_eq_zero_of_notMem_tsupport fun c => h1 (ψ.tsupport_subset c)]
      have hva : v - a ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hv
        linarith
      have hR' : (R:ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
      obtain ⟨y, hy⟩ : ∃ y : ℂ, y = (R:ℂ)/(v-a) := ⟨_, rfl⟩
      have hy0 : y ≠ 0 := hy ▸ div_ne_zero hR' hva
      have hfy : a + (R:ℂ)/y = v := by
        rw [hy]
        field_simp
        ring
      have hyD : y ∈ points punctured := by
        rw [show points punctured = D \ {0} from N29_7.points_win isOpen_punct351]
        exact inv_norm351 (a := a) hR y (by rw [hfy]; exact hv)
      have h1 := hχ y hyD
      have hder : deriv (fun v : ℂ => a + (R : ℂ) / v) y = -(R:ℂ)/y^2 := by
        have : HasDerivAt (fun v : ℂ => a + (R : ℂ) / v) (-(R:ℂ)/y^2) y :=
          (((hasDerivAt_inv hy0).const_mul (R:ℂ)).const_add a).congr_deriv (by ring)
        exact this.deriv
      have hnorm : ‖-(R:ℂ)/y^2‖^2 = R^2/‖y‖^4 := by
        rw [norm_div, norm_neg, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le]
        ring
      beta_reduce at h1
      rw [hder, hnorm, hfy, show (asTest punctured φ) y = φ y from congrFun hcoe y, hφ y,
        if_neg hy0, hfy] at h1
      have hne : R^2/‖y‖^4 ≠ 0 :=
        div_ne_zero (pow_ne_zero _ hR.ne') (pow_ne_zero _ (norm_ne_zero_iff.2 hy0))
      exact mul_right_cancel₀ hne h1
    have e1 : restrictField punctured (V.disk x) (asTest punctured φ) = V.disk x (asTest dWin φ) := by
      rw [N4_7.restrictField_apply punct_le351]
      congr 1
      refine DFunLike.ext _ _ fun y => ?_
      rw [coe_asTest351 punct_le351, hcoe, coe_asTest351 (hW.trans punct_le351)]
    rw [← e1, hk, hχψ, hcoe]
    rfl
  have e1 := hside A hA
  have e2 := hside B hB
  have : A.sample.field x ψ = B.sample.field x ψ := by linarith
  show A.sample.field x ψ - B.sample.field x ψ = ∫ y, (0:ℝ) * ψ y
  simp [this]

end IGBlueprint.Lib.N35_1
