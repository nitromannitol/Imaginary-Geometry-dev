import IGBlueprint.Lib.N29_12FinRead
import IGBlueprint.Lib.N35_1Inversion
import IGBlueprint.Lib.N27_5DrawRows
import IGBlueprint.Lib.N4_7
import IGBlueprint.Lib.N25_1FinMove
import IGBlueprint.Lib.N2_2PTest

/-!
# IG IV 1.7, one path from a regular point: the disc and the field about it

For an allowed travel disc: the translated windows, a smooth compactly supported function which
is the insertion on the collar, the transport of tests under a translation, the path read from
the translated field, and the law of that field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped NNReal ENNReal Real Classical ContDiff
open InnerProductSpace LQGMetric LQGMetric.MarkovZB

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib

theorem points_outer (d : TravelDisk) : points d.outer = ball d.z (3 * d.r) :=
  N28_2Fin.points_ball _ _

theorem points_collar (d : TravelDisk) : points d.collar = ball d.z (2 * d.r) :=
  N28_2Fin.points_ball _ _

/-- Translating both windows keeps compact containment. -/
theorem inside_around {A B : Window} (h : insideCompactly A B) (w : ℂ) :
    insideCompactly (around A w) (around B w) := by
  have hpt : ∀ C : Window, points (around C w) = (Homeomorph.addRight w) ⁻¹' points C := by
    intro C
    ext v
    exact N25_1Fin.mem_around
  refine ⟨?_, ?_⟩
  · rw [hpt, ← Homeomorph.preimage_closure]
    exact (Homeomorph.addRight w).isCompact_preimage.2 h.1
  · rw [hpt, hpt, ← Homeomorph.preimage_closure]
    exact preimage_mono h.2

theorem outer_inside {d : TravelDisk} {U : Window} (hd : d.allowed U) :
    insideCompactly d.outer U := by
  refine ⟨?_, hd.2.2.2.trans sdiff_subset⟩
  rw [points_outer]
  exact isBounded_ball.isCompact_closure

theorem collar_le {d : TravelDisk} {U : Window} (hd : d.allowed U) : d.collar ≤ U := by
  intro v hv
  have h1 : v ∈ points d.outer := by
    have h2 : v ∈ points d.collar := hv
    rw [points_collar, mem_ball] at h2
    rw [points_outer, mem_ball]
    have := hd.1
    linarith
  exact (hd.2.2.2 (subset_closure h1)).1

theorem around_mono {A B : Window} (h : A ≤ B) (w : ℂ) : around A w ≤ around B w :=
  fun _ hv => N25_1Fin.mem_around.2 (h (N25_1Fin.mem_around.1 hv))

theorem far {d : TravelDisk} {U : Window} (hd : d.allowed U) : 3 * d.r < ‖d.z‖ := by
  have h0 : (0 : ℂ) ∉ closure (points d.outer) := fun h => (hd.2.2.2 h).2 rfl
  have hr : (3 * d.r) ≠ 0 := by
    have := hd.1
    positivity
  rw [points_outer, closure_ball d.z hr, mem_closedBall, dist_zero_left, not_le] at h0
  exact h0

/-- A smooth function supported in the translated domain which is the insertion on the collar.
It is harmonic there. -/
theorem exists_theta {d : TravelDisk} {U : Window} (hd : d.allowed U) (p : Seed) (l : Sheet)
    (hl0 : l.z = 0) (hl : l.«over» d.collar) (w : ℂ) :
    ∃ θ : zsSub (points (around U w) : Set ℂ),
      (∀ y ∈ points (around d.collar w), (θ : ℂ → ℝ) y = l.insertion p (y + w)) ∧
        ∀ y ∈ points (around d.collar w), negLap (θ : ℂ → ℝ) y = 0 := by
  have hr := hd.1
  have hfar := far hd
  have hz0 : d.z ≠ 0 := by
    intro h
    rw [h, norm_zero] at hfar
    linarith
  set L3 : ℂ → ℂ := fun v => Complex.log (v / d.z) + Complex.log d.z with hL3
  have hslit : ∀ v ∈ ball d.z (3 * d.r), v / d.z ∈ Complex.slitPlane := by
    intro v hv
    rw [mem_ball, dist_eq_norm] at hv
    have h1 : ‖v / d.z - 1‖ < 1 := by
      rw [show v / d.z - 1 = (v - d.z) / d.z by field_simp, norm_div,
        div_lt_one (norm_pos_iff.2 hz0)]
      exact hv.trans hfar
    refine Complex.mem_slitPlane_iff.2 (Or.inl ?_)
    have h2 := (abs_lt.1 ((Complex.abs_re_le_norm (v / d.z - 1)).trans_lt h1)).1
    rw [Complex.sub_re, Complex.one_re] at h2
    linarith
  have han : ∀ v ∈ ball d.z (3 * d.r), AnalyticAt ℂ L3 v := fun v hv =>
    ((analyticAt_id.div_const).clog (hslit v hv)).add analyticAt_const
  have hexp : ∀ v ∈ ball d.z (3 * d.r), Complex.exp (L3 v) = v := by
    intro v hv
    rw [hL3]
    dsimp only
    rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero (hslit v hv)),
      Complex.exp_log hz0, div_mul_cancel₀ v hz0]
  have h23 : ball d.z (2 * d.r) ⊆ ball d.z (3 * d.r) := ball_subset_ball (by linarith)
  have hld : ∀ v ∈ ball d.z (2 * d.r), DifferentiableAt ℂ l.log v := by
    intro v hv
    refine (hl.1.mono ?_).differentiableAt (isOpen_ball.mem_nhds hv)
    rw [points_collar]
  have hlexp : ∀ v ∈ ball d.z (2 * d.r), Complex.exp (l.log v) = v := by
    intro v hv
    have h1 := hl.2 v (by rw [points_collar]; exact hv)
    rwa [hl0, sub_zero] at h1
  have hderiv : ∀ f : ℂ → ℂ, (∀ v ∈ ball d.z (2 * d.r), DifferentiableAt ℂ f v) →
      (∀ v ∈ ball d.z (2 * d.r), Complex.exp (f v) = v) →
      ∀ v ∈ ball d.z (2 * d.r), v * deriv f v = 1 := by
    intro f hf he v hv
    have h1 : HasDerivAt (fun u => Complex.exp (f u)) (Complex.exp (f v) * deriv f v) v :=
      (hf v hv).hasDerivAt.cexp
    have h2 : HasDerivAt (fun u => Complex.exp (f u)) 1 v := by
      refine (hasDerivAt_id v).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds hv] with u hu using he u hu
    have h3 := h1.unique h2
    rwa [he v hv] at h3
  set c : ℂ := L3 d.z - l.log d.z with hc
  have hzm : d.z ∈ ball d.z (2 * d.r) := mem_ball_self (by linarith)
  have hconst : ∀ v ∈ ball d.z (2 * d.r), l.log v = L3 v - c := by
    intro v hv
    have h1 : (fun u => L3 u - l.log u) v = (fun u => L3 u - l.log u) d.z := by
      refine IsOpen.is_const_of_deriv_eq_zero (𝕜 := ℂ) (G := ℂ) (f := fun u => L3 u - l.log u)
        isOpen_ball (convex_ball d.z (2 * d.r)).isPreconnected ?_ ?_ hv hzm
      · exact fun u hu => ((han u (h23 hu)).differentiableAt.sub
          (hld u hu)).differentiableWithinAt
      · intro u hu
        have hu0 : u ≠ 0 := by
          rw [← hlexp u hu]
          exact Complex.exp_ne_zero _
        have e1 := hderiv L3 (fun v hv => (han v (h23 hv)).differentiableAt)
          (fun v hv => hexp v (h23 hv)) u hu
        have e2 := hderiv l.log hld hlexp u hu
        have e3 : deriv L3 u = deriv l.log u := mul_left_cancel₀ hu0 (e1.trans e2.symm)
        show deriv (fun u => L3 u - l.log u) u = 0
        rw [deriv_fun_sub (han u (h23 hu)).differentiableAt (hld u hu), e3, sub_self]
    have h2 : L3 v - l.log v = c := h1
    rw [← h2]
    ring
  set F : ℂ → ℝ := fun v => (((p.A : ℂ) * Complex.I - p.b) * (L3 v - c)).re with hF
  have hFins : ∀ v ∈ ball d.z (2 * d.r), F v = l.insertion p v := by
    intro v hv
    rw [hF]
    dsimp only
    rw [← hconst v hv, Sheet.insertion]
    simp [Complex.mul_re]
    ring
  let χ : ContDiffBump (d.z - w) := ⟨2 * d.r, 5 * d.r / 2, by linarith, by linarith⟩
  set θ : ℂ → ℝ := fun y => χ y * F (y + w) with hθ
  have hbig : ∀ y ∈ ball (d.z - w) (3 * d.r), y + w ∈ ball d.z (3 * d.r) := by
    intro y hy
    rw [mem_ball, dist_eq_norm] at hy ⊢
    rwa [show y + w - d.z = y - (d.z - w) by ring]
  have han' : ∀ y ∈ ball (d.z - w) (3 * d.r),
      AnalyticAt ℂ (fun u => ((p.A : ℂ) * Complex.I - p.b) * (L3 (u + w) - c)) y := by
    intro y hy
    have h1 : AnalyticAt ℂ (fun u : ℂ => L3 (u + w)) y :=
      (han _ (hbig y hy)).comp_of_eq (analyticAt_id.add analyticAt_const) rfl
    exact analyticAt_const.mul (h1.sub analyticAt_const)
  have hFh : ∀ y ∈ ball (d.z - w) (3 * d.r), HarmonicAt (fun u => F (u + w)) y :=
    fun y hy => (han' y hy).harmonicAt_re
  have hθs : ContDiff ℝ ∞ θ := by
    refine contDiff_iff_contDiffAt.2 fun y => ?_
    by_cases hy : y ∈ ball (d.z - w) (3 * d.r)
    · have h1 : ContDiffAt ℝ ∞ (fun u => F (u + w)) y :=
        Complex.reCLM.contDiff.contDiffAt.comp y
          (((han' y hy).contDiffAt (n := ∞)).restrict_scalars ℝ)
      exact χ.contDiff.contDiffAt.mul h1
    · have h1 : y ∉ tsupport (χ : ℂ → ℝ) := by
        intro h
        rw [χ.tsupport_eq] at h
        refine hy (closedBall_subset_ball ?_ h)
        show 5 * d.r / 2 < 3 * d.r
        linarith
      have h2 : θ =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 h1] with u hu
        rw [hθ]
        dsimp only
        rw [hu]
        exact zero_mul _
      exact contDiffAt_const.congr_of_eventuallyEq h2
  have hθc : HasCompactSupport θ := χ.hasCompactSupport.mul_right
  have hθsup : tsupport θ ⊆ (points (around U w) : Set ℂ) := by
    refine (tsupport_mul_subset_left (g := fun y => F (y + w))).trans ?_
    rw [χ.tsupport_eq]
    intro y hy
    refine N25_1Fin.mem_around.2 (hd.2.2.2 (subset_closure ?_)).1
    rw [points_outer]
    refine hbig y (closedBall_subset_ball ?_ hy)
    show 5 * d.r / 2 < 3 * d.r
    linarith
  have hC : ∀ y ∈ points (around d.collar w), y ∈ ball (d.z - w) (2 * d.r) := by
    intro y hy
    have h1 : y + w ∈ points d.collar := N25_1Fin.mem_around.1 hy
    rw [points_collar, mem_ball, dist_eq_norm] at h1
    rw [mem_ball, dist_eq_norm]
    rwa [show y - (d.z - w) = y + w - d.z by ring]
  refine ⟨⟨θ, hθs, hθc, hθsup⟩, fun y hy => ?_, fun y hy => ?_⟩
  · have h1 : χ y = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall (hC y hy))
    show χ y * F (y + w) = _
    rw [h1, one_mul]
    refine hFins _ ?_
    have h2 : y + w ∈ points d.collar := N25_1Fin.mem_around.1 hy
    rwa [points_collar] at h2
  · show negLap θ y = 0
    have h1 : θ =ᶠ[𝓝 y] fun u => F (u + w) := by
      filter_upwards [χ.eventuallyEq_one_of_mem_ball (hC y hy)] with u hu
      rw [hθ]
      dsimp only
      rw [hu, Pi.one_apply, one_mul]
    have h2 : HarmonicAt θ y := (harmonicAt_congr_nhds h1).2
      (hFh y (ball_subset_ball (by linarith) (hC y hy)))
    rw [N2_2Integrand.negLap_eq (contDiff_infty.1 hθs 2)]
    rw [h2.2.eq_of_nhds]
    simp

/-- The tests of one window as tests of its translate. -/
theorem exists_shift {X Y : Window} (w : ℂ) (h : ∀ y ∈ points X, y + w ∈ points Y) :
    ∃ Q : Test X → Test Y, (∀ (φ : Test X) v, Q φ v = φ (v - w)) ∧
      ∀ (F : Fld Y) (c : ℝ) (φ : Test X),
        moveField X w c F φ = F (Q φ) + c * ∫ y, φ y := by
  have hd : DifferentiableOn ℂ (fun y : ℂ => y + w) (points X) :=
    (differentiable_id.add_const _).differentiableOn
  have hi : InjOn (fun y : ℂ => y + w) (points X) := fun a _ b _ hab => add_right_cancel hab
  have hm : MapsTo (fun y : ℂ => y + w) (points X) (points Y) := h
  have key : ∀ c : ℝ, ∃ P : Test X → Test Y, (∀ (φ : Test X) v, P φ v = φ (v - w)) ∧
      ∀ (F : Fld Y) (φ : Test X), moveField X w c F φ = F (P φ) + c * ∫ y, φ y := by
    intro c
    obtain ⟨P, hPs, hPv, -, hPd⟩ := N4_6FieldCompose.pullAdd_rule
      (U := Y) (b := fun _ => c) hd hi hm continuousOn_const
    refine ⟨P, fun φ v => ?_, fun F φ => ?_⟩
    · by_cases hv : v - w ∈ points X
      · have h1 := hPd φ (v - w) hv
        have h2 : deriv (fun y : ℂ => y + w) (v - w) = 1 := by simp
        rw [h2] at h1
        simpa using h1
      · have h1 : φ (v - w) = 0 :=
          image_eq_zero_of_notMem_tsupport fun ht => hv (φ.tsupport_subset ht)
        rw [h1]
        refine image_eq_zero_of_notMem_tsupport fun ht => hv ?_
        obtain ⟨a, ha, rfl⟩ := hPs φ ht
        simpa using ha
    · rw [moveField, hPv, integral_const_mul]
  obtain ⟨Q, hQ, -⟩ := key 0
  refine ⟨Q, hQ, fun F c φ => ?_⟩
  obtain ⟨P, hP, hPf⟩ := key c
  have : P φ = Q φ := DFunLike.ext _ _ fun v => by rw [hP, hQ]
  rw [hPf, this]

theorem integrable_mul_test {X : Window} {f : ℂ → ℝ} (hf : ContinuousOn f (points X))
    (φ : Test X) : Integrable (fun z => f z * φ z) := by
  have hc : ContinuousOn (fun z => f z * φ z) (tsupport φ) :=
    (hf.mono φ.tsupport_subset).mul φ.continuous.continuousOn
  refine (hc.integrableOn_compact φ.hasCompactSupport).integrable_of_forall_notMem_eq_zero
    fun z hz => ?_
  rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]

/-- The path read in the disc is the graph of the translated field with `θ` added. -/
theorem read_eq {U : Window} {d : TravelDisk} (hcu : d.collar ≤ U) (p : Seed) (w : ℂ) (v : ℝ)
    (l : Sheet) (hins : ContinuousOn (l.insertion p) (points d.collar)) (θ : ℂ → ℝ)
    (hθc : Continuous θ)
    (hθ : ∀ y ∈ points (around d.collar w), θ y = l.insertion p (y + w)) (h : Fld U) :
    d.read p w v l h = (d.graph p.q w (reduceField (Seed.flow p.q 0 0).r
      (restrictField (around d.collar w)
        (moveField (around U w) w v h + regular (around U w) θ)))).map (translate w) := by
  have hCD : around d.collar w ≤ around U w := around_mono hcu w
  have key : moveField (around d.collar w) w v (l.field d.collar p h) =
      restrictField (around d.collar w)
        (moveField (around U w) w v h + regular (around U w) θ) := by
    refine ContinuousLinearMap.ext fun φ => ?_
    obtain ⟨Q1, hQ1, hQ1f⟩ := exists_shift (X := around d.collar w) (Y := d.collar) w
      fun y hy => N25_1Fin.mem_around.1 hy
    obtain ⟨Q2, hQ2, hQ2f⟩ := exists_shift (X := around U w) (Y := U) w
      fun y hy => N25_1Fin.mem_around.1 hy
    have hadd : ∀ {X : Window} (a b : Fld X) (ψ : Test X), (a + b) ψ = a ψ + b ψ :=
      fun _ _ _ => rfl
    have hT : asTest U (Q1 φ) = Q2 (asTest (around U w) φ) :=
      DFunLike.ext _ _ fun u => by
        rw [N4_7.asTest_apply hcu, hQ1, hQ2, N4_7.asTest_apply hCD]
    have hI : (∫ y, asTest (around U w) φ y) = ∫ y, φ y :=
      integral_congr_ae (ae_of_all _ fun y => N4_7.asTest_apply hCD φ y)
    have hθI : (∫ z, θ z * asTest (around U w) φ z) = ∫ z, l.insertion p z * Q1 φ z := by
      rw [← integral_add_right_eq_self (fun z => l.insertion p z * Q1 φ z) w]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only
      rw [N4_7.asTest_apply hCD, hQ1, add_sub_cancel_right]
      by_cases hy : y ∈ points (around d.collar w)
      · rw [hθ y hy]
      · rw [image_eq_zero_of_notMem_tsupport fun ht => hy (φ.tsupport_subset ht), mul_zero,
          mul_zero]
    erw [hQ1f, N4_7.restrictField_apply hCD, hadd, hadd, hQ2f,
      N25_2.regular_apply (hθc.locallyIntegrable.locallyIntegrableOn _),
      N4_7.restrictField_apply hcu,
      N25_2.regular_apply (hins.locallyIntegrableOn d.collar.isOpen.measurableSet), hT, hI, hθI]
    ring
  show (d.graph p.q w (reduceField (Seed.flow p.q 0 0).r
    (moveField (around d.collar w) w v (l.field d.collar p h)))).map (translate w) = _
  rw [key]

/-- The law of the translated field with the added constant. -/
theorem map_move {U D : Window} (hU : ZBAdmissible U) (hD : ZBAdmissible D) (w : ℂ) (v : ℝ)
    (hpts : points D = {y : ℂ | y + w ∈ points U}) {m : ℂ → ℝ}
    (hm : ContinuousOn m (points U)) :
    (gffLaw U m).map (moveField D w v) = gffLaw D (fun y => m (y + w) + v) := by
  have hmaps : ∀ y ∈ points D, y + w ∈ points U := fun y hy => by rwa [hpts] at hy
  have hmL : LocallyIntegrableOn m (points U) := hm.locallyIntegrableOn U.isOpen.measurableSet
  have hm' : ContinuousOn (fun y => m (y + w) + v) (points D) :=
    (hm.comp (continuous_add_const w).continuousOn hmaps).add continuousOn_const
  have hm'L : LocallyIntegrableOn (fun y => m (y + w) + v) (points D) :=
    hm'.locallyIntegrableOn D.isOpen.measurableSet
  have hmw : ContinuousOn (fun y => m (y + w)) (points D) :=
    hm.comp (continuous_add_const w).continuousOn hmaps
  obtain ⟨Q, hQ, hQf⟩ := exists_shift w hmaps
  have hadd : ∀ {X : Window} (a b : Fld X) (ψ : Test X), (a + b) ψ = a ψ + b ψ :=
    fun _ _ _ => rfl
  have e : moveField D w v ∘ (fun T : Fld U => T + regular U m) =
      (fun T : Fld D => T + regular D fun y => m (y + w) + v) ∘ moveField D w 0 := by
    funext T
    refine ContinuousLinearMap.ext fun φ => ?_
    show moveField D w v (T + regular U m) φ
      = (moveField D w 0 T + regular D fun y => m (y + w) + v) φ
    have h1 : (∫ z, m z * Q φ z) = ∫ z, m (z + w) * φ z := by
      rw [← integral_add_right_eq_self (fun z => m z * Q φ z) w]
      simp only [hQ, add_sub_cancel_right]
    have h2 : (∫ z, (m (z + w) + v) * φ z) = (∫ z, m (z + w) * φ z) + v * ∫ z, φ z := by
      rw [← integral_const_mul,
        ← integral_add (integrable_mul_test hmw φ) (integrable_mul_test continuousOn_const φ)]
      exact integral_congr_ae (ae_of_all _ fun z => by ring)
    rw [hadd, hQf, hQf, hadd, N25_2.regular_apply hmL, N25_2.regular_apply hm'L, h1, h2]
    ring
  have h0 : Measurable (moveField (U := U) D w 0) := N25_1.measurable_moveField w 0 hmaps
  have hv : Measurable (moveField (U := U) D w v) := N25_1.measurable_moveField w v hmaps
  rw [N35_1.gffLaw_eq_map_regular hU hmL, Measure.map_map hv (N25_2.measurable_add_fld _), e,
    ← Measure.map_map (N25_2.measurable_add_fld _) h0,
    N27_5.map_moveField_gffLaw w 0 hU hD hpts, ← N35_1.gffLaw_eq_map_regular hD hm'L]

/-- Translating back and removing the constant recovers the field. -/
theorem move_back {U D : Window} (w : ℂ) (v : ℝ)
    (hUD : ∀ y ∈ points U, y + -w ∈ points D) (hDU : ∀ y ∈ points D, y + w ∈ points U) :
    ∃ Q : Test U → Test D, (∀ (φ : Test U) y, Q φ y = φ (y + w)) ∧
      (∀ (g : Fld D) (φ : Test U), moveField U (-w) (-v) g φ = g (Q φ) - v * ∫ y, φ y) ∧
        ∀ F : Fld U, moveField U (-w) (-v) (moveField D w v F) = F := by
  obtain ⟨Q, hQ, hQf⟩ := exists_shift (-w) hUD
  obtain ⟨Q', hQ', hQ'f⟩ := exists_shift w hDU
  have hQv : ∀ (φ : Test U) y, Q φ y = φ (y + w) := fun φ y => by rw [hQ, sub_neg_eq_add]
  have hf : ∀ (g : Fld D) (φ : Test U),
      moveField U (-w) (-v) g φ = g (Q φ) - v * ∫ y, φ y := fun g φ => by
    rw [hQf, neg_mul, ← sub_eq_add_neg]
  refine ⟨Q, hQv, hf, fun F => ContinuousLinearMap.ext fun φ => ?_⟩
  have h1 : Q' (Q φ) = φ := DFunLike.ext _ _ fun y => by rw [hQ', hQv, sub_add_cancel]
  have h2 : (∫ y, Q φ y) = ∫ y, φ y := by
    simp only [hQv]
    exact integral_add_right_eq_self (fun y => φ y) w
  erw [hf, hQ'f, h1, h2]
  ring_nf <;> rfl

end IGBlueprint.PrintedP5
