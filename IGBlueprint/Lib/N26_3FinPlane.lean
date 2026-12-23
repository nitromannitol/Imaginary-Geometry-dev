import IGBlueprint.Lib.N26_3FinRay
import IGBlueprint.Lib.N26_3FinMove
import IGBlueprint.Lib.N26_3FinCap
import IGBlueprint.Lib.N25_1FinPlane
import IGBlueprint.Lib.N28_3ReplicaFamily
import IGBlueprint.Lib.N29_1

/-!
# Node 26.3: one ray of the plane background

* `plane_small`: second moments of small tests of mass zero under the plane law.
* `plane_annulus`: a circle about a point near the seed is crossed by a long stopped trace.
* `near_plane`: a pairing is read from the geometry of one ray, up to a multiple of `r` times the
  mass of the test and an error of small variance.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N26_3Fin

open IGBlueprint IGBlueprint.Lib.N22_1Fin LQGMetric

/-- the frozen statement of node 21.2 -/
def H21 : Prop := ∀ (p : Seed) (_ : p.good),
    (∃! ν : Measure (WPField p.r), IsWPField ν) ∧ ∃ J, IsEntrance p J

section Law

theorem planeCov_smul (s : ℝ) (φ : PlaneTest) :
    planeCov (s • φ) (s • φ) = s ^ 2 * planeCov φ φ := by
  unfold planeCov
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  show ∫ y, _ = s ^ 2 * ∫ y, _
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  show -Real.log ‖x - y‖ * (s * φ x) * (s * φ y) = s ^ 2 * (-Real.log ‖x - y‖ * φ x * φ y)
  ring

/-- **Small tests of mass zero.** -/
theorem plane_small {r : ℝ} (hr : 0 < r) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → PlaneField} (hh : HasLawOn P h (Background.plane r).law) (hP : IsProbabilityMeasure P)
    {K : Set ℂ} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : PlaneTest, mass g = 0 → tsupport (g : ℂ → ℝ) ⊆ K → ∀ s : ℝ, 0 ≤ s →
      (∀ w, |g w| ≤ s) → ∫⁻ ω, ENNReal.ofReal (h ω g ^ 2) ∂P ≤ ENNReal.ofReal (C * s ^ 2) := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨C, hC, hb⟩ := planeCov_small (le_max_right R 0)
  refine ⟨C, hC, fun g hg0 hg s hs hgs => ?_⟩
  set μ : Measure PlaneField := (Background.plane r).law with hμ
  have hμP : IsProbabilityMeasure μ := by
    rw [← hh.2]; exact (Measure.isProbabilityMeasure_map_iff hh.1).2 hP
  have hchar := N25_1Fin.planeChar_of_law (P := μ) (h := id) hr measurable_id Measure.map_id
  have hv0 : 0 ≤ planeCov g g := by
    rw [N25_1Fin.planeCov_eq_norm ⟨g, hg0⟩]; positivity
  have hcg : CG μ ⊥ (fun T : PlaneField => T g) (fun _ => planeCov g g) := by
    refine ⟨(measurable_distOn_apply g).aemeasurable, aestronglyMeasurable_const,
      ae_of_all _ fun _ => hv0, fun s S hS => ?_⟩
    rcases MeasurableSpace.measurableSet_bot_iff.1 hS with rfl | rfl
    · simp
    · have hm : mass (s • g) = 0 := by rw [mass_smul', hg0, mul_zero]
      have h1 := hchar (s • g) (N25_1Fin.resonant_zero hm)
      rw [ite_eq_left hm, planeCov_smul] at h1
      rw [Measure.restrict_univ, integral_const, probReal_univ, one_smul]
      refine Eq.trans ?_ (h1.trans ?_)
      · refine integral_congr_ae (ae_of_all _ fun T => ?_)
        show cis _ = cis (T (s • g))
        rw [map_smul, smul_eq_mul]
      · unfold charGaussian
        rw [Complex.ofReal_exp]
        congr 1; push_cast; ring
  have h2 := moment_le bot_le hcg (C := C * s ^ 2) (ae_of_all _ fun _ =>
    (le_abs_self _).trans (hb g (hg.trans (hR.trans (closedBall_subset_closedBall (le_max_left _ _))))
      s hs hgs))
  exact (lintegral_law (f := fun T : PlaneField => ENNReal.ofReal (T g ^ 2)) hh
    ((measurable_distOn_apply g).pow_const 2).ennreal_ofReal.aemeasurable).trans_le h2

/-- the lift is normalized on the unit test -/
theorem unit_mem {p : Seed} (hp : p.good) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → PlaneField} (hh : HasLawOn P h (Background.plane p.r).law) :
    ∀ᵐ x ∂P, h x (unitTest ⊤) ∈ Ico 0 p.r := by
  have hr := N21_2.seed_r_pos hp
  have h1 : ∀ᵐ T ∂(Background.plane p.r).law, (T : PlaneField) (unitTest ⊤) ∈ Ico 0 p.r := by
    rw [N28_3.plane_background_law hp]
    refine (ae_map_iff (N21_2.measurable_rep hr).aemeasurable
      ((measurable_distOn_apply _) measurableSet_Ico)).2 (ae_of_all _ fun x => ?_)
    have := (N21_2.rep_spec hr x).2 hr.ne'
    rwa [abs_of_pos hr] at this
  rw [← hh.2] at h1
  exact ae_of_ae_map hh.1 h1

end Law

section Ray

variable {p : Seed} {V : Window}

theorem leaves_ray (hp : p.good) (hV : IGBlueprint.exitWindow V ⊤) :
    ∀ᵐ e ∂p.rayLaw, e ∈ Starts ∧ Leaves V e := by
  filter_upwards [ae_rayLaw_starts hp] with e he
  exact ⟨he.1, leaves_of hV.1 (Starts.tendsto he.1) he.1.1.2.1 (he.2.2.2 V ⊤ hV.2.2)⟩

theorem circle_meets {K : Set ℂ} (hK : IsPreconnected K) {c y y' : ℂ} {r : ℝ} (hy : y ∈ K)
    (hyr : ‖y - c‖ < r) (hy' : y' ∈ K) (hyr' : r < ‖y' - c‖) : ∃ w ∈ sphere c r, w ∈ K := by
  obtain ⟨w, hw, hwK⟩ := sphere_meets (hK.image pt OnePoint.continuous_coe.continuousOn)
    ⟨y, hy, rfl⟩ hyr ⟨y', hy', rfl⟩ fun h => by
      have := pt_mem_image.1 h
      rw [mem_closedBall, dist_eq_norm] at this
      linarith
  exact ⟨w, hw, pt_mem_image.1 hwK⟩

/-- **Circles about points near the seed.** -/
theorem plane_annulus {J : Measure (PlanePair p)} (hJ : IsEntrance p J)
    (hV : ∀ᵐ e ∂p.rayLaw, e ∈ Starts ∧ Leaves V e) (φ : TestC) {c₀ : ℂ} {a b : ℝ} (ha : 0 < a)
    (hca : ‖c₀‖ ≤ a) (hφ : tsupport (φ : ℂ → ℝ) ⊆ {w | ‖w - c₀‖ ∈ Ioo a b})
    (hb : closedBall 0 (b + ‖c₀‖) ⊆ points V) :
    ∀ᵐ x ∂J, greenCov (x.1.outside (x.1.exitTime V)) φ φ ≤ (2 * π) ^ 3 * wsq φ c₀ := by
  have hV' := hV
  rw [← hJ.1.1] at hV'
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hV', hJ.2.1.2.2.1] with x hx hadm
  set T := x.1.exitTime V
  have hpit := pit_outside hadm T
  refine green_annulus (A := hpit.op) hpit.anch hpit.ne φ ha hφ fun ρ hρ => ?_
  have htip : b + ‖c₀‖ < ‖x.1.η T‖ := by
    by_contra h
    exact hx.2.1 (hb (mem_closedBall_zero_iff.2 (not_lt.1 h)))
  obtain ⟨w, hw, hwK⟩ := circle_meets
    (trace_isConnected (Starts.tendsto hx.1) hx.1.1.2.1.continuousOn (t := T)).isPreconnected
    (c := c₀) (r := ρ) (mem_insert _ _) (by rw [zero_sub, norm_neg]; exact hca.trans_lt hρ.1)
    (mem_insert_of_mem _ ⟨T, mem_Iic.2 le_rfl, rfl⟩) (by
      have := norm_sub_norm_le (x.1.η T) c₀
      linarith [hρ.2])
  exact ⟨w, hw, fun h => h hwK⟩

theorem exitPath_sequence {e : PlaneRay} (hl : Leaves V e) (n : ℤ) :
    ((e.addIndex n).exitRay V).exitPath V = e.exitPath V := by
  have h0 : (e.addIndex n).exitTime V = e.exitTime V := rfl
  have h1 : ((e.addIndex n).exitRay V).exitTime V = (e.addIndex n).exitTime V :=
    exitTime_congr (SamePast.absolute _ _) (show Leaves V (e.addIndex n) from hl) le_rfl
  have h2 : ((e.addIndex n).exitRay V).exitPath V = (e.addIndex n).exitPath V :=
    exitPath_congr h1 fun s hs => by
      rw [h1] at hs
      show e.η (min ((e.addIndex n).exitTime V) s) = e.η s
      rw [min_eq_right (mem_Iic.1 hs)]
  rw [h2]; rfl

/-- **The pairing read from one ray.** -/
theorem near_plane (h21 : H21) {k : ℝ} (hp : (Seed.flow k 0 0).good) {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} {z : ℕ → ℂ} {θ : ℕ → ℝ} {h : Ω → PlaneField}
    {γ : Ω → ℕ → Ray}
    (hs : SameField (Background.plane (Seed.flow k 0 0).r) k P z θ h γ) (i j : ℕ) (φ : TestC)
    {C : ℝ} (hC : ∀ᵐ x ∂entrance (Seed.flow k 0 0),
      greenCov (x.1.outside (x.1.exitTime (exhauster ⊤ j))) φ φ ≤ C)
    (t : PlaneTest) (ht : ∀ w, t (w + z i) = φ w) :
    ∃ (Y : Ω → ℝ) (n : Ω → ℤ), Rd P (fun x => geometries ⊤ z (γ x)) Y ∧
      ∫⁻ x, ENNReal.ofReal ((h x t - Y x - (Seed.flow k 0 0).r * n x * mass φ) ^ 2) ∂P ≤
        ENNReal.ofReal C := by
  set p := Seed.flow k 0 0 with hpdef
  have hJ : IsEntrance p (entrance p) := Classical.epsilon_spec (h21 p hp).2
  have hr := N21_2.seed_r_pos hp
  obtain ⟨-, -, hray⟩ := hs.2.2.2.2 i
  rw [ite_eq_left (show (Background.plane p.r).U = ⊤ from rfl)] at hray
  obtain ⟨e, he, hγ⟩ := hray
  set c := θ i * p.σ with hc
  set V : Window := exhauster ⊤ j with hVdef
  have hexit : IGBlueprint.exitWindow V ⊤ := (N29_1.exhauster_top.1 j).1
  have hleave := leaves_ray hp hexit
  obtain ⟨Y, n, hY, hYm, hY2⟩ := plane_ray hp hJ hexit.1 hleave φ hC
  set F : Ω → PlanePair p := fun x => (e x, reduceField p.r (moveField ⊤ (z i) c (h x))) with hF
  have hlift : ∀ x, ∃ l : ℤ, (F x).2.rep φ = h x t + c * mass φ + l * p.r * mass φ := fun x => by
    obtain ⟨l, hl⟩ := N21_2.reduce_eq_iff.1 (N21_2.reduce_rep hr (F x).2).symm
    refine ⟨l, ?_⟩
    rw [hl, N21_2.shift_apply]
    congr 1
    exact move_apply (U := ⊤) (W := ⊤) (a := z i) (by ext w; exact ⟨fun _ => trivial, fun _ => trivial⟩)
      c (h x) φ t ht
  choose l hl using hlift
  refine ⟨fun x => Y (F x) - c * mass φ, fun x => n (F x) - l x, ?_, ?_⟩
  · refine Rd.comp (f := fun s : ℝ => s - c * mass φ) ?_ (measurable_id.sub_const _)
    refine Rd.of_read (F := fun Z : ℕ → OpenPath => (Z i j).map (translate (-(z i))))
      ((measurable_mapCurve (N30_2Trace.continuous_translate _)).comp
        ((measurable_pi_apply j).comp (measurable_pi_apply i))) ?_ (Rd.of_law he hY)
    have h1 : ∀ᵐ x ∂P, e x ∈ Starts ∧ Leaves V (e x) := by
      have h2 := hleave
      rw [← hJ.1.1, ← he.2] at h2
      exact ae_of_ae_map he.1 (ae_of_ae_map measurable_fst.aemeasurable h2)
    filter_upwards [h1, hγ] with x hx hx'
    obtain ⟨n', -, hn'⟩ := hx'
    have h3 : geometries ⊤ z (γ x) i j = ((e x).exitPath V).map (translate (z i)) := by
      show ((γ x i j).exitPath (exhauster (around ⊤ (z i)) j)).map (translate (z i)) = _
      rw [show around ⊤ (z i) = ⊤ from ite_eq_left rfl]
      have h4 : γ x i j = ((e x).addIndex n').exitRay V := congrFun hn' j
      rw [h4, ← hVdef, exitPath_sequence hx.2]
    rw [h3]
    exact translate_cancel _ _
  · refine le_trans (le_of_eq ?_) hY2
    rw [← lintegral_law he (hYm.pow_const 2).ennreal_ofReal]
    refine lintegral_congr fun x => ?_
    show ENNReal.ofReal ((h x t - (Y (F x) - c * mass φ) -
      p.r * ((n (F x) - l x : ℤ) : ℝ) * mass φ) ^ 2) =
      ENNReal.ofReal (((F x).2.rep φ - Y (F x) - p.r * n (F x) * mass φ) ^ 2)
    rw [hl x]
    congr 2; push_cast; ring

end Ray

end IGBlueprint.Lib.N26_3Fin
