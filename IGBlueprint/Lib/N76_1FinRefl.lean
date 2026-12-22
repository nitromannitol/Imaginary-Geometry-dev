import IGBlueprint.Lib.N76_1FinDefs
import IGBlueprint.Lib.N76_1FinGood
import IGBlueprint.Lib.N76_1ReflectionRead

/-!
# Node 76.1: circle readings of the pull-backs of the reflected field

`raw_refl`: for `G = reflectedDisk h` the circle readings of `G ∘ F + b` converge to the average of the
readings of `h` on the image circles under `F` and under the reflected chart `conj ∘ F ∘ conj`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric QuantumZipper
open scoped ENNReal NNReal Classical ComplexConjugate

namespace IGBlueprint.Lib.N76_1Fin

open N76_1ZeroWidth N76_1CirclePatch N76_1CircleRead N76_1Reflection

theorem kernel_conj (t : ℝ) (z : ℂ) (r : ℝ) (w : ℂ) :
    circleKernel t (conj z, r) (conj w) = circleKernel t (z, r) w := by
  have hm : ∀ w : ℂ, Measurable fun v : ℂ => scaledBump t (w - v) := fun w =>
    ((scaledBump_smooth t).continuous.comp (continuous_const.sub continuous_id)).measurable
  have h1 : ∀ z w : ℂ, circleKernel t (z, r) w =
      ∫ v, scaledBump t (w - (z + r • v)) ∂circleUnif 0 1 := fun z w => by
    unfold circleKernel
    rw [← CoordReg.integral_circleUnif_eq_circleAverage (hm w), ← N76_1SourceMixture.circle_map,
      integral_map (by fun_prop) (hm w).aestronglyMeasurable]
  have h2 := K3.integral_circleUnif_conj (t := 0) (r := 1)
    (g := fun v => scaledBump t (conj w - (conj z + r • v)))
    ((hm (conj w)).comp (measurable_const.add (measurable_id.const_smul r)))
  simp only [Complex.ofReal_zero] at h2
  rw [h1, h1, ← h2]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only
  rw [← N76_1ReflectionRead.bump_conj t (w - (z + r • v))]
  congr 1
  simp

/-- A test composed with complex conjugation. -/
def flipTest {A B : Window} (hAB : MapsTo conj (points A) (points B)) (φ : Test A) : Test B :=
  ⟨φ ∘ star, φ.contDiff.comp Complex.conjLIE.toContinuousLinearEquiv.contDiff,
    HasCompactSupport.intro (K := star '' tsupport φ) (φ.hasCompactSupport.isCompact.image continuous_star)
      (fun z hz => image_eq_zero_of_notMem_tsupport (f := φ) (fun h => hz ⟨star z, h, star_star z⟩)),
    (closure_minimal (fun z hz => show z ∈ star '' tsupport φ from
      ⟨star z, subset_tsupport φ hz, star_star z⟩)
        ((φ.hasCompactSupport.isCompact.image continuous_star).isClosed)).trans
      (by rintro _ ⟨z, hz, rfl⟩; exact hAB (φ.tsupport_subset hz))⟩

theorem flipTest_apply {A B : Window} (hAB : MapsTo conj (points A) (points B)) (φ : Test A) (z : ℂ) :
    flipTest hAB φ z = φ (conj z) := rfl

theorem integral_star (f : ℂ → ℝ) : ∫ z, f (conj z) = ∫ z, f z :=
  Complex.conjLIE.measurePreserving.integral_comp
    Complex.conjLIE.toHomeomorph.measurableEmbedding f

/-- The reflected chart. -/
def Fs (F : ℂ → ℂ) : ℂ → ℂ := conj ∘ F ∘ conj

/-- The reflected window. -/
def Vs (V : Window) : Window :=
  ⟨conj ⁻¹' points V, V.isOpen.preimage Complex.continuous_conj⟩

theorem mem_Vs {V : Window} {z : ℂ} : z ∈ points (Vs V) ↔ conj z ∈ points V := Iff.rfl

theorem flip_in (V : Window) : MapsTo conj (points (Vs V)) (points V) := fun _ hz => hz

theorem Fs_diff {V : Window} {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (points V)) :
    DifferentiableOn ℂ (Fs F) (points (Vs V)) := fun _ hz =>
  (differentiableAt_conj_conj_iff.2
    (hF.differentiableAt (V.isOpen.mem_nhds (mem_Vs.1 hz)))).differentiableWithinAt

theorem Fs_inj {V : Window} {F : ℂ → ℂ} (hi : InjOn F (points V)) :
    InjOn (Fs F) (points (Vs V)) := fun z hz w hw h => by
  have h1 : F (conj z) = F (conj w) := (starRingEnd ℂ).injective h
  exact (starRingEnd ℂ).injective (hi hz hw h1)

theorem Fs_maps {V : Window} {F : ℂ → ℂ} (hm : MapsTo F (points V) (points dWin)) :
    MapsTo (Fs F) (points (Vs V)) (points dWin) := fun _ hz => disk_conj (hm (mem_Vs.1 hz))

theorem Fs_deriv (F : ℂ → ℂ) (z : ℂ) : ‖deriv (Fs F) z‖ = ‖deriv F (conj z)‖ := by
  unfold Fs
  rw [deriv_conj_conj]
  simp

theorem ball_Vs {V : Window} {z : ℂ} {r : ℝ} (h : closedBall z r ⊆ points V) :
    closedBall (conj z) r ⊆ points (Vs V) := fun w hw => by
  refine mem_Vs.2 (h ?_)
  rw [mem_closedBall] at hw ⊢
  rwa [← Complex.dist_conj_conj, Complex.conj_conj]

theorem reflectedDisk_apply (h : Fld dWin) (φ : Test dWin) :
    reflectedDisk h φ = (h φ + h (conjTest disk_conj φ)) / √2 :=
  reflected_choice_apply disk_conj h φ

theorem raw_refl {V : Window} {F : ℂ → ℂ} {b : ℂ → ℝ} {h : Fld dWin} (hh : ChartGood h)
    (hF : DifferentiableOn ℂ F (points V)) (hi : InjOn F (points V))
    (hm : MapsTo F (points V) (points dWin)) (hb : ContinuousOn b (points V)) :
    RawTo (pullAdd V F b (reflectedDisk h)) fun p =>
      (rawRead h (curve F p.1 p.2) + rawRead h (curve (Fs F) (conj p.1) p.2)) / √2 +
        Real.circleAverage b p.1 p.2 := by
  refine ⟨(((rawRead_cont hh hF hi hm).add ?_).div_const _).add (avg_cont hb), fun z r hz => ?_⟩
  · refine (rawRead_cont hh (Fs_diff hF) (Fs_inj hi) (Fs_maps hm)).comp
      (f := fun p : ℂ × ℝ => (conj p.1, p.2)) (Continuous.continuousOn ?_)
      fun p hp => ⟨hp.1, ball_Vs hp.2⟩
    exact (Complex.continuous_conj.comp continuous_fst).prodMk continuous_snd
  obtain ⟨ρ, hrρ, hρ⟩ := exists_larger hz
  obtain ⟨P, p1, p2, p3, p4⟩ := N4_6FieldCompose.pullAdd_rule hF hi hm hb
  let P' : Test (Vs V) → Test dWin := fun ψ => conjTest disk_conj (P (flipTest (flip_in V) ψ))
  have hP' : ∀ ψ w, P' ψ w = P (flipTest (flip_in V) ψ) (conj w) := fun _ _ => rfl
  have h1 := tendsto_pushed hh hF hi hm p1 p3 p4 hz.1 hrρ hρ
  have h2 : Tendsto (fun n => h (P' (circleTest (U := Vs V) (conj z) r n))) atTop
      (𝓝 (rawRead h (curve (Fs F) (conj z) r))) := by
    refine tendsto_pushed hh (Fs_diff hF) (Fs_inj hi) (Fs_maps hm) (fun ψ w hw => ?_)
      (fun a ψ => ?_) (fun ψ w hw => ?_) hz.1 hrρ (ball_Vs hρ)
    · have hc : tsupport (P' ψ : ℂ → ℝ) ⊆ conj ⁻¹' tsupport (P (flipTest (flip_in V) ψ) : ℂ → ℝ) :=
        tsupport_comp_subset_preimage (P (flipTest (flip_in V) ψ) : ℂ → ℝ) Complex.continuous_conj
      obtain ⟨y, hy, hyw⟩ := p1 _ (hc hw)
      refine ⟨conj y, mem_Vs.2 (by rwa [Complex.conj_conj]), ?_⟩
      show conj (F (conj (conj y))) = w
      rw [Complex.conj_conj, hyw, Complex.conj_conj]
    · have e1 : ∫ y, a y * P' ψ y = ∫ y, a (conj y) * P (flipTest (flip_in V) ψ) y := by
        rw [← integral_star]
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        simp only [hP', Complex.conj_conj]
      rw [e1, p3 (fun y => a (conj y)), ← integral_star]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [flipTest_apply, Complex.conj_conj]
      rfl
    · rw [hP', Fs_deriv]
      have := p4 (flipTest (flip_in V) ψ) (conj w) (mem_Vs.1 hw)
      rw [flipTest_apply, Complex.conj_conj] at this
      rw [← this]
      show P _ (conj (conj (F (conj w)))) * _ = _
      rw [Complex.conj_conj]
  have h3 : ∀ᶠ n : ℕ in atTop, P' (circleTest (U := Vs V) (conj z) r n) =
      conjTest disk_conj (P (circleTest (U := V) z r n)) := by
    filter_upwards [eventually_ball hz.1 hz.2] with n hn
    show conjTest disk_conj (P _) = _
    congr 2
    ext w
    rw [flipTest_apply, circleTest_apply hz.1 (ball_Vs hn), circleTest_apply hz.1 hn, kernel_conj]
  have h4 := tendsto_average hb hz.1 hrρ hρ
  refine ((((h1.add h2).div_const (√2)).add h4).congr' ?_)
  filter_upwards [h3] with n hn
  rw [p2, reflectedDisk_apply, hn]

end IGBlueprint.Lib.N76_1Fin
