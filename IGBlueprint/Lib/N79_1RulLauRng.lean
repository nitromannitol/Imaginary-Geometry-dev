import IGBlueprint.Lib.N79_1RulLauPul
import IGBlueprint.Lib.N79_1RulCry
import IGBlueprint.Lib.N79_1RulGroRng
import IGBlueprint.Lib.N79_1RulRaiPts
import IGBlueprint.Lib.N79_1RulRayDet

/-!
# Step 1b of 79.1, `LaunchStep`: two means at a common wall which may lie on the inner edge

The map of the cut need not be injective on the inner edge (two sides of the stub), so `carry_line` is of no use there. On the round ring the edge is a
circle. `carry_strip`: the mean off the held line and the mean off a second window have the same values at each common wall in the closed strip.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N79_1Rul.Lau

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Rul IGBlueprint.Lib.N79_1Rul.Law IGBlueprint.Lib.N79_1Rul.Rai IGBlueprint.Lib.N79_1Rul.Ray
open IGBlueprint.Lib.N79_1Rul.Gro (ringW ringField ring_map ring_cont ring_meas ring_green)

variable {p : PairParameters} {I : AnnularCut}

/-- The strip read on the ring. -/
def toRing (I : AnnularCut) (w : ℂ) : ℂ := Complex.exp (w - (I.modulus : ℂ))

theorem look_ring (w : ℂ) : localCoord I.map (toRing I w) = look I w := rfl

theorem toRing_mem {w : ℂ} : toRing I w ∈ points (ringW I) ↔ w ∈ I.openStrip := by
  have h : ‖toRing I w‖ = Real.exp (w.re - I.modulus) := by
    unfold toRing; rw [Complex.norm_exp]; simp
  show Real.exp (-I.modulus) < ‖toRing I w‖ ∧ ‖toRing I w‖ < 1 ↔ 0 < w.re ∧ w.re < I.modulus
  rw [h, Real.exp_lt_exp, Real.exp_lt_one_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem toRing_inj {S : Set ℂ} (hS : ∀ x ∈ S, ∀ y ∈ S, |x.im - y.im| < 2 * π) : InjOn (toRing I) S := fun x hx y hy e => by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 e
  have h1 := congrArg Complex.re hn
  have h2 := congrArg Complex.im hn
  simp at h1 h2
  have h3 := hS x hx y hy
  rw [h2, add_sub_cancel_left, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at h3
  have h4 : |(n : ℝ)| < 1 := by
    by_contra h5
    have := mul_le_mul_of_nonneg_right (not_lt.1 h5) (by positivity : (0 : ℝ) ≤ 2 * π)
    linarith
  have h5 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h4)
  rw [h5] at h2
  exact Complex.ext h1 (by rw [h2]; simp)

/-- A half disk in the strip off the window `W`, whose wall is not in it. The wall may lie on the inner edge. -/
def Wall (I : AnnularCut) (W : Window) (r : ℝ) (f : ℂ → ℂ) : Prop :=
  MapsTo f (halfDisk r) {w ∈ I.openStrip | look I w ∈ points W} ∧ ∀ x ∈ Icc (-r) r, f (x : ℝ) ∈ I.openStrip → look I (f (x : ℝ)) ∉ points W

/-- A small closed half disk. -/
def Neat (r : ℝ) (f : ℂ → ℂ) : Prop :=
  0 < r ∧ ContinuousOn f (closure (halfDisk r)) ∧ InjOn f (closure (halfDisk r)) ∧ DifferentiableOn ℂ f (halfDisk r) ∧
    ∀ x ∈ closure (halfDisk r), ∀ y ∈ closure (halfDisk r), |(f x).im - (f y).im| < 2 * π

theorem collar_ring (hI : I.marked) {W : Window} {r : ℝ} {f : ℂ → ℂ} (hN : Neat r f) (hW : Wall I W r f) :
    Collar (points (back (ringW I) (localCoord I.map) W)) r fun z => toRing I (f z) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hN
  have hc := (ring_map hI).1.continuousOn
  have hd : Differentiable ℂ (toRing I) := by unfold toRing; fun_prop
  refine ⟨h1, hd.continuous.comp_continuousOn h2, fun z hz w hw e => ?_, hd.comp_differentiableOn h4, fun z hz => ?_, fun x hx h => ?_⟩
  · refine h3 hz hw (toRing_inj (I := I) (S := f '' closure (halfDisk r)) ?_ ⟨z, hz, rfl⟩ ⟨w, hw, rfl⟩ e)
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact h5 a ha b hb
  · rw [points_back hc]
    exact ⟨toRing_mem.2 (hW.1 hz).1, (hW.1 hz).2⟩
  · rw [points_back hc] at h
    exact hW.2 x hx (toRing_mem.1 h.1) h.2

theorem mean_harm (p : PairParameters) (hI : I.marked) : Harmonic (points (ringW I)) (fun z => -I.physicalMean p (localCoord I.map z)) := fun _ hz =>
  (N4_1.harmonicAt_comp (N79_1PosSta.harmonic_mean p hI _ ((ring_map hI).2.mapsTo hz))
    ((ring_map hI).1.analyticAt ((ringW I).isOpen.mem_nhds hz))).neg

/-- Two means in one chart. -/
theorem carry_pull {Ω : Type} {G₁ G₂ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {U V : Window} {f : ℂ → ℂ} {β m : ℂ → ℝ}
    {h M₁ M₂ : Ω → Fld U} {A₁ A₂ : Ω → Window} (hP : IsProbabilityMeasure P) (g1 : G₁ ≤ mΩ) (g2 : G₂ ≤ mΩ) (hh : AEMeasurable h P)
    (hc : SupercriticalConformalCovariance.IsConformalBijection f V U) (hβ : Harmonic (points V) β) (hV : LQGMetric.ZBAdmissible V)
    (hA₁ : ∀ᵐ x ∂P, A₁ x ≤ U) (hA₂ : ∀ᵐ x ∂P, A₂ x ≤ U) (s1 : SplitMean (.proper U m) P G₁ h A₁ M₁) (s2 : SplitMean (.proper U m) P G₂ h A₂ M₂) :
    ∀ᵐ x ∂P, ∀ (r : ℝ) (F : ℂ → ℂ), Collar (points (back V f (A₁ x))) r F → Collar (points (back V f (A₂ x))) r F →
      Tendsto (fun w => hvalue (M₁ x) (f (F w)) - hvalue (M₂ x) (f (F w))) (𝓝[H] (0 : ℂ)) (𝓝 0) := by
  have adm : ∀ W, back V f W ≤ V ∧ LQGMetric.ZBAdmissible (back V f W) := fun W =>
    ⟨back_le _ _ _, InteractingSLE.GFF.zbAdmissible_mono (back_le _ _ _) hV⟩
  have hbc : ContinuousOn β (points V) := fun w hw => (hβ w hw).1.continuousAt.continuousWithinAt
  have key := @carryStep Ω G₁ G₂ mΩ P (.proper V fun _ => 0) (fun x => pullAdd V f β (h x)) _ _ _ _ hP g1 g2
    ((N9_5Fin.meas_pull hc hbc).comp_aemeasurable hh) (Eventually.of_forall fun x => adm _) (Eventually.of_forall fun x => adm _)
    (split_pull hc hβ hA₁ s1) (split_pull hc hβ hA₂ s2)
  filter_upwards [key, hA₁, hA₂, s1.2.2.2.1, s2.2.2.2.1] with x k1 e1 e2 k3 k4 r F c1 c2
  refine (k1 r F c1 c2).congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ) c1.1)] with w a b
  have a1 := (pull_value hc hβ e1 k3).2 _ (c1.2.2.2.2.1 ⟨a, b⟩)
  have a2 := (pull_value hc hβ e2 k4).2 _ (c2.2.2.2.2.1 ⟨a, b⟩)
  exact (congrArg₂ (· - ·) a1 a2).trans (by ring)

/-- **Two means at a common wall.** `B` is the window off an edge line, `N` the mean off it. -/
theorem carry_strip (hI : I.marked) (hP : IsProbabilityMeasure (I.gaussian p)) {second : Bool} {E : Set Curve} {M : Fld I.window → Fld I.window}
    (hM : LocalMean (bg p I) (I.gaussian p) (fun h => h) (fun h => seenOff I second E (line p I second h)) M)
    {B : Fld I.window → Window} {N : Fld I.window → Fld I.window} (hB : ∀ᵐ h ∂I.gaussian p, B h ≤ I.window)
    (hN : Splits (bg p I) (I.gaussian p) (fun h => h) B N) :
    ∀ᵐ h ∂I.gaussian p, line p I second h ∈ E → line p I second h ∈ Law.lands I second →
      ∀ (r : ℝ) (f : ℂ → ℂ), Neat r f → Wall I (off I (line p I second h)) r f → Wall I (B h) r f →
        Tendsto (fun w => hvalue (M h) (look I (f w)) - hvalue (N h) (look I (f w))) (𝓝[H] (0 : ℂ)) (𝓝 0) := by
  have hle : ∀ A, seenOff I second E A ≤ I.window := fun A => by
    unfold seenOff
    split_ifs with h1
    · exact off_le I A
    · exact bot_le
  have g1 := N21_3.readSigma_le (I.gaussian p) (fun h => (seenOff I second E (line p I second h), (bg p I).gauge.pin (M h)))
  have h0 : AEMeasurable (fun h : Fld I.window => h) (I.gaussian p) := aemeasurable_id
  obtain ⟨G₂, g2, s2⟩ := hN
  have key := @carry_pull (Fld I.window) _ G₂ (LQGMetric.DistOn.measurableSpace I.window) (I.gaussian p) I.window (ringW I) (localCoord I.map) _ _ _ _ _ _ _ hP
    g1 g2 h0 (ring_map hI) (mean_harm p hI) (ring_green hI).2 (Eventually.of_forall fun h => hle _) hB hM s2
  clear s2 g2 G₂
  filter_upwards [key] with h k1 hE hl r f hn w1 w2
  have h5 : seenOff I second E (line p I second h) = off I (line p I second h) := ite_eq_left ⟨hE, hl⟩
  rw [← h5] at w1
  exact k1 r _ (collar_ring hI hn w1) (collar_ring hI hn w2)

end IGBlueprint.Lib.N79_1Rul.Lau
