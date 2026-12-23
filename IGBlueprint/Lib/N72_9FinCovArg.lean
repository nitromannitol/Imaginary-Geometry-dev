import IGBlueprint.Lib.N72_9FinCovDefs
import IGBlueprint.S72Cone

/-!
# Node 72.9, `CoverStep`: the argument along the path

`arg_ext`: a continuous argument on `O ∩ D` extends to `O ∩ closure D`. `swept_ae`: almost surely the path is `Swept`, from the two random parts and 72.2.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal ComplexConjugate

namespace IGBlueprint.Lib.N72_9FinCov
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_2Fin (Whole)
open IGBlueprint.Lib.N72_2Fin.Fo (w_gen w_tip w_compact w_norm)
open IGBlueprint.ConeCollision (collisionTime)
open IGBlueprint.Lib.N72_9Fin.Cut (ex_good)

theorem cis_cont : Continuous cis := by unfold cis; fun_prop

theorem argOf_arg {z : ℂ} (h : z ≠ 0) : ArgOf z.arg z := ⟨h, (Complex.norm_mul_exp_arg_mul_I z).symm⟩

theorem argOf_diff {a b : ℝ} {z : ℂ} (ha : ArgOf a z) (hb : ArgOf b z) : ∃ n : ℤ, a = b + n * (2 * π) := by
  have h1 := ha.2.symm.trans hb.2
  have h2 : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.2 ha.1)
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (mul_left_cancel₀ h2 h1)
  refine ⟨n, ?_⟩
  have := congrArg Complex.im hn
  simpa using this

/-- A continuous argument near a point. -/
theorem arg_local {z₀ : ℂ} (h : z₀ ≠ 0) : ∃ α : ℂ → ℝ, ContinuousAt α z₀ ∧ ∃ δ > 0, ContinuousOn α (ball z₀ δ) ∧ ∀ z ∈ ball z₀ δ, ArgOf (α z) z := by
  have hq : ContinuousAt (fun z : ℂ => z / z₀) z₀ := continuousAt_id.div_const _
  have hs : ∀ᶠ z in 𝓝 z₀, z / z₀ ∈ Complex.slitPlane := hq.eventually (by
    show ∀ᶠ y in 𝓝 (z₀ / z₀), y ∈ Complex.slitPlane
    rw [div_self h]; exact Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane)
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 hs
  have hc : ∀ z ∈ ball z₀ δ, ContinuousAt (fun z : ℂ => z₀.arg + (z / z₀).arg) z := fun z hz =>
    continuousAt_const.add (ContinuousAt.comp (f := fun z : ℂ => z / z₀) (Complex.continuousAt_arg (hb z hz)) (continuousAt_id.div_const _))
  refine ⟨fun z => z₀.arg + (z / z₀).arg, hc _ (mem_ball_self hδ), δ, hδ, fun z hz => (hc z hz).continuousWithinAt, fun z hz => ?_⟩
  have hz0 : z ≠ 0 := fun e => by have := hb z hz; rw [e, zero_div] at this; exact Complex.slitPlane_ne_zero this rfl
  have h1 := argOf_arg h
  have h2 := argOf_arg (div_ne_zero hz0 h)
  refine ⟨hz0, ?_⟩
  have e : z = z₀ * (z / z₀) := by field_simp
  have e2 : cis (z₀.arg + (z / z₀).arg) = cis z₀.arg * cis (z / z₀).arg := by
    unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [e2]
  have e3 : (‖z‖ : ℂ) = ‖z₀‖ * ‖z / z₀‖ := by rw [← Complex.ofReal_mul, ← norm_mul, ← e]
  rw [e3]
  calc z = z₀ * (z / z₀) := e
    _ = ((‖z₀‖ : ℂ) * cis z₀.arg) * ((‖z / z₀‖ : ℂ) * cis (z / z₀).arg) := by rw [← h1.2, ← h2.2]
    _ = _ := by ring

/-- **A continuous argument on the disc part of an open set extends to the circle.** -/
theorem arg_ext {O : Set ℂ} (hO : IsOpen O) {ω : ℂ → ℝ} (hω : ContinuousOn ω (O ∩ D)) (ha : ∀ z ∈ O ∩ D, ArgOf (ω z) z) (h0 : (0 : ℂ) ∉ O) :
    ∃ ω' : ℂ → ℝ, ContinuousOn ω' (O ∩ closedBall 0 1) ∧ ∀ z ∈ O ∩ closedBall 0 1, ArgOf (ω' z) z := by
  have hD : IsOpen D := isOpen_ball
  -- near each point the argument differs from a local one by a constant
  have key : ∀ z₀ ∈ O ∩ closedBall (0 : ℂ) 1, ∃ y, Tendsto ω (𝓝[O ∩ D] z₀) (𝓝 y) ∧ ArgOf y z₀ := fun z₀ hz => by
    have hn : z₀ ≠ 0 := fun e => h0 (e ▸ hz.1)
    obtain ⟨α, a1, δ, hδ, a2, a3⟩ := arg_local hn
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hO z₀ hz.1
    set ρ := min δ ε with hρ
    have hρ0 : 0 < ρ := lt_min hδ hε
    set C := ball z₀ ρ ∩ D with hC
    have hCs : C ⊆ O ∩ D := fun z h => ⟨hb (ball_subset_ball (min_le_right _ _) h.1), h.2⟩
    have hCb : C ⊆ ball z₀ δ := fun z h => ball_subset_ball (min_le_left _ _) h.1
    have hCp : IsPreconnected C := ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
    have hz1 : z₀ ∈ closure D := by rw [D, closure_ball _ one_ne_zero]; exact hz.2
    obtain ⟨u, hu⟩ : C.Nonempty := mem_closure_iff_nhds.1 hz1 _ (ball_mem_nhds _ hρ0)
    obtain ⟨n, hN⟩ := argOf_diff (ha u (hCs hu)) (a3 u (hCb hu))
    have hd : ∀ z ∈ C, ω z = α z + n * (2 * π) := fun z hz => by
      refine N5_3LiftBase.arg_lifts_eqOn (D := C) hCp (f := fun z => z) (b := fun z => α z + n * (2 * π)) (hω.mono hCs) ((a2.mono hCb).add continuousOn_const) (fun z hz => ha z (hCs hz))
        (fun z hz => ?_) hu hN hz
      obtain ⟨h1, h2⟩ := a3 z (hCb hz)
      refine ⟨h1, h2.trans ?_⟩
      congr 1
      unfold cis
      exact Complex.exp_eq_exp_iff_exists_int.2 ⟨-n, by push_cast; ring⟩
    refine ⟨α z₀ + n * (2 * π), ?_, ?_⟩
    · have h1 : Tendsto (fun z => α z + n * (2 * π)) (𝓝[O ∩ D] z₀) (𝓝 (α z₀ + n * (2 * π))) := (a1.tendsto.mono_left nhdsWithin_le_nhds).add tendsto_const_nhds
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds z₀ hρ0)] with z h2 h3
      exact (hd z ⟨h3, h2.2⟩).symm
    · obtain ⟨h1, h2⟩ := a3 z₀ (mem_ball_self hδ)
      refine ⟨h1, h2.trans ?_⟩
      congr 1
      unfold cis
      exact Complex.exp_eq_exp_iff_exists_int.2 ⟨-n, by push_cast; ring⟩
  have hcl : O ∩ closedBall (0 : ℂ) 1 ⊆ closure (O ∩ D) := fun z hz => by
    refine hO.inter_closure ⟨hz.1, ?_⟩
    rw [D, closure_ball _ one_ne_zero]; exact hz.2
  refine ⟨extendFrom (O ∩ D) ω, continuousOn_extendFrom hcl fun z hz => (key z hz).imp fun y h => h.1, fun z hz => ?_⟩
  obtain ⟨y, h1, h2⟩ := key z hz
  rw [extendFrom_eq (hcl hz) h1]; exact h2

/-- **Before a time with a valid comparison the path has a continuous argument.** -/
theorem arg_of_valid {p : ConeProfile} {x : DiskPair} {t v : ℝ≥0} (hr : Whole x.1) (htv : t ≤ v) {B : ConeComparison p x v} (hB : B.valid) :
    ∃ ω : ℂ → ℝ, ContinuousOn ω (x.1.trace t) ∧ ∀ z ∈ x.1.trace t, ArgOf (ω z) z := by
  obtain ⟨⟨O, hO, hAO, h0, hov, -, -⟩, -, -, -, -, -, -, -, -, ω, w1, w2, -⟩ := hB
  set P : Set ℂ := pt ⁻¹' O with hP
  have hPo : IsOpen P := hO.preimage OnePoint.continuous_coe
  have e : points B.overlap = P ∩ D := by
    ext z
    constructor
    · intro hz
      have : pt z ∈ O ∩ disc := hov ▸ mem_image_of_mem pt hz
      obtain ⟨u, hu, h⟩ := this.2
      exact ⟨this.1, OnePoint.coe_injective h ▸ hu⟩
    · intro hz
      have : pt z ∈ onSphere B.overlap := by rw [hov]; exact ⟨hz.1, mem_image_of_mem _ hz.2⟩
      obtain ⟨u, hu, h⟩ := this
      exact OnePoint.coe_injective h ▸ hu
  rw [e] at w1 w2
  obtain ⟨ω', c1, c2⟩ := arg_ext hPo w1 w2 (fun h => h0 h)
  have hs : x.1.trace t ⊆ P ∩ closedBall 0 1 := by
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨?_, mem_closedBall_zero_iff.2 (w_norm hr s)⟩
    refine hAO ?_
    rw [hr.arc_trace]
    exact ⟨_, ⟨s, ⟨hs.1, hs.2.trans htv⟩, rfl⟩, rfl⟩
  exact ⟨ω', c1.mono hs, fun z hz => c2 z (hs hz)⟩

/-- **A path which is `Whole` and passes the two random parts is `Swept` at its full fusion.** -/
theorem swept_of {p : ConeProfile} {x : DiskPair} {T : ChordTests} {z : ℕ → ℂ} (hr : Whole x.1) (hb : p.Before T z x) (hfin : p.fusionTime x.1 < ⊤)
    (h1 : ∀ y : ℝ, cis y ∈ x.1.trace (collisionTime p x))
    (h2 : ∀ t : ℝ≥0, (t : ℝ≥0∞) < p.fusionTime x.1 →
      ∀ y : ℝ, cis y ∈ closure (x.1.dom t) → cis y ∈ closure ((x.1.inv t ∘ cis) '' x.1.spanAt p.markedWord t)) :
    Swept x.1 (collisionTime p x) := by
  have hT : ((collisionTime p x : ℝ≥0) : ℝ≥0∞) = p.fusionTime x.1 := ENNReal.coe_toNNReal hfin.ne
  have lt : ∀ {t : ℝ≥0}, t < collisionTime p x → (t : ℝ≥0∞) < p.fusionTime x.1 := fun h => by rw [← hT]; exact_mod_cast h
  obtain ⟨-, -, -, -, -, hc, hu⟩ := hb
  refine ⟨hr, h1, touch_of (S := fun t => x.1.spanAt p.markedWord t) hr (fun t _ => isPreconnected_Ioo) (fun t ht => ?_)
    (fun t ht u hu' => ((hu t (lt ht)).1.2.2.2 u hu').1) h1 (fun t ht => h2 t (lt ht)), fun t ht => ?_⟩
  · intro u hu'
    obtain ⟨hci, A, hA, f, hf, -, he⟩ := (hu t (lt ht)).1.2.2.2 u hu'
    have hcl : ∀ s : ℝ, cis s ∈ closure D := fun s => by
      rw [D, closure_ball _ one_ne_zero, mem_closedBall_zero_iff]
      exact (Complex.norm_exp_ofReal_mul_I s).le
    have h3 : ContinuousAt (fun s => f (cis s)) u := ContinuousAt.comp (f := cis) (hf.continuousOn.continuousAt hA) cis_cont.continuousAt
    refine (h3.congr ?_).continuousWithinAt
    filter_upwards [cis_cont.continuousAt.preimage_mem_nhds hA] with s hs
    exact he ⟨hs, hcl s⟩
  · obtain ⟨t', h3, h4⟩ := exists_between ht
    obtain ⟨v, hv, B, hB⟩ := hc t t' h3 (lt h4)
    exact arg_of_valid hr hv.1.le hB.1

/-- The example is at the first threshold: the total weight is `0`. -/
theorem ex_c : boundaryConeExample.c = 0 := by
  have h2 : dual 8 = 2 := by unfold dual; norm_num
  have h8 : √(8 : ℝ) = 2 * √2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hs : √(2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h0 : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
  have hp := Real.pi_pos
  show period (dual 8) / 2 / lam 8 - 2 = 0
  rw [h2]
  show 2 * π * (2 / √2 - √2 / 2) / 2 / (π / √8) - 2 = 0
  rw [h8]
  field_simp
  nlinarith

theorem ex_crit : boundaryConeExample.c = crit boundaryConeExample.K := by
  rw [ex_c]; show (0 : ℝ) = 8 / 2 - 4; norm_num

theorem ex_avoid : boundaryConeExample.c < avoid boundaryConeExample.K := by
  rw [ex_c]; show (0 : ℝ) < 8 / 2 - 2; norm_num

/-- **The path of the example is `Swept`, from the two random parts.** -/
theorem swept_ae (s1 : SweepStep) (s2 : TouchStep) :
    ∀ᵐ x ∂boundaryConeExample.markedLaw, Swept x.1 (collisionTime boundaryConeExample x) := by
  have hr0 : 0 < period (dual 8) / 2 := half_pos N72_9Fin.Cut.period_pos
  have hp : boundaryConeExample.good := ex_good hr0
  have hc2 : -2 < boundaryConeExample.c := by rw [ex_c]; norm_num
  obtain ⟨z, hz⟩ : ∃ z : ℕ → ℂ, denseList hWin z := N43_1Fin.exists_dense hWin ⟨Complex.I, by
    show 0 < Complex.I.im; norm_num⟩
  filter_upwards [s1, s2, N72_2Fin.lifeStep _ hp hc2, n72_2 _ hp hc2 (fun _ => univ) (fun _ _ => Eventually.of_forall fun _ => mem_univ _) z hz] with x h1 h2 h3 h4
  exact swept_of h3.1 h4 (h3.2 ex_avoid) h1 h2

end IGBlueprint.Lib.N72_9FinCov
