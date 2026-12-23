import IGBlueprint.Lib.N20_1R
import IGBlueprint.Lib.N20_1S
import IGBlueprint.Lib.N20_1G

/-!
# The driver of a radial ray whose marks have weight zero

`wlaw`: the driver of such a ray, seen from its start, is a Brownian motion, whatever the marks. `law_nil`: there is a
radial law without marks, and it is carried by paths determined by the driver. `nil_cover`: a set of paths without
marks is covered by a Borel event of the driver of the same measure.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N39_2Fin
open IGBlueprint IGBlueprint.Lib
open QuantumZipper.RS (CPath toCPath)

/-- The driver seen from its start. -/
def frm (w : ℝ) (r : Radial) : Angle := fun t => r.W t - w

/-- The path without marks of a driver. -/
def bare (W : Angle) : Radial := ⟨W, fun _ _ => 0, ⊤⟩

theorem measurable_frm (w : ℝ) : Measurable (frm w) :=
  Measurable.of_eval fun t => ((measurable_pi_apply t).comp N20_1R.measurable_W).sub_const w

/-- The reading of the path without marks, defined on the paths with continuous coordinates. -/
def rdBare (w : ℝ) (r : Radial) : Radial :=
  open Classical in if (Continuous r.W ∧ ∀ i, Continuous (r.V i)) then bare (frm w r) else bare fun _ => 0

/-- The path without marks of a multiple of a continuous path. -/
def scl (q : ℝ) (f : CPath) : Radial := bare fun t => Real.sqrt q * f.1 t

theorem measurable_to {Ω : Type*} [MeasurableSpace Ω] {F : Ω → Angle} (hc : ∀ ω, Continuous (F ω))
    (hF : ∀ t, Measurable fun ω => F ω t) : Measurable fun ω => bare (F ω) := by
  classical
  have hm : Measurable fun ω => ((bare (F ω)).W, (bare (F ω)).V, (bare (F ω)).life,
      decide (Continuous (bare (F ω)).W ∧ ∀ i, Continuous ((bare (F ω)).V i))) := by
    refine (Measurable.of_eval hF).prodMk (measurable_const.prodMk (measurable_const.prodMk ?_))
    have h : (fun ω => decide (Continuous (bare (F ω)).W ∧ ∀ i, Continuous ((bare (F ω)).V i))) =
        fun _ => true := by
      funext ω
      exact decide_eq_true ⟨hc ω, fun _ => continuous_const⟩
    rw [h]
    exact measurable_const
  exact measurable_comap_iff.2 hm

theorem measurable_scl (q : ℝ) : Measurable (scl q) :=
  measurable_to (fun f => continuous_const.mul f.2) fun t =>
    ((measurable_pi_apply t).comp measurable_subtype_coe).const_mul _

theorem measurableSet_cts : MeasurableSet {r : Radial | Continuous r.W ∧ ∀ i, Continuous (r.V i)} := by
  classical
  have h : {r : Radial | Continuous r.W ∧ ∀ i, Continuous (r.V i)} =
      (fun r : Radial => (r.W, r.V, r.life, decide (Continuous r.W ∧ ∀ i, Continuous (r.V i)))) ⁻¹'
        {x | x.2.2.2 = true} := by
    ext r
    simp
  rw [h]
  exact RadTransfer.measurable_obs (measurableSet_eq_fun measurable_snd.snd.snd measurable_const)

theorem measurable_rdBare (w : ℝ) : Measurable (rdBare w) := by
  classical
  let G : Set Radial := {r | Continuous r.W ∧ ∀ i, Continuous (r.V i)}
  have hG : MeasurableSet G := measurableSet_cts
  let F : Radial → Angle := fun r => if r ∈ G then frm w r else fun _ => 0
  have h : rdBare w = fun r => bare (F r) := by
    funext r
    by_cases hr : r ∈ G
    · have : Continuous r.W ∧ ∀ i, Continuous (r.V i) := hr
      simp only [rdBare, F, ite_eq_left this, ite_eq_left hr]
    · have : ¬ (Continuous r.W ∧ ∀ i, Continuous (r.V i)) := hr
      simp only [rdBare, F, ite_eq_right this, ite_eq_right hr]
  rw [h]
  refine measurable_to (fun r => ?_) fun t => ?_
  · by_cases hr : r ∈ G
    · simp only [F, ite_eq_left hr]
      exact hr.1.sub continuous_const
    · simp only [F, ite_eq_right hr]
      exact continuous_const
  · have h2 : (fun r => F r t) = fun r => if r ∈ G then frm w r t else 0 := by
      funext r
      by_cases hr : r ∈ G <;> simp only [F, hr, ite_true, ite_false]
    rw [h2]
    exact Measurable.ite hG ((measurable_pi_apply t).comp (measurable_frm w)) measurable_const

theorem nil_zero : ∀ i, CircleWord.ρ ⟨0, []⟩ i = 0 := fun i => Fin.elim0 i

theorem not_killed {a : CircleWord} (ha : ∀ i, a.ρ i = 0) (r : Radial) (t : ℝ≥0) : ¬ (r.atCut a t).killed := by
  have h2 : ∀ i, (r.atCut a t).ρ i = 0 := by
    intro i
    have h3 : (r.atCut a t).ρ i = a.ρ ⟨i.1, by simpa [Radial.atCut] using i.2⟩ := by
      exact (congrArg (fun x : ℝ × ℝ × ℤ => x.2.1)
        (List.get_ofFn (fun i : a.Idx => (r.V i.val t, a.ρ i, a.turns i)) i)).trans rfl
    rw [h3, ha]
  intro h1
  unfold CircleWord.killed CircleWord.atGap at h1
  simp only [h2, ite_self, Finset.sum_const_zero] at h1
  norm_num at h1

theorem life_top {q : ℝ} {a : CircleWord} (ha : ∀ i, a.ρ i = 0) {r : Radial} {B : Angle}
    (h : r.solves q 0 a B) : r.life = ⊤ := by
  unfold Radial.solves at h
  by_contra hn
  exact not_killed ha r _ ((h.2 r.life.toNNReal (by rw [ENNReal.coe_toNNReal hn])).2.1.2 (ENNReal.coe_toNNReal hn))

theorem driver_eq {q : ℝ} {a : CircleWord} (ha : ∀ i, a.ρ i = 0) {r : Radial} {B : Angle}
    (h : r.solves q 0 a B) (t : ℝ≥0) : r.W t = a.w + Real.sqrt q * B t := by
  have h1 := (h.2 t (by rw [life_top ha h]; exact le_top)).2.2.2
  simp only [ha, zero_mul, Finset.sum_const_zero, zero_div, sub_zero, mul_zero, add_zero] at h1
  exact h1

/-- The path without marks, read from a ray with weights zero, comes from a Brownian motion. -/
theorem read_law {q : ℝ} {a : CircleWord} (ha : ∀ i, a.ρ i = 0) {ν : Measure Radial} (h : RadialLaw q 0 a ν)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hBm : ∀ r, Measurable (B r)) (hBc : ∀ ω, Continuous (B · ω)) :
    ν.map (rdBare a.w) = (P.map (toCPath B hBc)).map (scl q) := by
  obtain ⟨e, F, X, B₁, h1, hX, rfl⟩ := h
  have := h1.1
  obtain ⟨B', hm, hc, -, hB', hae⟩ := QuantumZipper.RS.exists_good_version0 h1.2.2.1.1
  rw [← QuantumZipper.RS.map_toCPath_eq hB'.toIsPreBrownianReal hB.toIsPreBrownianReal hm hBm hc hBc,
    Measure.map_map (measurable_scl q) (QuantumZipper.RS.measurable_toCPath hm hc),
    Measure.map_map (measurable_rdBare _) h1.2.1]
  refine Measure.map_congr ?_
  filter_upwards [h1.2.2.2.2, hae] with ω h2 h3
  simp only [Function.comp_apply, rdBare, scl]
  rw [ite_eq_left ⟨h2.1.1, h2.1.2.1⟩]
  congr 1
  funext t
  simp only [frm, toCPath]
  rw [driver_eq ha h2 t, h3 t]
  ring

/-- There is a radial law without marks. -/
theorem exists_nil (q : ℝ) : ∃ ν, RadialLaw q 0 ⟨0, []⟩ ν := by
  obtain ⟨Ω, mΩ, P, hP, B, hB, hBm, hBc, hB0⟩ := OneUnique.exists_goodBM
  have h0 : (0 : ℝ) ∈ Icc 0 (2 * π) := ⟨le_rfl, Real.two_pi_pos.le⟩
  have h1 := (OneLaw.radialSDE_radProc (q := 1) (μ := 0) (ρ := 0) (w := 0) hB hBm hBc hB0 (by norm_num) h0).2.2.1
  let F := OneLaw.radFilt (1 : ℝ) 0 0 0 hBm hBc (by norm_num)
  let X : Ω → Radial := fun ω => bare fun t => Real.sqrt q * B t ω
  have hXm : Measurable X := measurable_to (fun ω => continuous_const.mul (hBc ω)) fun t => (hBm t).const_mul _
  refine ⟨P.map X, ⟨Ω, mΩ, P⟩, F, X, B, ⟨hP, hXm, h1, fun t => ?_, ?_⟩, hXm.aemeasurable, rfl⟩
  · have h2 : (fun ω => (X ω).past t) = fun ω => ((fun s => Real.sqrt q * B (min t s) ω : Angle),
        (fun _ _ => 0 : ℕ → Angle), (⊤ : ℝ≥0∞)) := by
      funext ω
      simp [X, bare, Radial.past]
    show Measurable[F t] fun ω => (X ω).past t
    rw [h2]
    have h3 : Measurable[F t] fun ω => (fun s => Real.sqrt q * B (min t s) ω : Angle) :=
      @measurable_pi_iff _ _ _ (F t) _ _ |>.2 fun s =>
        ((h1.2.1 (min t s)).mono (F.mono (min_le_left t s)) le_rfl).const_mul _
    exact h3.prodMk measurable_const
  · refine .of_forall fun ω => ⟨⟨continuous_const.mul (hBc ω), fun _ => continuous_const, fun _ _ => rfl,
      fun t ht => absurd ht (by simp [X, bare])⟩, fun t _ => ⟨⟨fun i => i.elim0, fun i => i.elim0⟩, ?_,
        fun i => i.elim0, ?_⟩⟩
    · exact ⟨fun h => absurd h (not_killed nil_zero _ _), fun h => absurd h (by simp [X, bare])⟩
    · have h4 : ∀ f : CircleWord.Idx ⟨0, []⟩ → ℝ, ∑ i, f i = 0 := fun f => Fin.sum_univ_zero f
      rw [h4]
      simp [X, bare]

theorem ae_cts {q : ℝ} {a : CircleWord} {ν : Measure Radial} (h : RadialLaw q 0 a ν) :
    ∀ᵐ r ∂ν, Continuous r.W ∧ ∀ i, Continuous (r.V i) := by
  obtain ⟨e, F, X, B₁, h1, hX, rfl⟩ := h
  refine (ae_map_iff hX measurableSet_cts).2 ?_
  filter_upwards [h1.2.2.2.2] with ω h2
  exact ⟨h2.1.1, h2.1.2.1⟩

/-- **The transfer to the radial law without marks.** -/
theorem bare_bound {q : ℝ} {a : CircleWord} (ha : ∀ i, a.ρ i = 0) {ν : Measure Radial} (h : RadialLaw q 0 a ν)
    (E : Set Radial) : ν {r | bare (frm a.w r) ∈ E} ≤ radial q 0 ⟨0, []⟩ E := by
  obtain ⟨Ω, _, P, _, B, hB, hBm, hBc, -⟩ := OneUnique.exists_goodBM
  have hN : RadialLaw q 0 ⟨0, []⟩ (radial q 0 ⟨0, []⟩) := Classical.epsilon_spec (exists_nil q)
  have h1 := read_law ha h hB hBm hBc
  have h0 := nil_zero
  have h2 := read_law h0 hN hB hBm hBc
  have h3 : (radial q 0 ⟨0, []⟩).map (rdBare 0) = radial q 0 ⟨0, []⟩ := by
    obtain ⟨e, F, X, B₁, h4, hX, h5⟩ := hN
    rw [← h5, Measure.map_map (measurable_rdBare _) h4.2.1]
    refine Measure.map_congr ?_
    filter_upwards [h4.2.2.2.2] with ω h7
    have h8 := life_top h0 h7
    have h9 : ∀ i, (X ω).V i = fun _ => 0 := fun i => h7.1.2.2.1 i (Nat.zero_le _)
    show rdBare 0 (X ω) = X ω
    simp only [rdBare]
    rw [ite_eq_left ⟨h7.1.1, h7.1.2.1⟩]
    have h10 : frm 0 (X ω) = (X ω).W := funext fun t => sub_zero _
    rw [h10]
    generalize X ω = r at *
    obtain ⟨W, V, l⟩ := r
    simp only at h8 h9
    subst h8
    simp only [bare, Radial.mk.injEq, true_and, and_true]
    exact (funext h9).symm
  let M := toMeasurable (radial q 0 ⟨0, []⟩) E
  have hM : MeasurableSet M := measurableSet_toMeasurable _ _
  have h4 : ν {r | bare (frm a.w r) ∈ E} ≤ ν (rdBare a.w ⁻¹' M) := by
    refine measure_mono_ae ?_
    filter_upwards [ae_cts h] with r hr hE
    show rdBare a.w r ∈ M
    simp only [rdBare]
    rw [ite_eq_left hr]
    exact subset_toMeasurable _ _ hE
  refine h4.trans ?_
  rw [← Measure.map_apply (measurable_rdBare _) hM, h1, ← h2]
  show ((radial q 0 ⟨0, []⟩).map (rdBare 0)) M ≤ _
  rw [h3, measure_toMeasurable]

end IGBlueprint.Lib.N39_2Fin
