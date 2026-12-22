import IGBlueprint.Lib.ExtYuMeas
import IGBlueprint.Lib.ExtYuSceneMk

/-!
# The path of the right chord in a pocket as a random driven curve

On a good event `G` the right chord `R` is read in the chart of the pocket along its clock. Off `G` the path
is the vertical line. The path, its clock and its times are measurable, and the clock and the path up to the
clock are decided by `R` up to the physical time.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.ExtYu

open IGBlueprint IGBlueprint.Lib.N5_3Fin IGBlueprint.Lib.N6_6Region
open InteractingSLE InteractingSLE.Sec7 InteractingSLE.Sec7.PocketTraversal InteractingSLE.Sec7.Lemma71C

variable {Ω : Type} [MeasurableSpace Ω]

/-- The good event of a pocket. -/
structure Reading (c : Curve) (p : Pocket) (G : Set Ω) (L R : Ω → ℝ≥0 → ℂ) : Prop where
  hp : p.ofChord c
  hs : p.side = .right
  hG : MeasurableSet G
  pair : ∀ ω ∈ G, Pair c (L ω) (R ω)
  hRm : ∀ t, Measurable fun ω => R ω t

def tE (G : Set Ω) (p : Pocket) (R : Ω → ℝ≥0 → ℂ) (ω : Ω) : ℝ≥0 :=
  if h : ω ∈ G ∧ ∃ e l, Pair.Times (R ω) p e l then h.2.choose else 0

def tL (G : Set Ω) (p : Pocket) (R : Ω → ℝ≥0 → ℂ) (ω : Ω) : ℝ≥0∞ :=
  if h : ω ∈ G ∧ ∃ e l, Pair.Times (R ω) p e l then h.2.choose_spec.choose else 0

/-- The clock of the pocket. -/
def clkG (G : Set Ω) (p : Pocket) (R : Ω → ℝ≥0 → ℂ) (t : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  if ω ∈ G then clk (pull p (R ω)) (tE G p R ω) (tL G p R ω) t else t

/-- The path in the pocket. -/
def pathG (G : Set Ω) (p : Pocket) (R : Ω → ℝ≥0 → ℂ) (ω : Ω) (u : ℝ) : ℂ :=
  if ω ∈ G then threadPath (pull p (R ω)) (tE G p R ω) (tL G p R ω) u else u * Complex.I

theorem isSegCurve_vertical : IsSegCurve fun u : ℝ => (u : ℂ) * Complex.I := by
  have hn : ∀ u : ℝ, ‖(u : ℂ) * Complex.I‖ = |u| := fun u => by simp
  refine ⟨by fun_prop, fun a _ b _ h => ?_, fun u hu => ?_, by simp, ?_, ?_⟩
  · have := congrArg Complex.im h; simpa using this
  · show 0 ≤ ((u : ℂ) * Complex.I).im
    simpa using hu
  · simp only [hn]; exact tendsto_abs_atTop_atTop
  · have : {u ∈ Ici (0 : ℝ) | 0 < u ∧ ((u : ℂ) * Complex.I).im = 0} = ∅ := by
      ext u; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      rintro - h; simpa using h.ne'
    rw [this, interior_empty]

namespace Reading

variable {c : Curve} {p : Pocket} {G : Set Ω} {L R : Ω → ℝ≥0 → ℂ} (Q : Reading c p G L R)
include Q

theorem times {ω : Ω} (hω : ω ∈ G) : Pair.Times (R ω) p (tE G p R ω) (tL G p R ω) := by
  have h : ω ∈ G ∧ ∃ e l, Pair.Times (R ω) p e l := ⟨hω, (Q.pair ω hω).exists_times Q.hp Q.hs⟩
  rw [tE, tL, dite_eq_left h, dite_eq_left h]
  exact h.2.choose_spec.choose_spec

theorem thread {ω : Ω} (hω : ω ∈ G) : Thread (pull p (R ω)) (tE G p R ω) (tL G p R ω) :=
  (Q.pair ω hω).thread Q.hp Q.hs (Q.times hω)

omit [MeasurableSpace Ω] Q in
theorem clk_eq {ω : Ω} (hω : ω ∈ G) (t : ℝ≥0) :
    clkG G p R t ω = clk (pull p (R ω)) (tE G p R ω) (tL G p R ω) t := ite_eq_left hω

omit [MeasurableSpace Ω] Q in
theorem path_eq {ω : Ω} (hω : ω ∈ G) :
    pathG G p R ω = threadPath (pull p (R ω)) (tE G p R ω) (tL G p R ω) := funext fun _ => ite_eq_left hω

theorem isSegCurve (ω : Ω) : IsSegCurve (pathG G p R ω) := by
  by_cases hω : ω ∈ G
  · rw [path_eq hω]; exact (Q.thread hω).isSegCurve
  · have : pathG G p R ω = fun u : ℝ => (u : ℂ) * Complex.I := funext fun _ => ite_eq_right hω
    rw [this]; exact isSegCurve_vertical

theorem unbounded (ω : Ω) (M : ℝ) : ∃ u, 0 ≤ u ∧ pathG G p R ω u ∈ QuantumZipper.H ∧ M < ‖pathG G p R ω u‖ := by
  by_cases hω : ω ∈ G
  · have T := Q.thread hω
    obtain ⟨t₀, h1, h2, h3⟩ := T.blow M
    obtain ⟨b, hb, hb'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h2
    obtain ⟨t, ht, hgen⟩ := T.gen t₀ b h1 (ENNReal.coe_lt_coe.1 hb) hb'
    have h4 : (t : ℝ≥0∞) < tL G p R ω := (ENNReal.coe_lt_coe.2 ht.2).trans hb'
    refine ⟨_, ENNReal.toReal_nonneg (a := clk (pull p (R ω)) (tE G p R ω) (tL G p R ω) t), ?_⟩
    rw [path_eq hω, T.path_eq (h1.trans ht.1.le) h4]
    exact ⟨hgen, h3 t ht.1.le h4⟩
  · refine ⟨max M 0 + 1, by positivity, ?_⟩
    have h1 : 0 < max M 0 + 1 := by positivity
    rw [pathG, ite_eq_right hω]
    refine ⟨?_, ?_⟩
    · show 0 < (((max M 0 + 1 : ℝ) : ℂ) * Complex.I).im
      simpa using h1
    · rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg h1.le]
      linarith [le_max_left M 0]

theorem clock (ω : Ω) : Continuous (fun t => clkG G p R t ω) ∧ Monotone (fun t => clkG G p R t ω) ∧
    clkG G p R 0 ω = 0 ∧ Tendsto (fun t => clkG G p R t ω) atTop (𝓝 ⊤) := by
  by_cases hω : ω ∈ G
  · have T := Q.thread hω
    simp only [clk_eq hω]
    exact ⟨T.clk_continuous, clk_mono, clk_zero zero_le, Thread.clk_tendsto⟩
  · have : (fun t => clkG G p R t ω) = fun t : ℝ≥0 => (t : ℝ≥0∞) := funext fun _ => ite_eq_right hω
    rw [this]
    refine ⟨ENNReal.continuous_coe, fun _ _ h => ENNReal.coe_le_coe.2 h, ite_eq_right hω, ?_⟩
    rw [ENNReal.tendsto_nhds_top_iff_nnreal]
    intro M
    filter_upwards [eventually_gt_atTop M] with t ht using ENNReal.coe_lt_coe.2 ht

/-- **The clock and the path are decided by the past of the chord.** -/
theorem agree {t : ℝ≥0} {ω ω' : Ω} (hω : ω ∈ G) (hω' : ω' ∈ G) (h : ∀ s ≤ t, R ω s = R ω' s) :
    clkG G p R t ω = clkG G p R t ω' ∧ AgreeTo (pathG G p R ω) (pathG G p R ω') (clkG G p R t ω) := by
  rw [clk_eq hω, clk_eq hω', path_eq hω, path_eq hω']
  have T := Q.times hω
  have T' := Q.times hω'
  have hi := (Q.pair ω hω).hR.2.1
  have hi' := (Q.pair ω' hω').hR.2.1
  -- the entry times
  have h1 : tE G p R ω ≤ t → tE G p R ω = tE G p R ω' := fun ht => hi' (ptInj (by
    rw [← h _ ht, ← T.entry, T'.entry]))
  have h1' : tE G p R ω' ≤ t → tE G p R ω' = tE G p R ω := fun ht => hi (ptInj (by
    rw [h _ ht, ← T'.entry, T.entry]))
  -- the exit times
  have h2 : ∀ v ≤ t, tL G p R ω = v → tL G p R ω' = v := fun v hv he => by
    have h3 : p.exit = pt (R ω' v) := by rw [T.exit v he, h v hv]
    cases hl : tL G p R ω' with
    | top => rw [T'.exit_top hl] at h3; exact absurd h3.symm (pt_ne _)
    | coe v' => rw [T'.exit v' hl] at h3; rw [hi' (ptInj h3)]
  have h2' : ∀ v ≤ t, tL G p R ω' = v → tL G p R ω = v := fun v hv he => by
    have h3 : p.exit = pt (R ω v) := by rw [T'.exit v he, h v hv]
    cases hl : tL G p R ω with
    | top => rw [T.exit_top hl] at h3; exact absurd h3.symm (pt_ne _)
    | coe v' => rw [T.exit v' hl] at h3; rw [hi (ptInj h3)]
  refine (Q.thread hω).agree (Q.thread hω') (fun s hs => ?_) (fun s hs => ?_) fun s hs _ _ => ?_
  · constructor
    · intro h3; by_contra h4
      rw [h1' ((not_le.1 h4).le.trans hs)] at h4; exact h4 h3
    · intro h3; by_contra h4
      rw [h1 ((not_le.1 h4).le.trans hs)] at h4; exact h4 h3
  · constructor
    · intro h3; by_contra h4
      obtain ⟨v, hv⟩ : ∃ v : ℝ≥0, (v : ℝ≥0∞) = tL G p R ω' :=
        ⟨_, ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (not_lt.1 h4))⟩
      rw [← hv, not_lt, ENNReal.coe_le_coe] at h4
      rw [h2' v (h4.trans hs) hv.symm] at h3
      exact absurd h3 (not_lt.2 (ENNReal.coe_le_coe.2 h4))
    · intro h3; by_contra h4
      obtain ⟨v, hv⟩ : ∃ v : ℝ≥0, (v : ℝ≥0∞) = tL G p R ω :=
        ⟨_, ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (not_lt.1 h4))⟩
      rw [← hv, not_lt, ENNReal.coe_le_coe] at h4
      rw [h2 v (h4.trans hs) hv.symm] at h3
      exact absurd h3 (not_lt.2 (ENNReal.coe_le_coe.2 h4))
  · rw [pull, pull, h s hs]

end Reading

end IGBlueprint.Lib.ExtYu
