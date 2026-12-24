import IGBlueprint.Lib.N59_1FinTrk
import IGBlueprint.Lib.N69_2FinPcs

/-!
# Node 69.2, `BankStep`: the extreme walks as tracks

`own_track`: for fixed boundary data `b` the walk `Wal.wk k b s ω` is a track (59.1) of the field `ω` turned by `s.θ`, with the root `0` and without a stem.
`Rdm.track`: the same for random boundary data. `low_track`: for the copies of the lower arrival.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin (St Path ae_path st_initial fit_initial translate_zero)
open IGBlueprint.Lib.N47_2Fin (runOf tipSteps tipSteps_valid tipPlan side_valid side_sub permits_mono)
open IGBlueprint.Lib.N42_1Fin (Fit)
open IGBlueprint.Lib.N59_1Fin (view_first Wlk Track Tested LaunchE ev clean clean_valid clean_value clean_jump word_agree exists_tested ae_launchE null_launchE)
open IGBlueprint.Lib.N62_8Fin (Sample Carrier)

variable {k K : ℝ} {b : Steps} {s : Side} {ω : HField} {C : Set Sample}

theorem ini_h (b : Steps) (ω : HField) : (Outward.initial k b ω).state.h = ω := N42_1Fin.pullAdd_zero ω

/-- The walk which starts again at the start is the walk. -/
theorem ini_reset (hk : flowing k) (hb : b.valid) (ω : HField) :
    Outward.initial k ((Outward.initial k b ω).stepMean k) ω = Outward.initial k b ω := by
  have h3 : ((Outward.initial k b ω).stepMean k).word k 0 0 = b.word k 0 0 := by
    refine word_agree (S := insert 0 b.changes) hb (tipSteps_valid (b.word k 0 0) 0) fun y hy => ?_
    rw [Finset.mem_insert, not_or] at hy
    show (b.word k 0 0).heights k y + -0 * chi k = _
    have h2 := N5_2Fin.lim_eq_of_notMem hb hy.2
    have h1 : y ∉ (b.word k 0 0).marks := by
      rw [N5_2Fin.word_marks hb]
      rintro (h | h)
      · exact hy.1 h
      · rw [add_zero] at h
        exact h (h2.1.trans h2.2.symm)
    rw [N5_2Fin.word_heights hk.1 hb 0 0 h1, add_zero, h2.2]; ring
  unfold Outward.initial SwitchState.start at h3 ⊢
  rw [h3]

theorem ini_run (hk : flowing k) (hb : b.valid) (u : BoundaryPlan) (n : ℕ) :
    runOf k u (Outward.initial k b ω) n = Outward.atStage k b u ω n := by
  unfold runOf Outward.atStage
  rw [ini_h, ini_reset hk hb]

theorem moved_zero (b : Steps) : b.moved 0 = b := by
  cases b with
  | mk v c =>
    unfold Steps.moved
    congr 1
    · funext t; simp
    · simp

theorem map_ident (c : Curve) : c.map id = c := by
  have e1 : c.map id = c.part 0 1 := by unfold Curve.map Curve.part; congr 1; funext s; simp
  rw [e1]; exact StrongMarkov.part_zero_one' c

/-- Good launches are enough for the invariant. -/
theorem path_of (hk : flowing k) (hb : b.valid) {u : BoundaryPlan} (hu : u.valid) (hL : ∀ n, N42_1Fin.Launch k u (Outward.atStage k b u ω n)) :
    Path k b u ω := by
  refine ⟨fun n => ?_, hL⟩
  induction n with
  | zero => exact st_initial hk hb
  | succ n ih =>
    rw [N42_1Fin.atStage_succ]
    exact ih.step hk hu.2.2 fun i hi hr => (hL n i hi hr).ok

/-- **The walk of fixed data**, with its stages in the tested set. -/
theorem own_wlk (hk : flowing k) (hb : b.valid) {E : Set (Word × (Stage × HField))} (hT : ∀ v X g, (v, (X, g)) ∈ E → Tested k C v X g)
    (hP : Path k b [ev s] ω) (hL : ∀ n, LaunchE k E [ev s] (Outward.atStage k b [ev s] ω n)) :
    ∃ c N, Wlk k C (clean b) s 0 c (shift ω (s.θ * chi k)) ω (Curve.const (realPt 0)) (N47_2Fin.Wal.wk k b s ω) N ∧
      ∀ n, (runOf k [ev s] c n).state.done = false → (runOf k [ev s] c n).state.runs k s.θ →
        ((runOf k [ev s] c n).state.turn k s.θ, ((runOf k [ev s] c n).state.strand k s.θ, shift (runOf k [ev s] c n).state.h (s.θ * chi k))) ∈ E := by
  set c := Outward.initial k b ω with hc
  set N := Outward.count k b [ev s] ω with hN
  have hR : ∀ n, runOf k [ev s] c n = Outward.atStage k b [ev s] ω n := fun n => ini_run hk hb _ n
  have hwalk : N47_2Fin.Wal.wk k b s ω = (runOf k [ev s] c N).state.past := by rw [hR]; rfl
  have hP' : Path k (c.stepMean k) [ev s] c.state.h :=
    path_of hk (tipSteps_valid (b.word k 0 0) 0) (side_valid s) fun n => by
      have h := hP.launch n
      rw [← hR n] at h; exact h
  have hid : translate ((0 : ℝ) : ℂ) ∘ c.state.chart = id := by
    show translate ((0 : ℝ) : ℂ) ∘ translate ((0 : ℝ) : ℂ) = id
    rw [translate_zero]; rfl
  have hfit : Fit k ((clean b).moved 0) [ev s] c.state.chart c.state.past c.state.w c.state.last := by
    rw [moved_zero]
    have h := fit_initial (u := [ev s]) hk (clean_valid hb)
    rw [word_agree (S := b.changes) hb (clean_valid hb) fun y hy => clean_value hb hy] at h
    exact h
  obtain ⟨a1, a2, a3, a4⟩ := N61_4Fin.walk_done hk hP
  have hsf : ∀ n, (runOf k [ev s] c n).state.done = false → (runOf k [ev s] c n).state.runs k s.θ →
      ((runOf k [ev s] c n).state.turn k s.θ, ((runOf k [ev s] c n).state.strand k s.θ, shift (runOf k [ev s] c n).state.h (s.θ * chi k))) ∈ E := fun n hn hr => by
    have h := hL n
    rw [← hR n] at h
    exact h (ev s) (Wlk.step n hn).2 hr
  refine ⟨c, N, ?_, hsf⟩
  exact
    { hk := hk
      fit := hfit
      path := hP'
      view := ⟨_, _, by
        have h := view_first (k := k) (b := b) (u := [ev s]) 0 ω
        rw [show pullAdd hWin (fun z => z + ((0 : ℝ) : ℂ)) (fun _ => 0) ω = ω from N42_1Fin.pullAdd_zero ω] at h
        exact h⟩
      test := fun n hn hr => hT _ _ _ (hsf n hn hr)
      shft := rfl
      stem := by
        show _ = (Curve.const (realPt 0)).map (translate ((0 : ℝ) : ℂ))
        rw [translate_zero]; exact (map_ident _).symm
      simple := a4
      finish := a2
      last := by rw [hid, map_ident, hwalk]
      live := fun n hn => by
        have h5 : ¬ (Outward.atStage k b [ev s] ω n).ended [ev s] := Nat.notMem_of_lt_sInf hn
        rw [hR]
        by_contra h6
        exact h5 (Or.inl (by simpa using h6)) }

/-- **The walk of fixed data is a track.** -/
theorem own_track (hk : flowing k) (hb : b.valid) {E : Set (Word × (Stage × HField))} (hT : ∀ v X g, (v, (X, g)) ∈ E → Tested k C v X g)
    (hP : Path k b [ev s] ω) (hL : ∀ n, LaunchE k E [ev s] (Outward.atStage k b [ev s] ω n)) :
    Track C k s.θ (clean b) (shift ω (s.θ * chi k)) 0 (Curve.const (realPt 0)) (N47_2Fin.Wal.wk k b s ω) := by
  obtain ⟨c, N, hW, -⟩ := own_wlk hk hb hT hP hL
  exact hW.track (clean_valid hb) fun y c h5 h6 => clean_jump hb h6 h5

variable {X : Type} [MeasurableSpace X] {P : Measure HField} [IsFiniteMeasure P] {old : HField → X} {κ : X → Measure HField}
  {B : HField → Steps} {f : HField → HField}

/-- **The walks of random data are tracks.** -/
theorem Rdm.track (h : Rdm P k old κ B f) (hk : flowing k) (hC : Carrier k C) (s : Side) (hG : ∀ᵐ g ∂P, (B g).permits k [ev s]) :
    ∀ᵐ g ∂P, Track C k s.θ (clean (B g)) (shift (f g) (s.θ * chi k)) 0 (Curve.const (realPt 0)) (N47_2Fin.Wal.wk k (B g) s (f g)) := by
  obtain ⟨E, hE, hf, hT⟩ := exists_tested hk hC
  have h1 : ∀ᵐ g ∂P, ∀ n, LaunchE k E [ev s] (Outward.atStage k (B g) [ev s] (f g) n) := ae_all_iff.2 fun n =>
    h.transfer (G := fun b => b.permits k [ev s]) (q := fun b ω => LaunchE k E [ev s] (Outward.atStage k b [ev s] ω n)) hG
      (fun b hb hp => (ae_launchE hk hb (side_valid s) hp hE hf).mono fun g a => a n) (null_launchE hE (h.run hk (side_valid s) hG n).1)
  filter_upwards [h1, h.path hk (side_valid s) hG, h.valid] with g a1 a2 a3
  exact own_track hk a3 hT a2 a1

/-- **The walks of the copies are tracks.** -/
theorem low_track {w : Word} {u : ℂ} (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (hC : Carrier (dual K) C) :
    ∀ᵐ g ∂w.field K, (low K w u g).regularHit → ∀ i ≤ (low K w u g).index.natAbs, ∀ s : Side,
      Track C (dual K) s.θ (clean (stp (low K w u g) i)) (shift (ofV (low K w u g) i) (s.θ * chi (dual K))) 0 (Curve.const (realPt 0))
        (wlkV K (low K w u g) i s) := by
  have hprob : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  have key : ∀ (i : ℕ) (s : Side), ∀ᵐ g ∂w.field K, g ∈ Reg K w u →
      Track C (dual K) s.θ (clean (stp (low K w u g) (cpyN (low K w u g) i))) (shift (ofV (low K w u g) (cpyN (low K w u g) i)) (s.θ * chi (dual K)))
        0 (Curve.const (realPt 0)) (wlkV K (low K w u g) (cpyN (low K w u g) i) s) := fun i s => by
    obtain ⟨h1, h2, κ, h3⟩ := low_rdm hK hu i
    refine (ae_restrict_iff'₀ h1).1 (h3.track (N47_2Fin.dual_flowing hK.1) hC s (h2.mono fun g h => permits_mono ?_ (side_sub s)))
    exact stp_permits hK rfl (by show Side.right.θ + π - π = _; ring) h.slit (min_le_right _ _) (gap_ne h.slit.mid) (low_window hK hw g)
  filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 (key i)] with g h hr i hi s
  have h1 := h i s hr
  rwa [show cpyN (low K w u g) i = i from min_eq_left hi] at h1

end IGBlueprint.Lib.N69_2Fin
