import IGBlueprint.Lib.N15_1Screen
import IGBlueprint.Lib.N15_1Gt4Germ
import IGBlueprint.Lib.N6_3Init
import IGBlueprint.Lib.N6_2Germ
import IGBlueprint.Lib.N6_2Parts
import IGBlueprint.Lib.N1_1Lift
import IGBlueprint.Lib.CurveRepMeasurable
import InteractingSLE.Spec.Supplement.CounterflowSeedGerm
import InteractingSLE.Spec.Restart.FCK2TermZero
import InteractingSLE.Frozen.Spec.IsIntegratedSLEEvolution_ae_exists_isGeneratingTrace
import QuantumZipper.Proofs.RS.GenerationBasic

/-!
# Node 15.1 (B) at `K > 4`: both rays early, and no return to the opening

IG.tex 7074-7079: "With just the indicated adjacent weights the last visit to zero is finite by
IG I, Theorem 1.3, hence zero by scaling. By the general variance argument in Lemma
prop:endavoid both rays are visited arbitrarily early. This includes zero weights since `K > 4`."

* `complete_twoSeed`: IG I, Theorem 1.3 (Leo's frozen `ae_exists_isGeneratingTrace`, a continuous
  transient trace) makes every two-seed word complete.
* `ae_driverGerm`: the germ of the driver of the two-seed word at `κ > 4` (Leo's
  `ae_driverGerm_twoSeed`: the tip does not vanish on some `(0, T]`, and positive points are
  swallowed by every time on each side of weight below `κ/2 - 2`) passes to every evolution with a
  mark at `0` on each side, possibly killed (`N6_2Germ.ae_of_twoSeed'`).
* `visit_of_swallow`: a swallowed point `x > 0` is visited beyond before the lifetime.
* `far_after`: once both rays are visited, without return to `0` in between, the domain of the
  chain stays away from a ball about `0`, and so does the tip (`N15_1.separates`).
* `stage_facts`: no return and early visits of both rays on a generated stage with the germ.
* `rayStart_gt4`, `noReturn_gt4`: the two inputs of `chord_clauses_of_inputs`. Words without a
  mark at `0` get a zero-weight one (`N6_3.chordal_more`). `chord_clauses_gt4`: the chord clauses
  of node 15.1.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N15_1

open IGBlueprint InteractingSLE InteractingSLE.CfNoReturn

universe u

/-! ### The chord -/

section Chord

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

/-- The curve meets `pt 0` at no positive time. -/
def ZeroOnce (c : Curve) : Prop := ∀ u ∈ Ioc (0 : ℝ) 1, c.run u ≠ pt 0

/-- The rational times of the `n`-th suffix start at `aN n > 0`. -/
def aN (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)

theorem aN_pos (n : ℕ) : 0 < aN n := by unfold aN; positivity

theorem aN_lt_one (n : ℕ) : aN n < 1 := by
  unfold aN
  rw [div_lt_one (by positivity)]
  linarith [n.cast_nonneg (α := ℝ)]

/-- Curves that stay a positive distance from `pt 0` on every suffix, read at rational times. -/
def A0 : Set Curve :=
  ⋂ n : ℕ, ⋃ m : ℕ, ⋂ q : ℚ,
    {c : Curve | (q : ℝ) ∈ Icc (aN n) 1 → 1 / ((m : ℝ) + 1) ≤ dist (c.run q) (pt 0)}

theorem measurableSet_A0 : MeasurableSet A0 := by
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m => MeasurableSet.iInter fun q => ?_
  by_cases hq : (q : ℝ) ∈ Icc (aN n) 1
  · have e : {c : Curve | (q : ℝ) ∈ Icc (aN n) 1 → 1 / ((m : ℝ) + 1) ≤ dist (c.run q) (pt 0)} =
        (fun c : Curve => c.run q) ⁻¹' {p : Sph | 1 / ((m : ℝ) + 1) ≤ dist p (pt 0)} := by
      ext c
      simp only [hq, true_implies, mem_preimage, mem_setOf_eq]
    rw [e]
    exact N1_1.measurable_run _
      (isClosed_le continuous_const (continuous_id.dist continuous_const)).measurableSet
  · have e : {c : Curve | (q : ℝ) ∈ Icc (aN n) 1 → 1 / ((m : ℝ) + 1) ≤ dist (c.run q) (pt 0)} =
        univ := by
      ext c
      simp only [hq, false_implies, setOf_true, mem_univ]
    rw [e]
    exact MeasurableSet.univ

theorem zeroOnce_of_mem {c : Curve} (hc : c ∈ A0) : ZeroOnce c := by
  intro t ht hpt
  obtain ⟨n, hn⟩ : ∃ n : ℕ, aN n ≤ t := by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt ht.1
    refine ⟨n, ?_⟩
    unfold aN
    have : 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  obtain ⟨m, hm⟩ := mem_iUnion.1 (mem_iInter.1 hc n)
  have ha := aN_lt_one n
  set S := {s : ℝ | 1 / ((m : ℝ) + 1) ≤ dist (c.run s) (pt 0)} with hSdef
  have hS : IsClosed S :=
    isClosed_le continuous_const ((N17_2Window.continuous_run c).dist continuous_const)
  have hsub : Ioo (aN n) 1 ∩ range ((↑) : ℚ → ℝ) ⊆ S := by
    rintro _ ⟨hs, q, rfl⟩
    exact mem_iInter.1 hm q ⟨hs.1.le, hs.2.le⟩
  have htS : t ∈ S := by
    have h1 : Icc (aN n) 1 ⊆ closure (Ioo (aN n) 1 ∩ range ((↑) : ℚ → ℝ)) := by
      rw [← closure_Ioo ha.ne]
      exact closure_minimal ((Rat.denseRange_cast (𝕜 := ℝ)).open_subset_closure_inter isOpen_Ioo)
        isClosed_closure
    exact closure_minimal hsub hS (h1 ⟨hn, ht.2⟩)
  have h0 : dist (c.run t) (pt 0) = 0 := by rw [hpt, dist_self]
  have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  have htS' : 1 / ((m : ℝ) + 1) ≤ dist (c.run t) (pt 0) := htS
  linarith

theorem mem_of_zeroOnce {c : Curve} (hc : ZeroOnce c) : c ∈ A0 := by
  refine mem_iInter.2 fun n => mem_iUnion.2 ?_
  have hK : IsCompact (c.run '' Icc (aN n) 1) :=
    isCompact_Icc.image (N17_2Window.continuous_run c)
  have hne : (c.run '' Icc (aN n) 1).Nonempty := ⟨_, 1, ⟨(aN_lt_one n).le, le_rfl⟩, rfl⟩
  obtain ⟨p, hp, hmin⟩ := hK.exists_isMinOn hne (continuous_id.dist continuous_const).continuousOn
  obtain ⟨s, hs, rfl⟩ := hp
  have hpos : 0 < dist (c.run s) (pt 0) := dist_pos.2 (hc s ⟨(aN_pos n).trans_le hs.1, hs.2⟩)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos
  exact ⟨m, mem_iInter.2 fun q hq => hm.le.trans (isMinOn_iff.1 hmin _ ⟨q, hq, rfl⟩)⟩

/-- **Meeting `pt 0` only at the start passes to the representative.** -/
theorem zeroOnce_ofRaw {p : RawCurve} (h0 : p 0 = pt 0)
    (hp : ∀ t : unitInterval, 0 < (t : ℝ) → p t ≠ pt 0) : ZeroOnce (Curve.ofRaw p) := by
  intro t ht hpt
  have hL : 0 < Curve.clock p 1 :=
    N6_3.clock_pos_of_ne (u := 1) (by rw [h0]; exact hp 1 (by simp))
  have htI : t ∈ unitInterval := Ioc_subset_Icc_self ht
  obtain ⟨s, hs⟩ := N4_3Rep.Phi_surj p hL ⟨t, htI⟩
  have e : (Curve.ofRaw p).run t = p s :=
    (N1_2.run_eq_rep (Curve.ofRaw p) ⟨t, htI⟩).trans (by rw [← hs, N1_1.rep_ofRaw_Phi hL])
  have hps : p s = pt 0 := by rw [← e]; exact hpt
  rcases (show (0 : ℝ) ≤ s from s.2.1).lt_or_eq with hs0 | hs0
  · exact hp s hs0 hps
  · have hs0' : s = 0 := Subtype.ext hs0.symm
    rw [hs0', N4_3Rep.Phi_zero p hL] at hs
    have : (0 : ℝ) = t := congrArg Subtype.val hs
    linarith [ht.1]

theorem endPoint_ne {a : Stage} (hl : 0 < a.life) (hnr : ∀ v : ℝ≥0, 0 < v → a.η v ≠ 0) :
    a.endPoint ≠ pt 0 := by
  unfold Stage.endPoint
  split_ifs with h
  · exact fun he => pt_ne_pole 0 he.symm
  · intro he
    refine hnr _ ?_ (OnePoint.coe_injective he)
    rw [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal h]
    simpa using hl

theorem fromTime_ne {a : Stage} (hl : 0 < a.life) (hnr : ∀ v : ℝ≥0, 0 < v → a.η v ≠ 0)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) : a.fromTime u ≠ pt 0 := by
  rcases hu1.lt_or_eq with h | h
  · rw [N6_2.fromTime_of_lt h]
    intro he
    exact hnr _ (Real.toNNReal_pos.2 (div_pos hu0 (by linarith))) (OnePoint.coe_injective he)
  · rw [h, N6_2.fromTime_one]
    exact endPoint_ne hl hnr

/-- The path of a generated stage without return meets `pt 0` only at its start. -/
theorem path_mem_A0 {a : Stage} (hg : a.generated) (hl : 0 < a.life)
    (hnr : ∀ v : ℝ≥0, 0 < v → a.η v ≠ 0) : a.path ∈ A0 := by
  have hgood := PathMeasurable.good_of_generated hg
  rw [PathMeasurable.path_eq_raw hgood]
  refine mem_of_zeroOnce (zeroOnce_ofRaw ?_ fun t ht => ?_)
  · rw [PathMeasurable.raw_apply, if_pos hgood]
    show a.fromTime 0 = pt 0
    rw [N6_2.fromTime_zero, hg.1.1]
  · rw [PathMeasurable.raw_apply, if_pos hgood]
    exact fromTime_ne hl hnr ht t.2.2

/-- **Chord events from the stage facts** at `K > 4`, for every ready word whose adjacent weights
are below `K/2 - 2`. -/
theorem ae_of_stage {K : ℝ} (hK : 4 < K) {w : Word} (hw : w.ready)
    (hl : ∀ s, w.cum s 0 ∈ Ioo (-2) (avoid K)) {P : Curve → Prop}
    (hP : MeasurableSet {c | P c})
    (h : ∀ a : Stage, a.generated → 0 < a.life → (∀ v : ℝ≥0, 0 < v → a.η v ≠ 0) →
      (∀ (s : Side) (δ : ℝ), 0 < δ →
        ∃ v : ℝ≥0, 0 < v ∧ (v : ℝ) < δ ∧ pt (a.η v) ∈ s.physicalRay) → P a.path) :
    ∀ᵐ c ∂chordal K w, P c := by
  have hK0 : 0 < K := by linarith
  rw [← N6_3.chordal_more hK0 hw.1]
  have hw' := seeded_ready hw
  have hSL : (N6_3.seeded w).cum .left 0 < K / 2 - 2 := by
    rw [N6_3.cum_more]; exact (hl .left).2
  have hSR : (N6_3.seeded w).cum .right 0 < K / 2 - 2 := by
    rw [N6_3.cum_more]; exact (hl .right).2
  refine ae_chordal_of_runs hK0 hw'.1 hP fun e X hR => ?_
  filter_upwards [run_facts hK hw' (seeded_xL w (Nat.succ_pos _)) (seeded_xR w (Nat.succ_pos _))
    hSL hSR hR] with ω hω
  exact h _ hω.1 hω.2.1 hω.2.2.1 hω.2.2.2

/-- **(B1) at `K > 4`: both rays are visited arbitrarily early.** -/
theorem rayStart_gt4 (K : ℝ) (hK : 4 < K) : ∀ w : Word, w.ready →
    (∀ s, w.cum s 0 ∈ Ioo (-2) (avoid K)) → ∀ᵐ c ∂chordal K w, RayStart c := by
  intro w hw hl
  have hside : ∀ s : Side, ∀ᵐ c ∂chordal K w, ∀ ε : ℝ, 0 < ε →
      ∃ t ∈ Ioo (0 : ℝ) (min 1 ε), c.run t ∈ s.physicalRay := fun s =>
    ae_of_stage hK hw hl (N6_2Parts.measurableSet_event s CurveRepMeasurable.measurable_rep)
      fun a hg hlife hnr hray => N6_2.path_hitsEarly
        (PathMeasurable.fromTime_continuousOn_good (PathMeasurable.good_of_generated hg))
        (N4_3Rep.hasRep _) hg.1.1 hnr (endPoint_ne hlife hnr) (hray s)
  filter_upwards [hside .left, hside .right] with c hL hR
  intro s ε hε
  have hs : ∀ ε : ℝ, 0 < ε → ∃ t ∈ Ioo (0 : ℝ) (min 1 ε), c.run t ∈ s.physicalRay := by
    cases s
    · exact hL
    · exact hR
  obtain ⟨t, ht, hc⟩ := hs ε hε
  exact ⟨t, by rwa [min_comm], hc⟩

/-- **(B2) at `K > 4`: the opening is never revisited.** -/
theorem noReturn_gt4 (K : ℝ) (hK : 4 < K) : ∀ w : Word, w.ready →
    (∀ s, w.cum s 0 ∈ Ioo (-2) (avoid K)) →
    ∀ᵐ c ∂chordal K w, ∀ u ∈ Ioc (0 : ℝ) 1, c.run u ≠ pt 0 := by
  intro w hw hl
  filter_upwards [ae_of_stage hK hw hl (P := fun c => c ∈ A0) measurableSet_A0
    fun a hg hlife hnr _ => path_mem_A0 hg hlife hnr] with c hc
  exact zeroOnce_of_mem hc

/-- **The chord clauses of node 15.1** (the first conjunct of `n15_1`). -/
theorem chord_clauses_gt4 (K : ℝ) (hK : 4 < K) :
    ∀ w : Word, w.ready → ∀ᵐ c ∂chordal K w,
      NoSimplePiece c ∧ ((∀ s, w.cum s 0 ∈ Ioo (-2) (avoid K)) →
        RayStart c ∧ EndScreen c ∧ c.times (pt 0) = {0}) :=
  chord_clauses_of_inputs hK (rayStart_gt4 K hK) (noReturn_gt4 K hK)

end Chord

end IGBlueprint.Lib.N15_1
