import IGBlueprint.Lib.N42_4FinSub
import IGBlueprint.Lib.N42_4FinBox
import IGBlueprint.Lib.N42_4FinAsm
import IGBlueprint.Lib.N40_3FinPerAll

/-!
# Node 42.4: the lines run on the chords

`inStep`: the step `InStep` from the statements of nodes 40.4 and 42.2. In a gap, a line is the switched path of the field of the
gap (40.4); its angles are strict, so its strands run on the chord (42.2).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N42_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N29_5Fin (pk lineArc lineArc_mid)
open IGBlueprint.Lib.N47_2Fin (Open42_2)
open IGBlueprint.StrictPlan (run)
open IGBlueprint.PlaneDictionary (dense)
open IGBlueprint.StrictPlan (line beforeGap follows throughGap)
open IGBlueprint.Lib.N40_4Fin (walls Stm40_4)

variable {K : ℝ} {p : Seed} {u : StrictPlan} {l : Lens}

/-- The instructions of a plan from the change `n`. -/
def ins (u : StrictPlan) (T : ℕ → OwnTest) (n i : ℕ) : Switch := (u.angle (n + i), T i)

theorem angle_strict (hu : u.valid) (n : ℕ) : u.angle n ∈ strictAngles := by
  unfold StrictPlan.angle
  rcases h : (u.changes.take n).getLast? with - | y
  · exact hu.1
  · exact (hu.2 y (List.mem_of_mem_take (List.mem_of_getLast? h))).2

theorem line_in {h : PlaneField} (hv : l.valid) (hL : ProperLine (line u p h).pos) (hc : l.crosses (line u p h).packedLine)
    {T : ℕ → OwnTest} (hf : follows u p l h T) {q : Curve}
    (hq : ∀ n m, ((gst p.q (l.field p 0 h)).run p.q (seg (ins u T n) m)).past.trace ⊆ insert (pt 0) q.trace) (s : ℝ) :
    pull l ((line u p h).pos s) ∈ insert (pt 0) q.trace := by
  classical
  by_cases hs : pt (pk ((line u p h).pos s)) ∈ closure l.room
  · obtain ⟨S, S', C⟩ := crs_of hv hL hc
    obtain ⟨t, ht, rfl⟩ := N29_5Fin.exists_lt s
    unfold pull
    rw [ite_eq_left hs]
    rw [← lineArc_mid ht] at hs ⊢
    have h1 : Gam l (line u p h).pos t ∈ (l.traversal (line u p h).packedLine).trace := by
      rw [C.whole hv hL]
      exact ⟨t, (C.mem t (Ioo_subset_Icc_self ht)).1 hs, rfl⟩
    obtain ⟨-, -, h2⟩ := hf
    rw [← h2] at h1
    exact hq _ _ h1
  · unfold pull
    rw [ite_eq_right hs]; exact Or.inl rfl

/-- **The lines run on the chords.** -/
theorem inStep (h404 : Stm40_4) (h42 : Open42_2) : InStep := by
  intro K p D hp hD
  have := prob_wp hp
  have hq : p.q = dual K := hp.2.1
  have h403 := N40_3Fin.n40_3_rep
  set C : Set StrictPlan := {u | D.offers rationalAngles u} with hC
  have hCc : C.Countable := countable_offers D countable_rational
  have hCv : ∀ u ∈ C, u.valid := fun u hu => offers_valid hD hu
  obtain ⟨-, hvis, J, hJ, hgap⟩ := h404 K p C hp hCc hCv
  have hline : ∀ᵐ x ∂wpField p.r, ∀ u ∈ C, ProperLine (line u p (sectorField p x)).pos :=
    (ae_ball_iff hCc).2 fun u hu => (ae_fct h403 hp (hCv u hu)).mono fun x hx => hx.1.line
  have hfib : ∀ᵐ d ∂(wpField p.r).map (walls p), ∀ᵐ y ∂J d, ∀ u ∈ C, ProperLine (line u p y).pos ∧
      visitsGaps p d (line u p y).packedLine :=
    ae_fib hp hJ (q := fun d y => ∀ u ∈ C, ProperLine (line u p y).pos ∧ visitsGaps p d (line u p y).packedLine) (by
      filter_upwards [hline, hvis] with x a1 a2 u hu
      exact ⟨a1 u hu, a2.2 u hu⟩)
  have hpr : ∀ᵐ d ∂(wpField p.r).map (walls p), IsProbabilityMeasure (J d) := hJ.2.2.2.1
  have key : ∀ u ∈ C, ∀ s : ℚ, ∀ᵐ x ∂wpField p.r, ∀ l : Lens, l.occupied p (walls p x) → l.scaled → ∀ w ∈ H,
      ((w, l.liftMap w), l.field p 0 (sectorField p x), (line u p (sectorField p x)).pos s) ∉
        {q : (ℂ × ℂ) × HField × ℂ | q.1.2 = q.2.2 ∧ pt q.1.1 ∉ (gchord K q.2.1).trace} := by
    intro u hu s
    have hz := aem_pos h403 hp (hCv u hu) (s : ℝ)
    have hB : MeasurableSet {q : (ℂ × ℂ) × HField × ℂ | q.1.2 = q.2.2 ∧ pt q.1.1 ∉ (gchord K q.2.1).trace} := by
      have h1 : Measurable fun q : (ℂ × ℂ) × HField × ℂ => (pt q.1.1, gchord K q.2.1) :=
        (OnePoint.continuous_coe.measurable.comp (measurable_fst.comp measurable_fst)).prodMk
          ((meas_gchord hp.1).comp (measurable_fst.comp measurable_snd))
      exact (measurableSet_eq_fun (measurable_snd.comp measurable_fst) (measurable_snd.comp measurable_snd)).inter
        (h1 N43_4Fin.measurableSet_mem_trace).compl
    refine lens_back hp hJ hz hB ?_
    have hzJ : ∀ᵐ d ∂(wpField p.r).map (walls p), ∀ᵐ y ∂J d, (line u p y).pos s = hz.mk _ y :=
      ae_fib hp hJ (q := fun _ y => (line u p y).pos s = hz.mk _ y) (ae_of_ae_map (aem_sector hp) hz.ae_eq_mk)
    filter_upwards [hgap, hfib, hpr, hzJ] with d a1 a2 a3 a4 l hl hls
    obtain ⟨h1, h2⟩ := a1.2 l hl
    obtain ⟨κ, hκ, h3⟩ := h2 u hu
    have hv : l.valid := hl.1.1
    have hzd : AEMeasurable (fun y => (line u p y).pos s) (J d) := ⟨_, hz.measurable_mk, a4⟩
    have hE : NullMeasurableSet {y | ((line u p y).pos s, l.field p 0 y) ∉ off K l} (J d) :=
      (hzd.prodMk h1.1).nullMeasurable (meas_off hp.1 hv).compl
    have h4 : ∀ᵐ y ∂J d, y ∈ {y | ((line u p y).pos s, l.field p 0 y) ∉ off K l} := by
      refine given_all hκ hE ?_
      filter_upwards [ae_of_ae_map hκ.1 h3, given_fib hκ (q := fun z => ProperLine (line u p z).pos ∧
        visitsGaps p d (line u p z).packedLine) (a2.mono fun y hy => hy u hu)] with y ⟨⟨b1, b2⟩, T, hT, b3⟩ b4
      have h5 : ∀ᵐ g ∂(gapHeights p.q).law, ∀ n m,
          ((gst p.q g).run p.q (seg (ins u T n) m)).past.trace ⊆ insert (pt 0) (gchord K g).trace := by
        rw [hq]
        exact ae_all_iff.2 fun n => gap_sub h42 hp.1 fun i => ⟨hT i, angle_strict (hCv u hu) _⟩
      rw [← b2] at h5
      filter_upwards [b3, b4, ae_of_ae_map b1 h5] with h c1 c2 c3
      exact not_not.2 (line_in hv c2.1 (c2.2.1 l hl) c1 c3 s)
    filter_upwards [h4] with y hy w hw hwB
    refine hwB.2 (on_chord hv hw ?_)
    have e : l.liftMap w = (line u p y).pos s := hwB.1
    rw [e]; exact hy
  have h6 : ∀ᵐ x ∂wpField p.r, ∀ u ∈ C, ∀ s : ℚ, _ := (ae_ball_iff hCc).2 fun u hu => ae_all_iff.2 fun s => key u hu s
  filter_upwards [h6] with x hx l hl hls u hu s w hw he
  by_contra hn
  exact hx u hu s l hl hls w hw ⟨he, hn⟩

end IGBlueprint.Lib.N42_4Fin
