import IGBlueprint.Lib.N10_7FinRet
import IGBlueprint.Lib.N10_5Fin

/-!
# Node 10.7: a piece that ends stays near its marks

`die_side`: a chord that ends before the pole leaves the ball of `R` times the size of the marks on the
side where it ends with probability at most `C R^{-c}`, uniformly over finitely many lists of weights
(node 10.5 on both sides).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_7Fin

open IGBlueprint
open IGBlueprint.Lib.StrongMarkov
open IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N9_3Fin (prob_chordal)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

/-- The curves that end before the pole and leave the disk of radius `R`. -/
def Far (R : ℝ) : Set Curve := {c | c.finish ≠ pole ∧ ¬ c.trace ⊆ lowC R}

theorem measurableSet_far (R : ℝ) : MeasurableSet (Far R) :=
  ((measurableSet_singleton pole).preimage N17_2Ends.continuous_finish.measurable).compl.inter
    (N17_2Chart.isClosed_traceIn (isClosed_lowC R)).measurableSet.compl

theorem far_mono {R R' : ℝ} (h : R ≤ R') : Far R' ⊆ Far R := fun _ hc =>
  ⟨hc.1, fun h1 => hc.2 (h1.trans (lowC_mono h))⟩

theorem far_mirror {R : ℝ} {c : Curve} : N1_1.cmap N1_1.iso_mirror c ∈ Far R ↔ c ∈ Far R := by
  have hm : ∀ p : Sph, p ∈ lowC R ↔ mirror p ∈ lowC R := by
    intro p
    induction p using OnePoint.rec with
    | infty =>
      rw [show mirror (OnePoint.infty) = pole from N1_1.mirror_pole]
      exact Iff.rfl
    | coe z =>
      show pt z ∈ _ ↔ mirror (pt z) ∈ _
      rw [N1_1.mirror_pt, mem_lowC, mem_lowC, norm_neg, norm_star]
  have hf : (N1_1.cmap N1_1.iso_mirror c).finish = mirror c.finish := N1_3.run_cmap _ _ _
  have ht : (N1_1.cmap N1_1.iso_mirror c).trace = mirror '' c.trace := by
    ext p
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [N1_3.run_cmap]
      exact ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨u, hu, N1_3.run_cmap _ _ _⟩
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun h => h1 (by rw [hf, h, N1_1.mirror_pole]), fun h => h2 ?_⟩
    rw [ht]
    rintro _ ⟨p, hp, rfl⟩
    exact (hm p).1 (h hp)
  · rintro ⟨h1, h2⟩
    refine ⟨fun h => h1 ?_, fun h => h2 fun p hp => (hm p).2 (h ?_)⟩
    · rw [hf] at h
      rw [← N1_1.mirror_mirror c.finish, h, N1_1.mirror_pole]
    · rw [ht]; exact ⟨p, hp, rfl⟩

theorem die_right {k : ℝ} (hk : ordinary k) (l r : List ℝ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ w : Word, w.hasWeights l r → w.ready →
      (∀ z, 0 ≤ z → avoid k ≤ w.cum .left z) → ∀ b R : ℝ, 0 < b →
      (∀ x ∈ w.sites .right, |x| ≤ b) → 2 ≤ R → (chordal k w).real (Far (R * b)) ≤ C * R ^ (-c) := by
  obtain ⟨C, c, hC, hc, h⟩ := N10_5.n10_5_of_width hk (l := l) (r := r)
    (fun hr => N10_5.widthTail_surv hk.1 hk.2 hr)
  refine ⟨C, c, hC, hc, fun w hw hrd hp b R hb hs hR => ?_⟩
  refine le_trans ?_ (h w hw hrd hp b R hb (fun x hx => (le_abs_self x).trans (hs x hx)) hR)
  have hpr := isProbabilityMeasure_stageLaw' hk.1 hrd.1
  unfold chordal
  rw [map_measureReal_apply_of_aemeasurable (PathMeasurable.aemeasurable_path hk.1 hrd.1)
    (measurableSet_far _)]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [N8_2Fin.ae_stage hk hrd] with a hF ha
  obtain ⟨h1, h2⟩ : a.path ∈ Far (R * b) := ha
  rw [N7_3Fin.finish_eq hF.gen] at h1
  have hl : a.life ≠ ⊤ := fun e => h1 (by rw [ite_eq_left e])
  refine ⟨lt_top_iff_ne_top.2 hl, ?_⟩
  obtain ⟨p, hp, hpn⟩ := not_subset.1 h2
  by_cases he : a.path.finish = p
  · rw [N7_3Fin.finish_eq hF.gen, ite_eq_right hl] at he
    rw [← he, mem_lowC] at hpn
    exact ⟨_, (ENNReal.coe_toNNReal hl).le, not_le.1 hpn⟩
  · obtain ⟨t, ht, rfl⟩ := N8_1Fin.mem_trace_path hF.gen hp he
    rw [mem_lowC] at hpn
    exact ⟨t, ht.le, not_le.1 hpn⟩

theorem atSide_swap (w : Word) (s : Side) :
    w.swap.atSide s = (w.atSide s.opp).map fun p => (-p.1, p.2) := by cases s <;> rfl

/-- The weights on one side. -/
def wts (w : Word) (s : Side) : List ℝ := (w.atSide s).map Prod.snd

theorem die_one {k : ℝ} (hk : ordinary k) (l r : List ℝ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (w : Word) (s : Side), wts w s.opp = l → wts w s = r → w.ready →
      (∀ z, 0 ≤ z → avoid k ≤ w.cum s.opp z) → ∀ b R : ℝ, 0 < b →
      (∀ x ∈ w.sites s, |x| ≤ b) → 2 ≤ R → (chordal k w).real (Far (R * b)) ≤ C * R ^ (-c) := by
  obtain ⟨C, c, hC, hc, h⟩ := die_right hk l r
  refine ⟨C, c, hC, hc, fun w s hl hr hw hp b R hb hs hR => ?_⟩
  cases s
  · have h1 := h w.swap ⟨?_, ?_⟩ (N5_4.swap_ready w hw)
      (fun z hz => by rw [N5_4.cum_swap_left]; exact hp z hz) b R hb ?_ hR
    · rw [N15_3.chordal_swap hk.1 hw.1, map_measureReal_apply
        (N1_1.measurable_cmap N1_1.iso_mirror) (measurableSet_far _)] at h1
      refine le_trans (le_of_eq ?_) h1
      congr 1
      ext c
      exact far_mirror.symm
    · rw [← hl]
      show (w.swap.atSide .left).map Prod.snd = _
      rw [atSide_swap, List.map_map]; rfl
    · rw [← hr]
      show (w.swap.atSide .right).map Prod.snd = _
      rw [atSide_swap, List.map_map]; rfl
    · rintro x ⟨m, hm⟩
      rw [atSide_swap] at hm
      obtain ⟨p, hp, e⟩ := List.mem_map.1 hm
      have e1 : x = -p.1 := (congrArg Prod.fst e).symm
      rw [e1, abs_neg]
      exact hs _ ⟨p.2, hp⟩
  · exact h w ⟨hl, hr⟩ hw hp b R hb hs hR

/-- One pair of constants for finitely many cases. -/
theorem unif_const {J : Type} {G : Set J} (hG : G.Finite) {Q : J → ℝ → ℝ → Prop}
    (hm : ∀ i C C' c c', Q i C c → C ≤ C' → 0 < c' → c' ≤ c → Q i C' c')
    (h : ∀ i, ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ Q i C c) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ i ∈ G, Q i C c := by
  induction G, hG using Set.Finite.induction_on with
  | empty => exact ⟨1, 1, one_pos, one_pos, fun i hi => hi.elim⟩
  | @insert a S _ _ ih =>
    obtain ⟨C, c, hC, hc, h1⟩ := ih
    obtain ⟨C', c', hC', hc', h2⟩ := h a
    refine ⟨max C C', min c c', lt_max_of_lt_left hC, lt_min hc hc', ?_⟩
    rintro i (rfl | hi)
    · exact hm _ _ _ _ _ h2 (le_max_right _ _) (lt_min hc hc') (min_le_right _ _)
    · exact hm _ _ _ _ _ (h1 i hi) (le_max_left _ _) (lt_min hc hc') (min_le_left _ _)

/-- **A chord that ends stays near its marks.** -/
theorem die_side {k : ℝ} (hk : ordinary k) {G : Set (List ℝ)} (hG : G.Finite) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (w : Word) (s : Side), (∀ σ, wts w σ ∈ G) → w.ready →
      (∀ z, 0 ≤ z → avoid k ≤ w.cum s.opp z) → ∀ b R : ℝ, 0 < b →
      (∀ x ∈ w.sites s, |x| ≤ b) → 2 ≤ R → (chordal k w).real (Far (R * b)) ≤ C * R ^ (-c) := by
  obtain ⟨C, c, hC, hc, h⟩ := unif_const (hG.prod hG) (Q := fun i C c => ∀ (w : Word) (s : Side),
      wts w s.opp = i.1 → wts w s = i.2 → w.ready →
      (∀ z, 0 ≤ z → avoid k ≤ w.cum s.opp z) → ∀ b R : ℝ, 0 < b →
      (∀ x ∈ w.sites s, |x| ≤ b) → 2 ≤ R → (chordal k w).real (Far (R * b)) ≤ C * R ^ (-c))
    (fun i C C' c c' h h1 h2 h3 w s hl hr hw hp b R hb hs hR => by
      refine (h w s hl hr hw hp b R hb hs hR).trans ?_
      have h4 : R ^ (-c) ≤ R ^ (-c') := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have h5 : 0 ≤ R ^ (-c) := Real.rpow_nonneg (by linarith) _
      have h6 : 0 ≤ (chordal k w).real (Far (R * b)) := measureReal_nonneg
      by_cases hC : 0 ≤ C'
      · exact (mul_le_mul_of_nonneg_right h1 h5).trans (mul_le_mul_of_nonneg_left h4 hC)
      · have h7 := h w s hl hr hw hp b R hb hs hR
        have h8 : 0 < R ^ (-c) := Real.rpow_pos_of_pos (by linarith) _
        nlinarith)
    (fun i => die_one hk i.1 i.2)
  exact ⟨C, c, hC, hc, fun w s hw => h (wts w s.opp, wts w s) ⟨hw _, hw _⟩ w s rfl rfl⟩

/-- Finitely many lists of bounded length with entries in a finite set. -/
theorem finite_lists {Q : Set ℝ} (hQ : Q.Finite) (N : ℕ) :
    {l : List ℝ | l.length ≤ N ∧ ∀ x ∈ l, x ∈ Q}.Finite := by
  have : Finite Q := hQ
  have h1 := List.finite_length_le Q N
  refine (h1.image fun l => l.map Subtype.val).subset fun l hl => ?_
  refine ⟨l.pmap Subtype.mk hl.2, by simpa using hl.1, ?_⟩
  show (List.pmap Subtype.mk l hl.2).map Subtype.val = l
  rw [List.map_pmap]
  simp

end IGBlueprint.Lib.N10_7Fin
