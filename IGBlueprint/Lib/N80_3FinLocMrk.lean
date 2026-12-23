import IGBlueprint.Lib.N80_3FinColAsm
import IGBlueprint.Lib.N64_7FinLab
import IGBlueprint.Lib.N47_2FinSpa
import IGBlueprint.Lib.N28_1FinSide
import IGBlueprint.Lib.N24_2FinPath
import IGBlueprint.Lib.N21_2FinTurn

/-!
# Node 80.3, part `MarkStep` of `CollarStep`

The lifted inverse map sends the two arcs between the driver and the force into the lifted path and the two arcs between the marks: `markStep`.
Inside the arcs this is `label_left` and `label_right` of 64.7 (follow the boundary point backward in time); the ends follow by continuity.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N80_3Fin.Loc

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N80_3Fin.Col
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverTip radialCoverInv_spec)
open IGBlueprint.Lib.N23_1Fin (AllGen ForceEq)

variable {W X : Angle}

/-- The lifted path up to `t` with a real interval is compact, hence closed. -/
theorem closed_target (hA : AllGen W) (t : ℝ≥0) (a b : ℝ) :
    IsClosed (radialCoverTip W '' Icc 0 t ∪ Complex.ofReal '' Icc a b) :=
  ((isCompact_Icc.image (N23_1Fin.continuous_coverTip hA)).union (isCompact_Icc.image Complex.continuous_ofReal)).isClosed

theorem cont_real (hA : AllGen W) (t : ℝ≥0) : Continuous fun u : ℝ => radialCoverInv W t u :=
  (radialCoverInv_spec hA.cont (hA.gen0 t)).1.comp_continuous Complex.continuous_ofReal fun u => by simp

/-- A closed condition on an open interval holds at its ends. -/
theorem ends {f : ℝ → ℂ} (hf : Continuous f) {T : Set ℂ} (hT : IsClosed T) {a b : ℝ} (hab : a < b) (h : ∀ u ∈ Ioo a b, f u ∈ T) :
    ∀ u ∈ Icc a b, f u ∈ T := fun u hu => by
  have h1 : closure (Ioo a b) ⊆ f ⁻¹' T := closure_minimal h (hT.preimage hf)
  rw [closure_Ioo hab.ne] at h1
  exact h1 hu

/-- The arc from the driver to the force. -/
theorem arc_left (hA : AllGen W) (hF : ForceEq W X) (t : ℝ≥0) : ∀ u ∈ Icc (W t) (W t + X t),
    radialCoverInv W t u ∈ radialCoverTip W '' Icc 0 t ∪ Complex.ofReal '' Icc (W 0) (W 0 + X 0) := by
  rcases (hF.mem t).1.eq_or_lt with h | h
  · intro u hu
    rw [← h, add_zero] at hu
    rw [le_antisymm hu.2 hu.1]
    exact .inl ⟨t, ⟨zero_le, le_rfl⟩, rfl⟩
  · refine ends (cont_real hA t) (closed_target hA t _ _) (by linarith) fun u hu => ?_
    rcases N64_7Fin.label_left hA hF hu.1 hu.2 with ⟨s, hs, e⟩ | ⟨y, h1, h2, e⟩
    · exact .inl ⟨s, ⟨zero_le, hs⟩, e.symm⟩
    · exact .inr ⟨y, ⟨h1.le, h2.le⟩, e.symm⟩

/-- The arc from the force to the driver, one turn below. -/
theorem arc_right (hA : AllGen W) (hF : ForceEq W X) (t : ℝ≥0) : ∀ u ∈ Icc (W t + X t - 2 * π) (W t),
    radialCoverInv W t u ∈ radialCoverTip W '' Icc 0 t ∪ Complex.ofReal '' Icc (W 0 + X 0 - 2 * π) (W 0) := by
  rcases (hF.mem t).2.eq_or_lt with h | h
  · intro u hu
    rw [h, add_sub_cancel_right] at hu
    rw [le_antisymm hu.2 hu.1]
    exact .inl ⟨t, ⟨zero_le, le_rfl⟩, rfl⟩
  · refine ends (cont_real hA t) (closed_target hA t _ _) (by linarith) fun u hu => ?_
    have hd := (radialCoverInv_spec hA.cont (hA.gen0 t)).2.2.2.2.2.2 (u : ℂ) 1
    have hy : (((u + 2 * π : ℝ)) : ℂ) = (u : ℂ) + 2 * π * ((1 : ℤ) : ℂ) := by push_cast; ring
    rw [← hy] at hd
    rcases N64_7Fin.label_right hA hF (y := u + 2 * π) (by linarith [hu.1]) (by linarith [hu.2]) with ⟨s, hs, e⟩ | ⟨y, h1, h2, e⟩
    · refine .inl ⟨s, ⟨zero_le, hs⟩, ?_⟩
      rw [hd] at e; push_cast at e; linear_combination -e
    · refine .inr ⟨y - 2 * π, ⟨by linarith, by linarith⟩, ?_⟩
      rw [hd] at e; push_cast at e ⊢; linear_combination -e

/-- What is used of a path of the law. -/
structure Run (w x : ℝ) (r : Radial) : Prop where
  cset : Continuous r.W ∧ ∀ i, Continuous (r.V i)
  gen : AllGen r.W
  force : ForceEq r.W fun t => r.V 0 t + 2 * π - r.W t
  zero : r.W 0 = w
  mark : r.V 0 0 = w - x

theorem marks_freeze {w x : ℝ} {r : Radial} (h : Run w x r) : Col.Marks w x (freeze r) := by
  have e : freeze r = ⟨fun t => r.W (min t 1), fun i t => r.V i (min t 1), ⊤⟩ := ite_eq_left h.cset
  have hc := freeze_cont r
  rw [e] at hc ⊢
  have hW : ∀ t ≤ (1 : ℝ≥0), r.W (min t 1) = r.W t := fun t ht => by rw [min_eq_left ht]
  have hinv : ∀ t ≤ (1 : ℝ≥0), radialCoverInv (fun s => r.W (min s 1)) t = radialCoverInv r.W t := fun t ht =>
    N28_1Fin.radialCoverInv_congr (N23_1.radialInv_eq_of_prefix fun s hs => hW s (le_trans hs ht))
  have htip : ∀ t ≤ (1 : ℝ≥0), radialCoverTip (fun s => r.W (min s 1)) t = radialCoverTip r.W t := fun t ht => by
    unfold radialCoverTip
    rw [hinv t ht]
    show radialCoverInv r.W t (r.W (min t 1) : ℝ) = _
    rw [hW t ht]
  refine ⟨hc.1, hc.2 0, (hW 0 zero_le).trans h.zero, ?_, fun t ht => ?_⟩
  · show r.V 0 (min 0 1) = _
    rw [min_eq_left zero_le, h.mark]
  have hX := h.force.mem t
  have himg : radialCoverTip (fun s => r.W (min s 1)) '' Icc 0 t = radialCoverTip r.W '' Icc 0 t :=
    image_congr fun s hs => htip s (hs.2.trans ht)
  have hV : r.V 0 (min t 1) = r.V 0 t := by rw [min_eq_left ht]
  have hT : fullTurn = 2 * π := rfl
  have h1 := arc_right h.gen h.force t
  have h2 := arc_left h.gen h.force t
  simp only [h.zero, h.mark] at h1 h2
  refine ⟨?_, ?_, ?_⟩
  · show -(r.V 0 (min t 1) - r.W (min t 1)) ∈ _
    rw [hV, hW t ht, hT]
    exact ⟨by linarith [hX.2], by linarith [hX.1]⟩
  · show ∀ u ∈ Icc (r.V 0 (min t 1)) (r.W (min t 1)), radialCoverInv (fun s => r.W (min s 1)) t u ∈
      radialCoverTip (fun s => r.W (min s 1)) '' Icc 0 t ∪ Complex.ofReal '' Icc (w - x) w
    rw [hV, hW t ht, hinv t ht, himg]
    intro u hu
    have h3 := h1 u ⟨by linarith [hu.1], hu.2⟩
    rwa [show w + (w - x + 2 * π - w) - 2 * π = w - x by ring] at h3
  · show ∀ u ∈ Icc (r.W (min t 1)) (r.V 0 (min t 1) + fullTurn), radialCoverInv (fun s => r.W (min s 1)) t u ∈
      radialCoverTip (fun s => r.W (min s 1)) '' Icc 0 t ∪ Complex.ofReal '' Icc w (w - x + fullTurn)
    rw [hV, hW t ht, hinv t ht, himg, hT]
    intro u hu
    have h3 := h2 u ⟨hu.1, by linarith [hu.2]⟩
    rwa [show w + (w - x + 2 * π - w) = w - x + 2 * π by ring] at h3

/-- Almost every path of the one-force law is good. -/
theorem ae_run {q ρ w x : ℝ} (hq : 0 < q) (hρ : -2 < ρ) (hx : x ∈ Ioo 0 fullTurn) : ∀ᵐ r ∂radial q 0 (refWord ρ w x), Run w x r := by
  have hleg : (refWord ρ w x).legal := word_legal hx hρ
  obtain ⟨ε, hε, hcl⟩ := N35_2Fin.exists_cls hleg
  have hT : fullTurn = 2 * π := rfl
  have hx' : w - x + 2 * π - w ∈ Icc 0 (2 * π) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  filter_upwards [N35_2Fin.ae_good (μ := 0) hq hε hcl, N21_1Pair.ae_radialValidityEvent (μ := 0) hq hleg.1,
    N21_2Fin.ae_recip (q := q) (μ := 0) hρ hx'] with r hr hv h3
  obtain ⟨B, -, -, hrun, hWB⟩ := hr.1.run
  have hF := N47_2Fin.run_force hrun hWB ⟨0, by simp [refWord, CircleWord.reciprocal]⟩
  refine ⟨⟨hr.1.contW, hr.1.contV⟩, N40_2Cor.allGen_of_event hr.1.life ⟨hr.1.contW, hr.1.contV⟩ hv, ?_, h3.2.2.2.2.1, h3.2.2.2.2.2⟩
  have e : r.gap (refWord ρ w x) ⟨0, by simp [refWord, CircleWord.reciprocal]⟩ = fun t => r.V 0 t + 2 * π - r.W t := by
    funext t
    simp [Radial.gap, CircleWord.offset, CircleWord.turns, refWord, CircleWord.reciprocal]
  rwa [e] at hF

/-- **`MarkStep`.** -/
theorem markStep : MarkStep := by
  intro q ρ w x hq _ hρ hx
  have hr := ae_run (w := w) hq hρ hx
  have : IsProbabilityMeasure (radial q 0 (refWord ρ w x)) := N24_2Fin.prob_radial hq (word_legal hx hρ).1
  refine N22_1Fin.ae_map_of_ae' measurable_freeze (N24_2Fin.stdAe_radial (hr.mono fun r h => h.cset)) (N24_2Fin.stdAe_radial ?_)
    (hr.mono fun r h => marks_freeze h)
  exact (ae_map_iff measurable_freeze.aemeasurable N21_3.measurableSet_Cset).2 (ae_of_all _ freeze_cont)

end IGBlueprint.Lib.N80_3Fin.Loc
