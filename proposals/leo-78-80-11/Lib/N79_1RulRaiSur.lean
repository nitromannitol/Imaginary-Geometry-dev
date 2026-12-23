import IGBlueprint.Lib.N79_1RulRaiRun
import IGBlueprint.Lib.N79_1RulHldEnd
import IGBlueprint.Lib.N79_1RulLawOff
import IGBlueprint.Lib.N43_1FinHalf

/-!
# `SureStep` from the parts

`rightStep`: almost surely the mean off the line has the heights of the line, the old values at the edges, and slow growth.
`right_unique`: these properties fix it. `sureStep_of`: so the mean is one function of the line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Rul.Rai

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Rul IGBlueprint.Lib.N79_1Rul.Law
open IGBlueprint.Lib.N79_1RulOrd (Graph graph_of)

variable {p : PairParameters} {I : AnnularCut} {second : Bool} {A : Curve}

/-- **The mean off the line.** -/
theorem rightStep (hR : RayStep) (hL : LaunchStep) (hS : ShowStep) (hE : EdgeZero) (hG : GrowZero) : InMean Right := by
  intro p hp hLi I hI hs hm second E hEm M hM
  have hq : 0 < chi p.q := N43_1Fin.chi_pos hp.1
  have hg := ae_imp_of_ae_restrict (N79_1RulHld.held_graph hI (hLi I hI hs) (receiveStep I hI (!second)))
  have hsh := ae_imp_of_ae_restrict (hS p hp hLi I hI hs hm second)
  filter_upwards [hR p hp hLi I hI hs hm second E hEm M hM, hL p hp hLi I hI hs hm second E hEm M hM,
    hE p hp hLi I hI hs hm second E hEm M hM, hG p hp hLi I hI hs hm second E hEm M hM, hM.2.2.2.1, hg, hsh]
    with h h1 h2 h3 h4 h5 h6 h7 hA hB
  replace h1 := h1 hA hB
  replace h2 := h2 hA hB
  have G : I.graphAt p h (!second) (line p I second h) := h6 hB
  have hh : seenOff I second E (line p I second h) = off I (line p I second h) := ite_eq_left ⟨hA, hB⟩
  refine ⟨?_, level_run hq (graph_of hI.2.2.2.1 G) (fun t ht => ?_) h2.1 (h7 hB), h3 hA hB, h4 hA hB⟩
  · obtain ⟨g, hg1, hg2⟩ := h5
    rw [hh] at hg1 hg2
    exact N37_2Fin.harmonic_congr (off I _).isOpen (fun z hz => N26_2.hvalue_eq (off I _).isOpen (off_le I _) hg1 hg2 hz) hg1
  · obtain ⟨z, e, hz⟩ := N79_1RulOrd.graph_trace hI.2.2.2.1 G (t := t) ⟨ht.1.le, ht.2.le⟩
    rcases hz.1.eq_or_lt with h0 | h0
    · exact h2.2 t ht ⟨z, h0.symm, e.symm⟩
    · have h8 := (graph_of hI.2.2.2.1 G).re_mid (t := t) ⟨ht.1.le, ht.2⟩
      rw [Graph.ext_mid ⟨ht.1.le, ht.2.le⟩, e] at h8
      exact h1 t ht ⟨z, ⟨h0, h8.2⟩, e.symm⟩

/-- **The properties fix the function.** -/
theorem right_unique {M : ℝ} {W : ℂ} (G : Graph M A W) {g g' : ℂ → ℝ} (h : Right p I second A g) (h' : Right p I second A g')
    (hN : ∀ u : ℂ → ℝ, Harmonic (points (off I A)) u →
      (∀ (e : Side) (r : ℝ) (f : ℂ → ℂ), Bank I A e 0 1 r f → Tendsto (fun w => u (look I (f w))) (𝓝[H] (0 : ℂ)) (𝓝 0)) →
      (∀ w₀ : ℂ, (w₀.re = 0 ∨ w₀.re = I.modulus) → (∀ j : ℤ, pt (deck j w₀) ∉ A.trace) →
        Tendsto (fun w => u (look I w)) (𝓝[I.openStrip] w₀) (𝓝 0)) →
      Slow I A u → ∀ z ∈ points (off I A), u z = 0) : EqOn g g' (points (off I A)) := by
  obtain ⟨a1, a2, a3, C, a4⟩ := h
  obtain ⟨b1, b2, b3, C', b4⟩ := h'
  have key := hN (fun z => g z - g' z) (a1.sub b1) (fun e r f b => ?_) (fun w₀ hw hj => ?_) ⟨C + C', fun w hw => ?_⟩
  · exact fun z hz => sub_eq_zero.1 (key z hz)
  · obtain ⟨T, a, F⟩ := exists_fit G le_rfl le_rfl b
    have h1 := (a2 e r f T a b F).sub (b2 e r f T a b F)
    rw [sub_self] at h1
    refine h1.congr fun w => ?_
    unfold turned; ring
  · have h1 := (a3 w₀ hw hj).sub (b3 w₀ hw hj)
    rw [sub_self] at h1
    refine h1.congr fun w => ?_
    ring
  · have h1 := a4 w hw
    have h2 := b4 w hw
    have e : g (look I w) - g' (look I w) = (g (look I w) - I.physicalMean p (look I w)) - (g' (look I w) - I.physicalMean p (look I w)) := by ring
    show |g (look I w) - g' (look I w)| ≤ _
    rw [e, add_mul]
    exact (abs_sub _ _).trans (add_le_add h1 h2)

/-- The function of the line. -/
def pick (p : PairParameters) (I : AnnularCut) (second : Bool) (A : Curve) : ℂ → ℝ :=
  Classical.epsilon (Right p I second A)

theorem pick_spec {g : ℂ → ℝ} (h : Right p I second A g) : Right p I second A (pick p I second A) := Classical.epsilon_spec ⟨g, h⟩

/-- **The mean is `pick` of the line.** -/
theorem mean_pick (hR : InMean Right) (hN : NullStep) (hp : p.good) (hLi : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p)
    (hI : I.marked) (hs : I.separated) (hm : I.outer.matched p) {E : Set Curve} (hE : MeasurableSet E) {M : Fld I.window → Fld I.window}
    (hM : LocalMean (bg p I) (I.gaussian p) (fun h => h) (fun h => seenOff I second E (line p I second h)) M) :
    ∀ᵐ h ∂I.gaussian p, line p I second h ∈ E → line p I second h ∈ Law.lands I second →
      EqOn (hvalue (M h)) (pick p I second (line p I second h)) (points (off I (line p I second h))) := by
  have hg := ae_imp_of_ae_restrict (N79_1RulHld.held_graph hI (hLi I hI hs) (receiveStep I hI (!second)))
  have hn := ae_imp_of_ae_restrict (hN p hp hLi I hI hs hm second)
  filter_upwards [hR p hp hLi I hI hs hm second E hE M hM, hg, hn] with h h1 h2 h3 hA hB
  have G : I.graphAt p h (!second) (line p I second h) := h2 hB
  exact right_unique (graph_of hI.2.2.2.1 G) (h1 hA hB) (pick_spec (h1 hA hB)) (h3 hB)

/-- **`SureStep` from the parts.** -/
theorem sureStep_of (hR : InMean Right) (hN : NullStep) : SureStep := fun p hp hLi I hI hs hm second =>
  ⟨pick p I second, fun _ hE _ hM => mean_pick hR hN hp hLi hI hs hm hE hM⟩

end IGBlueprint.Lib.N79_1Rul.Rai
