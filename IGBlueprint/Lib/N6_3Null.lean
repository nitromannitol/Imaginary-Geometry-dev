import IGBlueprint.Lib.N6_3Term
import IGBlueprint.Lib.N61_1U

/-!
# Node 6.3: the conditional terminal null transfer from the two printed steps

IG.tex 2351-2356: "It suffices to identify the terminal germ for every legal word. Indeed
conditional on one initial stub the slit word is legal with the same final cumulatives and
unchanged domain near the target. Its terminal reference thus has the same germ by the opening
comparison."

* `TermIdent k w`: the terminal identification for one word (the subject of IG.tex 2369-2412):
  the reversed chord agrees with the terminal reference on terminal germ sets.
* `KeepsTarget k u v f`: a continuous chart under which terminal germ sets pull back to germ
  sets and reference-null ones stay null (unchanged domain near the target, and the opening
  comparison).
* `StubMarkov k w N`: the domain Markov property at the initial stub, as a disintegration of the
  joint law of (stub, reversed chord) through the reversed chords of legal slit words with the
  same final cumulatives, read in charts keeping the target.
* `kernel_ae`: a disintegration identifies `termKernel` almost surely (Mathlib's uniqueness of
  the conditional kernel).
* `term_null_of`: the conditional terminal null transfer from `TermIdent` for every legal word
  and `StubMarkov`; `n6_3_of_ident` the node.
* `termIdent_adj`: `TermIdent` for adjacent words from the statement of 3.2.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N6_3

open IGBlueprint

/-- The terminal reference of the final cumulatives `u` (right) and `v` (left). -/
abbrev termRef (k u v : ℝ) : Measure Curve := inChart exchange (adjLaw k u v)

/-- **Terminal identification for one word.** -/
def TermIdent (k : ℝ) (w : Word) : Prop :=
  ∀ G, Germ stubSeq G →
    chordal k w (Curve.rev ⁻¹' G) = termRef k (w.total .right) (w.total .left) G

/-- **A chart keeping the target**: terminal germ sets pull back to germ sets, and null sets of
the terminal reference stay null. -/
def KeepsTarget (k u v : ℝ) (f : SphereMap) : Prop :=
  Continuous f ∧ ∀ G, Germ stubSeq G →
    Germ stubSeq ((fun c : Curve => c.map f) ⁻¹' G) ∧
    (termRef k u v G = 0 → termRef k u v ((fun c : Curve => c.map f) ⁻¹' G) = 0)

/-- **The domain Markov property at the initial stub of level `N`.** -/
def StubMarkov (k : ℝ) (w : Word) (N : ℕ) : Prop :=
  ∃ κ : Kernel Curve Curve, IsMarkovKernel κ ∧
    (chordal k w).map (fun c => (stubSeq N c, c.rev)) =
      ((chordal k w).map (stubSeq N)) ⊗ₘ κ ∧
    ∀ᵐ c ∂chordal k w, ∃ (w' : Word) (f : SphereMap), w'.legal ∧
      w'.total .left = w.total .left ∧ w'.total .right = w.total .right ∧
      KeepsTarget k (w.total .right) (w.total .left) f ∧
      κ (stubSeq N c) = (inChart f (chordal k w')).map Curve.rev

/-- **A disintegration identifies the conditional kernel** almost surely. -/
theorem kernel_ae (μ : Measure Curve) [IsFiniteMeasure μ] (N : ℕ) (κ : Kernel Curve Curve)
    [IsFiniteKernel κ]
    (h : μ.map (fun c => (stubSeq N c, c.rev)) = (μ.map (stubSeq N)) ⊗ₘ κ) :
    ∀ᵐ c ∂μ, κ (stubSeq N c) = termKernel μ N (stubSeq N c) := by
  have hY : Measurable (stubSeq N) := measurable_stub _
  set ρ : Measure (Curve × Curve) := μ.map fun c => (stubSeq N c, c.rev) with hρ
  have hfst : ρ.fst = μ.map (stubSeq N) :=
    Measure.fst_map_prodMk hY N17_2Rev.continuous_rev.measurable
  have h' : ρ = ρ.fst ⊗ₘ κ := by rw [hfst]; exact h
  have hae := eq_condKernel_of_measure_eq_compProd κ h'
  rw [hfst] at hae
  exact ae_of_ae_map hY.aemeasurable hae

/-- **The conditional terminal null transfer** from the terminal identification of every legal
word and the domain Markov property at the initial stub. -/
theorem term_null_of (k : ℝ) (w : Word) (hk : flowing k) (hw : w.legal)
    (hid : ∀ w' : Word, w'.legal → TermIdent k w') (N : ℕ) (hm : StubMarkov k w N) :
    ∀ᵐ c ∂chordal k w, ∀ G, Germ stubSeq G →
      inChart exchange (adjLaw k (w.total .right) (w.total .left)) G = 0 →
      haveI := StageLaw.isProbabilityMeasure_chordal hk.1 hw.1
      termKernel (chordal k w) N (stubSeq N c) G = 0 := by
  haveI := StageLaw.isProbabilityMeasure_chordal hk.1 hw.1
  obtain ⟨κ, hκ, hdis, hrep⟩ := hm
  filter_upwards [hrep, kernel_ae (chordal k w) N κ hdis] with c hc hck G hG h0
  obtain ⟨w', f, hw', hL, hR, ⟨hfc, hf⟩, hker⟩ := hc
  obtain ⟨hGf, hnull⟩ := hf G hG
  have hGm : MeasurableSet G := germ_measurable (measurable_stub _) hG
  have hGfm : MeasurableSet ((fun c : Curve => c.map f) ⁻¹' G) :=
    germ_measurable (measurable_stub _) hGf
  show termKernel (chordal k w) N (stubSeq N c) G = 0
  rw [← hck, hker, N3_2.rev_inChart (K := univ) isClosed_univ
    (Eventually.of_forall fun _ => subset_univ _) hfc.continuousOn]
  unfold inChart
  rw [Measure.map_apply (N61_1.measurable_cmap hfc) hGm,
    Measure.map_apply N17_2Rev.continuous_rev.measurable hGfm, hid w' hw' _ hGf, hL, hR]
  exact hnull h0

/-- **Node 6.3 from the two printed steps**: the terminal identification for every legal word
and the domain Markov property at every initial stub. -/
theorem n6_3_of_ident (k : ℝ) (w : Word) (hk : flowing k) (hw : w.legal)
    (hid : ∀ w' : Word, w'.legal → TermIdent k w') (hm : ∀ N, StubMarkov k w N) :
    EndTrivial (chordal k w) ∧ CommonGerm (twoEnds (chordal k w)) (endReference k w) :=
  n6_3_of_null k w hk hw fun N => term_null_of k w hk hw hid N (hm N)

theorem total_adjacent (a b : ℝ) :
    (Word.adjacent a b).total .left = a ∧ (Word.adjacent a b).total .right = b := by
  constructor
  · show (∑ i : Fin 1, ([((0 : ℝ), a)].get i).2) = a
    simp
  · show (∑ i : Fin 1, ([((0 : ℝ), b)].get i).2) = b
    simp

/-- **The terminal identification of an adjacent word**, from the statement of 3.2. -/
theorem termIdent_adj {k a b : ℝ} (hrev : AdjacentReversal k a b) :
    TermIdent k (Word.adjacent a b) := by
  intro G hG
  obtain ⟨hl, hr⟩ := total_adjacent a b
  rw [hl, hr]
  exact term_adj hrev G hG

/-- The terminal identification depends on the word only through its chord and its final
cumulatives. -/
theorem termIdent_congr {k : ℝ} {w w' : Word} (hc : chordal k w' = chordal k w)
    (hL : w'.total .left = w.total .left) (hR : w'.total .right = w.total .right)
    (h : TermIdent k w) : TermIdent k w' := by
  intro G hG
  rw [hc, hL, hR]
  exact h G hG

/-- The identity chart keeps the target. -/
theorem keepsTarget_id (k u v : ℝ) : KeepsTarget k u v id := by
  refine ⟨continuous_id, fun G hG => ?_⟩
  have e : (fun c : Curve => c.map id) ⁻¹' G = G := by
    ext c
    simp only [mem_preimage]
    rw [N61_1.map_eq_ofRaw continuous_id]
    show Curve.ofRaw c.rep ∈ G ↔ c ∈ G
    rw [N17_2Chart.ofRaw_rep]
  rw [e]
  exact ⟨hG, id⟩

end IGBlueprint.Lib.N6_3
