import IGBlueprint.Lib.N6_3Field

/-!
# Node 6.3: the terminal identification of a legal word from merger couplings

IG.tex 2369-2413 (the terminal transfer): "alter the short interval before a remote integer root.
The excursion from that root has a positive confined chance of merging into the chosen suffix …
The event of merger away from the changes is dominated by the adjacent law. Countably many
choices cover the original law, so all adjacent null germ events transfer."

The measure-theoretic half of this route:

* `termIdent_of_null`: by the zero-one law of the adjacent germ (`adj_germ_zeroOne`), the
  terminal identification `TermIdent k w` of a legal word follows from the transfer of null
  terminal germ sets alone.
* `null_of_cover`: a set is null once each piece of a countable almost sure cover meets it in a
  null set.
* `MergeCoupling`: a coupling of the chord of `w` with a merger event of positive conditional
  probability on a set `E` of chords, on which the reversed chord has the terminal germ of a
  second curve whose restricted law charges no null terminal germ set of the reference.
* `piece_null_of_coupling`: such a coupling dominates the piece `E` of the chord law by the
  terminal reference on terminal germ sets.
* `dom_of_ac`: the domination from absolute continuity with respect to a law with the same
  null terminal germ sets; `mergeCoupling_of_sure` the case of sure merger.
* `termIdent_of_couplings`: countably many merger couplings covering the chord law give the
  terminal identification; `hid_of_couplings` the identification for every legal word, and
  `n6_3_of_couplings` the node from it.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N6_3Hid

open IGBlueprint IGBlueprint.Lib.N6_3

/-- **Null transfer suffices**: by the zero-one law of the terminal reference on terminal germ
sets, the transfer of its null sets to the reversed chord identifies the terminal germ. -/
theorem termIdent_of_null {k : ℝ} {w : Word} (hk : flowing k) (hw : w.legal)
    (h : ∀ G, Germ stubSeq G → termRef k (w.total .right) (w.total .left) G = 0 →
      chordal k w (Curve.rev ⁻¹' G) = 0) :
    TermIdent k w := by
  intro G hG
  have := StageLaw.isProbabilityMeasure_chordal hk.1 hw.1
  have := isProbabilityMeasure_ref (a := w.total .right) (b := w.total .left) hk.1
  have hrm : Measurable Curve.rev := N17_2Rev.continuous_rev.measurable
  have : IsProbabilityMeasure ((chordal k w).map Curve.rev) := inferInstance
  have h01 := zeroOne_exchange fun T hT =>
    adj_germ_zeroOne k _ _ hk.1 (total_gt hw .right) (total_gt hw .left) T hT
  have hval : ∀ G, Germ stubSeq G →
      ((chordal k w).map Curve.rev) G = chordal k w (Curve.rev ⁻¹' G) := fun G hG =>
    Measure.map_apply hrm (germ_measurable (measurable_stub _) hG)
  have heq := eq_of_null (ν := (chordal k w).map Curve.rev) h01
    (fun G hG h0 => by rw [hval G hG]; exact h G hG h0) G hG
  rw [← hval G hG, heq]

/-- **Countable cover**: a set is null once each piece of a countable almost sure cover meets it
in a null set. -/
theorem null_of_cover {X : Type*} [MeasurableSpace X] {μ : Measure X} (E : ℕ → Set X)
    (hcov : ∀ᵐ x ∂μ, ∃ n, x ∈ E n) {S : Set X} (hS : ∀ n, μ (E n ∩ S) = 0) : μ S = 0 := by
  have hbad : μ {x | ¬∃ n, x ∈ E n} = 0 := by
    rw [ae_iff] at hcov
    exact hcov
  refine measure_mono_null (t := (⋃ n, E n ∩ S) ∪ {x | ¬∃ n, x ∈ E n}) ?_
    (measure_union_null (measure_iUnion_null hS) hbad)
  intro x hx
  by_cases h : ∃ n, x ∈ E n
  · obtain ⟨n, hn⟩ := h
    exact Or.inl (mem_iUnion.2 ⟨n, hn, hx⟩)
  · exact Or.inr h

/-- **A merger coupling** of the chord of `w` on the set `E` of chords (IG.tex 2390-2412): a
random curve `X` with the chord law, a merger event `M` and a random curve `Z` (the second
graph `B`, read near the target), such that
* every positive piece of `{X ∈ E}` keeps positive mass on `M` (positive conditional
  probability of merger, Lemma fixedcorridor),
* on `M` the reversed chord and `Z` have the same terminal germ (merger to infinity, IG I
  Theorem 1.5(ii)),
* `Z` restricted to `M` charges no null terminal germ set of the terminal reference (the
  interval comparison with the adjacent chord, the opening comparison and Theorem chordalrev). -/
def MergeCoupling (k : ℝ) (w : Word) (E : Set Curve) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X Z : Ω → Curve) (M : Set Ω),
    Measurable X ∧ P.map X = chordal k w ∧
    (∀ S, MeasurableSet S → S ⊆ E → 0 < P (X ⁻¹' S) → 0 < P (X ⁻¹' S ∩ M)) ∧
    (∀ᵐ ω ∂P, ω ∈ M → ∀ G, Germ stubSeq G → ((X ω).rev ∈ G ↔ Z ω ∈ G)) ∧
    ∀ G, Germ stubSeq G → termRef k (w.total .right) (w.total .left) G = 0 →
      P (M ∩ Z ⁻¹' G) = 0

/-- **The merger event is dominated by the adjacent law**: a merger coupling on `E` transfers
the null terminal germ sets of the terminal reference to the piece `E` of the chord law. -/
theorem piece_null_of_coupling {k : ℝ} {w : Word} {E : Set Curve} (hE : MeasurableSet E)
    (hc : MergeCoupling k w E) (G : Set Curve) (hG : Germ stubSeq G)
    (h0 : termRef k (w.total .right) (w.total .left) G = 0) :
    chordal k w (E ∩ Curve.rev ⁻¹' G) = 0 := by
  obtain ⟨Ω, _, P, X, Z, M, hX, hXl, hpos, hgerm, hdom⟩ := hc
  have hGm : MeasurableSet G := germ_measurable (measurable_stub _) hG
  have hS : MeasurableSet (E ∩ Curve.rev ⁻¹' G) :=
    hE.inter (N17_2Rev.continuous_rev.measurable hGm)
  rw [← hXl, Measure.map_apply hX hS]
  by_contra hne
  have hp := hpos _ hS inter_subset_left (pos_iff_ne_zero.2 hne)
  have h0' : P (X ⁻¹' (E ∩ Curve.rev ⁻¹' G) ∩ M) = 0 := by
    refine measure_mono_null_ae ?_ (hdom G hG h0)
    filter_upwards [hgerm] with ω hω hmem
    obtain ⟨⟨-, hxG⟩, hm⟩ := hmem
    exact ⟨hm, (hω hm G hG).1 hxG⟩
  exact hp.ne' h0'

/-- **The domination in two steps**: if the merged reading `Z` on `M` is absolutely continuous
with respect to a law `ν` (the interval comparison with the adjacent chord from `y`), and `ν`
charges no null terminal germ set of the terminal reference (the opening comparison and Theorem
chordalrev), then `Z` on `M` charges none. -/
theorem dom_of_ac {k u v : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Curve}
    (hZ : Measurable Z) {M : Set Ω} {ν : Measure Curve} (hac : (P.restrict M).map Z ≪ ν)
    (hν : ∀ G, Germ stubSeq G → termRef k u v G = 0 → ν G = 0) (G : Set Curve)
    (hG : Germ stubSeq G) (h0 : termRef k u v G = 0) : P (M ∩ Z ⁻¹' G) = 0 := by
  have hGm : MeasurableSet G := germ_measurable (measurable_stub _) hG
  have h := hac (hν G hG h0)
  rw [Measure.map_apply hZ hGm, Measure.restrict_apply (hZ hGm), inter_comm] at h
  exact h

/-- Reading in `exchange` and then in a continuous `g` is reading in `g ∘ exchange`. -/
theorem inChart_comp_exchange {g : SphereMap} (hg : Continuous g) (P : Measure Curve) :
    inChart (g ∘ exchange) P = inChart g (inChart exchange P) := by
  have hx := iso_exchange.continuous
  unfold inChart
  rw [Measure.map_map (N61_1.measurable_cmap hg) (N61_1.measurable_cmap hx)]
  congr 1
  funext c
  exact (N17_2Chart.map_map isCompact_univ isCompact_univ (subset_univ _) hx.continuousOn
    (mapsTo_univ _ _) hg.continuousOn).symm

/-- **The opening comparison for the adjacent chord read in a chord chart**: by the chart form
of Theorem chordalrev (3.2) its reversal is the terminal reference read in `g`, and an open
launch of `g` keeps the null terminal germ sets of the terminal reference. -/
theorem rev_null_of_open {k u v : ℝ} (hk : flowing k) (hu : -2 < u) (hv : -2 < v)
    (hrev : AdjacentReversal k v u) {g : SphereMap} {U : Region} {x y : Sph}
    (hg : ChordChart g U x y) (hgc : Continuous g) (hopen : OpenLaunch k u v g)
    (G : Set Curve) (hG : Germ stubSeq G) (h0 : termRef k u v G = 0) :
    backwards (inChart g (adjLaw k v u)) G = 0 := by
  rw [hrev.2.1 U x y g hg, inChart_comp_exchange hgc]
  have hGm : MeasurableSet G := germ_measurable (measurable_stub _) hG
  show (termRef k u v).map (fun c : Curve => c.map g) G = 0
  rw [Measure.map_apply (N61_1.measurable_cmap hgc) hGm]
  exact null_of_open hk.1 hu hv hgc hopen G hG h0

/-- **The domination of the merged reading** from the interval comparison with the adjacent
chord read in a chord chart `g` with an open launch (the chord from `y` in IG.tex 2373-2378). -/
theorem dom_of_rev {k u v : ℝ} (hk : flowing k) (hu : -2 < u) (hv : -2 < v)
    (hrev : AdjacentReversal k v u) {g : SphereMap} {U : Region} {x y : Sph}
    (hg : ChordChart g U x y) (hgc : Continuous g) (hopen : OpenLaunch k u v g)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Curve} (hZ : Measurable Z)
    {M : Set Ω} (hac : (P.restrict M).map Z ≪ backwards (inChart g (adjLaw k v u)))
    (G : Set Curve) (hG : Germ stubSeq G) (h0 : termRef k u v G = 0) :
    P (M ∩ Z ⁻¹' G) = 0 :=
  dom_of_ac hZ hac (fun G hG h0 => rev_null_of_open hk hu hv hrev hg hgc hopen G hG h0) G hG h0

/-- **Sure merger**: a coupling of the chord with the terminal reference read in a chart keeping
the target, merging almost surely on `{X ∈ E}`, is a merger coupling on `E`. -/
theorem mergeCoupling_of_sure {k : ℝ} {w : Word} {E : Set Curve} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → Curve} {f : SphereMap}
    (hX : Measurable X) (hY : Measurable Y) (hXl : P.map X = chordal k w)
    (hYl : P.map Y = termRef k (w.total .right) (w.total .left))
    (hf : KeepsTarget k (w.total .right) (w.total .left) f)
    (hae : ∀ᵐ ω ∂P, X ω ∈ E → ∀ G, Germ stubSeq G → ((X ω).rev ∈ G ↔ (Y ω).map f ∈ G)) :
    MergeCoupling k w E := by
  refine ⟨Ω, inferInstance, P, X, fun ω => (Y ω).map f, X ⁻¹' E, hX, hXl, ?_, hae, ?_⟩
  · intro S _ hSE hp
    rwa [inter_eq_left.2 (preimage_mono hSE)]
  · intro G hG h0
    obtain ⟨hGf, hnull⟩ := hf.2 G hG
    have hGfm : MeasurableSet ((fun c : Curve => c.map f) ⁻¹' G) :=
      germ_measurable (measurable_stub _) hGf
    refine measure_mono_null inter_subset_right ?_
    change P (Y ⁻¹' ((fun c : Curve => c.map f) ⁻¹' G)) = 0
    rw [← Measure.map_apply hY hGfm, hYl]
    exact hnull h0

/-- **Countably many merger couplings covering the chord law identify the terminal germ.** -/
theorem termIdent_of_couplings {k : ℝ} {w : Word} (hk : flowing k) (hw : w.legal)
    (E : ℕ → Set Curve) (hEm : ∀ n, MeasurableSet (E n))
    (hcov : ∀ᵐ c ∂chordal k w, ∃ n, c ∈ E n) (hc : ∀ n, MergeCoupling k w (E n)) :
    TermIdent k w :=
  termIdent_of_null hk hw fun G hG h0 =>
    null_of_cover E hcov fun n => piece_null_of_coupling (hEm n) (hc n) G hG h0

/-- **The terminal identification for every legal word** from countable merger covers. -/
theorem hid_of_couplings {k : ℝ} (hk : flowing k)
    (hcover : ∀ w' : Word, w'.legal → ∃ E : ℕ → Set Curve, (∀ n, MeasurableSet (E n)) ∧
      (∀ᵐ c ∂chordal k w', ∃ n, c ∈ E n) ∧ ∀ n, MergeCoupling k w' (E n)) :
    ∀ w' : Word, w'.legal → TermIdent k w' := by
  intro w' hw'
  obtain ⟨E, hEm, hcov, hc⟩ := hcover w' hw'
  exact termIdent_of_couplings hk hw' E hEm hcov hc

/-- **Node 6.3 from countable merger covers** of every legal word. -/
theorem n6_3_of_couplings (k : ℝ) (w : Word) (hk : flowing k) (hw : w.legal)
    (hcover : ∀ w' : Word, w'.legal → ∃ E : ℕ → Set Curve, (∀ n, MeasurableSet (E n)) ∧
      (∀ᵐ c ∂chordal k w', ∃ n, c ∈ E n) ∧ ∀ n, MergeCoupling k w' (E n)) :
    EndTrivial (chordal k w) ∧ CommonGerm (twoEnds (chordal k w)) (endReference k w) :=
  N6_3Field.n6_3_of_hid k w hk hw (hid_of_couplings hk hcover)

end IGBlueprint.Lib.N6_3Hid
