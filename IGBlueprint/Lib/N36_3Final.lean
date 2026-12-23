import IGBlueprint.S36CLEData
import IGBlueprint.S35Targets
import IGBlueprint.S36Jordan
import IGBlueprint.Lib.N36_3Order
import IGBlueprint.Lib.N36_3Disk
import IGBlueprint.Lib.N36_3Count
import IGBlueprint.Lib.N36_3Net
import IGBlueprint.Lib.N36_3Fill
import IGBlueprint.Lib.N36_3Chord
import IGBlueprint.Lib.N36_3Dom
import IGBlueprint.Lib.N36_3Reading
import IGBlueprint.Lib.N36_3Split
import IGBlueprint.Lib.N36_3Close
import IGBlueprint.Lib.N36_3Far
import IGBlueprint.Lib.N36_3BareRoot
import IGBlueprint.Lib.N36_3Usual
import IGBlueprint.Lib.N7_4PassChart

import IGBlueprint.Lib.N36_3GapField
import IGBlueprint.Lib.N36_3Pair
import IGBlueprint.Lib.N36_3Ends
import IGBlueprint.Lib.N36_3Birth
import IGBlueprint.Lib.N4_1Mk
/-!
# Node 36.3: local finiteness of branching CLE (IG IV, Theorem 1.17)

The root rests on the frozen words of 35.3 and 36.2; nothing else is left open.
* `bare_restart` (`Lib/N36_3BareRoot`) and `far_turns` (`Lib/N36_3Far`) give `chord_closes`
  (`Lib/N36_3Close`, with `birth_point`, `Lib/N36_3Birth`); `bare_exists` by `Lib/N36_3Chord`;
* `probe_reading` gives `tree_structure` (`Lib/N36_3Dom`) and, by the projections of 36.2
  (`Lib/N36_3Fill`), `bare_structure`;
* `usual_of_bare` (`Lib/N36_3Usual`): the usual tree from the tree with distinct accesses.

`split_ends` is in `Lib/N36_3Ends`, `pair_agree` in `Lib/N36_3Pair`, `gap_returns` in
`Lib/N36_3GapField`, `chord_common` in `Lib/N36_3Split`; the curve theory and topology are in
`Lib/N36_3{Defs,Order,Disk,Count,Net,Fill,Chord,Prefix,Dom}`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N36_3

variable (K : ℝ) (w : Word) (i : ℕ) (z : SeedList) (h : HField)

/-- All branches of a branching word are generated and end at their targets. -/
theorem branches_good (h35 : type_of% @IGBlueprint.n35_3) (hK : 4 < K) (hw : w.branching K)
    (hz : inHalf z) (U : Region) (x y : Sph) (f : SphereMap) (hf : StripChart f U x y) :
    ∀ᵐ h ∂w.field K, ∀ q, (radialTarget K w (z q) h).life = ⊤ ∧
      (radialTarget K w (z q) h).valid ∧
      Tendsto (radialTarget K w (z q) h).tip atTop (𝓝 0) := by
  have h1 := h35 K w hK hw U x y f hf
  refine ae_all_iff.2 fun q => ?_
  have hq : z q ∈ H := hz.1.1 (mem_range_self q)
  exact (h1.2.1 (z q) hq).1.2.2.2.2.2

/-! ### Probabilistic pieces -/

/-- When a probe is cut off from another, the force point is left behind for one of the two: its gap
is then at an end of the circle. `τ'` is the time at which the second probe has the same past. -/
theorem split_ends (h35 : type_of% @IGBlueprint.n35_3) (hK : narrow K) (hz : inHalf z) :
    ∀ᵐ h ∂Word.bare.field K, ∀ p q (τ τ' : ℝ≥0),
      (∀ t < τ, rdConn K .bare z h p q t) → ¬ rdConn K .bare z h p q τ →
      rdTr K .bare z h q τ' = rdTr K .bare z h p τ →
      rdEnds K .bare 1 z h p τ ∨ rdEnds K .bare 1 z h q τ' := by
  have h1 := h35 K .bare hK.1 (bare_branching K hK.1) _ _ _ _ N7_4.stripChart_exchange
  have hq : ∀ q, z q ∈ H := fun q => hz.1.1 (mem_range_self q)
  exact bare_split_ends hK.1 z hq (fun q => (h1.2.1 (z q) (hq q)).1) h1.2.2.2

/-- Two probes read one branch until one of them is cut off: before that the past of the one is the
past of the other up to a monotone change of time, with the same gap ends and the same interior
times (the curve part is the agreement clause of 35.3). -/
theorem pair_agree (h35 : type_of% @IGBlueprint.n35_3) (hK : narrow K) (hz : inHalf z) :
    ∀ᵐ h ∂Word.bare.field K, ∀ p q, z p ≠ z q → PairAgree K .bare 1 h (z p) (z q) := by
  have h1 := h35 K .bare hK.1 (bare_branching K hK.1) _ _ _ _ N7_4.stripChart_exchange
  have hq : ∀ q, z q ∈ H := fun q => hz.1.1 (mem_range_self q)
  exact bare_pair_agree hK.1 z hq (fun q => (h1.2.1 (z q) (hq q)).1) h1.2.2.2

/-- The branch of every probe is a projection of the filling (36.2). -/
theorem fill_projects (h36 : type_of% @IGBlueprint.n36_2) (hK : narrow K) (hz : inHalf z) :
    ∀ᵐ h ∂Word.bare.field K, ∀ q,
      (plainFill K h).projectsTo half (pt (z q)) (interiorTarget K .bare (z q) h) := by
  have hG := (h36 K hK.1).1.1
  have hp : ∀ᵐ h ∂Word.bare.field K, ∀ q,
      (plainFill K h).projectsTo half (pt (z q)) (targetBranch K .bare (pt (z q)) h) :=
    ae_all_iff.2 fun q => hG.2.2.2.1 (pt (z q))
      (subset_closure (mem_image_of_mem _ (hz.1.1 (mem_range_self q))))
  filter_upwards [hp] with h hp q
  have hq : z q ∈ H := hz.1.1 (mem_range_self q)
  have h0 : pt (z q) ≠ pt 0 := fun e => by
    have h1 : (0 : ℝ) < (z q).im := hq
    rw [OnePoint.coe_injective e] at h1
    simp at h1
  have h1 : pt (z q) ≠ pole := OnePoint.coe_ne_infty _
  have h2 : pt (z q) ∈ half := mem_image_of_mem _ hq
  have e : targetBranch K .bare (pt (z q)) h = interiorTarget K .bare (z q) h := by
    rw [targetBranch, if_neg h0, if_neg h1, if_pos h2]
    rfl
  exact e ▸ hp q

/-- Target invariance: all arcs of one birth lie on one chord (the loop). Two arcs are nested,
since their probes follow one path until one of the two closes, and the filling bounds their
oscillation. -/
theorem chord_common (h35 : type_of% @IGBlueprint.n35_3) (h36 : type_of% @IGBlueprint.n36_2)
    (hK : narrow K) (hz : inHalf z) :
    ∀ᵐ h ∂Word.bare.field K, CommonChord K .bare 1 z h := by
  filter_upwards [branches_good K .bare z h35 hK.1 (bare_branching K hK.1) hz _ _ _ _
    N7_4.stripChart_exchange, pair_agree K z h35 hK hz, split_ends K z h35 hK hz,
    fill_projects K z h36 hK hz] with h hg hQ hS hP
  exact commonChord_of_split K .bare 1 z h hz hg hQ hS (plainFill K h) hP

/-- The force point of a bare branch, pulled back during an excursion, is the tip at the birth of
the excursion. -/
theorem birth_point (h35 : type_of% @IGBlueprint.n35_3) (hK : narrow K) (hz : inHalf z) (k : ℕ) :
    ∀ᵐ h ∂Word.bare.field K, BirthPoint K z h k := by
  have h1 := h35 K .bare hK.1 (bare_branching K hK.1) _ _ _ _ N7_4.stripChart_exchange
  have hq : ∀ q, z q ∈ H := fun q => hz.1.1 (mem_range_self q)
  exact ae_birthPoint (by linarith [hK.1]) z (fun q => (h1.2.1 (z q) (hq q)).1) k

/-- The bare tree restarted at the time `r` of probe `k`, when that time is inside an excursion
(strong Markov, coordinate change and target change; the chart sends the force point to the pole,
so the pole goes to the force point). -/
theorem bare_restart (h35 : type_of% @IGBlueprint.n35_3) (hK : narrow K) (hz : inHalf z) (k : ℕ)
    (r : ℝ≥0) :
    ∃ (R : Type) (_ : MeasurableSpace R) (E : HField → R) (T : HField → HField)
      (Y : R → SeedList) (Φ : R → Sph → Sph),
      AEMeasurable E (Word.bare.field K) ∧ AEMeasurable T (Word.bare.field K) ∧ Measurable Y ∧
      (Word.bare.field K).map (fun h => (E h, T h)) =
        ((Word.bare.field K).map E).prod (Word.bare.field K) ∧
      (∀ᵐ e ∂(Word.bare.field K).map E, inHalf (Y e)) ∧
      ∀ᵐ h ∂Word.bare.field K,
        gapAt (radialTarget K .bare (z k) h) 1 r ∈ Ioo 0 fullTurn →
          BareCut K z h k r (T h) (Φ (E h)) (Y (E h)) ∧
            ∀ q, (radialTarget K .bare (Y (E h) q) (T h)).life = ⊤ ∧
              (radialTarget K .bare (Y (E h) q) (T h)).valid := by
  exact bare_restart_of_h35 h35 hK hz k r

/-- Turns of either sense arbitrarily far out, after any initial excursion, for seeds independent
of the field (chordal swallowing from either side, IG.tex 17385-17412). -/
theorem far_turns (h35 : type_of% @IGBlueprint.n35_3) (hK : narrow K)
    {R : Type} [MeasurableSpace R] (μ : Measure R) [IsProbabilityMeasure μ] (Y : R → SeedList)
    (hY : Measurable Y) (hμ : ∀ᵐ e ∂μ, inHalf (Y e)) :
    ∀ᵐ p ∂μ.prod (Word.bare.field K),
      (∀ q, (radialTarget K .bare (Y p.1 q) p.2).life = ⊤ ∧
        (radialTarget K .bare (Y p.1 q) p.2).valid) → FarTurns K p.2 (Y p.1) :=
  IGBlueprint.Lib.N36_3.ae_farTurns hK.1 hK.2 h35 μ Y hY hμ

/-- Arcs of one birth extend each other to ends arbitrarily close to the birth point. -/
theorem chord_closes (h35 : type_of% @IGBlueprint.n35_3) (h36 : type_of% @IGBlueprint.n36_2)
    (hK : narrow K) (hz : inHalf z) :
    ∀ᵐ h ∂Word.bare.field K, ChordCloses K .bare 1 z h := by
  have hcut : ∀ᵐ h ∂Word.bare.field K, ∀ (k : ℕ) (r : ℚ),
      gapAt (radialTarget K .bare (z k) h) 1 (r : ℝ).toNNReal ∈ Ioo 0 fullTurn →
      ∃ (h' : HField) (φ : Sph → Sph) (y : SeedList),
        BareCut K z h k (r : ℝ).toNNReal h' φ y ∧ FarTurns K h' y := by
    refine ae_all_iff.2 fun k => ae_all_iff.2 fun r => ?_
    obtain ⟨R, _, E, T, Y, Φ, hE, hT, hY, hlaw, hin, hgood⟩ :=
      bare_restart K z h35 hK hz k (r : ℝ).toNNReal
    have hK0 : (0 : ℝ) < K := by linarith [hK.1]
    have hord := (bare_branching K hK.1).1.1
    haveI := N4_1.isProbabilityMeasure_paired hK0 (w := Word.bare) hord
    have : IsProbabilityMeasure (Word.bare.field K) := by
      rw [← N4_1.paired_snd' hK0 hord]
      exact (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
    have : IsProbabilityMeasure ((Word.bare.field K).map E) :=
      (Measure.isProbabilityMeasure_map_iff hE).2 inferInstance
    have hf := far_turns K h35 hK ((Word.bare.field K).map E) Y hY hin
    rw [← hlaw] at hf
    filter_upwards [ae_of_ae_map (hE.prodMk hT) hf, hgood] with h h1 h2 hgap
    exact ⟨T h, Φ (E h), Y (E h), (h2 hgap).1, h1 (h2 hgap).2⟩
  filter_upwards [branches_good K .bare z h35 hK.1 (bare_branching K hK.1) hz _ _ _ _
    N7_4.stripChart_exchange, chord_common K z h35 h36 hK hz,
    ae_all_iff.2 (birth_point K z h35 hK hz), hcut] with h hg hc hbp hcut
  exact chordCloses_of_cut K z h hz hg hc hbp hcut

theorem bare_exists (h35 : type_of% @IGBlueprint.n35_3) (h36 : type_of% @IGBlueprint.n36_2)
    (hK : narrow K) (hz : inHalf z) :
    ∀ᵐ h ∂Word.bare.field K, Completed K .bare 1 z h := by
  have h1 := h35 K .bare hK.1 (bare_branching K hK.1) _ _ _ _ N7_4.stripChart_exchange
  filter_upwards [branches_good K .bare z h35 hK.1 (bare_branching K hK.1) hz _ _ _ _
    N7_4.stripChart_exchange, chord_common K z h35 h36 hK hz, chord_closes K z h35 h36 hK hz]
    with h hg hc hcl
  exact completes_of_chord K .bare 1 z h hz (fun q => ⟨(hg q).1, (hg q).2.1⟩) hc hcl

/-- `pair_agree` for the usual CLE word and its marker; used by the small-loop estimate there. -/
theorem pair_agree_usual (h35 : type_of% @IGBlueprint.n35_3) (hK : narrow K) (hz : inHalf z) :
    ∀ᵐ h ∂(cleWord K).field K, ∀ p q, z p ≠ z q → PairAgree K (cleWord K) 2 h (z p) (z q) := by
  have h1 := h35 K (cleWord K) hK.1 (cle_branching K hK.1) _ _ _ _ N7_4.stripChart_exchange
  have hq : ∀ q, z q ∈ H := fun q => hz.1.1 (mem_range_self q)
  exact usual_pair_agree hK.1 z hq (fun q => (h1.2.1 (z q) (hq q)).1) h1.2.2.2

/-- The gap of each probe branch is continuous and is at an end of the circle at arbitrarily late
times (IG.tex 17417-17447: every excursion of the force point process is finite). -/
theorem gap_returns (h35 : type_of% @IGBlueprint.n35_3) (hK : narrow K) (hz : inHalf z) :
    ∀ᵐ h ∂Word.bare.field K, ∀ q,
      Continuous (fun s => gapAt (radialTarget K .bare (z q) h) 1 s) ∧
        ∀ s, ∃ t, s ≤ t ∧ (gapAt (radialTarget K .bare (z q) h) 1 t = 0 ∨
          gapAt (radialTarget K .bare (z q) h) 1 t = fullTurn) := by
  have h1 := h35 K .bare hK.1 (bare_branching K hK.1) _ _ _ _ N7_4.stripChart_exchange
  have hq : ∀ q, z q ∈ H := fun q => hz.1.1 (mem_range_self q)
  exact bare_gap_returns hK.1 hK.2 z (fun q => (h1.2.1 (z q) (hq q)).1)

/-- What is read off the other probes of a birth domain: for each probe in the domain of a loop, an
excursion whose path, with the domain of the far side, covers the loop; loops sharing a probe have
distinct births and disjoint far domains (IG.tex 17417-17447). -/
theorem probe_reading (h35 : type_of% @IGBlueprint.n35_3) (hK : narrow K) (hz : inHalf z) :
    ∀ᵐ h ∂Word.bare.field K, ProbeReading K .bare 1 z h := by
  filter_upwards [branches_good K .bare z h35 hK.1 (bare_branching K hK.1) hz _ _ _ _
    N7_4.stripChart_exchange, pair_agree K z h35 hK hz, gap_returns K z h35 hK hz] with h hg hQ hG
  exact probeReading_of_pairs K .bare 1 z h hz hg hQ hG

/-- Birth and far domains are survivor domains of probe branches. No filling occurs in it. -/
theorem tree_structure (h35 : type_of% @IGBlueprint.n35_3) (hK : narrow K) (hz : inHalf z) :
    ∀ᵐ h ∂Word.bare.field K, TreeStructure K .bare 1 z h := by
  filter_upwards [branches_good K .bare z h35 hK.1 (bare_branching K hK.1) hz _ _ _ _
    N7_4.stripChart_exchange, probe_reading K z h35 hK hz] with h hg hp
  exact treeStructure_of_reading K .bare 1 z h hz hg hp

theorem bare_structure (h35 : type_of% @IGBlueprint.n35_3) (h36 : type_of% @IGBlueprint.n36_2)
    (hK : narrow K) (hz : inHalf z) :
    ∀ᵐ h ∂Word.bare.field K, Structure K .bare 1 z h (plainFill K h) := by
  have hG := (h36 K hK.1).1.1
  filter_upwards [tree_structure K z h35 hK hz, hG.2.2.1, fill_projects K z h36 hK hz]
    with h ht hs hp
  exact structure_of_tree K .bare 1 z h hz (plainFill K h) hs.1 hp ht

theorem usual_of_bare (h35 : type_of% @IGBlueprint.n35_3) (hK : narrow K)
    (hbare : ∀ z : SeedList, inHalf z → ∀ᵐ h ∂Word.bare.field K,
      Completed K .bare 1 z h ∧ Small K .bare 1 z h)
    (hz : inHalf z) :
    ∀ᵐ h ∂(cleWord K).field K, Completed K (cleWord K) 2 z h ∧ Small K (cleWord K) 2 z h := by
  exact usual_of_bare_of_pairs K z h35 hK
    (fun z' hz' => pair_agree_usual K z' h35 hK hz') hbare hz

/-! ### The root -/

/-- The counting of the paper: large loops from the structure and two finite nets. -/
theorem small_of_structure (hz : inHalf z) (F : Curve) (ht : F.trace = closure half)
    (hb : F.blocks half) (hd : F.denseVisits z)
    (hr : ∀ q, (radialTarget K w (z q) h).life = ⊤ ∧ (radialTarget K w (z q) h).valid ∧
      Tendsto (radialTarget K w (z q) h).tip atTop (𝓝 0))
    (hs : Structure K w i z h F) : Small K w i z h := by
  obtain ⟨dom, birth, stop, far, h1, h2, h3⟩ := hs
  intro δ hδ
  obtain ⟨N, hN⟩ := probe_net z F hz ht hb hd δ hδ
  obtain ⟨M, hM⟩ := probe_net z F hz ht hb hd (δ/2) (half_pos hδ)
  have hsub : ∀ l ∈ loopsAt K w i z h, (∃ σ ∈ unitInterval,
      IsComp (F.remaining half σ) (dom l)) → dom l ⊆ half := by
    rintro l - ⟨σ, -, v, -, e⟩
    rw [e]
    exact (connectedComponentIn_subset _ _).trans diff_subset
  have hcover : {l ∈ loopsAt K w i z h | δ ≤ Metric.diam (toDisk '' l.trace)} ⊆
      ⋃ q ∈ N, {l ∈ loopsAt K w i z h | pt (z q) ∈ dom l ∧
        δ ≤ Metric.diam (toDisk '' l.trace)} := by
    rintro l ⟨hl, hlarge⟩
    obtain ⟨⟨σ, hσ, hcomp⟩, htr⟩ := h1 l hl
    have hdom := hlarge.trans (diam_closure_disk (dom l) (hsub l hl ⟨σ, hσ, hcomp⟩) l.trace htr)
    obtain ⟨q, hqN, hq⟩ := hN σ hσ (dom l) hcomp hdom
    exact mem_biUnion hqN ⟨hl, hq, hlarge⟩
  refine Finite.subset (N.finite_toSet.biUnion fun q _ => ?_) hcover
  set T := {l ∈ loopsAt K w i z h | pt (z q) ∈ dom l ∧
    δ ≤ Metric.diam (toDisk '' l.trace)} with hT
  set TE := {l ∈ T | δ/2 ≤ Metric.diam (diskPath K w z h q '' Icc (birth l q) (stop l q))}
  set TV := {l ∈ T | δ/2 ≤ Metric.diam (toDisk '' far l q)}
  have hsplit : T ⊆ TE ∪ TV := by
    intro l hl
    have h4 := (h2 l hl.1 q hl.2.1).2.2
    by_cases hE : δ/2 ≤ Metric.diam (diskPath K w z h q '' Icc (birth l q) (stop l q))
    · exact Or.inl ⟨hl, hE⟩
    · refine Or.inr ⟨hl, ?_⟩
      have := hl.2.2
      push Not at hE
      linarith
  refine Finite.subset (Finite.union ?_ ?_) hsplit
  · set e : Curve → ℝ≥0 × ℝ≥0 := fun l => (birth l q, stop l q) with he
    have hinj : InjOn e TE := by
      intro l hl l' hl' heq
      by_contra hne
      exact (h3 l hl.1.1 l' hl'.1.1 hne q hl.1.2.1 hl'.1.2.1).1 (congrArg Prod.fst heq)
    refine Finite.of_finite_image ?_ hinj
    obtain ⟨hc, c₀, hlim⟩ := path_regular K w z h hz q (hr q)
    have hex : ∀ p ∈ e '' TE, excur (radialTarget K w (z q) h) i p.1 p.2 ∧
        δ/2 ≤ Metric.diam (diskPath K w z h q '' Icc p.1 p.2) := by
      rintro p ⟨l, hl, rfl⟩
      exact ⟨(h2 l hl.1.1 q hl.1.2.1).1, hl.2⟩
    have hpair : (e '' TE).Pairwise fun p p' => Disjoint (Ioo p.1 p.2) (Ioo p'.1 p'.2) := by
      rintro p ⟨l, hl, rfl⟩ p' ⟨l', hl', rfl⟩ hne
      have hll : l ≠ l' := fun e' => hne (congrArg e e')
      exact excur_disjoint i _ _ _ _ _ (h2 l hl.1.1 q hl.1.2.1).1 (h2 l' hl'.1.1 q hl'.1.2.1).1
        (h3 l hl.1.1 l' hl'.1.1 hll q hl.1.2.1 hl'.1.2.1).1
    exact (excursions_finite _ c₀ hc hlim (e '' TE) hpair (fun p hp => (hex p hp).1.1)
      (δ/2) (half_pos hδ)).subset fun p hp => ⟨hp, (hex p hp).2⟩
  · have hprobe : ∀ l ∈ TV, ∃ m, m ∈ M ∧ pt (z m) ∈ far l q := by
      intro l hl
      rcases (h2 l hl.1.1 q hl.1.2.1).2.1 with h0 | ⟨τ, hτ, hcomp⟩
      · have := hl.2
        rw [h0, image_empty, Metric.diam_empty] at this
        linarith
      · exact hM τ hτ _ hcomp hl.2
    choose! m hm using hprobe
    have hinj : InjOn m TV := by
      intro l hl l' hl' heq
      by_contra hne
      have hdis := (h3 l hl.1.1 l' hl'.1.1 hne q hl.1.2.1 hl'.1.2.1).2
      exact Set.disjoint_left.1 hdis (hm l hl).2 (heq ▸ (hm l' hl').2)
    refine Finite.of_finite_image (M.finite_toSet.subset ?_) hinj
    rintro _ ⟨l, hl, rfl⟩
    exact (hm l hl).1

theorem n36_3 (h35 : type_of% @IGBlueprint.n35_3) (h36 : type_of% @IGBlueprint.n36_2)
    (K : ℝ) (hK : narrow K) (U : Window) (x y : Sph)
    (f : SphereMap) (hf : StripChart f (onSphere U) x y)
    (hb : Bornology.IsBounded (points U)) (z : SeedList) (hz : inHalf z) :
    ∀ᵐ h ∂(cleWord K).field K,
      (∀ a : Excursion, a.occurs K z h → ∃! l, a.completes K z h l) ∧
      ∀ ε : ℝ, 0 < ε →
        {c ∈ fullCLE K z f h | ε ≤ Metric.diam c.finiteTrace}.Finite := by
  have hK4 : 4 < K := hK.1
  have hbare : ∀ z : SeedList, inHalf z → ∀ᵐ h ∂Word.bare.field K,
      Completed K .bare 1 z h ∧ Small K .bare 1 z h := by
    intro z hz
    have hfill := (h36 K hK4).1.1
    filter_upwards [bare_exists K z h35 h36 hK hz, bare_structure K z h35 h36 hK hz,
      branches_good K .bare z h35 hK4 (bare_branching K hK4) hz _ x y f hf,
      hfill.2.2.1, hfill.2.2.2.2 z hz] with h hc hs hg hF hd
    exact ⟨hc, small_of_structure K .bare 1 z h hz (plainFill K h) hF.2.2.2.1 hF.2.2.2.2.1 hd
      hg hs⟩
  filter_upwards [usual_of_bare K z h35 hK hbare hz,
    branches_good K (cleWord K) z h35 hK4 (cle_branching K hK4) hz _ x y f hf] with h hcle hg
  refine ⟨fun a ha => ?_, fun ε hε => ?_⟩
  · obtain ⟨l, hl⟩ := hcle.1 a ha
    exact ⟨l, hl, fun l' hl' => completion_unique K (cleWord K) 2 z h a l' l hl' hl⟩
  · have hset : fullCLE K z f h =
        (fun l : Curve => l.map f) '' loopsAt K (cleWord K) 2 z h := by
      ext c
      constructor
      · rintro ⟨a, ha, l, hl, rfl⟩
        exact ⟨l, ⟨a, ha, hl⟩, rfl⟩
      · rintro ⟨l, ⟨a, ha, hl⟩, rfl⟩
        exact ⟨a, ha, l, hl, rfl⟩
    rw [hset]
    exact transport U x y f hf hb _
      (fun l hl => loop_in_half K (cleWord K) 2 z h hz (fun q => ⟨(hg q).1, (hg q).2.1⟩) l hl)
      hcle.2 ε hε

end IGBlueprint.Lib.N36_3
