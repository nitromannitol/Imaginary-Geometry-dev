import IGBlueprint.Lib.N79_1DkfSma

/-!
# Node 79.1: `EdgeSmall`, the edge clause in half discs below any radius, for the lines of a cut

`EdgeOk`, `EdgeSmall`: the words of the other group (`proposals/open-pieces/79.1/EdgeSmall.lean`, commit 7af7395b), unchanged; `edgeSmall` is their open statement. Their line `true` is
the second line, which starts at the force mark (`I.start true`).
`small_reference`: in the reference the second line has the clause at all contacts, for all radii `1/(n+1)` (`smallAt_second`). `small_line`: so it has it for the field of the cut, up to each
level. A line of the field is a piece of such a line, and `clause_piece` gives the clause for the piece.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.EdgeSmall79

open IGBlueprint AnnularCut MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Real Classical

/-- An edge line as the edge clause of `AnnularCut.follows` uses it. -/
def EdgeOk (p : PairParameters) (I : AnnularCut) (s : Bool) : ℚ × ℚ × ℝ → Prop
  | (c,ε,y) => 0 < ε ∧ 2*(ε : ℝ) < min π I.modulus ∧ |y-c| < ε ∧
      (y = (if s then I.force else I.driver) ∨ ∃ x : ℚ, y = x) ∧
      ((I.edgeSteps p c ε).word p.q (-y) (pathAngle p s)).ready

/-- At every contact of line `true` of a cut with its inner edge, at a time `t > 0`, the line runs, around the time `t`, along a
line of the edge in a half disc of radius below any given `r`. -/
def EdgeSmall (p : PairParameters) : Prop :=
  ∀ J : AnnularCut, J.marked → J.separated → ∀ᵐ h ∂J.gaussian p, ∀ A : Curve, J.lineBefore p h true A →
    ∀ r : ℝ, 0 < r → ∀ t ∈ Ioo (0:ℝ) 1, A.run t ∈ J.base →
      ∃ (c ε : ℚ) (y a b : ℝ), EdgeOk p J true (c,ε,y) ∧ (ε:ℝ) < r ∧ 0 < a ∧ a < t ∧ t < b ∧ b < 1 ∧
        (A.part a b).subarc (J.edgeLine p true c ε y h)

end IGBlueprint.EdgeSmall79

namespace IGBlueprint.Lib.N79_1Dkm

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Dkf
open IGBlueprint.Lib.N79_1FedSnd (refWordAt RefLineAt snd_law EdgeAtS refWordAt_ordered)

/-- The clause at all contacts, for all radii `1/(n+1)`. -/
def SmallOn (p : PairParameters) (I : AnnularCut) (h : Fld I.window) (A : Curve) : Prop :=
  ∀ n : ℕ, ∀ t ∈ Ico (0:ℝ) 1, A.run t ∈ I.base → EdgeAtS true p I h A t (1 / ((n:ℝ) + 1))

/-- **The second line in the reference, with the clause in small half discs.** The proof is that of `N79_1Dkf.line_reference`. -/
theorem small_reference {p : PairParameters} {I : AnnularCut} (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I) {x : ℝ} (hx : x ∈ Ioo 0 I.modulus) :
    ∃ ν : Measure (Fld (collar I (mid I x)) × Curve), IsProbabilityMeasure ν ∧ ν.fst = (refLaw p I).map (toCollar p I (mid I x)) ∧
      ∀ᵐ y ∂ν, ∀ h : Fld I.window, restrictField (collar I (mid I x)) h = y.1 → StoppedLine p I h true x y.2 ∧ SmallOn p I h y.2 := by
  have hx' : mid I x ∈ Ioo 0 I.modulus := by unfold mid; exact ⟨by linarith [hx.1, hx.2], by linarith [hx.2]⟩
  obtain ⟨-, L, hL⟩ := N21_1Final.n21_1 p.q 0 (refC p) hp.1.1
  have ha := refWordAt_ordered p I hp hI hs ht true
  have hl : (refWordAt p I true).legal := N79_1FedSnf.fore_legal hp hI hs ht
  have hprob : IsProbabilityMeasure (L (refWordAt p I true)) := hL.1.2 _ ha
  have h1 : (L (refWordAt p I true)).map Prod.fst = radial p.q 0 (refWordAt p I true) := by
    simpa only [zero_div] using (hL.2 _ ha).1.1
  have h2 : (L (refWordAt p I true)).map Prod.snd = refLaw p I := snd_law p I hp hI hs ht hL true
  obtain ⟨hd, hi, hm, hb⟩ := ref_chart p I hp hI hs ht _ hx'
  have hT : Measurable (toCollar p I (mid I x)) := N27_1.measurable_pullAdd_fixed hd hi hm hb
  obtain ⟨G, hG, hline0⟩ := N79_1FedSnf.fore_curve p I hp hI hs ht x hx
  have hline : ∀ᵐ r ∂radial p.q 0 (refWordAt p I true), RefLineAt I x r true (G r) :=
    hline0.mono fun _ hy => ⟨hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.1, hy.2.2.2.2.1, hy.2.2.2.2.2.1, fun h => absurd h (by decide), hy.2.2.2.2.2.2⟩
  let Ψ : DiskPair → Fld (collar I (mid I x)) × Curve := fun y => (toCollar p I (mid I x) y.2, G y.1)
  have hΨ : Measurable Ψ := (hT.comp measurable_snd).prodMk (hG.comp measurable_fst)
  refine ⟨(L (refWordAt p I true)).map Ψ, ⟨by rw [Measure.map_apply hΨ MeasurableSet.univ, Set.preimage_univ]; exact measure_univ⟩, ?_, ?_⟩
  · change ((L (refWordAt p I true)).map Ψ).map Prod.fst = (refLaw p I).map (toCollar p I (mid I x))
    rw [Measure.map_map measurable_fst hΨ, ← h2, Measure.map_map hT measurable_snd]
    rfl
  · rw [← h1] at hline
    have hline' : ∀ᵐ y ∂L (refWordAt p I true), RefLineAt I x y.1 true (G y.1) := ae_of_ae_map measurable_fst.aemeasurable hline
    have hcont : ∀ᵐ y ∂L (refWordAt p I true), Continuous y.1.W ∧ ∀ i, Continuous (y.1.V i) := by
      have h := N24_2.ae_radial_cont (μ := 0) hp.1.1 hl
      rw [← h1] at h
      exact ae_of_ae_map measurable_fst.aemeasurable h
    have : StandardBorelSpace (Fld (collar I (mid I x))) := LQGMetric.standardBorelSpace_distOn _
    refine ae_map_pair hΨ hcont (q := fun z => ∀ h : Fld I.window, restrictField (collar I (mid I x)) h = z.1 →
      StoppedLine p I h true x z.2 ∧ SmallOn p I h z.2) ?_
    filter_upwards [hline', line_follows (N79_1FedSnf.diskRef_of_gap foreGapStep) (followsEdgeAt_true foreGapStep) hp hI hs ht hx hL,
      ae_all_iff.2 fun n : ℕ => smallAt_second (1 / ((n:ℝ) + 1)) (by positivity) p I hp hI hs ht x hx L hL] with y hy hf hsm h hh
    exact ⟨⟨⟨hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.1, hf _ hy h hh⟩, hy.2.2.2.2.1, hy.2.2.2.2.2.1⟩, fun n => hsm n _ hy h hh⟩

/-- **The second line up to a level, with the clause in small half discs.** The proof is that of `N79_1Dkf.stopped_line`. -/
theorem small_line {p : PairParameters} {I : AnnularCut} (hp : p.good) (hI : I.marked) (hs : I.separated) {x : ℝ} (hx : x ∈ Ioo 0 I.modulus) :
    ∃ F : Fld I.window → Curve, Measurable F ∧ ∀ᵐ h ∂I.gaussian p, StoppedLine p I h true x (F h) ∧ SmallOn p I h (F h) := by
  have ht : TipRead I := hI.2.2.2.2.2.2.2.1
  have hx' : mid I x ∈ Ioo 0 I.modulus := ⟨by unfold mid; linarith [hx.1, hx.2], by unfold mid; linarith [hx.2]⟩
  obtain ⟨hμ, hle, hac⟩ := collar_equivalent p I hp hI hs ht _ hx'
  obtain ⟨ν', hν', hf, hR'⟩ := small_reference hp hI hs ht hx
  rw [← hf] at hac
  obtain ⟨ν, hν, hfst, hR⟩ := transfer (I.gaussian p) (restrictField (collar I (mid I x))) (N25_2.measurable_restrictField hle) ν' hac
    (R := fun h A => StoppedLine p I h true x A ∧ SmallOn p I h A) hR'
  have huniq : ∀ᵐ h ∂ν.fst, ∀ A B : Curve,
      (StoppedLine p I h true x A ∧ SmallOn p I h A) → (StoppedLine p I h true x B ∧ SmallOn p I h B) → A = B := by
    rw [hfst]
    filter_upwards [linesNested p I hp hI hs true] with h hn A B hA hB
    rcases hn A B hA.1.1 hB.1.1 with hAB | hBA
    · exact stopped_unique hAB hA.1.2.1 hB.1.2.2
    · exact (stopped_unique hBA hB.1.2.1 hA.1.2.2).symm
  have := point_mass ν (R := fun h A => StoppedLine p I h true x A ∧ SmallOn p I h A) hR huniq
  rwa [hfst] at this

end IGBlueprint.Lib.N79_1Dkm

namespace IGBlueprint.EdgeSmall79

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib IGBlueprint.Lib.N79_1Dkf IGBlueprint.Lib.N79_1Dkm

theorem edgeSmall (p : PairParameters) (hp : p.good) : EdgeSmall p := by
  intro I hI hs
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hx : ∀ n : ℕ, I.modulus - I.modulus / ((n : ℝ) + 2) ∈ Ioo 0 I.modulus := fun n => by
    have h2 : (1 : ℝ) < (n : ℝ) + 2 := by have := n.cast_nonneg (α := ℝ); linarith
    have h3 := div_lt_self hm h2
    have h4 : 0 < I.modulus / ((n : ℝ) + 2) := div_pos hm (by linarith)
    exact ⟨by linarith, by linarith⟩
  choose F _ hF using fun n => small_line hp hI hs (hx n)
  filter_upwards [linesNested p I hp hI hs true, ae_all_iff.2 hF] with h hn hF' A hA r hr t ht hb
  obtain ⟨M, hM, hbd⟩ := trace_bound I hm A hA.2.2.2.1
  obtain ⟨n, hn'⟩ := exists_nat_gt (I.modulus / (I.modulus - M))
  have hxn : M < I.modulus - I.modulus / ((n : ℝ) + 2) := by
    have h1 : 0 < I.modulus - M := by linarith
    have h2 : I.modulus / ((n : ℝ) + 2) < I.modulus - M := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ h1] at hn'
      nlinarith
    linarith
  have hB := hF' n
  obtain ⟨u, hu, hAe⟩ : A.Prefix (F n h) := by
    refine (hn A (F n h) hA hB.1.1).resolve_right ?_
    rintro ⟨u, hu, e⟩
    obtain ⟨w, hw, hwf⟩ := hB.1.2.1
    have h1 : pt w ∈ A.trace := by
      refine ⟨u, hu, ?_⟩
      rw [hwf, ← e, N31_6.finish_part]
    have := hbd w h1
    have hw' : w.re = I.modulus - I.modulus / ((n : ℝ) + 2) := hw
    linarith
  have hAG : (A.part 0 1).subarc (F n h) := by
    rw [N1_1.part_zero_one, ← hAe]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, u, ⟨hu.1, hu.2⟩, rfl⟩
  obtain ⟨σ, hσ, hrun, hback⟩ := N79_1Pos.time_in hA.1 hB.1.1.1 le_rfl ht.1 ht.2 le_rfl hAG
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hr
  obtain ⟨c, ε, y, a, b, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    N79_1FedSnf.clause_piece hback hσ.1.ne' (hB.2 k σ ⟨hσ.1.le, hσ.2⟩ (hrun ▸ hb))
  obtain ⟨ha, hat, hy⟩ := h5.resolve_left fun h => ht.1.ne' h.1
  exact ⟨c, ε, y, a, b, ⟨h1, h2, h4, Or.inr hy, h6⟩, h3.trans hk, ha, hat, h7, h8, h9⟩

end IGBlueprint.EdgeSmall79
