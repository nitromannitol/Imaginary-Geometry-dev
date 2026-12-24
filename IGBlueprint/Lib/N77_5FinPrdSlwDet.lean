import IGBlueprint.Lib.N77_5FinPrdSlwIns
import IGBlueprint.Lib.N77_5FinFstLenCls
import IGBlueprint.Lib.N77_3FinWay
import IGBlueprint.Lib.N77_5RayMeas

/-!
# 77.5, `SecondLaw`: what the head and the tail determine, and the readings with a parameter

`two_uniq`: the times of the tips are unique. `head_keep`, `tail_keep`: a longer head (tail) with the same other chords has the same tip.
`chords_eq`: the path is known from its chords. `run_comp`, `part_comp`: measurability with a parameter.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology

attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable
attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.Lib.N77_5FinPrd.Slw
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N77_5FinFst (Fam ch outS Nice Chord)

variable {Y X X' : Curve} {ι : Type} {L : ι → Lens} {i : ι} {s t a b a' b' : ℝ}

theorem tip_uniq (hF : Fam Y L) (hX : Nice X Y) {p : Sph} (h : TipAt Y (L i) X p a) (ha' : a' ∈ Icc (0 : ℝ) 1)
    (h' : lensMap (L i) ((ch Y (L i) X).run a') = p) : a' = a := by
  have hc := chord_of hF hX i
  exact hc.1 ha' (Ioo_subset_Icc_self h.1) (lens_inj hF hX i (hc.2.2.2 ⟨a', ha', rfl⟩) h.2.1 (h'.trans h.2.2.symm))

theorem two_uniq (hF : Fam Y L) (hX : Nice X Y) (T : Two Y (L i) X s t a b) (T' : Two Y (L i) X s t a' b') : a' = a ∧ b' = b :=
  ⟨tip_uniq hF hX T.one (Ioo_subset_Icc_self T'.one.1) T'.one.2.2, tip_uniq hF hX T.two (Ioo_subset_Icc_self T'.two.1) T'.two.2.2⟩

theorem head_keep (hF : Fam Y L) (hX : Nice X Y) (hX' : Nice X' Y) (h : ∀ j ≠ i, ch Y (L j) X' = ch Y (L j) X)
    (T : Two Y (L i) X s t a b) (T' : Two Y (L i) X' s t a' b') (hp : ((ch Y (L i) X).part 0 a).Prefix (ch Y (L i) X')) :
    (ch Y (L i) X').part 0 a' = (ch Y (L i) X).part 0 a := by
  obtain ⟨u, hu, e⟩ := hp
  obtain ⟨⟨c, κ, R⟩, -⟩ := rays hX
  obtain ⟨⟨c', κ', R'⟩, -⟩ := rays hX'
  obtain ⟨k1, -, -⟩ := keep_head hF hX hX' h T.one hu e R R'
  have r := congrArg Curve.finish e
  rw [N1_1J.part_finish, N1_1J.part_finish] at r
  have h1 : TipAt Y (L i) X' (orderedPrefix X s).finish a' := k1 ▸ T'.one
  have h2 : lensMap (L i) ((ch Y (L i) X').run u) = (orderedPrefix X s).finish := by rw [r]; exact T.one.2.2
  rw [← tip_uniq hF hX' h1 hu h2, e]

theorem tail_keep (hF : Fam Y L) (hX : Nice X Y) (hX' : Nice X' Y) (h : ∀ j ≠ i, ch Y (L j) X' = ch Y (L j) X)
    (T : Two Y (L i) X s t a b) (T' : Two Y (L i) X' s t a' b') (hp : ((ch Y (L i) X).part b 1).rev.Prefix (ch Y (L i) X').rev) :
    (ch Y (L i) X').part b' 1 = (ch Y (L i) X).part b 1 := by
  obtain ⟨v, hv, e0⟩ := hp
  obtain ⟨u, hu, e1, -⟩ := N77_3Fin.Sup.part_back (ch Y (L i) X') (a := 0) ⟨le_rfl, zero_le_one⟩ hv
  rw [N1_1.part_zero_one, e0] at e1
  have e : (ch Y (L i) X').part u 1 = (ch Y (L i) X).part b 1 := by
    have := congrArg Curve.rev e1
    rw [N14_1.rev_rev_curve, N14_1.rev_rev_curve] at this
    exact this.symm
  obtain ⟨-, d, δ, N⟩ := rays hX
  obtain ⟨-, d', δ', N'⟩ := rays hX'
  obtain ⟨k1, -, -⟩ := keep_tail hF hX hX' h T.two hu e N N'
  have r := congrArg Curve.start e
  rw [N31_6.start_part, N31_6.start_part] at r
  have h1 : TipAt Y (L i) X' (invertedReverse (orderedPrefix (invertedReverse X) t)).start b' := k1 ▸ T'.two
  have h2 : lensMap (L i) ((ch Y (L i) X').run u) = (invertedReverse (orderedPrefix (invertedReverse X) t)).start := by rw [r]; exact T.two.2.2
  rw [← tip_uniq hF hX' h1 hu h2, e]

/-- **The path is known from its chords.** -/
theorem chords_eq [Countable ι] (hF : Fam Y L) (hX : Nice X Y) (hX' : Nice X' Y) (h : ∀ j, ch Y (L j) X' = ch Y (L j) X) : X = X' := by
  refine N1_2.eq_of_fd_eq_zero (le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) (IGBlueprint.Lib.fd_nonneg _ _))
  obtain ⟨F, η, -, hc⟩ := N77_5FinFst.Len.lenses_close hF hX.ord hε
  rw [zero_add]
  exact hc X' hX'.ord fun j _ => .inl (h j)

section Meas

variable {P : Type} [MeasurableSpace P]

theorem run_comp {c : P → Curve} {u : P → ℝ} (hc : Measurable c) (hu : Measurable u) : Measurable fun p => (c p).run (u p) := by
  exact N27_4.measurable_curve_run_uncurry.comp (hu.prodMk hc)

theorem part_comp {c : P → Curve} {u v : P → ℝ} (hc : Measurable c) (hu : Measurable u) (hv : Measurable v) :
    Measurable fun p => (c p).part (u p) (v p) := by
  have e : (fun p => (c p).part (u p) (v p)) = (Curve.ofRaw ∘ fun x : RawCurve × ℝ × ℝ => N17_2Raw.piece x.1 x.2.1 x.2.2) ∘
      fun p => ((c p).rep, u p, v p) := funext fun p => N17_2Step.part_eq_piece (c p) _ _
  rw [e]
  exact (CurveBorel.continuous_ofRaw.comp N17_2Step.continuous_piece).measurable.comp
    ((CurveRepMeasurable.measurable_rep.comp hc).prodMk (hu.prodMk hv))

end Meas

end IGBlueprint.Lib.N77_5FinPrd.Slw
