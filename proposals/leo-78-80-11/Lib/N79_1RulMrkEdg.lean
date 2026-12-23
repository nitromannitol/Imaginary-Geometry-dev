import IGBlueprint.Lib.N79_1PosStaLaw
import IGBlueprint.Lib.N79_1RulMrkWrd

/-!
# Step 1b of 79.1, `MarkStep`: real points of a line of the edge

`edge_only`: let `T` be open and `Q` countable, and let the chord of the word of the line visit the points of `T ∪ Q` off its start at most at its
end. Then for almost every field of the strip `edgeLine` is simple, stays in its half disc, and visits none of these points at an interior time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1RulMrk

open IGBlueprint IGBlueprint.Lib IGBlueprint.AnnularCut
open IGBlueprint.Lib.N79_1PosSta (edgeWord edgeSteps_spec edge_equiv edgeField_meas ae_graph meas_map halfDisc_eq mem_half)
open IGBlueprint.Lib.N79_1Edge (rot halfD)

attribute [local instance] PathMeasurable.sph_borel

variable {I : AnnularCut} {p : PairParameters} {j : Bool} {c ε y : ℝ}

/-- The line from `x`, moved to its place and stopped at the first exit of the half disc. -/
def cut (c ε x : ℝ) (L : Curve) : Curve := (L.map (translate (x : ℂ))).through (halfD c ε)ᶜ

/-- The chords of a word, read through its field. -/
theorem ae_field {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) {P : Curve → Prop} (h : ∀ᵐ L ∂chordal k w, P L) :
    ∀ᵐ g ∂w.field k, P (graphPath k w g) := by
  have hpath : AEMeasurable (fun g => (graphPath k w g, g)) (w.field k) ∧ (w.field k).map (fun g => (graphPath k w g, g)) = paired k w :=
    N14_1.pathOf_graphPath hk hw (N14_1.hasLawOn_id (w.field k))
  rw [← N15_6.paired_fst hk hw, ← hpath.2] at h
  exact ae_of_ae_map hpath.1 (ae_of_ae_map measurable_fst.aemeasurable h)

/-- The stopped line is simple, stays in the half disc, and visits the given points at most at its end. -/
theorem cut_facts {x : ℝ} (hx : |x + c| < ε) {Z : Set ℝ} {L : Curve} (hL : L.Simple) (h0 : L.start = pt 0) (hc : L.trace ⊆ closure half)
    (hZ : ∀ z ∈ Z, z ≠ x → realPt (z - x) ∈ L.trace → L.finish = realPt (z - x)) :
    (cut c ε x L).Simple ∧ (cut c ε x L).run 0 = realPt x ∧ (cut c ε x L).trace ⊆ pt '' closedBall (-(c : ℂ)) ε ∧
      ∀ z ∈ Z, z ≠ x → realPt z ∈ (cut c ε x L).trace → (cut c ε x L).finish = realPt z := by
  have htc := N30_2Trace.continuous_translate (x : ℂ)
  have hti := N79Edges.translate_injective' (x : ℂ)
  obtain ⟨hTi, hT0, hT1⟩ := ExtWangWuLevel.map_simple hL htc hti
  have hT0 : (L.map (translate (x : ℂ))).start = realPt x := by
    refine hT0.trans ?_
    rw [show L.run 0 = pt 0 from h0]; show pt (0 + (x : ℂ)) = _; rw [zero_add]; rfl
  have hTt : (L.map (translate (x : ℂ))).trace ⊆ closure half := by
    rw [N30_2Trace.trace_map _ htc]
    refine (image_mono hc).trans ?_
    refine (image_closure_subset_closure_image htc).trans (closure_mono ?_)
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z + (x : ℂ), by show 0 < (z + (x : ℂ)).im; rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hz, rfl⟩
  have hpos : 0 < (L.map (translate (x : ℂ))).firstTime (halfD c ε)ᶜ := N79Edges.firstTime_pos hT0 hTt hx
  have hmem := N15_3G1Cut.firstTime_mem (L.map (translate (x : ℂ))) (halfD c ε)ᶜ
  set M := L.map (translate (x : ℂ)) with hM
  set T := M.firstTime (halfD c ε)ᶜ with hTd
  have hC0 : (cut c ε x L).run 0 = realPt x := (N1_1J.part_start _ _ _).trans hT0
  refine ⟨N4_5B.simple_part hTi le_rfl hpos hmem.2, hC0, ?_, fun z hz hzx hzt => ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact N79_1Edge.through_mem hx hC0 t ht
  · obtain ⟨t, ht, e⟩ := hzt
    rcases ht.2.eq_or_lt with rfl | ht1
    · exact e
    exfalso
    have e1 : M.run (T * t) = realPt z := (N1_1.part_run M hmem ht).symm.trans e
    have hTt1 : T * t < 1 := (mul_le_of_le_one_left ht.1 hmem.2).trans_lt ht1
    have hTI : T * t ∈ unitInterval := ⟨mul_nonneg hmem.1 ht.1, hTt1.le⟩
    have h2 : realPt z ∈ M.trace := ⟨_, hTI, e1⟩
    rw [hM, N30_2Trace.trace_map _ htc] at h2
    obtain ⟨q, hq, hqe⟩ := h2
    have h3 : translate (x : ℂ) (realPt (z - x)) = realPt z := by
      show pt (((z - x : ℝ) : ℂ) + (x : ℂ)) = pt (z : ℂ)
      congr 1; push_cast; ring
    have h4 : q = realPt (z - x) := hti (hqe.trans h3.symm)
    have h5 : M.run 1 = realPt z := by
      rw [hT1, show L.run 1 = realPt (z - x) from hZ z hz hzx (h4 ▸ hq), h3]
    exact hTt1.ne (hTi hTI ⟨zero_le_one, le_rfl⟩ (e1.trans h5.symm))

/-- Interior times of the turned curve are interior times of the curve. -/
theorem rot_time {C : Curve} (hC : C.Simple) {τ : ℝ} (hτ : τ ∈ Ioo (0:ℝ) 1) : ∃ u ∈ Ioo (0:ℝ) 1, (C.map rot).run τ = rot (C.run u) := by
  obtain ⟨φ, -, hs, h0, h1, hr⟩ := N79_1Edge.exists_rot_clock hC
  obtain ⟨u, hu⟩ := hs ⟨τ, hτ.1.le, hτ.2.le⟩
  have hv : ((φ u : unitInterval) : ℝ) = τ := congrArg Subtype.val hu
  refine ⟨u, ⟨lt_of_le_of_ne u.2.1 fun e => ?_, lt_of_le_of_ne u.2.2 fun e => ?_⟩, by rw [← hv, hr]⟩
  · have e' : u = 0 := Subtype.ext e.symm
    rw [e', h0] at hv; exact hτ.1.ne hv
  · have e' : u = 1 := Subtype.ext e
    rw [e', h1] at hv; exact hτ.2.ne' hv

/-- **Real points of a line of the edge.** -/
theorem edge_only (hp : p.good) (hI : I.marked) (h0 : 0 < ε) (hε : 2*ε < min π I.modulus) (hy : |y - c| < ε)
    (hW : (edgeWord p I j c ε y).ready) {T Q : Set ℝ} (hT : IsOpen T) (hQ : Q.Countable)
    (hL : ∀ᵐ L ∂chordal p.q (edgeWord p I j c ε y), ∀ z ∈ T ∪ Q, z ≠ -y → realPt (z - -y) ∈ L.trace → L.finish = realPt (z - -y)) :
    ∀ᵐ h ∂I.gaussian p, (I.edgeLine p j c ε y h).Simple ∧ ∀ τ ∈ Ioo (0:ℝ) 1,
      (∃ z : ℂ, (I.edgeLine p j c ε y h).run τ = pt (-Complex.I * z) ∧ ‖z + c‖ ≤ ε) ∧
        ∀ z ∈ T ∪ Q, (I.edgeLine p j c ε y h).run τ ≠ pt (-Complex.I * z) := by
  obtain ⟨hv, -⟩ := edgeSteps_spec p I c ε
  have hx : |-y + c| < ε := by rw [show -y + c = -(y - c) by ring, abs_neg]; exact hy
  set F := Classical.epsilon (I.EdgeVersion p j c ε y) with hF
  obtain ⟨hFm, hFe⟩ : I.EdgeVersion p j c ε y F :=
    Classical.epsilon_spec (HalfDiscLine.exists_stopped_line_reader hp.1 hv (-y) (pathAngle p j) c ε hW hx)
  set N : Set Curve := {C | (C.trace ⊆ pt '' closedBall (-(c : ℂ)) ε ∧ C.Simple ∧ C.run 0 = realPt (-y)) ∧
    (∀ a b : ℚ, Icc (a : ℝ) b ⊆ T \ {-y} → EndsIn (realPt '' Icc (a : ℝ) b) C) ∧ ∀ z ∈ Q \ {-y}, EndsIn {realPt z} C} with hN
  have hNm : MeasurableSet N := by
    refine ((N79_1Graphs.measurableSet_trace_subset ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed).inter
      (N4_5I.measurableSet_simple.inter (N1_1.measurable_run 0 (measurableSet_singleton _)))).inter (.inter ?_ ?_)
    · have e : {C : Curve | ∀ a b : ℚ, Icc (a : ℝ) b ⊆ T \ {-y} → EndsIn (realPt '' Icc (a : ℝ) b) C} =
          ⋂ (a : ℚ) (b : ℚ) (_ : Icc (a : ℝ) b ⊆ T \ {-y}), {C | EndsIn (realPt '' Icc (a : ℝ) b) C} := by
        ext C; simp only [mem_ofPred_eq, mem_iInter]
      show MeasurableSet {C : Curve | ∀ a b : ℚ, Icc (a : ℝ) b ⊆ T \ {-y} → EndsIn (realPt '' Icc (a : ℝ) b) C}
      rw [e]
      exact .iInter fun a => .iInter fun b => .iInter fun _ => measurableSet_endsIn (closed_seg _ _)
    · have e : {C : Curve | ∀ z ∈ Q \ {-y}, EndsIn {realPt z} C} = ⋂ z ∈ Q \ {-y}, {C | EndsIn {realPt z} C} := by
        ext C; simp only [mem_ofPred_eq, mem_iInter]
      show MeasurableSet {C : Curve | ∀ z ∈ Q \ {-y}, EndsIn {realPt z} C}
      rw [e]
      exact .biInter (hQ.mono sdiff_subset) fun z _ => measurableSet_endsIn isClosed_singleton
  have hlaw := N79Transfer.field_law hp.1.1 hv (-y) (pathAngle p j) hW
  have hb : ∀ᵐ g ∂(I.edgeSteps p c ε).law, F (restrictField (halfDisc c ε) g) ∈ N := by
    have h1 := ae_of_ae_map hlaw.1.1 (hlaw.1.2 ▸ ae_field hp.1.1 hW.1 hL)
    have h2 := ae_of_ae_map hlaw.1.1 (hlaw.1.2 ▸ ae_graph hp.1 hW)
    filter_upwards [hFe, h1, h2] with g e1 e2 e3
    obtain ⟨g1, g2, g3, g4⟩ := cut_facts hx e3.1 e3.2.1 e3.2.2 e2
    have e4 : F (restrictField (halfDisc c ε) g) =
        cut c ε (-y) (graphPath p.q (edgeWord p I j c ε y) (N79Transfer.shift p.q (-y) (pathAngle p j) g)) := by
      rw [e1, hlaw.2 g]; rfl
    rw [e4]
    refine ⟨⟨g3, g1, g2⟩, fun a b hab => ?_, fun z hz => ?_⟩
    · by_contra hn
      obtain ⟨h5, h6⟩ := not_or.1 hn
      obtain ⟨_, h7, z, hz, rfl⟩ := not_not.1 h6
      exact h5 ⟨z, hz, (g4 z (.inl (hab hz).1) (hab hz).2 h7).symm⟩
    · by_contra hn
      obtain ⟨h5, h6⟩ := not_or.1 hn
      obtain ⟨_, h7, rfl⟩ := not_not.1 h6
      exact h5 (g4 z (.inr hz.1) hz.2 h7)
  have hle : halfDisc c ε ≤ hWin := by rw [halfDisc_eq]; exact fun z hz => (mem_half.1 hz).2
  have h1 : ∀ᵐ k ∂(I.edgeSteps p c ε).law.map (restrictField (halfDisc c ε)), F k ∈ N :=
    (ae_map_iff (N79Transfer.measurable_restrict hle).aemeasurable (hFm hNm)).2 hb
  have h2 := ae_of_ae_map (edgeField_meas (p := p) (c := c) hI h0 hε).aemeasurable ((edge_equiv p hI h0 hε).1.ae_le h1)
  filter_upwards [h2] with h hh
  obtain ⟨⟨g1, g2, g3⟩, g4, g5⟩ := hh
  have e : I.edgeLine p j c ε y h = (F (I.edgeField p h c ε)).map rot :=
    N79_1Edge.map_eq_rot fun t ht => N79_1Edge.ne_infty_of_mem (g1 ⟨t, ht, rfl⟩)
  rw [e]
  refine ⟨N79_1Edge.rot_simple g2, fun τ hτ => ?_⟩
  obtain ⟨u, hu, eu⟩ := rot_time g2 hτ
  have huI : u ∈ unitInterval := ⟨hu.1.le, hu.2.le⟩
  rw [eu]
  refine ⟨?_, fun z hz ez => ?_⟩
  · obtain ⟨z, hz, ez⟩ := g1 ⟨u, huI, rfl⟩
    refine ⟨z, by rw [← ez]; rfl, ?_⟩
    rwa [mem_closedBall, dist_eq_norm, sub_neg_eq_add] at hz
  · have e1 : (F (I.edgeField p h c ε)).run u = realPt z := N79_1Edge.injective_rot ez
    have hzt : realPt z ∈ (F (I.edgeField p h c ε)).trace := ⟨u, huI, e1⟩
    have hzy : z ≠ -y := by
      rintro rfl
      exact hu.1.ne (g2 ⟨le_rfl, zero_le_one⟩ huI (g3.trans e1.symm))
    have hfin : (F (I.edgeField p h c ε)).finish = realPt z := by
      rcases hz with hz | hz
      · exact only_end (hT.sdiff isClosed_singleton) g4 ⟨hz, hzy⟩ hzt
      · rcases g5 z ⟨hz, hzy⟩ with h5 | h5
        · exact h5
        · exact absurd ⟨_, hzt, rfl⟩ h5
    exact hu.2.ne (g2 huI ⟨zero_le_one, le_rfl⟩ (e1.trans hfin.symm))

end IGBlueprint.Lib.N79_1RulMrk
