import IGBlueprint.Lib.N11_4TrimRegionHull
import IGBlueprint.Lib.N11_4ArcMiss
import IGBlueprint.Lib.N11_4TrimBarrier

/-!
# Node 11.4: the far tail of a flank

`farTail` is the flank from its gate back to the first visit of a level circle.  Two facts about it.
Behind the last visit of the gate a flank which uses a label and whose initial part lies in the compact
family of an edge is never deeper than `5 L`.  And the far tail runs on the flank between the last visit
of the circle and the gate.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real unitInterval ComplexConjugate

namespace IGBlueprint.Lib.N11_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg

/-- **Behind the gate a flank is not deep.** -/
theorem tw_past_gate {A : ArcLabel} (hB : A.B.valid) {e : End} {d : ℝ} {c : Curve}
    (hc : halfChord c) (hs : c.Simple) (h : Uses A e (zoomEnd e d c)) {K : Set Curve} {L n m : ℝ}
    (L0 : 0 < L) (hK : ∀ k ∈ K, Staged e L k) (mL : -(5 * L) ≤ m)
    (hst : startIn K e n m (centralPart A e (zoomEnd e d c))) {θ : ℝ}
    (hθ : LastIn (e.outward c) (A.gate e d) θ) :
    ∀ u ∈ Icc θ 1, (e.outward c).run u ∉ e.near (d + 5 * L) := by
  set δ : SphereMap := dilation (Real.exp (-(e.sign * d))) with hδ
  have δc : Continuous δ := N17_2Rev.continuous_dilation (Real.exp_pos _)
  have back : ∀ z, dilation (Real.exp (e.sign * d)) (δ z) = z := fun z => dil_cancel _ z
  have δi : Function.Injective δ := fun p q h => by rw [← back p, ← back q, h]
  have hrev : ∀ x : Curve, (x.map δ).rev = x.rev.map δ := fun x =>
    N3_2.rev_map isCompact_univ (subset_univ _) δc.continuousOn
  have hout : e.outward (zoomEnd e d c) = (e.outward c).map δ := by
    show e.outward (c.map δ) = _
    unfold End.outward
    split
    · rfl
    · exact hrev c
  have hA : (e.outward c).Simple := (outward_facts hs hc e).1
  set a := e.outward c with had
  obtain ⟨κ, hκ, haδ, hrun⟩ := map_clock hA δc δi
  rw [← hout] at haδ hrun
  set a' := e.outward (zoomEnd e d c) with ha'
  have hcp : centralPart A e (zoomEnd e d c) = A.B.fromV a' := rfl
  rw [hcp] at hst
  obtain ⟨τ, τI, hτK, -, hτ⟩ := hst
  -- the part of the flank from the box on
  obtain ⟨T, q0, cut, -, hv⟩ := N11_3Fin.exists_cut hB a'
  have hz := N11_3Fin.run_cont a'
  have hq0 : q0 ∈ unitInterval := ⟨cut.σ_mem.1, cut.σ_mem.2.trans cut.T_mem.2⟩
  have hf : A.B.fromV a' = N11_3Fin.seg a'.run q0 1 := by
    unfold EndBox.fromV
    rw [cut.toV]
    have h := N11_3Fin.seg_after (F := a'.run) hz N11_3Fin.I0 N11_3Fin.I1 hq0
    rw [← N11_3Fin.seg_run a', show (0 : ℝ) + (1 - 0) * q0 = q0 by ring] at h
    exact h
  set z := A.B.fromV a' with hzd
  have htr : z.trace = a'.run '' Icc q0 1 := by
    rw [hf, N11_3Fin.seg_trace hz hq0 N11_3Fin.I1, uIcc_of_le hq0.2]
  intro u hu
  have θI : θ ∈ unitInterval := Ioo_subset_Icc_self hθ.mem
  have uI : u ∈ unitInterval := ⟨θI.1.trans hu.1, hu.2⟩
  obtain ⟨s, hs', es⟩ : ∃ s ∈ unitInterval, κ s = u := by
    have k := intermediate_value_Icc zero_le_one hκ.cont
    rw [hκ.zero, hκ.one] at k
    exact k uI
  have q0s : q0 ≤ s := by
    rcases hq0.1.eq_or_lt with h0 | h0
    · rw [← h0]
      exact hs'.1
    have kqv : κ q0 ∈ unitInterval := hκ.maps hq0
    have hg : a.run (κ q0) ∈ A.gate e d :=
      ⟨a'.run q0, hv h0, by rw [hrun q0 hq0, back]⟩
    have le : κ q0 ≤ θ := not_lt.1 fun k => hθ.out _ ⟨k, kqv.2⟩ hg
    exact (hκ.mono.le_iff_le hq0 hs').1 (es ▸ le.trans hu.1)
  have hmem : a'.run s ∈ z.trace := by
    rw [htr]
    exact ⟨s, ⟨q0s, hs'.2⟩, rfl⟩
  -- no point of that part is deep
  have shallow : a'.run s ∉ e.near (5 * L) := by
    obtain ⟨w, wI, ew⟩ := hmem
    rcases le_or_gt w τ with wτ | wτ
    · have q : a'.run s ∈ (z.part 0 τ).trace := by
        rw [N15_1.trace_part z le_rfl τI.1 τI.2]
        exact ⟨w, ⟨wI.1, wτ⟩, ew⟩
      intro k
      exact (hK _ hτK).1.le_bot ⟨q, subset_closure k⟩
    · have k := hτ w ⟨wτ.le, wI.2⟩
      rw [ew] at k
      refine fun near5 => k ?_
      rcases near5 with h0 | ⟨hp, hlt⟩
      · exact Or.inl h0
      · exact Or.inr ⟨hp, lt_of_lt_of_le hlt (by linarith)⟩
  intro hn
  refine shallow ?_
  have ea : a.run u = dilation (Real.exp (e.sign * d)) (a'.run s) := by
    rw [hrun s hs', es, back]
  induction hq : e.turn (a'.run s) using OnePoint.rec with
  | infty =>
    have : e.turn (a.run u) = pole := by
      rw [ea, turn_dil, hq]
      exact dil_pole _
    rcases hn with h0 | ⟨hp, -⟩
    · rw [this] at h0
      exact (OnePoint.infty_ne_coe _ h0).elim
    · exact (hp this).elim
  | coe w =>
    have e1 : e.turn (a.run u) = pt ((Real.exp (-d) : ℂ) * w) := by
      rw [ea, turn_dil, hq]
      exact dil_pt _ _
    have k := (tw_near_iff e1).1 hn
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      show -(d + 5 * L) = -d + -(5 * L) by ring, Real.exp_add] at k
    exact (tw_near_iff hq).2 (lt_of_mul_lt_mul_left k (Real.exp_pos _).le)

/-- **The far tail runs on the flank from the last visit of the circle to the gate.** -/
theorem tw_far {c : Curve} (hs : c.Simple) (e : End) {G Z : Set Sph} (hG : IsClosed G) (hZ : IsClosed Z)
    {θ l : ℝ} (hθ : LastIn (e.outward c) G θ) (hl : LastIn (e.outward c) Z l) (lθ : l ≤ θ) :
    ((c.cutTo e G).rev.through Z).finish = (e.outward c).run l ∧
      ((c.cutTo e G).rev.through Z).trace ⊆ (e.outward c).run '' Icc l θ := by
  have ha : (e.outward c).Simple := by
    unfold End.outward
    split
    · exact hs
    · exact N14_1.simple_rev hs
  set a := e.outward c with had
  have θI : θ ∈ unitInterval := Ioo_subset_Icc_self hθ.mem
  have lI : l ∈ unitInterval := Ioo_subset_Icc_self hl.mem
  have hb : a.rev.Simple := N14_1.simple_rev ha
  obtain ⟨h1, -⟩ := rev_first_of_last ha hG θI hθ.hit hθ.out
  set τ := a.rev.firstTime G with hτ
  have τI : τ ∈ unitInterval := N15_3G1Cut.firstTime_mem _ _
  have e1 : (c.cutTo e G).rev = a.rev.part τ 1 := by
    have e0 : c.cutTo e G = (a.rev.part τ 1).rev := by
      show (a.rev.after (a.rev.through G)).rev = _
      rw [N14_1.after_through_simple hb G]
    rw [e0, rev_rev']
  rw [e1]
  obtain ⟨ψ, hψ, -, hrun⟩ := rev_clock ha
  have τ1 : τ < 1 := by
    refine lt_of_le_of_ne τI.2 fun k => ?_
    have e2 : a.rev.run 1 = a.run θ := k ▸ h1
    rw [hrun 1 unitInterval.one_mem, hψ.one, sub_self] at e2
    have := ha unitInterval.zero_mem θI e2
    exact hθ.mem.1.ne this
  obtain ⟨α, hα, α0, α1⟩ := along_part hb τI unitInterval.one_mem τ1
  set b := a.rev.part τ 1 with hbd
  set χ : ℝ → ℝ := fun w => 1 - ψ (α w) with hχ
  have brun : ∀ w ∈ unitInterval, b.run w = a.run (χ w) := fun w hw => by
    rw [hα.run w hw, hrun _ (hα.maps w hw)]
  have χI : ∀ w ∈ unitInterval, χ w ∈ unitInterval := fun w hw => by
    have k := hψ.maps (hα.maps w hw)
    exact ⟨sub_nonneg.2 k.2, sub_le_self _ k.1⟩
  have chanti : StrictAntiOn χ unitInterval := fun u hu v hv h =>
    sub_lt_sub_left (hψ.mono (hα.maps u hu) (hα.maps v hv) (hα.mono hu hv h)) 1
  have χc : ContinuousOn χ unitInterval :=
    continuousOn_const.sub (hψ.cont.comp hα.cont fun w hw => hα.maps w hw)
  have χ0 : χ 0 = θ := by
    have k : a.run (χ 0) = a.run θ := by
      rw [← brun 0 unitInterval.zero_mem, hα.run 0 unitInterval.zero_mem, α0, h1]
    exact ha (χI 0 unitInterval.zero_mem) θI k
  have χ1 : χ 1 = 0 := by
    show 1 - ψ (α 1) = 0
    rw [α1, hψ.one, sub_self]
  obtain ⟨wl, wlI, ewl⟩ : ∃ w ∈ unitInterval, χ w = l := by
    have k := intermediate_value_Icc' zero_le_one χc
    rw [χ0, χ1] at k
    exact k ⟨lI.1, lθ⟩
  have hit : b.run wl ∈ Z := by
    rw [brun wl wlI, ewl]
    exact hl.hit
  set w0 := b.firstTime Z with hw0
  have w0I : w0 ∈ unitInterval := N15_3G1Cut.firstTime_mem _ _
  have hZ0 : b.run w0 ∈ Z := run_firstTime_closed hZ ⟨_, ⟨wl, wlI, rfl⟩, hit⟩
  have w0l : w0 ≤ wl := N15_3G1Cut.firstTime_le wlI hit
  have e0 : χ w0 = l := by
    refine le_antisymm (not_lt.1 fun k => ?_) (ewl ▸ chanti.antitoneOn w0I wlI w0l)
    refine hl.out _ ⟨k, (χI w0 w0I).2⟩ ?_
    rw [← brun w0 w0I]
    exact hZ0
  have ht : b.through Z = b.part 0 w0 := rfl
  rw [ht]
  refine ⟨?_, ?_⟩
  · rw [Lib.N1_1J.part_finish, brun w0 w0I, e0]
  · rw [N15_1.trace_part b le_rfl w0I.1 w0I.2]
    rintro _ ⟨w, hw, rfl⟩
    have wI : w ∈ unitInterval := ⟨hw.1, hw.2.trans w0I.2⟩
    refine ⟨χ w, ⟨e0 ▸ chanti.antitoneOn wI w0I hw.2, ?_⟩, (brun w wI).symm⟩
    exact χ0 ▸ chanti.antitoneOn unitInterval.zero_mem wI hw.1

end IGBlueprint.Lib.N11_4
