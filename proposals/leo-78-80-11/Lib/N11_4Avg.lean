import IGBlueprint.Lib.N11_4AvgSid
import IGBlueprint.Lib.N11_4CupPart

/-!
# Node 11.4, the arrival of the free chord: the two gates and the core (`GateStepA`)

`side_uniform` gives a disc about each mark; `discs_dis` keeps the two discs apart; `part_of` is the partition. The clauses of
`Placed` are read off from the two components `Tn` (of the end, up to the level `4L`) and `Wn` (of a mark, from `5L` on).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric

namespace IGBlueprint.Lib.N11_4Avg

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4Arv
open IGBlueprint.Lib.N11_4Rga (lsph)

/-- The side of a gate. -/
def sd : Fin 2 → Side := ![.left, .right]

theorem sd_surj (s : Side) : ∃ i, sd i = s := by
  cases s
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩

theorem ho_ball {L : ℂ → ℂ} : lsph L '' ho ⊆ lsph L '' ball 0 1 := image_mono fun _ hw => mem_ball_zero_iff.2 hw.2

theorem inr_pos {ρ α : ℝ} (h : 0 < ρ) : 0 < inr ρ α := mul_pos h (Real.exp_pos _)

/-- **A5**: the two gates and the core, with constants which do not depend on the key. -/
theorem gateStepA : GateStepA := by
  intro J hJ r
  choose δ H hδ hH main using side_uniform hJ
  refine ⟨min (δ .left) (δ .right), max (H .left) (H .right), lt_min (hδ _) (hδ _), lt_max_of_lt_left (hH _),
    fun k a b ℓ hk hd C => ?_⟩
  have hδs : ∀ s, min (δ .left) (δ .right) ≤ δ s := fun s => by
    cases s
    · exact min_le_left _ _
    · exact min_le_right _ _
  have hHs : ∀ s, H s ≤ max (H .left) (H .right) := fun s => by
    cases s
    · exact le_max_left _ _
    · exact le_max_right _ _
  choose L ρ α D using fun s => main s r k a b ℓ hk hd C
  have hbp : ∀ s, 0 < b s := fun s => (C.short s).1.trans (C.short s).2
  have h0T : pt 0 ∈ Tn J a := zero_T hJ hk hd C
  have hzo : ∀ s, pt 0 ∉ lsph (L s) '' ball 0 1 := fun s => disjoint_left.1 (D s).off h0T
  have hLR : Disjoint (lsph (L .left) '' ho) (lsph (L .right) '' ho) :=
    discs_dis (D .left).dsc (D .right).dsc (D .left).mark (D .right).mark
      (by show (-1 : ℝ) * b .left < 0; linarith [hbp .left]) (by show 0 < (1 : ℝ) * b .right; linarith [hbp .right])
      (T_closed C (pole_T hJ C)) isPreconnected_connectedComponentIn (mem_connectedComponentIn (pole_T hJ C)) h0T
      (fun p hp => (T_sub hp).1) (D .left).off (D .right).off
  have hdis : ∀ s t : Side, s ≠ t → Disjoint (lsph (L s) '' ho) (lsph (L t) '' ho) := fun s t h => by
    cases s <;> cases t
    · exact absurd rfl h
    · exact hLR
    · exact hLR.symm
    · exact absurd rfl h
  have h0o : (0 : ℂ) ∈ ho := ⟨by simp, by simp⟩
  have CC : Caps (fun i => L (sd i)) (fun i => ρ (sd i)) :=
    { dsc := fun i => (D (sd i)).dsc
      pos := fun i => (D (sd i)).pos
      lt := fun i => (D (sd i)).lt
      dis := fun i j hij => hdis _ _ fun e => hij (by
        fin_cases i <;> fin_cases j
        · rfl
        · exact Side.noConfusion e
        · exact Side.noConfusion e
        · rfl)
      zero := fun i => hzo _ }
  have hmarks : ∀ s, ∀ w : ℂ, 0 ≤ w.im → inr (ρ s) (α s) < ‖w‖ → ‖w‖ < 1 → ∀ x : ℝ, L s w = x → x ∉ a.w.marks := by
    intro s w hw h1 h2 x hx
    refine notMem_marks ?_ fun t m hm e => ?_
    · rintro rfl
      exact hzo s ⟨w, mem_ball_zero_iff.2 h2, congrArg pt (hx.trans ofReal_zero)⟩
    · rw [C.word t] at hm
      rw [List.mem_singleton.1 hm] at e
      have e2 : lsph (L t) 0 = lsph (L s) w := congrArg pt ((D t).mark.trans (by rw [hx, ← e]))
      by_cases hst : t = s
      · subst hst
        have h3 := (D t).dsc.sinj (by simp) h2 e2
        rw [← h3, norm_zero] at h1
        exact lt_asymm h1 (inr_pos (D t).pos)
      · exact disjoint_left.1 (hdis t s hst) ⟨0, h0o, rfl⟩ ⟨w, ⟨hw, h2⟩, e2.symm⟩
  obtain ⟨core, gate, g1, g2, g3, g4, g5⟩ := part_of (a := fun i => α (sd i)) (δ := min (δ .left) (δ .right)) CC
    (fun i => (D (sd i)).wpos) (fun i => (D (sd i)).wle) (fun i => (D (sd i)).out) C.good (fun i => hmarks (sd i))
    (fun i => (min_le_left _ _).trans ((hδs _).trans (D (sd i)).wide)) (fun i => (hδs _).trans (D (sd i)).der)
  have hfit : ∀ s, ∀ w ∈ ho, lsph (L s) w ∈ fitDom ⟨a, core, gate⟩ ↔ inr (ρ s) (α s) < ‖w‖ := fun s => by
    obtain ⟨i, rfl⟩ := sd_surj s
    exact g4 i
  refine ⟨core, gate, g1, ⟨fun Y hY hYc hY0 hYf => ?_, fun W hW hWc ⟨u, hu, huf⟩ hWf => ?_, fun s y hy hyf => ?_, ?_, ?_⟩, fun i => ?_⟩
  · have hYT : Y ⊆ Tn J a := by
      have h := hY.subset_connectedComponentIn hY0 (F := closure half ∩ a.f ⁻¹' S4 J)
        fun p hp => ⟨hYc hp, subset_closure (hYf ⟨p, hp, rfl⟩)⟩
      rwa [← connectedComponentIn_eq h0T] at h
    have key := fun p (hp : p ∈ Y) => g3 p (hYc hp) fun i h => disjoint_left.1 (D (sd i)).off (hYT hp) (ho_ball h)
    exact ⟨fun p hp => (key p hp).2.1, disjoint_left.2 fun p hp => (key p hp).2.2⟩
  · obtain ⟨s, hs⟩ := far_mark hJ hk C hW hWc hWf hu huf
    refine disjoint_left.2 fun p hp h => ?_
    obtain ⟨w, w1, w2, rfl⟩ := (D s).hold p (hs hp)
    exact lt_asymm w2 ((hfit s w ⟨w1, w2.trans ((inr_lt (D s).pos (D s).wpos).trans (D s).lt)⟩).1 h)
  · -- a point of the line which is cut out lies in a small half disc, and so does the line from there to the mark
    have back : ∀ u : ℝ, realPt u ∉ fitDom ⟨a, core, gate⟩ → ∃ t, ∀ x ∈ uIcc u (t.sign * b t), x ≠ 0 ∧
        realPt x ∉ fitDom ⟨a, core, gate⟩ := by
      intro u hu
      obtain ⟨i, w, hw, e⟩ : ∃ i, realPt u ∈ lsph (L (sd i)) '' ho := by
        by_contra h
        exact hu (g3 _ (N2_9.realPt_mem_closure_half _) (not_exists.1 h)).1
      have h1 : ‖w‖ ≤ inr (ρ (sd i)) (α (sd i)) := not_lt.1 fun h => hu (e ▸ (hfit _ w hw).2 h)
      refine ⟨sd i, fun x hx => ?_⟩
      obtain ⟨v, hv, hvw, ev⟩ := line_back (D (sd i)).dsc hw (OnePoint.coe_injective e) (D (sd i)).mark hx
      refine ⟨?_, fun h => ?_⟩
      · rintro rfl
        exact hzo (sd i) (ho_ball ⟨v, hv, congrArg pt (ev.trans ofReal_zero)⟩)
      · have h2 : lsph (L (sd i)) v ∈ fitDom ⟨a, core, gate⟩ := by
          rw [show lsph (L (sd i)) v = realPt x from congrArg pt ev]; exact h
        exact absurd ((hfit _ v hv).1 h2) (not_lt.2 (hvw.trans h1))
    have hne : realPt (s.sign * b s) ∉ fitDom ⟨a, core, gate⟩ := fun h => by
      have h2 : lsph (L s) 0 ∈ fitDom ⟨a, core, gate⟩ := by
        rw [show lsph (L s) 0 = realPt (s.sign * b s) from congrArg pt (D s).mark]; exact h
      have h3 := (hfit s 0 h0o).1 h2
      rw [norm_zero] at h3
      exact lt_asymm h3 (inr_pos (D s).pos)
    have hl := hbp .left
    have hr := hbp .right
    rcases lt_trichotomy (b s) |y| with h | h | h
    · exact Or.inl h
    · refine absurd hyf ?_
      have e : y = s.sign * b s := by
        rw [h]
        cases s
        · have : 0 < (-1 : ℝ) * y := hy
          rw [abs_of_neg (by linarith)]; show y = -1 * -y; ring
        · have : 0 < (1 : ℝ) * y := hy
          rw [abs_of_pos (by linarith)]; show y = 1 * y; ring
      rw [e]; exact hne
    · refine Or.inr ⟨h, fun u hu => by_contra fun hn => ?_⟩
      obtain ⟨t, ht⟩ := back u hn
      cases s
      · have h3 : 0 < (-1 : ℝ) * y := hy
        have h4 : y < 0 := by linarith
        rw [abs_of_neg h4] at h
        rw [uIcc_of_ge h4.le] at hu
        cases t
        · exact (ht y (mem_uIcc.2 (Or.inr ⟨by show (-1 : ℝ) * b .left ≤ y; linarith, hu.1⟩))).2 hyf
        · exact (ht 0 (mem_uIcc.2 (Or.inl ⟨hu.2, by show 0 ≤ (1 : ℝ) * b .right; linarith⟩))).1 rfl
      · have h3 : 0 < (1 : ℝ) * y := hy
        have h4 : 0 < y := by linarith
        rw [abs_of_pos h4] at h
        rw [uIcc_of_le h4.le] at hu
        cases t
        · exact (ht 0 (mem_uIcc.2 (Or.inr ⟨by show (-1 : ℝ) * b .left ≤ 0; linarith, hu.1⟩))).1 rfl
        · exact (ht y (mem_uIcc.2 (Or.inl ⟨hu.2, by show y ≤ (1 : ℝ) * b .right; linarith⟩))).2 hyf
  · have h1 : IsOpen (pt ⁻¹' (⋃ i, lsph (L (sd i)) '' N11_4Avg.hd (ρ (sd i)))ᶜ) := CC.caps_closed.isOpen_compl.preimage OnePoint.continuous_coe
    obtain ⟨ε, hε, h2⟩ := Metric.isOpen_iff.1 h1 0 fun h => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact CC.zero_off i hi
    refine ⟨ε, hε, fun z hz hz0 => ?_⟩
    rw [g2]
    exact ⟨⟨z, hz0, rfl⟩, h2 hz⟩
  · rw [g2]
    exact CC.mem_closure N17_2Chart.pole_mem CC.pole_cap
  · show |level (a.f (gate i rCenter))| ≤ _
    rw [show gate i rCenter = _ from g5 i]
    exact (D (sd i)).lev.trans (hHs _)

end IGBlueprint.Lib.N11_4Avg
