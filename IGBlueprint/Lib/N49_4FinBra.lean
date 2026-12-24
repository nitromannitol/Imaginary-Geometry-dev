import IGBlueprint.Lib.N49_4FinDet

/-!
# Node 49.4: the branches to boundary points

`chd_ae`: almost surely the chord has the properties `Chd`. `through_eq`: a branch to a boundary point which agrees with the chord up to the
split is the chord up to its first visit. `targetStep`: the last clause of 49.4.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N49_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N36_2Fin (Past Sv)
open IGBlueprint.Lib.N51_1Fin.Tre (trace_past)

local notation "I" => unitInterval

/-- **The chord of a filling word.** -/
theorem chd_ae {K : ℝ} {w : Word} (hK : narrow K) (hw : w.filling K) : ∀ᵐ g ∂w.field K, Chd (graphPath K w g) := by
  have hK0 : 0 < K := by linarith [hK.1]
  filter_upwards [N51_1Fin.Tre.graph_runs hK0 hw.1, N49_3Fin.graph_side hK0 hw.1, visitStep K w hK hw] with g h1 h2 h3
  exact ⟨h1, h2.1, h2.2.2, h3⟩

theorem first_pole {c : Curve} (h : N36_2Fin.Ends c pole) : c.firstTime {pole} = 1 :=
  le_antisymm (N16_1Fin.firstTime_le ⟨zero_le_one, le_rfl⟩ h.1) (N16_1Fin.le_firstTime ⟨zero_le_one, le_rfl⟩ fun s hs e => (h.2 s hs e).ge)

theorem through_pole {c : Curve} (h : N36_2Fin.Ends c pole) : c.through {pole} = c := by
  unfold Curve.through
  rw [first_pole h, N1_1.part_zero_one]

theorem Chd.avail {c : Curve} (h : Chd c) {v : Sph} (hv : v ∈ frontier half) {t : ℝ} (ht : t ∈ Ico 0 (c.firstTime {v})) :
    availableTogether half v pole c t := by
  have h1 := N17_2Step.firstTime_spec (h.bd hv)
  have ht1 : t ∈ Ico (0:ℝ) 1 := ⟨ht.1, ht.2.trans_le h1.1.2⟩
  have hP : v ∉ Past c t := by
    rintro ⟨r, hr, e⟩
    exact absurd (N16_1Fin.firstTime_le ⟨hr.1, hr.2.trans ht1.2.le⟩ e) (not_le.2 (hr.2.trans_lt ht.2))
  have hvc := frontier_subset_closure hv
  have e := trace_past c (ico ht1)
  refine ⟨by rw [e]; exact hP, by rw [e]; exact h.pole_off ht1.2, Sv (Past c t) pole, by rw [e]; exact h.comp ht1.2, ?_, (h.cell ht1.2).mem_closure⟩
  rw [← h.free ht1 hvc hP (h.bd hv)]
  exact (N36_2Fin.exists_cell (N36_2Fin.isClosed_past c t) hvc hP).mem_closure

/-- **The branch is the chord up to its first visit of the target.** -/
theorem Chd.through_eq {b c : Curve} (h : Chd c) {v : Sph} (hv : v ∈ frontier half) (hE : N36_2Fin.Ends b v)
    (hs : b.toSplit half v pole = c.toSplit half v pole) : b = c.through {v} := by
  have h1 := N17_2Step.firstTime_spec (h.bd hv)
  obtain ⟨s1, s2⟩ := N36_2Fin.split_facts c v pole
  obtain ⟨b1, -⟩ := N36_2Fin.split_facts b v pole
  set σ' := sSup (insert 0 {t ∈ I | availableTogether half v pole c t}) with hσ'
  set σ := sSup (insert 0 {t ∈ I | availableTogether half v pole b t}) with hσ
  have e1 : σ' = c.firstTime {v} := by
    refine le_antisymm (csSup_le ⟨0, Or.inl rfl⟩ ?_) (le_of_forall_lt fun a ha => ?_)
    · rintro t (rfl | ⟨ht, hav⟩)
      · exact h1.1.1
      · by_contra hn
        refine hav.1 ?_
        rw [trace_past c ht, ← h1.2]
        exact ⟨_, ⟨h1.1.1, (not_le.1 hn).le⟩, rfl⟩
    · rcases lt_or_ge a 0 with h2 | h2
      · exact h2.trans_le s1.1
      · obtain ⟨a', h3, h4⟩ := exists_between ha
        exact h3.trans_le (s2 a' ⟨h2.trans h3.le, h4.le.trans h1.1.2⟩ (h.avail hv ⟨h2.trans h3.le, h4⟩))
  have e2 : b.part 0 σ = c.part 0 (c.firstTime {v}) := by rw [← e1]; exact hs
  have e3 : b.run σ = v := by
    rw [← N31_6.finish_part b 0 σ, e2, N31_6.finish_part]; exact h1.2
  have e4 : σ = 1 := hE.2 σ b1 e3
  rw [e4, N1_1.part_zero_one] at e2
  exact e2

theorem frontier_ne_half {v : Sph} (hv : v ∈ frontier half) : v ∉ half := by
  rw [N36_2Fin.isOpen_half.frontier_eq] at hv; exact hv.2

/-- **The step `TargetStep`**, the last clause of 49.4. -/
theorem targetStep : TargetStep := by
  intro h35 K w hK hw v hv
  have hb := filling_branching hK hw
  by_cases h0 : v = pt 0
  · subst h0
    filter_upwards [chd_ae hK hw] with g hg
    have e : (graphPath K w g).firstTime {pt 0} = 0 :=
      le_antisymm (N16_1Fin.firstTime_le ⟨le_rfl, zero_le_one⟩ hg.start) (N37_3.firstTime_mem _ _).1
    unfold targetBranch Curve.through
    rw [ite_eq_left rfl, e]
    refine N1_2.ofFun_congr fun s hs => ?_
    rw [sub_self, zero_mul, add_zero]; exact hg.start.symm
  by_cases hp : v = pole
  · subst hp
    filter_upwards [chd_ae hK hw] with g hg
    rw [through_pole hg.runs.1]
    unfold targetBranch
    rw [ite_eq_right h0, ite_eq_left rfl]
  filter_upwards [chd_ae hK hw, N51_1Fin.Tre.branch_runs hK hb hv h0,
    N51_1Fin.Tre.split_ae h35 hK hb (frontier_subset_closure hv) pole_cl hp] with g h1 h2 h3
  refine h1.through_eq hv h2.1 (h3.trans ?_)
  unfold targetBranch
  rw [ite_eq_right (show pole ≠ pt 0 from OnePoint.infty_ne_coe _), ite_eq_left rfl]

end IGBlueprint.Lib.N49_4Fin
