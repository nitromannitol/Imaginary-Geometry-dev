import IGBlueprint.Lib.N30_5FinMovRead

/-!
# Node 30.5, `FamilyMove`: a geometric schedule which completes every ray

Its record and the record of the family of all complete rays are functions of each other, and its integers are read from
the record and the integers of the family (`J_split`). So its conditional law is an image of that of the family
(`given_same`, `given_out`), and the lattices and the costs correspond (`cmp`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_5Fin

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_5FinMov
  IGBlueprint.Lib.N30_2Rec IGBlueprint.Lib.N30_3FinTd

variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n} {P : Measure Ω} {r : SurveyRun d m Ω}

/-- Without labels no request is positive. -/
theorem terminal_zero (h : P.restrict r.positive = 0) : r.terminalLaw P := by
  unfold SurveyRun.terminalLaw
  simp only [h]
  refine ⟨fun _ => Measure.dirac 0, ⟨aemeasurable_zero_measure, aemeasurable_zero_measure, by
    rw [Measure.map_zero]; exact aemeasurable_zero_measure, by rw [Measure.map_zero]; exact ae_zero.le trivial,
    fun A B _ _ => by simp⟩, ae_zero.le trivial⟩

/-- **`FamilyMove`**: the law of the integers of a geometric schedule which completes every ray. -/
theorem familyMove (d : Survey n) (m : ℕ) : FamilyMove d m := by
  intro Ω _ P r hO hg ho hA hF
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0
    refine terminal_zero ?_
    have h1 : r.positive = ∅ := eq_empty_of_forall_notMem fun x ⟨i, _⟩ => (r.s x i).label.elim0
    rw [h1, Measure.restrict_empty]
  have : NeZero n := ⟨hn.ne'⟩
  have hrg := (N30_2FinG.ae_rays hO.1).2
  have hz : ∀ i, d.z i ∈ points d.b.U := fun i => (hO.1.2.2.2.2.2.2.1 i).1
  have e1 : P.restrict (fam r).positive = P :=
    Measure.restrict_eq_self_of_ae_mem (ae_of_all _ fun x => ⟨⟨0, hn⟩, fam_act (r := r) (x := x) _⟩)
  have e2 : P.restrict r.positive = P := Measure.restrict_eq_self_of_ae_mem (hA.mono fun x hx => by
    obtain ⟨j, -, h2⟩ := hx ⟨0, hn⟩
    exact ⟨j, active_full h2⟩)
  unfold SurveyRun.terminalLaw at hF ⊢
  simp only [e1] at hF
  simp only [e2]
  obtain ⟨K, hK, hKl⟩ := hF
  obtain ⟨K', hKm, hKp, hKe, hK'⟩ := exists_version hK
  have hZ : AEMeasurable (fam r).Z P := hK.1
  have hrZ : AEMeasurable r.Z P := aemeasurable_record_geometric hg
  have hpick : ∀ᵐ x ∂P, pick m id (r.Z x) = (fam r).Z x := hA.mono fun x hx => by
    rw [pick_eq (e := id) hx, famZ_eq]; rfl
  -- the integers of the turned rays
  obtain ⟨g, hgm, hge⟩ := exists_fun (F := r.Z) (V := fun x => Jv d.b.U d.z (tur r x) (r.s x)) fun c =>
    (rd_Jv hZ hrg hz hg c).comp (measurable_pick id) hpick
  -- the conditional law
  let S : Reports n → Charges n → Charges m := fun w j => g w + Tm d.b.U (patZ m w) j
  have h1 := given_same hK' hKm hKp hrZ (measurable_pick (m := m) id) hpick fun A hA => rd_Z hZ hrg hz hg hA
  have hS : ∀ j, Measurable fun w => S w j := fun j =>
    hgm.add ((measurable_of_countable fun σ : Pat n m => Tm d.b.U σ j).comp measurable_patZ)
  have hJ : ∀ᵐ x ∂P, r.J x = S (r.Z x) ((fam r).J x) := hge.mono fun x hx => by
    show _ = g (r.Z x) + Tm d.b.U (patZ m (r.Z x)) _
    rw [hx, patZ_eq]; exact J_split
  refine ⟨_, given_out h1 (hKm.comp (measurable_pick id)) (fun _ => hKp _) hS hJ, ?_⟩
  filter_upwards [hKl, hKe, hpick, hJ, hA, ae_smp hO] with x h2 h3 h4 h5 h6 H
  obtain ⟨c1, c2, c3, c4⟩ := cmp h6 H
  show latticeLaw _ _ _ _ ((K' (pick m id (r.Z x))).map (S (r.Z x)))
  rw [h4, h3]
  refine latticeLaw_map (T := Tm d.b.U (pat r x)) h2 (fun b => ?_) (Tm_zero _ _) (zero_mem (fam_smp H)) c1 c2 c3 c4
  rw [h5]
  show g (r.Z x) + Tm d.b.U (patZ m (r.Z x)) _ = g (r.Z x) + Tm d.b.U (patZ m (r.Z x)) _ + _
  rw [patZ_eq, Tm_add, add_assoc]

end IGBlueprint.Lib.N30_5Fin
