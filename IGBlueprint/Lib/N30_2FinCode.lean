import IGBlueprint.Lib.N30_2FinA1
import IGBlueprint.Lib.N30_2FinPairNear

/-!
# Node 30.2: standard codes of the records, and the set of the positive requests read from the record
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal

namespace IGBlueprint.Lib.N30_2Fin

open IGBlueprint N22_1Fin N25_1Fin N30_2Rec N30_2Cpl

variable {n m : ℕ}

/-- The records of `m` requests with continuous rays. -/
def GoodRec (n m : ℕ) : Set (Reports n) :=
  {L | ∃ e : Fin m → Entry n, L = List.ofFn e ∧ ∀ i k, (e i).2.2.2 k ∈ Good}

theorem std_rec [NeZero n] : N30_2FinA1.StdOn (GoodRec n m) := by
  have h1 : N30_2FinA1.StdOn {g : Ray | ∀ k, g k ∈ Good} := N30_2FinA1.std_ray.pi
  have h2 : N30_2FinA1.StdOn ((univ : Set (Fin n)) ×ˢ (univ : Set RayCut) ×ˢ (univ : Set Bool) ×ˢ
      {g : Ray | ∀ k, g k ∈ Good}) :=
    N30_2FinA1.StdOn.univ.prod (N30_2FinA1.std_cut.prod (N30_2FinA1.StdOn.univ.prod h1))
  have h3 := h2.pi (ι := Fin m)
  refine h3.of_code (f := fun L i => entry L i) (g := fun e => List.ofFn e)
    (measurable_pi_iff.2 fun i => measurable_entry i) (measurable_ofFn fun i => measurable_pi_apply i) ?_ ?_
  · rintro _ ⟨e, rfl, he⟩ i
    show entry (List.ofFn e) i ∈ _
    rw [entry_ofFn]
    exact ⟨trivial, trivial, trivial, he i⟩
  · rintro _ ⟨e, rfl, he⟩
    show List.ofFn (fun i : Fin m => entry (List.ofFn e) i) = _
    simp only [entry_ofFn]

theorem good_addIndex {e : PlaneRay} (h : e ∈ Good) (j : ℤ) : e.addIndex j ∈ Good :=
  ⟨h.1.add continuous_const, h.2.1, h.2.2⟩

theorem good_default : (default : PlaneRay) ∈ Good :=
  ⟨continuous_const, continuous_const, continuous_const⟩

variable {d : Survey n} {f : Fin n → ℚ → ℕ → Reports n → Fld d.b.U}
  {μ : Fin n → ℚ → ℕ → Fld d.b.U} {γ : Fin n → Ray} {s : Schedule n m} {M : Fld d.b.U}

theorem Fine.rec_mem (F : Fine d f μ γ s M) : Schedule.record d.b.U d.z γ s .all ∈ GoodRec n m := by
  refine ⟨_, record_eq _ _ _ _ _, fun i k => ?_⟩
  have hg : ∀ j k, γ j k ∈ Good := fun j k => ((F.rg j).adm k).good
  by_cases h : (s i).atCut = .seed
  · have e : (rep1 d.b.U d.z γ .all (Request.origin d.b.U d.z γ (List.ofFn s)) (s i)).2.2.2 = default := ite_eq_left h
    rw [e]
    exact good_default
  · have e : (rep1 d.b.U d.z γ .all (Request.origin d.b.U d.z γ (List.ofFn s)) (s i)).2.2.2 =
        Ray.addIndex ((s i).atCut.sample (γ (s i).label)) (-(Request.origin d.b.U d.z γ (List.ofFn s))) := ite_eq_right h
    rw [e]
    refine good_addIndex ?_ _
    cases h' : (s i).atCut with
    | seed => exact absurd h' h
    | cut t => exact good_absolute (hg _ k) t
    | full => exact hg _ k

/-- The set of the positive requests, read from the record. -/
def recK [NeZero n] (U : Window) (z : Fin n → ℂ) (m : ℕ) (L : Reports n) : Set ℂ :=
  ⋃ j : {j : Fin m // (entry L j).2.1 ≠ .seed}, points U \ points (readWin U z [entry L j])

theorem seenR_rep1 (U : Window) (z : Fin n → ℂ) (γ : Fin n → Ray) (o o' : ℤ) (r : Request n) :
    seenR z (rep1 U z γ .all o r) = seenR z (rep1 U z γ .all o' r) := by
  unfold seenR rep1
  by_cases h : r.atCut = .seed
  · simp only [h, ite_true]
  · simp only [h, ite_false]
    rfl

theorem Fine.recK_eq [NeZero n] (F : Fine d f μ γ s M) :
    recK d.b.U d.z m (Schedule.record d.b.U d.z γ s .all) = cutSet d γ s := by
  have h1 : ∀ j : Fin m, points d.b.U \ points (readWin d.b.U d.z [entry (Schedule.record d.b.U d.z γ s .all) j]) =
      (s j).seen d.b.U d.z γ := by
    intro j
    have hout := outside_eq_readWin' (U := d.b.U) (z := d.z) (s := fun _ : Fin 1 => s j) .all (fun _ => F.fits j) F.rg
    have e1 : readWin d.b.U d.z [entry (Schedule.record d.b.U d.z γ s .all) j] =
        readWin d.b.U d.z (Schedule.record d.b.U d.z γ (fun _ : Fin 1 => s j) .all) := by
      have e2 : Schedule.record d.b.U d.z γ (fun _ : Fin 1 => s j) .all =
          [rep1 d.b.U d.z γ .all (Request.origin d.b.U d.z γ (List.ofFn fun _ : Fin 1 => s j)) (s j)] := by
        rw [record_eq]; simp
      rw [entry_record, e2]
      unfold readWin readSet
      simp only [List.mem_singleton, iUnion_iUnion_eq_left]
      rw [seenR_rep1]
    rw [e1, ← hout, points_outside, iUnion_const, (F.seen_closed j).closure_eq, Set.sdiff_sdiff_right_self]
    refine inter_eq_right.2 ?_
    obtain ⟨h2, h3⟩ := F.sub (fun _ : Fin 1 => j)
    have h4 := (F.thin 1 _ h2 h3).2.1
    exact (subset_iUnion (fun i : Fin 1 => ((s ∘ fun _ => j) i).seen d.b.U d.z γ) 0).trans h4
  have h2 : ∀ j : Fin m, (entry (Schedule.record d.b.U d.z γ s .all) j).2.1 = (s j).atCut := fun j => by
    rw [entry_record]; rfl
  ext w
  simp only [recK, cutSet, mem_iUnion, Subtype.exists, h1, h2]

/-- Inclusion of the set in an open set is an event of the record. -/
theorem measurableSet_recK [NeZero n] (U : Window) (z : Fin n → ℂ) (m : ℕ) (O : Window) :
    MeasurableSet {L : Reports n | recK U z m L ⊆ points O} := by
  have e : {L : Reports n | recK U z m L ⊆ points O} = ⋂ j : Fin m, {L | (entry L j).2.1 = .seed} ∪
      {L | points U \ points (readWin U z [entry L j]) ⊆ points O} := by
    ext L
    simp only [recK, mem_ofPred_eq, iUnion_subset_iff, Subtype.forall, mem_iInter, mem_union]
    exact forall_congr' fun j => ⟨fun h => or_iff_not_imp_left.2 h, fun h => or_iff_not_imp_left.1 h⟩
  rw [e]
  refine MeasurableSet.iInter fun j => ?_
  have h1 : Measurable fun L : Reports n => entry L (j : ℕ) := measurable_entry _
  have h2 : Measurable fun L : Reports n => [entry L (j : ℕ)] := by
    have := measurable_ofFn (m := 1) (F := fun (L : Reports n) (_ : Fin 1) => entry L (j : ℕ)) fun _ => h1
    simpa using this
  exact ((measurable_fst.comp (measurable_snd.comp h1)) measurableSet_seed).union
    ((measurable_readWin U z).comp h2 (measurableSet_wall_sub U O))

end IGBlueprint.Lib.N30_2Fin
