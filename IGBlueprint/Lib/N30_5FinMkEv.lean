import IGBlueprint.Lib.N30_5FinMkCut

/-!
# Node 30.5, `MarkedOn`: a complete ray and its cuts

`exT l (a, L)`: the smaller of `a` and the exit of the ray `j` from the stage `l`, read from a record in which this ray is
cut not before `a`. If the ray is cut at `min k (e k)`, `e k` the exit from the stage `k`, then for large `k` the
origin and each stage of the ray are those of the complete ray (`origin_big`, `entry_big`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_5FinMk

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_2Rec
  IGBlueprint.Lib.N30_2Meas IGBlueprint.Lib.N30_3FinAdv IGBlueprint.Lib.N30_2FinG IGBlueprint.Lib.N30_5FinHel
  IGBlueprint.Lib.N30_5Fin

/-! ### Limits which are reached -/

section Limits
variable {Ω X : Type} [MeasurableSpace X] {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- A limit which is reached at a finite time. -/
theorem evt_limit {f : Ω → X} {g : ℕ → Ω → X} (hg : ∀ k, EventuallyMeasurable m (ae P) (g k))
    (h : ∀ᵐ x ∂P, ∃ N, ∀ k ≥ N, g k x = f x) : EventuallyMeasurable m (ae P) f := by
  intro B hB
  refine EventuallyMeasurableSet.congr (t := ⋃ N, ⋂ k, ⋂ (_ : k ≥ N), g k ⁻¹' B) ?_ ?_
  · exact MeasurableSet.iUnion fun N => MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => hg k hB
  · filter_upwards [h] with x ⟨N, hN⟩
    refine propext ?_
    show f x ∈ B ↔ x ∈ ⋃ N, ⋂ k, ⋂ (_ : k ≥ N), g k ⁻¹' B
    simp only [mem_iUnion, mem_iInter, mem_preimage]
    constructor
    · intro hx; exact ⟨N, fun k hk => by rw [hN k hk]; exact hx⟩
    · rintro ⟨N', hN'⟩
      have := hN' (max N N') (le_max_right _ _)
      rwa [hN _ (le_max_left _ _)] at this

/-- A σ-algebra with all null sets. -/
theorem mem_of_ae_eq {Y : Type} [MeasurableSpace Y] {F : Ω → Y} (hm : readSigma P F ≤ m) (hm' : m ≤ mΩ) {A S : Set Ω}
    (hA : MeasurableSet[mΩ] A) (hS : MeasurableSet[m] S) (h : ∀ᵐ x ∂P, x ∈ A ↔ x ∈ S) : MeasurableSet[m] A := by
  have hS' := hm' _ hS
  have n1 : MeasurableSet[m] (S \ A) := hm _ (N22_1Fin.mem_readSigma.2 ⟨hS'.diff hA, ∅, MeasurableSet.empty,
    h.mono fun x hx => ⟨fun h1 => h1.2 (hx.2 h1.1), fun h1 => h1.elim⟩⟩)
  have n2 : MeasurableSet[m] (A \ S) := hm _ (N22_1Fin.mem_readSigma.2 ⟨hA.diff hS', ∅, MeasurableSet.empty,
    h.mono fun x hx => ⟨fun h1 => h1.2 (hx.1 h1.1), fun h1 => h1.elim⟩⟩)
  have e : A = (S \ (S \ A)) ∪ (A \ S) := by ext x; by_cases h1 : x ∈ A <;> by_cases h2 : x ∈ S <;> simp [h1, h2]
  rw [e]
  exact (hS.diff n1).union n2

theorem readSigma_le_of_evt {Y : Type} [MeasurableSpace Y] {F : Ω → Y} (hm : readSigma P F ≤ m) (hm' : m ≤ mΩ) {R : Ω → X}
    (hR : EventuallyMeasurable m (ae P) R) : readSigma P R ≤ m := by
  intro A hA
  obtain ⟨h1, C, hC, h2⟩ := N22_1Fin.mem_readSigma.1 hA
  obtain ⟨S, hS, h3⟩ := hR hC
  refine mem_of_ae_eq hm hm' h1 hS ?_
  filter_upwards [h2, h3] with x a1 a2
  exact a1.trans (iff_of_eq a2)

end Limits

/-- The infimum of the rationals after `b`, stopped at `a`. -/
theorem iInf_rat (a b : ℝ) : ⨅ q : ℚ, (if (q : ℝ) < a ∧ b ≤ (q : ℝ) then (q : ℝ) else a) = min b a := by
  have hb : ∀ q : ℚ, min b a ≤ if (q : ℝ) < a ∧ b ≤ (q : ℝ) then (q : ℝ) else a := fun q => by
    split_ifs with hh
    · exact (min_le_left _ _).trans hh.2
    · exact min_le_right _ _
  refine le_antisymm ?_ (le_ciInf hb)
  have hbd : BddBelow (range fun q : ℚ => if (q : ℝ) < a ∧ b ≤ (q : ℝ) then (q : ℝ) else a) :=
    ⟨min b a, by rintro _ ⟨q, rfl⟩; exact hb q⟩
  rcases lt_or_ge b a with hta | hta
  · rw [min_eq_left hta.le]
    refine le_of_forall_gt fun u hu => ?_
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn (lt_min hu hta)
    refine lt_of_le_of_lt (ciInf_le hbd q) ?_
    rw [ite_eq_left ⟨h2.trans_le (min_le_right _ _), h1.le⟩]
    exact h2.trans_le (min_le_left _ _)
  · rw [min_eq_right hta]
    refine (ciInf_le hbd 0).trans ?_
    split_ifs with hh
    · exact hh.1.le
    · exact le_rfl

/-! ### The exits seen in a record -/

variable {n m : ℕ} {d : Survey n} {Ω : Type} {r : SurveyRun d m Ω} {j : Fin m} {i : Fin n} {x : Ω}

section Exit
variable [NeZero n]

def exT (U : Window) (z : Fin n → ℂ) (j : Fin m) (l : ℕ) (w : ℝ × Reports n) : ℝ :=
  ⨅ q : ℚ, if (q : ℝ) < w.1 ∧ recut U z j ((q : ℝ), w.2) ∈ seesExit U z j l then (q : ℝ) else w.1

theorem measurable_exT (U : Window) (z : Fin n → ℂ) (j : Fin m) (l : ℕ) : Measurable (exT U z j l) := by
  refine Measurable.iInf fun q => Measurable.ite (MeasurableSet.inter ?_ ?_) measurable_const measurable_fst
  · exact measurableSet_lt measurable_const measurable_fst
  · exact ((measurable_recut j).comp (measurable_const.prodMk measurable_snd)) (measurableSet_seesExit _ _)

theorem exT_eq (hN : ∀ i, Rg d.p (around d.b.U (d.z i)) (r.γ x i)) (l : ℕ) {κ : Ω → RayCut} {a : ℝ}
    (hκ : (∃ b, κ x = .cut b ∧ a ≤ b) ∨ κ x = .full) :
    exT d.b.U d.z j l (a, (chg r j i κ).R x) = min (et d.b.U d.z (r.γ x) i l) a := by
  rw [← iInf_rat]
  unfold exT
  congr 1
  funext q
  have key : (q : ℝ) < a → (recut d.b.U d.z j ((q : ℝ), (chg r j i κ).R x) ∈ seesExit d.b.U d.z j l ↔
      et d.b.U d.z (r.γ x) i l ≤ q) := fun hq => by
    have h1 := (recut_upd (s := r.s x) (j := j) (i := i) (t := q) hN
      (hκ.imp_left fun ⟨b, h1, h2⟩ => ⟨b, h1, hq.le.trans h2⟩)).1
    have h2 : (chg r j i fun _ => .cut q).s x j = ⟨i, .cut q, true⟩ := Function.update_self _ _ _
    have h3 := sees_run (r := chg r j i fun _ => .cut q) (j := j) (i := i) (l := l) (σ := q) (x := x) hN
      (by rw [h2]) (by rw [h2])
    exact (iff_of_eq (congrArg (· ∈ seesExit d.b.U d.z j l) h1)).trans h3
  by_cases hq : (q : ℝ) < a
  · simp only [hq, true_and, key hq]
  · simp only [hq, false_and]

end Exit

/-! ### Late cuts -/

theorem et_mono (hN : ∀ i, Rg d.p (around d.b.U (d.z i)) (r.γ x i)) {k l : ℕ} (h : k ≤ l) :
    et d.b.U d.z (r.γ x) i k ≤ et d.b.U d.z (r.γ x) i l := ((N28_2Fin.walks_of_rg (hN i)).past h).1

theorem abs_late {U : Window} {g : Ray} (w : N25_6Fin.Walks U g) {l : ℕ} {t : ℝ} (h : Ray.endTime U g l ≤ t) :
    (g l).absolute t = g l := by
  have h1 := w.frozen l
  conv_lhs => rw [← h1, N22_1Fin.absolute_absolute_min, min_eq_right h]
  exact h1

theorem origin_congr {U : Window} {z : Fin n → ℂ} {g : Fin n → Ray} : ∀ (k : ℕ) (f f' : Fin k → Request n),
    (∀ i, ((f i).atCut = .seed ↔ (f' i).atCut = .seed) ∧ (f i).index U z g = (f' i).index U z g) →
      Request.origin U z g (List.ofFn f) = Request.origin U z g (List.ofFn f') := by
  intro k f f' h
  unfold Request.origin
  split_ifs
  · induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.ofFn_succ, List.ofFn_succ, List.find?_cons, List.find?_cons]
      by_cases h0 : (f 0).atCut = .seed
      · have h1 : ((f 0).atCut != .seed) = false := by simp [h0]
        have h2 : ((f' 0).atCut != .seed) = false := by simp [(h 0).1.1 h0]
        rw [h1, h2]
        exact ih _ _ fun i => h i.succ
      · have h1 : ((f 0).atCut != .seed) = true := by simpa using h0
        have h2 : ((f' 0).atCut != .seed) = true := by simpa using fun e => h0 ((h 0).1.2 e)
        rw [h1, h2]
        exact (h 0).2
  · rfl

/-- **The origin is seen after the first exit.** -/
theorem origin_big {k : ℕ} {a : ℝ} (h : et d.b.U d.z (r.γ x) i 0 ≤ min a (et d.b.U d.z (r.γ x) i k)) :
    (tr r j i k a).origin x = (chg r j i fun _ => .full).origin x := by
  refine origin_congr m _ _ fun k' => ?_
  by_cases hk : k' = j
  · subst hk
    have e1 : (tr r k' i k a).s x k' = ⟨i, .cut (min a (et d.b.U d.z (r.γ x) i k)), true⟩ := tr_s
    have e2 : (chg r k' i fun _ => .full).s x k' = ⟨i, .full, true⟩ := Function.update_self _ _ _
    rw [e1, e2]
    refine ⟨by simp, ?_⟩
    show (r.γ x i 0).index (min _ (et d.b.U d.z (r.γ x) i 0)) = (r.γ x i 0).index (et d.b.U d.z (r.γ x) i 0)
    rw [min_eq_right h]
  · have e1 : (tr r j i k a).s x k' = r.s x k' := Function.update_of_ne hk _ _
    have e2 : (chg r j i fun _ => .full).s x k' = r.s x k' := Function.update_of_ne hk _ _
    rw [e1, e2]
    exact ⟨Iff.rfl, rfl⟩

variable [NeZero n]

theorem entry_big {k : ℕ} {a : ℝ} (h : et d.b.U d.z (r.γ x) i 0 ≤ min a (et d.b.U d.z (r.γ x) i k)) {k' : Fin m}
    (hk : k' ≠ j) : entry ((tr r j i k a).R x) k' = entry ((chg r j i fun _ => .full).R x) k' := by
  have h1 := origin_big (j := j) h
  unfold SurveyRun.origin at h1
  unfold SurveyRun.R SurveyRun.record
  rw [entry_record, entry_record, h1]
  have e1 : (tr r j i k a).s x k' = r.s x k' := Function.update_of_ne hk _ _
  have e2 : (chg r j i fun _ => .full).s x k' = r.s x k' := Function.update_of_ne hk _ _
  rw [e1, e2]
  rfl

theorem stage_big (hN : ∀ i, Rg d.p (around d.b.U (d.z i)) (r.γ x i)) {k l : ℕ} {a : ℝ}
    (h : et d.b.U d.z (r.γ x) i l ≤ min a (et d.b.U d.z (r.γ x) i k)) :
    (entry ((tr r j i k a).R x) j).2.2.2 l = (entry ((chg r j i fun _ => .full).R x) j).2.2.2 l := by
  have h1 := origin_big (r := r) (j := j) ((et_mono hN l.zero_le).trans h)
  unfold SurveyRun.origin at h1
  unfold SurveyRun.R SurveyRun.record
  rw [entry_record, entry_record, h1]
  have e2 : (chg r j i fun _ => .full).s x j = ⟨i, .full, true⟩ := Function.update_self _ _ _
  rw [tr_s, e2]
  unfold rep1
  simp only [reduceCtorEq, ite_false]
  show ((r.γ x i l).absolute _).addIndex _ = (r.γ x i l).addIndex _
  rw [abs_late (N28_2Fin.walks_of_rg (hN i)) h]
  rfl

theorem entry_full : (entry ((chg r j i fun _ => .full).R x) j).1 = i ∧
    (entry ((chg r j i fun _ => .full).R x) j).2.1 = .full ∧ (entry ((chg r j i fun _ => .full).R x) j).2.2.1 = true := by
  have e2 : (chg r j i fun _ => .full).s x j = ⟨i, .full, true⟩ := Function.update_self _ _ _
  unfold SurveyRun.R SurveyRun.record
  rw [entry_record, e2]
  exact ⟨rfl, rfl, rfl⟩

end IGBlueprint.Lib.N30_5FinMk
