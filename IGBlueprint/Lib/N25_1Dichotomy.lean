import IGBlueprint.Schedules

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N25_1

/-- When every request in `l` is a `.seed`, `Request.report` does not depend on `U`, `z`, or `γ`. -/
theorem report_eq_of_forall_seed {n : ℕ} (U : Window) (z : Fin n → ℂ) (γ : Fin n → Ray)
    (l : RequestList n) (d : Disclosure) (hl : ∀ r ∈ l, r.atCut = .seed) :
    Request.report U z γ l d =
      l.map fun r => (r.label, RayCut.seed, r.shows d, (default : Ray)) := by
  unfold Request.report
  dsimp only
  refine List.map_congr_left fun r hr => ?_
  have hrc : r.atCut = .seed := hl r hr
  simp [hrc]

/-- Taking the first `k` entries of `List.ofFn s` equals `List.ofFn` on `Fin k` when `k ≤ l`. -/
theorem list_ofFn_take_eq {α : Type*} {l k : ℕ} (hk : k ≤ l) (s : Fin l → α) :
    (List.ofFn s).take k = List.ofFn (fun i : Fin k => s ⟨i.1, lt_of_lt_of_le i.2 hk⟩) := by
  refine List.ext_getElem ?_ ?_
  · simp [Nat.min_eq_left hk]
  · intro i hi₁ hi₂
    simp

/-- Strong induction prefix step for `Schedule.adapted ... .all`:
for every `k ≤ l`, either there is a deterministic prefix `r₀ : Fin k → Request n` of `.seed`
requests agreeing with `s` a.e., or there is a deterministic first positive index `j₀ < k`
preceded by a deterministic `.seed` prefix and having a deterministic label `i₀` and non-seed cut a.e. -/
theorem adapted_prefix_dichotomy {Ω : Type} [MeasurableSpace Ω] {n l : ℕ}
    {U : Window} {z : Fin n → ℂ} {P : Measure Ω} {γ : Ω → Fin n → Ray}
    {s : Ω → Schedule n l} (ha : Schedule.adapted U z P γ s .all) :
    ∀ (k : ℕ) (hkl : k ≤ l),
      (∃ r₀ : Fin k → Request n,
        (∀ i : Fin k, (r₀ i).atCut = .seed) ∧
        ∀ᵐ x ∂P, ∀ i : Fin k, s x ⟨i.1, lt_of_lt_of_le i.2 hkl⟩ = r₀ i) ∨
      (∃ (j₀ : Fin l) (hj₀ : j₀.1 < k) (r₀ : Fin j₀.1 → Request n) (i₀ : Fin n),
        (∀ i : Fin j₀.1, (r₀ i).atCut = .seed) ∧
        ∀ᵐ x ∂P,
          (∀ i : Fin j₀.1, s x ⟨i.1, lt_trans i.2 j₀.2⟩ = r₀ i) ∧
          (s x j₀).label = i₀ ∧ (s x j₀).atCut ≠ .seed) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact Or.inl ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      Eventually.of_forall fun _ i => Fin.elim0 i⟩
  | succ k ih =>
    intro hkl
    have hk : k ≤ l := Nat.le_of_succ_le hkl
    rcases ih hk with ⟨r₀, hr₀seed, hr₀ae⟩ | ⟨j₀, hj₀, r₀, i₀, hr₀seed, hposae⟩
    · let j : Fin l := ⟨k, hkl⟩
      have haj := ha.2 j
      obtain ⟨_, f₁, _, hf₁⟩ := haj.2.1
      let p₀ : RequestList n := List.ofFn r₀
      have hp₀seed : ∀ r ∈ p₀, r.atCut = .seed := by
        intro r hr
        obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hr
        exact hr₀seed i
      let old₀ : Reports n := p₀.map fun r => (r.label, RayCut.seed, r.shows .all, (default : Ray))
      have hold : ∀ᵐ x ∂P,
          Request.report U z (γ x) ((List.ofFn (s x)).take j.1) .all = old₀ := by
        filter_upwards [hr₀ae] with x hx
        have htake : (List.ofFn (s x)).take j.1 = p₀ := by
          change (List.ofFn (s x)).take k = List.ofFn r₀
          rw [list_ofFn_take_eq hk (s x)]
          exact congrArg List.ofFn (funext hx)
        rw [htake]
        exact report_eq_of_forall_seed U z (γ x) p₀ .all hp₀seed
      have hpair : ∀ᵐ x ∂P, ((s x j).label, decide ((s x j).atCut = .seed)) = f₁ old₀ := by
        filter_upwards [hold, hf₁] with x h1 h2
        rw [← h2, h1]
      let i₀ : Fin n := (f₁ old₀).1
      cases hb : (f₁ old₀).2
      · -- Positive at step j = k!
        refine Or.inr ⟨j, Nat.lt_succ_self k, r₀, i₀, hr₀seed, ?_⟩
        filter_upwards [hr₀ae, hpair] with x hx hp
        refine ⟨hx, ?_, ?_⟩
        · exact congrArg Prod.fst hp
        · have hdec : decide ((s x j).atCut = .seed) = false := by
            have h2 := congrArg Prod.snd hp
            simpa [hb] using h2
          exact of_decide_eq_false hdec
      · -- Seed at step j = k: recover showMark too!
        obtain ⟨_, f₂, _, hf₂⟩ := haj.2.2.1
        let now₀ : Reports n :=
          (p₀ ++ [Request.mk i₀ .seed true]).map
            fun (r : Request n) => (r.label, RayCut.seed, r.shows .all, (default : Ray))
        have hnow : ∀ᵐ x ∂P,
            Request.report U z (γ x)
              ((List.ofFn (s x)).take j.1 ++ [Request.mk (s x j).label (s x j).atCut true]) .all =
            now₀ := by
          filter_upwards [hr₀ae, hpair] with x hx hp
          have htake : (List.ofFn (s x)).take j.1 = p₀ := by
            change (List.ofFn (s x)).take k = List.ofFn r₀
            rw [list_ofFn_take_eq hk (s x)]
            exact congrArg List.ofFn (funext hx)
          have hlab : (s x j).label = i₀ := congrArg Prod.fst hp
          have hcut : (s x j).atCut = .seed := by
            have h2 := congrArg Prod.snd hp
            exact of_decide_eq_true (by simpa [hb] using h2)
          have hl_eq : (List.ofFn (s x)).take j.1 ++ [Request.mk (s x j).label (s x j).atCut true] =
              p₀ ++ [Request.mk i₀ .seed true] := by
            rw [htake, hlab, hcut]
          rw [hl_eq]
          refine report_eq_of_forall_seed U z (γ x) (p₀ ++ [Request.mk i₀ .seed true]) .all ?_
          intro r hr
          rcases List.mem_append.1 hr with hr | hr
          · exact hp₀seed r hr
          · rcases List.mem_singleton.1 hr with rfl
            rfl
        have hmark : ∀ᵐ x ∂P, (s x j).showMark = f₂ now₀ := by
          filter_upwards [hnow, hf₂] with x h1 h2
          rw [← h2, h1]
        let r₁ : Fin (k + 1) → Request n := fun m =>
          if hmk : m.1 < k then r₀ ⟨m.1, hmk⟩ else ⟨i₀, .seed, f₂ now₀⟩
        refine Or.inl ⟨r₁, ?_, ?_⟩
        · intro m
          dsimp only [r₁]
          split_ifs with hmk
          · exact hr₀seed ⟨m.1, hmk⟩
          · rfl
        · filter_upwards [hr₀ae, hpair, hmark] with x hx hp hm
          intro m
          dsimp only [r₁]
          split_ifs with hmk
          · exact hx ⟨m.1, hmk⟩
          · have hmeq : m.1 = k := by omega
            have hfin : (⟨m.1, lt_of_lt_of_le m.2 hkl⟩ : Fin l) = j := Fin.ext hmeq
            rw [hfin]
            have hlab : (s x j).label = i₀ := congrArg Prod.fst hp
            have hcut : (s x j).atCut = .seed := by
              have h2 := congrArg Prod.snd hp
              exact of_decide_eq_true (by simpa [hb] using h2)
            cases hs : s x j with
            | mk lab cut showM =>
              rw [hs] at hlab hcut hm
              simp only at hlab hcut hm
              subst hlab; subst hcut; subst hm; rfl
    · exact Or.inr ⟨j₀, Nat.lt_succ_of_lt hj₀, r₀, i₀, hr₀seed, hposae⟩

/-- Full schedule dichotomy under `Schedule.adapted ... .all`:
either the schedule is a.e. equal to a deterministic all-seed schedule (so `¬ Schedule.positive` a.e.),
or `Schedule.positive` holds a.e. with a deterministic first positive index `j₀` and label `i₀`. -/
theorem schedule_dichotomy {Ω : Type} [MeasurableSpace Ω] {n l : ℕ}
    {U : Window} {z : Fin n → ℂ} {P : Measure Ω} {γ : Ω → Fin n → Ray}
    {s : Ω → Schedule n l} (ha : Schedule.adapted U z P γ s .all) :
    (∃ s₀ : Schedule n l, (∀ i : Fin l, (s₀ i).atCut = .seed) ∧ (∀ᵐ x ∂P, s x = s₀)) ∨
    (∃ (j₀ : Fin l) (r₀ : Fin j₀.1 → Request n) (i₀ : Fin n),
      (∀ i : Fin j₀.1, (r₀ i).atCut = .seed) ∧
      ∀ᵐ x ∂P,
        (∀ i : Fin j₀.1, s x ⟨i.1, lt_trans i.2 j₀.2⟩ = r₀ i) ∧
        (s x j₀).label = i₀ ∧ (s x j₀).atCut ≠ .seed) := by
  rcases adapted_prefix_dichotomy ha l le_rfl with ⟨r₀, hr₀, hae⟩ | ⟨j₀, _, r₀, i₀, hr₀, hae⟩
  · refine Or.inl ⟨r₀, hr₀, ?_⟩
    filter_upwards [hae] with x hx
    exact funext hx
  · exact Or.inr ⟨j₀, r₀, i₀, hr₀, hae⟩

/-- On the all-seed branch, `P.restrict {x | Schedule.positive (s x)} = 0` and
`P.restrict {x | ¬ Schedule.positive (s x)} = P`. -/
theorem restrict_of_all_seed {Ω : Type} [MeasurableSpace Ω] {n l : ℕ}
    {P : Measure Ω} {s : Ω → Schedule n l} {s₀ : Schedule n l}
    (hs₀ : ∀ i : Fin l, (s₀ i).atCut = .seed) (hae : ∀ᵐ x ∂P, s x = s₀) :
    P.restrict {x | Schedule.positive (s x)} = 0 ∧
    P.restrict {x | ¬ Schedule.positive (s x)} = P := by
  have hneg : ∀ᵐ x ∂P, ¬ Schedule.positive (s x) := by
    filter_upwards [hae] with x hx ⟨i, hi⟩
    rw [hx] at hi
    exact hi (hs₀ i)
  have hnull : P {x | Schedule.positive (s x)} = 0 := by
    simpa using ae_iff.1 hneg
  refine ⟨Measure.restrict_eq_zero.2 hnull, Measure.restrict_eq_self_of_ae_mem hneg⟩

/-- On the positive branch, `P.restrict {x | Schedule.positive (s x)} = P` and
`P.restrict {x | ¬ Schedule.positive (s x)} = 0`. -/
theorem restrict_of_positive {Ω : Type} [MeasurableSpace Ω] {n l : ℕ}
    {P : Measure Ω} {s : Ω → Schedule n l} (hpos : ∀ᵐ x ∂P, Schedule.positive (s x)) :
    P.restrict {x | Schedule.positive (s x)} = P ∧
    P.restrict {x | ¬ Schedule.positive (s x)} = 0 := by
  have hnull : P {x | ¬ Schedule.positive (s x)} = 0 :=
    ae_iff.1 hpos
  exact ⟨Measure.restrict_eq_self_of_ae_mem hpos, Measure.restrict_eq_zero.2 hnull⟩

/-- The zero-only law clause `P₀.map h = P₀ univ • b.law` holds unconditionally from
`Schedule.adapted ... .all`, `IsProbabilityMeasure P`, and `HasLawOn P h b.law`. -/
theorem zero_only_field_law {Ω : Type} [MeasurableSpace Ω] {n l : ℕ}
    {b : Background} {z : Fin n → ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → Fld b.U} {γ : Ω → Fin n → Ray} {s : Ω → Schedule n l}
    (hh : HasLawOn P h b.law) (ha : Schedule.adapted b.U z P γ s .all) :
    let P₀ := P.restrict {x | ¬ Schedule.positive (s x)}
    P₀.map h = P₀ univ • b.law := by
  dsimp only
  rcases schedule_dichotomy ha with ⟨s₀, hs₀, hae⟩ | ⟨j₀, _, _, _, hae⟩
  · have hP₀ : P.restrict {x | ¬ Schedule.positive (s x)} = P :=
      (restrict_of_all_seed hs₀ hae).2
    rw [hP₀, measure_univ, one_smul, hh.2]
  · have hpos : ∀ᵐ x ∂P, Schedule.positive (s x) :=
      hae.mono fun x hx => ⟨j₀, hx.2.2⟩
    have hP₀ : P.restrict {x | ¬ Schedule.positive (s x)} = 0 :=
      (restrict_of_positive hpos).2
    rw [hP₀, Measure.map_zero, Measure.coe_zero, Pi.zero_apply, zero_smul]

/-- Under the zero measure every mean splits, for every σ-algebra `G`. The measure is bound
before `G`, so that it lives on the ambient σ-algebra of `Ω` and not on `G` itself. -/
theorem splitMean_zero_measure {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    (hP : P = 0) (b : Background) (h : Ω → Fld b.U) (A : Ω → Window) (M : Ω → Fld b.U)
    (G : MeasurableSpace Ω) : @SplitMean Ω mΩ b P G h A M := by
  subst hP
  refine ⟨⟨aemeasurable_zero_measure, fun B _ => ⟨∅, @MeasurableSet.empty Ω G, by simp⟩⟩,
    aemeasurable_zero_measure,
    ⟨aemeasurable_zero_measure, fun B _ => ⟨∅, @MeasurableSet.empty Ω G, by simp⟩⟩,
    by simp,
    ⟨aemeasurable_zero_measure, fun B _ => ⟨∅, @MeasurableSet.empty Ω G, by simp⟩,
      fun φ => by rw [ae_zero]; exact Filter.eventually_bot⟩⟩

end IGBlueprint.Lib.N25_1
