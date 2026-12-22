import IGBlueprint.Lib.N42_3FinDefs
import IGBlueprint.Lib.N5_2FinU

/-!
# Node 42.3: from the dictionary to constant times and back

`all_step`: the ordinary ranges of the dictionary are covered by the tips after constant times (stage one of node 40.1).
`first_step`: tips after constant times with the first angle `φ` are covered by the ranges of the programs of the dictionary with
the first angle `φ` (stage two of node 40.1, which keeps the angles).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N42_3Fin

open IGBlueprint IGBlueprint.Lib.N40_1Fin
open TopologicalSpace (denseSeq denseRange_denseSeq)

variable {k : ℝ} {b : Steps} {A : Set ℝ} {D : ChordDictionary} {φ : ℝ}

theorem window : ordinaryAngles = Ioo (-(π / 2)) (-(π / 2) + π) := by
  unfold ordinaryAngles
  congr 1
  ring

theorem Tq_sub (ω : HField) :
    Tq k b 0 A ω ⊆ Tips k A (range (denseSeq ℝ≥0)) (SwitchState.start k b 0 ω) := by
  rintro z ⟨l, h1, h2, h3⟩
  refine ⟨qs l, fun h => h1 (List.map_eq_nil_iff.1 h), fun i hi => ⟨mem_qs i hi, ?_⟩, h2, h3⟩
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hi
  exact ⟨j.2, rfl⟩

theorem all_step : AllStep := by
  intro k b A D hk hb ha hi hd
  have hw : A ⊆ Ioo (-(π / 2)) (-(π / 2) + π) := by rw [← window]; exact hi
  refine ⟨range (denseSeq ℝ≥0), countable_range _, ?_⟩
  have : Countable A := ha.to_subtype
  have g1 : ∀ᵐ ω ∂b.law, ∀ l : List (A × ℕ), ∀ θ ∈ A, Rg k (SwitchState.start k b 0 ω) (ds D l ++ [hold θ]) :=
    ae_all_iff.2 fun l => (ae_ball_iff ha).2 fun θ _ => ae_rg hk hb 0 _ fun i hi => by
      rcases List.mem_append.1 hi with h1 | h1
      · exact valid_ds hd i h1
      · rw [List.mem_singleton.1 h1]; exact valid_const ⊤
  have g2 : ∀ᵐ ω ∂b.law, ∀ l : List (A × ℕ), ∀ θ ∈ A, ∀ n : ℕ, ∀ j ∈ {j | j ∈ ds D l ++ [hold θ]}, ∀ m : ℕ,
      ω ∈ AV k b 0 ((ds D l ++ [hold θ]).take n ++ [kt j.1 m]) →
        tip (ct k b 0 ((ds D l ++ [hold θ]).take n ++ [kt j.1 m]) ω) ∈ closure (Tq k b 0 A ω) := by
    refine ae_all_iff.2 fun l => (ae_ball_iff ha).2 fun θ hθ => ae_all_iff.2 fun n =>
      (ae_ball_iff (List.finite_toSet _).countable).2 fun j hj => ae_all_iff.2 fun m => ?_
    have hp : ∀ i ∈ ds D l ++ [hold θ], i.1 ∈ A ∧ OwnTest.valid i.2 := fun i hi => by
      rcases List.mem_append.1 hi with h1 | h1
      · exact ⟨(mem_ds i h1).1, valid_ds hd i h1⟩
      · rw [List.mem_singleton.1 h1]; exact ⟨hθ, valid_const ⊤⟩
    have h := stage_one (x₀ := 0) hk hb hw ((ds D l ++ [hold θ]).take n ++ [kt j.1 m]) (fun i hi => by
      rcases List.mem_append.1 hi with h1 | h1
      · exact hp i (List.mem_of_mem_take h1)
      · rw [List.mem_singleton.1 h1]; exact ⟨(hp j hj).1, valid_const _⟩) []
    rw [show (ds D l ++ [hold θ]).take n ++ [kt j.1 m] ++ cs (qs ([] : List (A × ℕ))) = _ from List.append_nil _] at h
    exact h (by simp)
  filter_upwards [g1, g2] with ω h1 h2
  set Z := closure (insert (pt 0) (Tips k A (range (denseSeq ℝ≥0)) (SwitchState.start k b 0 ω)))
  refine closure_minimal ?_ isClosed_closure
  rintro z ⟨p, ⟨u, hu, θ, hθ, rfl⟩, hi, hz⟩
  have hl : ∃ l : List (A × ℕ), ds D l = u := by
    clear hi hz
    induction u with
    | nil => exact ⟨[], rfl⟩
    | cons i u ih =>
      obtain ⟨l, hl⟩ := ih fun j hj => hu j (List.mem_cons_of_mem _ hj)
      obtain ⟨a1, m, a2⟩ := hu i List.mem_cons_self
      refine ⟨(⟨i.1, a1⟩, m) :: l, ?_⟩
      show (i.1, D i.1 m) :: ds D l = i :: u
      rw [hl, ← a2]
  obtain ⟨l, rfl⟩ := hl
  refine run_sub isClosed_closure _ (inc_start k b 0 ω) (h1 l θ hθ) hi ?_ ?_ hz
  · intro u i w hu' hA m hm
    have e : (ds D l ++ [hold θ]).take u.length = u := by rw [hu']; simp
    have h4 := h2 l θ hθ u.length i (by rw [hu']; simp) m
    rw [e] at h4
    have h5 := h4 (mem_snoc.2 ⟨hA, hm⟩)
    rw [ct_snoc (u := u) (i := kt i.1 m) hm] at h5
    exact closure_mono ((Tq_sub ω).trans (subset_insert _ _)) h5
  · rintro _ ⟨t, ht, rfl⟩
    have e : (Curve.const (realPt 0)).run t = realPt 0 := N5_2Fin.run_const (fun _ => rfl) t ht
    show (Curve.const (realPt 0)).run t ∈ _
    rw [e]
    exact subset_closure (mem_insert _ _)

/-! ### The first angle -/

/-- The tips after programs of the dictionary with the first angle `φ`. -/
def Tf (k : ℝ) (b : Steps) (D : ChordDictionary) (A : Set ℝ) (φ : ℝ) (ω : HField) : Set Sph :=
  {z | ∃ (i : A × ℕ) (l : List (A × ℕ)), (i.1 : ℝ) = φ ∧ ω ∈ AV k b 0 (ds D (i :: l)) ∧
    z = tip (ct k b 0 (ds D (i :: l)) ω)}

/-- Stage two of node 40.1 for programs which begin with a fixed letter. -/
theorem stage_two_first (hk : flowing k) (hb : b.valid) (hw : A ⊆ Ioo (-(π / 2)) (-(π / 2) + π)) (hd : D.valid A)
    (hr : ∀ᵐ ω ∂b.law, D.dense (SwitchState.start k b 0 ω) k A) (l : List (ℝ × ℝ≥0)) :
    (∀ i ∈ l, i.1 ∈ A) → ∀ (j : A × ℕ) (v : List (A × ℕ)), (j.1 : ℝ) = φ →
      ∀ᵐ ω ∂b.law, ω ∈ AV k b 0 (ds D (j :: v) ++ cs l) →
        tip (ct k b 0 (ds D (j :: v) ++ cs l) ω) ∈ closure (Tf k b D A φ ω) := by
  induction l with
  | nil =>
    intro _ j v hj
    have e : ds D (j :: v) ++ cs [] = ds D (j :: v) := List.append_nil _
    rw [e]
    exact ae_of_all _ fun ω hω => subset_closure ⟨j, v, hj, hω, rfl⟩
  | cons i l ih =>
    intro hl j v hj
    obtain ⟨θ, q⟩ := i
    have hi : θ ∈ A := hl (θ, q) (by simp)
    have hl' : ∀ i ∈ l, i.1 ∈ A := fun i hi => hl i (by simp [hi])
    have h1 := limit_family (E := fun m => D θ m) (T := fun _ _ => (q : ℝ≥0∞)) (u := ds D (j :: v)) (x₀ := 0)
      (θ := θ) hk hb (valid_ds hd) ⟨measurable_const, fun _ _ _ _ _ => Iff.rfl⟩ (fun m => hd θ hi m)
      (by
        filter_upwards [hr] with ω h2 h3 h4 w hw1 hw2
        obtain ⟨m, hm, -⟩ := h2 (ds D (j :: v)) mem_ds (al_iff.1 h3) θ hi h4.1 _ w hw1 hw2
        exact ⟨m, hm⟩)
      l (sm_of hk hw hi hl')
    have e : ∀ m : ℕ, ds D (j :: (v ++ [(⟨θ, hi⟩, m)])) ++ cs l = ds D (j :: v) ++ (θ, D θ m) :: cs l := fun m => by
      simp [ds]
    have h2 : ∀ᵐ ω ∂b.law, ∀ m : ℕ, ω ∈ AV k b 0 (ds D (j :: v) ++ (θ, D θ m) :: cs l) →
        tip (ct k b 0 (ds D (j :: v) ++ (θ, D θ m) :: cs l) ω) ∈ closure (Tf k b D A φ ω) :=
      ae_all_iff.2 fun m => by
        have h3 := ih hl' j (v ++ [(⟨θ, hi⟩, m)]) hj
        rwa [e] at h3
    filter_upwards [h1, h2] with ω h3 h4 hω
    refine closure_minimal ?_ isClosed_closure (h3 hω)
    rintro _ ⟨m, h5, rfl⟩
    exact h4 m h5

theorem stage_first (hk : flowing k) (hb : b.valid) (hw : A ⊆ Ioo (-(π / 2)) (-(π / 2) + π)) (hd : D.valid A)
    (hφ : φ ∈ A) (hr : ∀ᵐ ω ∂b.law, D.dense (SwitchState.start k b 0 ω) k A) {s : ℝ≥0} {l : List (ℝ × ℝ≥0)}
    (hl : ∀ i ∈ l, i.1 ∈ A) : ∀ᵐ ω ∂b.law, ω ∈ AV k b 0 (cs ((φ, s) :: l)) →
      tip (ct k b 0 (cs ((φ, s) :: l)) ω) ∈ closure (Tf k b D A φ ω) := by
  have h1 := limit_family (E := fun m => D φ m) (T := fun _ _ => (s : ℝ≥0∞)) (u := []) (x₀ := 0)
    (θ := φ) hk hb (by simp) ⟨measurable_const, fun _ _ _ _ _ => Iff.rfl⟩ (fun m => hd φ hφ m)
    (by
      filter_upwards [hr] with ω h2 h3 h4 w hw1 hw2
      obtain ⟨m, hm, -⟩ := h2 [] (by simp) (al_iff.1 h3) φ hφ h4.1 _ w hw1 hw2
      exact ⟨m, hm⟩)
    l (sm_of hk hw hφ hl)
  have h2 : ∀ᵐ ω ∂b.law, ∀ m : ℕ, ω ∈ AV k b 0 ([] ++ (φ, D φ m) :: cs l) →
      tip (ct k b 0 ([] ++ (φ, D φ m) :: cs l) ω) ∈ closure (Tf k b D A φ ω) :=
    ae_all_iff.2 fun m => stage_two_first hk hb hw hd hr l hl (⟨φ, hφ⟩, m) [] rfl
  filter_upwards [h1, h2] with ω h3 h4 hω
  refine closure_minimal ?_ isClosed_closure (h3 hω)
  rintro _ ⟨m, h5, rfl⟩
  exact h4 m h5

theorem Tf_sub {ω : HField}
    (hD : ∀ l : List (A × ℕ), ∀ θ ∈ A, Rg k (SwitchState.start k b 0 ω) (ds D l ++ [hold θ])) :
    Tf k b D A φ ω ⊆ ordinaryRanges (SwitchState.start k b 0 ω) k (fixedStart D A φ) := by
  rintro z ⟨i, l, hi, hω, hz⟩
  obtain ⟨l', j, hj⟩ := (List.eq_nil_or_concat (i :: l)).resolve_left (List.cons_ne_nil _ _)
  have e : ds D (i :: l) = ds D l' ++ [((j.1 : ℝ), D j.1 j.2)] := by rw [hj]; simp [ds]
  rw [e] at hω hz
  obtain ⟨h1, h2⟩ := mem_snoc.1 hω
  have hg := hD l' _ j.1.2
  have h3 : Inc (ct k b 0 (ds D l') ω) := inc_run (inc_start k b 0 ω) hg h1
  have h4 := hg (ds D l') (hold j.1) [] rfl h1 h2.1
  have h5 := tip_hold (i := ((j.1 : ℝ), D j.1 j.2)) h3 h2 h4
  refine subset_closure ⟨ds D l' ++ [hold j.1], ⟨⟨ds D l', mem_ds, j.1, j.1.2, rfl⟩, ?_⟩, interior_snoc h1 _, ?_⟩
  · cases l' with
    | nil =>
      have h6 : i = j := by simpa using (List.cons.inj hj).1
      exact ⟨_, [], by rw [← hi, h6]; rfl⟩
    | cons j' l'' =>
      have h6 : i = j' := (List.cons.inj hj).1
      exact ⟨D j'.1 j'.2, ds D l'' ++ [hold j.1], by rw [← hi, h6]; rfl⟩
  · rw [hz, ct_snoc h2, run_snoc_hold]
    exact h5

theorem first_step : FirstStep := by
  intro k b A D φ hk hb ha hi hd hφ hr
  have hw : A ⊆ Ioo (-(π / 2)) (-(π / 2) + π) := by rw [← window]; exact hi
  have : Countable A := ha.to_subtype
  have g1 : ∀ᵐ ω ∂b.law, ∀ l : List (A × ℕ), ∀ θ ∈ A, Rg k (SwitchState.start k b 0 ω) (ds D l ++ [hold θ]) :=
    ae_all_iff.2 fun l => (ae_ball_iff ha).2 fun θ _ => ae_rg hk hb 0 _ fun i hi => by
      rcases List.mem_append.1 hi with h1 | h1
      · exact valid_ds hd i h1
      · rw [List.mem_singleton.1 h1]; exact valid_const ⊤
  have hT : ratT.Countable := by
    refine (countable_range fun r : ℚ => (r : ℝ).toNNReal).mono ?_
    rintro t ⟨-, r, hr⟩
    exact ⟨r, by simp [← hr]⟩
  have := hT.to_subtype
  have g2 : ∀ᵐ ω ∂b.law, ∀ (s : ratT) (l : List (A × ratT)),
      ω ∈ AV k b 0 (cs ((φ, s.1) :: l.map fun i => ((i.1 : ℝ), (i.2 : ℝ≥0)))) →
      tip (ct k b 0 (cs ((φ, s.1) :: l.map fun i => ((i.1 : ℝ), (i.2 : ℝ≥0)))) ω) ∈ closure (Tf k b D A φ ω) := by
    refine ae_all_iff.2 fun s => ae_all_iff.2 fun l => stage_first hk hb hw hd hφ hr fun i hi => ?_
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hi
    exact j.1.2
  filter_upwards [g1, g2] with ω h1 h2
  rintro z ⟨s, l, hl, hA, rfl⟩
  have h3 : ∃ m : List (A × ratT), (m.map fun i => ((i.1 : ℝ), (i.2 : ℝ≥0))) = l := by
    have h4 : ∀ i ∈ l, i.1 ∈ A ∧ i.2 ∈ ratT := fun i hi => hl i (List.mem_cons_of_mem _ hi)
    clear hA hl
    induction l with
    | nil => exact ⟨[], rfl⟩
    | cons i l ih =>
      obtain ⟨m, hm⟩ := ih fun j hj => h4 j (List.mem_cons_of_mem _ hj)
      have h5 := h4 i List.mem_cons_self
      exact ⟨(⟨i.1, h5.1⟩, ⟨i.2, h5.2⟩) :: m, by rw [List.map_cons, hm]⟩
  obtain ⟨m, rfl⟩ := h3
  exact closure_minimal (Tf_sub h1) isClosed_closure (h2 ⟨s, (hl _ List.mem_cons_self).2⟩ m hA)

end IGBlueprint.Lib.N42_3Fin
