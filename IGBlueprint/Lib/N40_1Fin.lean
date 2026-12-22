import IGBlueprint.Lib.N40_1FinTrace

/-!
# Node 40.1: changing the stopping dictionary at fresh tips

The ordinary ranges of a countable class of programs of own tests lie in the ordinary ranges of the
programs of a dense dictionary. The past of a run of the class is covered by the tips of programs of own
tests, and these tips are limits of tips of programs of the dictionary (`tip_mem`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_1Fin

open IGBlueprint IGBlueprint.Lib.N42_1Fin
open TopologicalSpace (denseSeq denseRange_denseSeq)

variable {k : ℝ} {b : Steps} {x₀ : ℝ} {A : Set ℝ} {D : ChordDictionary}

/-! ### Dictionary tips are on dictionary ranges -/

theorem interior_snoc {c : SwitchState} {u : List Switch} (h : Al k c u) (i : Switch) :
    c.interior k (u ++ [i]) := by
  intro u₀ j v he hv
  obtain ⟨v', x, rfl⟩ := (List.eq_nil_or_concat v).resolve_left hv
  have h1 : u ++ [i] = (u₀ ++ j :: v') ++ [x] := by rw [he]; simp
  have h2 : u = u₀ ++ j :: v' := (List.append_inj' h1 rfl).1
  exact fun _ _ => al_iff.1 h u₀ j v' h2

theorem inc_run {v : List Switch} : ∀ {u : List Switch} {c : SwitchState}, Inc c → Rg k c (u ++ v) →
    Al k c u → Inc (c.run k u) := by
  intro u
  induction u with
  | nil => exact fun h _ _ => h
  | cons i u ih =>
    intro c hc h hu
    rw [run_cons, step_cut hu.1]
    exact ih (hc.cut hu.1 (Rg.head h hu.1.1).1) (Rg.tail h hu.1) hu.2

theorem run_snoc_hold (c : SwitchState) (u : List Switch) (θ : ℝ) :
    c.run k (u ++ [hold θ]) = (c.run k u).step k (hold θ) := run_snoc c k u (hold θ)

/-- One dictionary tip. -/
theorem tip_range {ω : HField} {u : List Switch} (hu : ∀ i ∈ u, i ∈ D.letters A) {θ : ℝ} (hθ : θ ∈ A)
    {T : OwnTest} (hg : Rg k (SwitchState.start k b x₀ ω) (u ++ [hold θ]))
    (hω : ω ∈ AV k b x₀ (u ++ [(θ, T)])) :
    ∃ p ∈ D.programs A, (SwitchState.start k b x₀ ω).interior k p ∧
      tip (ct k b x₀ (u ++ [(θ, T)]) ω) ∈ ((SwitchState.start k b x₀ ω).run k p).past.trace := by
  obtain ⟨h1, h2⟩ := mem_snoc.1 hω
  have h3 : Inc (ct k b x₀ u ω) := inc_run (inc_start k b x₀ ω) hg h1
  have h4 := hg u (hold θ) [] rfl h1 h2.1
  have h5 := tip_hold (i := (θ, T)) h3 h2 h4
  refine ⟨u ++ [hold θ], ⟨u, hu, θ, hθ, rfl⟩, interior_snoc h1 _, ?_⟩
  rw [ct_snoc h2, run_snoc_hold]
  exact h5

theorem closure_Td {ω : HField}
    (hD : ∀ l : List (A × ℕ), ∀ θ ∈ A, Rg k (SwitchState.start k b x₀ ω) (ds D l ++ [hold θ])) :
    closure (Td k b x₀ D A ω) ⊆ ordinaryRanges (SwitchState.start k b x₀ ω) k (D.programs A) := by
  refine closure_mono ?_
  rintro z ⟨l, hl, hω, hz⟩
  obtain ⟨l', j, hj⟩ := (List.eq_nil_or_concat l).resolve_left hl
  have e : ds D l = ds D l' ++ [((j.1 : ℝ), D j.1 j.2)] := by rw [hj]; simp [ds]
  rw [e] at hω hz
  rw [hz]
  exact tip_range mem_ds j.1.2 (hD l' _ j.1.2) hω

theorem start_sub {ω : HField}
    (hD : ∀ l : List (A × ℕ), ∀ θ ∈ A, Rg k (SwitchState.start k b x₀ ω) (ds D l ++ [hold θ]))
    {θ : ℝ} (hθ : θ ∈ A) : (SwitchState.start k b x₀ ω).past.trace ⊆
      ordinaryRanges (SwitchState.start k b x₀ ω) k (D.programs A) := by
  intro z hz
  refine subset_closure ⟨[] ++ [hold θ], ⟨[], by simp, θ, hθ, rfl⟩, interior_snoc (u := []) trivial _, ?_⟩
  exact past_subset (inc_start k b x₀ ω) (fun hr => hD [] θ hθ [] (hold θ) [] rfl trivial hr) hz

/-! ### The past of a run -/

/-- A cut at a constant time of the dense sequence. -/
def kt (θ : ℝ) (m : ℕ) : Switch := (θ, fun _ _ => ((denseSeq ℝ≥0 m : ℝ≥0) : ℝ≥0∞))

theorem interior_tail {c : SwitchState} {i : Switch} {v : List Switch} (h : c.interior k (i :: v))
    (ha : c.available k i) : (cut c k i).interior k v := by
  intro u j w he hw
  have h1 := h (i :: u) j w (by rw [he]; rfl) hw
  rw [run_cons, step_cut ha] at h1
  exact h1

/-- **The past of a run is covered by the tips after cuts at constant times.** -/
theorem run_sub {Z : Set Sph} (hZ : IsClosed Z) (v : List Switch) : ∀ {c : SwitchState}, Inc c → Rg k c v →
    c.interior k v → (∀ u i w, v = u ++ i :: w → Al k c u → ∀ m, (c.run k u).available k (kt i.1 m) →
      tip (cut (c.run k u) k (kt i.1 m)) ∈ Z) → c.past.trace ⊆ Z → (c.run k v).past.trace ⊆ Z := by
  induction v with
  | nil => exact fun _ _ _ _ h => h
  | cons i v ih =>
    intro c hc hg hi hm hp
    rw [run_cons]
    by_cases hr : c.runs k i.1
    · obtain ⟨g1, g2⟩ := Rg.head hg hr
      obtain ⟨e, he, h1, h2⟩ := step_past hr g1 g2
      have h3 : (c.step k i).past.trace ⊆ Z := by
        rw [h1, (inc_join hc he).1]
        refine union_subset hp ((he.image g1 hc.cont).trans (closure_minimal ?_ hZ))
        rintro _ ⟨_, ⟨m, m1, m2, m3, rfl⟩, rfl⟩
        have ha : c.available k (kt i.1 m) := ⟨hr, ENNReal.coe_pos.2 m1, m2, m3⟩
        have h4 := hm [] i v rfl trivial m ha
        have h5 : tip (cut c k (kt i.1 m)) = c.chart (pt ((c.strand k i.1).η (denseSeq ℝ≥0 m))) := by
          show c.chart ((c.strand k i.1).zipChart (tm c k (kt i.1 m)) (pt 0)) = _
          rw [(N4_6PostPhys.zipChart_geom g1.gen g1.fr.1 g1.zero (tm_pos ha) (tm_lt ha)).2.2.2]
          rfl
        rw [← h5]
        exact h4
      by_cases ht : i.2 c.record (c.strand k i.1) < (c.strand k i.1).life
      · by_cases hv : v = []
        · rw [hv]; exact h3
        · have ha : c.available k i := hi [] i v rfl hv hr ht
          rw [step_cut ha] at h3 ⊢
          refine ih (hc.cut ha g1) (Rg.tail hg ha) (interior_tail hi ha) (fun u j w hu hA m hq => ?_) h3
          have h4 := hm (i :: u) j w (by rw [hu]; rfl) ⟨ha, hA⟩ m
          rw [run_cons, step_cut ha] at h4
          exact h4 hq
      · rw [run_done v (h2 (not_lt.1 ht)).1]
        exact h3
    · have h2 : c.step k i = {c with done := true} := by
        unfold SwitchState.step; rw [ite_eq_right hr]
      rw [h2, run_done v rfl]
      exact hp

theorem valid_const (q : ℝ≥0∞) : OwnTest.valid fun _ _ => q :=
  ⟨measurable_const, fun _ _ _ _ _ => Iff.rfl⟩

/-- **40.1, changing the stopping dictionary at fresh tips.** -/
theorem n40_1 (k x α : ℝ) (b : Steps) (C : Set (List Switch))
    (A : Set ℝ) (D : ChordDictionary) (hk : flowing k) (hb : b.valid)
    (hc : C.Countable) (ha : A.Countable) (hw : A ⊆ Ioo α (α+π))
    (hs : ∀ p ∈ C, p ≠ [] ∧ ∀ i ∈ p, i.1 ∈ A ∧ OwnTest.valid i.2)
    (hd : D.valid A)
    (hr : ∀ᵐ h ∂b.law,
      let c := SwitchState.start k b x h
      D.dense c k A ∧ ∀ p ∈ C, c.interior k p ∧ c.protects k p) :
    ∀ᵐ h ∂b.law,
      let c := SwitchState.start k b x h
      let Y := ordinaryRanges c k C
      let Z := ordinaryRanges c k (D.programs A)
      Y ⊆ Z ∧ ∀ (old : Region) (f : SphereMap), ContinuousOn f (closure half) →
                    closure (old ∪ f '' Y) ⊆ closure (old ∪ f '' Z) := by
  have : Countable A := ha.to_subtype
  have hr' : ∀ᵐ h ∂b.law, D.dense (SwitchState.start k b x h) k A := hr.mono fun _ h => h.1
  have g1 : ∀ᵐ ω ∂b.law, ∀ p ∈ C, Rg k (SwitchState.start k b x ω) p :=
    (ae_ball_iff hc).2 fun p hp => ae_rg hk hb x p fun i hi => ((hs p hp).2 i hi).2
  have g2 : ∀ᵐ ω ∂b.law, ∀ l : List (A × ℕ), ∀ θ ∈ A,
      Rg k (SwitchState.start k b x ω) (ds D l ++ [hold θ]) :=
    ae_all_iff.2 fun l => (ae_ball_iff ha).2 fun θ _ => ae_rg hk hb x _ fun i hi => by
      rcases List.mem_append.1 hi with h1 | h1
      · exact valid_ds hd i h1
      · rw [List.mem_singleton.1 h1]; exact valid_const ⊤
  have g3 : ∀ᵐ ω ∂b.law, ∀ p ∈ C, ∀ n : ℕ, ∀ j ∈ {j | j ∈ p}, ∀ m : ℕ,
      ω ∈ AV k b x (p.take n ++ [kt j.1 m]) →
        tip (ct k b x (p.take n ++ [kt j.1 m]) ω) ∈ closure (Td k b x D A ω) :=
    (ae_ball_iff hc).2 fun p hp => ae_all_iff.2 fun n =>
      (ae_ball_iff (List.finite_toSet p).countable).2 fun j hj => ae_all_iff.2 fun m =>
        tip_mem hk hb ha hw hd hr' (fun i hi => by
          rcases List.mem_append.1 hi with h1 | h1
          · exact (hs p hp).2 i (List.mem_of_mem_take h1)
          · rw [List.mem_singleton.1 h1]
            exact ⟨((hs p hp).2 j hj).1, valid_const _⟩) (by simp)
  filter_upwards [g1, g2, g3] with ω h1 h2 h3
  have hYZ : ordinaryRanges (SwitchState.start k b x ω) k C ⊆
      ordinaryRanges (SwitchState.start k b x ω) k (D.programs A) := by
    refine closure_minimal ?_ isClosed_closure
    rintro z ⟨p, hp, hi, hz⟩
    obtain ⟨i₀, hi₀⟩ := List.exists_mem_of_ne_nil p (hs p hp).1
    refine run_sub isClosed_closure p (inc_start k b x ω) (h1 p hp) hi ?_
      (start_sub h2 ((hs p hp).2 i₀ hi₀).1) hz
    intro u i w hu hA m hm
    have e : p.take u.length = u := by rw [hu]; simp
    have h4 := h3 p hp u.length i (by rw [hu]; simp) m
    rw [e] at h4
    have h5 := h4 (mem_snoc.2 ⟨hA, hm⟩)
    rw [ct_snoc (u := u) (i := kt i.1 m) hm] at h5
    exact closure_Td h2 h5
  exact ⟨hYZ, fun old f _ => closure_mono (union_subset_union_right _ (image_mono hYZ))⟩

end IGBlueprint.Lib.N40_1Fin
