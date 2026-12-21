import IGBlueprint.S28Loops

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- The exact clean-stop and future-cover premise of 28.1 yields one
simultaneous event on the genuine plane law on which every finite time
is reached by a finite ordered chain starting arbitrarily far back. -/
theorem ae_finite_clean_chain {p : Seed}
    (h : (∃ Z : ℕ → PlaneRay → ℝ, (∀ n, RecordStop p.rayLaw PlaneRay.past (Z n)) ∧
      ∀ᵐ a ∂p.rayLaw, (∀ n, a.clean (Z n a)) ∧
        Tendsto (fun n => Z n a) atTop atBot) ∧
      ∀ τ, RecordStop p.rayLaw PlaneRay.past τ →
        (∀ᵐ a ∂p.rayLaw, (∃ u, a.closes u (τ a)) → a.coversFuture (τ a)) ∧
        ∀ t, Known p.rayLaw (observed (fun a : PlaneRay => a.past t))
          {a | τ a ≤ t ∧ ¬ InjOn a.η (Icc (τ a) t)}) :
    ∀ᵐ a ∂p.rayLaw, ∀ L T : ℝ, ∃ n : ℕ, ∃ c : ℕ → ℝ,
      c 0 < min L T ∧ a.clean (c 0) ∧ c n ≤ T ∧
      (∀ i < n, a.nextLoop (c i) (c (i+1))) ∧
      (∀ i ≤ n, a.intervalRule (c i)) ∧ InjOn a.η (Icc (c n) T) := by
  obtain ⟨⟨Z,hZ,hclean⟩,hfuture⟩ := h
  have hAll : ∀ᵐ a ∂p.rayLaw, ∀ n : ℕ,
      (∃ u, a.closes u (Z n a)) → a.coversFuture (Z n a) :=
    ae_all_iff.2 fun n => (hfuture (Z n) (hZ n)).1
  filter_upwards [hclean,hAll] with a ha hA
  intro L T
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ha.2.eventually (eventually_lt_atBot (min L T)))
  have hNlt := hN N le_rfl
  obtain ⟨s,u,hsu,hclose,_,_,_⟩ := ha.1 N
  obtain ⟨n,c,hc0,hcn,hloops,hrules,hinj⟩ := hA N ⟨u,hclose⟩ T
    (hNlt.trans_le (min_le_right _ _))
  refine ⟨n,c,?_,?_,hcn,hloops,hrules,hinj⟩
  · rw [hc0]; exact hNlt
  · rw [hc0]; exact ha.1 N

end IGBlueprint.Lib.N28_2
