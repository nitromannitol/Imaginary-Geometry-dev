import IGBlueprint.Lib.N28_2LoopCover
import IGBlueprint.Lib.N21_3Stop

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N28_2

/-- First failure of simplicity after the current recorded
closure, capped at the prescribed finite deadline. The cap is
never before the current stop. -/
def cappedClosureStop (τ : PlaneRay→ℝ) (M : ℝ) (a : PlaneRay) : ℝ :=
  sInf ({t|τ a≤t ∧ ¬InjOn a.η (Icc (τ a) t)}∪{max (τ a) M})

theorem cappedClosureStop_bounds (τ : PlaneRay→ℝ) (M : ℝ) (a : PlaneRay) :
    τ a≤cappedClosureStop τ M a ∧ cappedClosureStop τ M a≤max (τ a) M := by
  let S := {t|τ a≤t ∧ ¬InjOn a.η (Icc (τ a) t)}∪{max (τ a) M}
  have hS : max (τ a) M∈S := Or.inr rfl
  have hLower : ∀ t∈S,τ a≤t := by
    intro t ht
    rcases ht with h|h
    · exact h.1
    · have he : t=max (τ a) M := h
      rw [he]
      exact le_max_left _ _
  exact ⟨le_csInf ⟨_,hS⟩ hLower,csInf_le ⟨τ a,hLower⟩ hS⟩

/-- If the capped time interval remains simple, the first-failure
stop is precisely the cap. -/
theorem cappedClosureStop_simple {τ : PlaneRay→ℝ} {M : ℝ} {a : PlaneRay}
    (h : InjOn a.η (Icc (τ a) (max (τ a) M))) :
    cappedClosureStop τ M a=max (τ a) M := by
  apply le_antisymm (cappedClosureStop_bounds τ M a).2
  apply le_csInf ⟨max (τ a) M,Or.inr rfl⟩
  intro t ht
  rcases ht with h'|h'
  · by_contra! hn
    exact h'.2 (h.mono (Icc_subset_Icc le_rfl hn.le))
  · exact le_of_eq h'.symm

/-- A nextLoop is exactly the first failure of simplicity,
provided it is reached by the cap. -/
theorem cappedClosureStop_nextLoop {τ : PlaneRay→ℝ} {M : ℝ} {a : PlaneRay} {s : ℝ}
    (h : a.nextLoop (τ a) s) (hs : s≤max (τ a) M) :
    cappedClosureStop τ M a=s := by
  obtain ⟨hi,u,hu,hc⟩ := h
  let S := {t|τ a≤t ∧ ¬InjOn a.η (Icc (τ a) t)}∪{max (τ a) M}
  have hS : s∈S := Or.inl ⟨hu.1.le.trans hu.2.le,fun hInj=>hc.1.ne
    (hInj ⟨hu.1.le,hu.2.le⟩ ⟨hu.1.le.trans hu.2.le,le_rfl⟩ hc.2.1)⟩
  have hLower (t : ℝ) (ht : t∈S) : s≤t := by
    rcases ht with h'|h'
    · by_contra! hn
      exact h'.2 (hi.mono (fun z hz=>⟨hz.1,hz.2.trans_lt hn⟩))
    · rw [show t=max (τ a) M from h'];exact hs
  exact le_antisymm (csInf_le ⟨s,hLower⟩ hS) (le_csInf ⟨s,hS⟩ hLower)

/-- The finite-chain assertion of 28.1 identifies either a first
Jordan closure before a deadline or a still-simple capped
interval. This uses the ordered chain, not an uncountable choice
of a stopping time. -/
theorem cappedClosureStop_cases {τ : PlaneRay→ℝ} {M : ℝ} {a : PlaneRay}
    (h : a.coversFuture (τ a)) (hM : τ a<M) :
    (cappedClosureStop τ M a=M ∧ InjOn a.η (Icc (τ a) M)) ∨
      (a.nextLoop (τ a) (cappedClosureStop τ M a) ∧ cappedClosureStop τ M a≤M) := by
  obtain ⟨n,c,hc0,hcn,hLoop,_,hInj⟩ := h M hM
  cases n with
  | zero =>
    have hi : InjOn a.η (Icc (τ a) M) := by rwa [←hc0]
    exact Or.inl ⟨by simpa [max_eq_right hM.le] using cappedClosureStop_simple (τ:=τ) (M:=M)
      (by simpa [max_eq_right hM.le] using hi),hi⟩
  | succ n =>
    have hStep (k : ℕ) (hk : k<n+1) : c k<c (k+1) := by
      obtain ⟨_,u,hu,_⟩ := hLoop k hk
      exact hu.1.trans hu.2
    have hMono : ∀ k≤n,c 1≤c (k+1) := by
      intro k
      induction k with
      | zero => intro _;exact le_rfl
      | succ k ih =>
        intro hk
        exact (ih (Nat.le_of_succ_le hk)).trans (hStep (k+1) (by omega)).le
    have h1M := (hMono n le_rfl).trans hcn
    have h1 : a.nextLoop (τ a) (c 1) := by rw [←hc0];exact hLoop 0 (by omega)
    have he := cappedClosureStop_nextLoop (τ:=τ) (M:=M) h1 (h1M.trans (le_max_right _ _))
    exact Or.inr ⟨he.symm ▸ h1,he.symm ▸ h1M⟩

/-- The known first-failure event of 28.1 is exactly the sublevel
event of the finite capped closure stop, on the original
closure-or-deadline invariant. -/
theorem cappedClosureStop_le_iff {τ : PlaneRay→ℝ} {M t : ℝ} {a : PlaneRay}
    (h : M≤τ a ∨ a.coversFuture (τ a)) :
    cappedClosureStop τ M a≤t ↔ τ a≤t ∧ (M≤t ∨ ¬InjOn a.η (Icc (τ a) t)) := by
  by_cases hM : M≤τ a
  · have he := le_antisymm (by simpa [max_eq_left hM] using (cappedClosureStop_bounds τ M a).2)
      (cappedClosureStop_bounds τ M a).1
    rw [he]
    exact ⟨fun ht=>⟨ht,Or.inl (hM.trans ht)⟩,fun ht=>ht.1⟩
  have hM' : τ a<M := lt_of_not_ge hM
  rcases cappedClosureStop_cases (h.resolve_left hM) hM' with ⟨he,hi⟩|⟨hNext,hCap⟩
  · rw [he]
    refine ⟨fun ht=>⟨hM'.le.trans ht,Or.inl ht⟩,?_⟩
    rintro ⟨ht,h|hn⟩
    · exact h
    · by_contra! h
      exact hn (hi.mono (Icc_subset_Icc le_rfl h.le))
  · obtain ⟨hi,u,hu,hc⟩ := hNext
    refine ⟨fun ht=>⟨hu.1.le.trans (hu.2.le.trans ht),Or.inr (fun hInj=>hc.1.ne
      (hInj ⟨hu.1.le,hu.2.le.trans ht⟩ ⟨hu.1.le.trans hu.2.le,ht⟩ hc.2.1))⟩,?_⟩
    rintro ⟨ht,h|hn⟩
    · exact hCap.trans h
    · by_contra! h
      exact hn (hi.mono (fun z hz=>⟨hz.1,hz.2.trans_lt h⟩))

end IGBlueprint.Lib.N28_2
