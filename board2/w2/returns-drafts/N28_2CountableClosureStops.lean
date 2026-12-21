import IGBlueprint.Lib.N28_2CappedClosureStop

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N28_2
open N21_3

/-- The original 28.1 record-stop premise gives a finite next
closure stop at any cap, preserving the invariant that the stop
is either a Jordan closure or already at or beyond the deadline. -/
theorem recordStop_cappedClosure {p : Seed} {τ : PlaneRay→ℝ} {M : ℝ}
    (hτ : RecordStop p.rayLaw PlaneRay.past τ)
    (hInv : ∀ᵐ a∂p.rayLaw,M≤τ a ∨ ∃ u,a.closes u (τ a))
    (hFuture :
      (∀ᵐ a∂p.rayLaw,(∃ u,a.closes u (τ a))→a.coversFuture (τ a)) ∧
      ∀ t,Known p.rayLaw (observed (fun a : PlaneRay=>a.past t))
        {a|τ a≤t ∧ ¬InjOn a.η (Icc (τ a) t)}) :
    RecordStop p.rayLaw PlaneRay.past (cappedClosureStop τ M) ∧
      ∀ᵐ a∂p.rayLaw,M≤cappedClosureStop τ M a ∨ ∃ u,a.closes u (cappedClosureStop τ M a) := by
  have hGood : ∀ᵐ a∂p.rayLaw,M≤τ a ∨ a.coversFuture (τ a) := by
    filter_upwards [hInv,hFuture.1] with a hi hf
    exact hi.imp id hf
  have hKnown (t : ℝ) : Known p.rayLaw (observed (fun a : PlaneRay=>a.past t))
      {a|cappedClosureStop τ M a≤t} := by
    by_cases h : M≤t
    · apply known_congr (hτ.2 t)
      filter_upwards [hGood] with a ha
      simpa [h] using (cappedClosureStop_le_iff (t:=t) ha)
    · apply known_congr (hFuture.2 t)
      filter_upwards [hGood] with a ha
      simpa [h] using (cappedClosureStop_le_iff (t:=t) ha)
  have hnull : ∀ t,NullMeasurableSet {a|cappedClosureStop τ M a≤t} p.rayLaw :=
    fun t=>nullMeasurableSet_of_known (measurable_past t) (hKnown t)
  have hM := measurable_of_Iic (δ := NullMeasurableSpace PlaneRay p.rayLaw) (f := cappedClosureStop τ M) hnull
  have hNM : NullMeasurable (cappedClosureStop τ M) p.rayLaw := fun B hB=>hM hB
  refine ⟨⟨hNM.aemeasurable,hKnown⟩,?_⟩
  filter_upwards [hGood] with a ha
  by_cases h : M≤τ a
  · exact Or.inl (h.trans (cappedClosureStop_bounds τ M a).1)
  · rcases cappedClosureStop_cases (ha.resolve_left h) (lt_of_not_ge h) with ⟨he,_⟩|⟨hn,_⟩
    · exact Or.inl he.ge
    · obtain ⟨_,u,_,hc⟩ := hn
      exact Or.inr ⟨u,hc⟩

/-- Iterate actual finite record stops for every initial clean stop
and every natural deadline. The countable choice is fixed before
any contact or helper window is selected. -/
def closureStopChain (Z : ℕ→PlaneRay→ℝ) (n M : ℕ) : ℕ→PlaneRay→ℝ
  | 0 => Z n
  | k+1 => cappedClosureStop (closureStopChain Z n M k) (M:ℝ)

theorem closureStopChain_recordStops {p : Seed} {Z : ℕ→PlaneRay→ℝ}
    (hZ : ∀ n,RecordStop p.rayLaw PlaneRay.past (Z n))
    (hClean : ∀ᵐ a∂p.rayLaw,∀ n,a.clean (Z n a))
    (hFuture : ∀ τ,RecordStop p.rayLaw PlaneRay.past τ →
      (∀ᵐ a∂p.rayLaw,(∃ u,a.closes u (τ a))→a.coversFuture (τ a)) ∧
      ∀ t,Known p.rayLaw (observed (fun a : PlaneRay=>a.past t))
        {a|τ a≤t ∧ ¬InjOn a.η (Icc (τ a) t)}) :
    ∀ n M k,RecordStop p.rayLaw PlaneRay.past (closureStopChain Z n M k) := by
  intro n M
  have h (k : ℕ) : RecordStop p.rayLaw PlaneRay.past (closureStopChain Z n M k) ∧
      ∀ᵐ a∂p.rayLaw,(M:ℝ)≤closureStopChain Z n M k a ∨
        ∃ u,a.closes u (closureStopChain Z n M k a) := by
    induction k with
    | zero =>
      refine ⟨hZ n,?_⟩
      filter_upwards [hClean] with a ha
      obtain ⟨_,u,_,hc,_,_,_⟩ := ha n
      exact Or.inr ⟨u,hc⟩
    | succ k ih =>
      exact recordStop_cappedClosure ih.1 ih.2 (hFuture _ ih.1)
  exact fun k=>(h k).1

/-- Every finite ordered future-cover chain agrees exactly with the
countable capped stop chain up to any deadline beyond its last
closure. This rules out selecting a different time for the
conditional record argument. -/
theorem closureStopChain_matches {Z : ℕ→PlaneRay→ℝ} {a : PlaneRay}
    {n M N : ℕ} {c : ℕ→ℝ}
    (h0 : c 0=Z n a) (hLast : c N≤(M:ℝ))
    (hLoop : ∀ k<N,a.nextLoop (c k) (c (k+1))) :
    ∀ k≤N,closureStopChain Z n M k a=c k := by
  have hOrder (j : ℕ) (hj : j≤N) : c j≤c N := by
    have hStep (k : ℕ) (hk : k<N) : c k≤c (k+1) := by
      obtain ⟨_,u,hu,_⟩ := hLoop k hk
      exact hu.1.le.trans hu.2.le
    induction N with
    | zero => have hj' : j=0 := Nat.eq_zero_of_le_zero hj;subst j;exact le_rfl
    | succ N ih =>
      by_cases he : j=N+1
      · rw [he]
      · exact (ih (fun k hk=>hLoop k (by omega)) (by omega)
          (fun k hk=>hStep k (by omega))).trans (hStep N (by omega))
  intro k
  induction k with
  | zero => intro _;exact h0.symm
  | succ k ih =>
    intro hk
    have he := ih (Nat.le_of_succ_le hk)
    have h := hLoop k (by omega)
    rw [←he] at h
    exact cappedClosureStop_nextLoop h
      ((hOrder (k+1) hk).trans (hLast.trans (le_max_right _ _)))

end IGBlueprint.Lib.N28_2
