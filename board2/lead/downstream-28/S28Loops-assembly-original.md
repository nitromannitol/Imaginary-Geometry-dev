# Exact root assembly after local geometry verification

The two outstanding inputs are an actual finite successful clean-closing RecordStop and the actual local interval rule at any finite closing RecordStop. No new hypothesis belongs in the frozen statement. The local theorems should use the existing plane/pocket definitions through their expanded statements. The following assembly is an additive helper in S28Loops, immediately before n28_1, so the exact frozen predicates can be used without a circular import. It uses only existing generic drafts in N28_1StationaryEarly, N28_1ShiftClean, N28_1CoverCap and N28_1StopKnown. Verification pending those modules' actual passes.

Add imports:

```lean
import IGBlueprint.Lib.N28_1StationaryEarly
import IGBlueprint.Lib.N28_1ShiftClean
import IGBlueprint.Lib.N28_1CoverCap
```

```lean
private theorem clean_shift {a : PlaneRay} {d t : ℝ} :
    (a.viewedAt d).clean t → a.clean (t+d) := by
  rintro ⟨s,u,hsu,⟨hut,he,hI,hzero,hencl,hdom⟩,hD,hStem,hD'⟩
  obtain ⟨hsu,hut',he',hI',hzero',hencl',hdom',hD₁,hStem',hD₂⟩ :=
    Lib.N28_1ShiftClean.clean_geometry_of_viewedAt
      (a:=a) (d:=d) (s:=s) (u:=u) (t:=t)
      hsu hut he hI hzero hencl hdom hD hStem hD'
  exact ⟨s+d,u+d,hsu,⟨hut',he',hI',hzero',hencl',hdom'⟩,hD₁,hStem',hD₂⟩

private theorem loop_assembly (p : Seed) (hp : p.good) (hk : p.q < 4)
    (hClean : ∃ Z : PlaneRay → ℝ, RecordStop p.rayLaw PlaneRay.past Z ∧
      ∀ᵐ a ∂p.rayLaw, a.clean (Z a))
    (hLocal : ∀ τ, RecordStop p.rayLaw PlaneRay.past τ →
      ∀ᵐ a ∂p.rayLaw, (∃ u, a.closes u (τ a)) → a.intervalRule (τ a)) :
    (∃ Z : ℕ → PlaneRay → ℝ, (∀ n, RecordStop p.rayLaw PlaneRay.past (Z n)) ∧
      ∀ᵐ a ∂p.rayLaw, (∀ n, a.clean (Z n a)) ∧
        Tendsto (fun n => Z n a) atTop atBot) ∧
    ∀ τ, RecordStop p.rayLaw PlaneRay.past τ →
      (∀ᵐ a ∂p.rayLaw, (∃ u, a.closes u (τ a)) → a.coversFuture (τ a)) ∧
      ∀ t, Known p.rayLaw (observed (fun a : PlaneRay => a.past t))
        {a | τ a ≤ t ∧ ¬ InjOn a.η (Icc (τ a) t)} := by
  obtain ⟨Z,hZ,hGood⟩ := hClean
  refine ⟨Lib.N28_1StationaryEarly.early_of_stationary_stop hp PlaneRay.clean
    (fun a d t => clean_shift (a:=a) (d:=d) (t:=t)) Z hZ hGood, ?_⟩
  intro τ hτ
  have hLocal' : ∀ σ, RecordStop p.rayLaw PlaneRay.past σ →
      ∀ᵐ a ∂p.rayLaw, (∃ u, a.closes u (σ a)) →
        a.intervalRule (σ a) ∧
          ((∃ t, ∃ u ∈ Ico (σ a) t, a.η u = a.η t) → ∃ t, a.nextLoop (σ a) t) := by
    intro σ hσ
    filter_upwards [hLocal σ hσ] with a ha hC
    exact ⟨ha hC, (ha hC).2.2⟩
  have hRead : ∀ a x t, a.nextLoop x t → InjOn a.η (Ico x t) ∧
      (∃ u∈Ioo x t, a.η u=a.η t) ∧ (∃ u, a.closes u t) := by
    intro a x t h
    obtain ⟨hI,u,hu,hC⟩ := h
    exact ⟨hI,⟨u,hu,hC.2.1⟩,⟨u,hC⟩⟩
  refine ⟨Lib.N28_1CoverCap.covers_all_caps hp hk
    (fun a t=>∃ u,a.closes u t) PlaneRay.intervalRule PlaneRay.nextLoop
    hLocal' hRead τ hτ, ?_⟩
  have hP : ∀ᵐ a ∂p.rayLaw, a∈Lib.N20_0.planeCont := by
    filter_upwards [(Lib.N21_3.rayLaw_planeLaw p hp).2.1] with a ha
    exact ⟨⟨Lib.N21_3.continuous_of_generated ha.1,
      Lib.N24_5.continuous_η_of_generated ha.1⟩,ha.2.1⟩
  exact fun t=>Lib.N28_1StopKnown.known_noninjective_since_stop hP hτ t
```

Final n28_1 is `exact loop_assembly p hp hk hClean hLocal` with the verified actual local results instantiated at `p hp hk hc`. No open input is discharged by this draft itself.
