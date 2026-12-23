import IGBlueprint.Lib.N77_4FinTipDefs
import IGBlueprint.Lib.N74_1Full
import IGBlueprint.Lib.SphereTopology
import IGBlueprint.Lib.N14_1Region
import IGBlueprint.Lib.N17_2Window

/-!
# Node 77.4: a filled stub without its tip is connected

`fill_diff`: let `T` be closed, `p ∈ T`, and `T` without `p` connected and not empty. Then the fill of `T` (all but the component
of `q` off `T`) without `p` is connected: every other component `W` off `T` has a boundary point different from `p`, because
the sphere without `p` is connected. `inner_diff`, `outer_diff`: the case of a curve which visits its end (its start) once.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N77_4FinTip

theorem fill_diff {T : Set Sph} (hT : IsClosed T) {p : Sph} (hp : p ∈ T) (hc : IsPreconnected (T \ {p}))
    (hn : (T \ {p}).Nonempty) (q : Sph) : IsPreconnected ((connectedComponentIn Tᶜ q)ᶜ \ {p}) := by
  by_cases hq : q ∈ T
  · rw [connectedComponentIn_eq_empty (not_not.2 hq), compl_empty, ← compl_eq_univ_sdiff]
    exact N74_1Full.isPreconnected_compl_singleton p
  obtain ⟨x₀, hx₀⟩ := hn
  have hTK : T \ {p} ⊆ (connectedComponentIn Tᶜ q)ᶜ \ {p} :=
    fun x hx => ⟨fun h => connectedComponentIn_subset _ _ h hx.1, hx.2⟩
  refine isPreconnected_of_forall x₀ fun y hy => ?_
  by_cases hyT : y ∈ T
  · exact ⟨T \ {p}, hTK, hx₀, ⟨hyT, hy.2⟩, hc⟩
  set W := connectedComponentIn Tᶜ y with hW
  have hyW : y ∈ W := mem_connectedComponentIn hyT
  have hWo : IsOpen W := hT.isOpen_compl.connectedComponentIn
  have hWT : W ⊆ Tᶜ := connectedComponentIn_subset _ _
  -- the frontier of `W` lies in `T`
  have hfr : ∀ x ∈ closure W, x ∉ W → x ∈ T := by
    intro x hx hxW
    by_contra hxT
    have h1 : IsPreconnected (insert x W) :=
      isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _) (insert_subset hx subset_closure)
    exact hxW (h1.subset_connectedComponentIn (mem_insert_of_mem _ hyW) (insert_subset hxT hWT) (mem_insert _ _))
  have hWp : p ∉ W := fun h => hWT h hp
  -- a point of `T` other than `p` on the frontier of `W`
  obtain ⟨x, hxW, hxT, hxp⟩ : ∃ x ∈ closure W, x ∈ T ∧ x ≠ p := by
    by_contra hno
    push Not at hno
    have h1 : ({p}ᶜ : Set Sph) ⊆ W := by
      refine N14_1.subset_of_frontier (N74_1Full.isPreconnected_compl_singleton p) hWo (fun x hx hxf => ?_) ⟨y, hy.2, hyW⟩
      rw [hWo.frontier_eq] at hxf
      exact hx (hno x hxf.1 (hfr x hxf.1 hxf.2))
    exact hWT (h1 hx₀.2) hx₀.1
  have h2 : IsPreconnected (insert x W) :=
    isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _) (insert_subset hxW subset_closure)
  have h3 : IsPreconnected (insert x W ∪ T \ {p}) := h2.union x (mem_insert _ _) ⟨hxT, hxp⟩ hc
  refine ⟨_, ?_, Or.inr hx₀, Or.inl (mem_insert_of_mem _ hyW), h3⟩
  rintro u (hu | hu)
  · rcases hu with rfl | hu
    · exact hTK ⟨hxT, hxp⟩
    · refine ⟨fun h => ?_, fun h => hWp (h ▸ hu)⟩
      have e1 := connectedComponentIn_eq h
      have e2 := connectedComponentIn_eq hu
      exact hy.1 (by rw [e1, ← e2]; exact hyW)
  · exact hTK hu

theorem isClosed_trace (A : Curve) : IsClosed A.trace :=
  (isCompact_Icc.image (N17_2Window.continuous_run A)).isClosed

theorem isClosed_fill (A : Curve) (q : Sph) : IsClosed (connectedComponentIn A.traceᶜ q)ᶜ :=
  (isClosed_trace A).isOpen_compl.connectedComponentIn.isClosed_compl

/-- The filled inner stub without its tip is connected. -/
theorem inner_diff {A : Curve} (ht : A.times A.finish = {1}) : IsPreconnected (innerFill A \ {A.finish}) := by
  have e : A.trace \ {A.finish} = A.run '' Ico 0 1 := by
    ext x
    constructor
    · rintro ⟨⟨t, ht', rfl⟩, hx⟩
      exact ⟨t, ⟨ht'.1, lt_of_le_of_ne ht'.2 fun h => hx (by rw [h]; rfl)⟩, rfl⟩
    · rintro ⟨t, ht', rfl⟩
      refine ⟨⟨t, ⟨ht'.1, ht'.2.le⟩, rfl⟩, fun h => ?_⟩
      have h1 : t ∈ A.times A.finish := ⟨⟨ht'.1, ht'.2.le⟩, h⟩
      rw [ht] at h1
      exact ht'.2.ne h1
  refine fill_diff (isClosed_trace A) ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩ ?_ ?_ pole
  · erw [e]; exact isPreconnected_Ico.image _ (N17_2Window.continuous_run A).continuousOn
  · erw [e]; exact ⟨_, 0, ⟨le_rfl, zero_lt_one⟩, rfl⟩

/-- The filled outer stub without its first point is connected. -/
theorem outer_diff {D : Curve} (ht : D.times D.start = {0}) : IsPreconnected (outerFill D \ {D.start}) := by
  have e : D.trace \ {D.start} = D.run '' Ioc 0 1 := by
    ext x
    constructor
    · rintro ⟨⟨t, ht', rfl⟩, hx⟩
      exact ⟨t, ⟨lt_of_le_of_ne ht'.1 fun h => hx (by rw [← h]; rfl), ht'.2⟩, rfl⟩
    · rintro ⟨t, ht', rfl⟩
      refine ⟨⟨t, ⟨ht'.1.le, ht'.2⟩, rfl⟩, fun h => ?_⟩
      have h1 : t ∈ D.times D.start := ⟨⟨ht'.1.le, ht'.2⟩, h⟩
      rw [ht] at h1
      exact ht'.1.ne' h1
  refine fill_diff (isClosed_trace D) ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ?_ ?_ (pt 0)
  · erw [e]; exact isPreconnected_Ioc.image _ (N17_2Window.continuous_run D).continuousOn
  · erw [e]; exact ⟨_, 1, ⟨zero_lt_one, le_rfl⟩, rfl⟩

end IGBlueprint.Lib.N77_4FinTip
