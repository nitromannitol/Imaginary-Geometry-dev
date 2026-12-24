import IGBlueprint.Lib.N40_4FinQCrv
import IGBlueprint.Lib.N40_4FinQArc
import IGBlueprint.Lib.N27_1PrefixPath
import IGBlueprint.Lib.N79_1RulPstStp

/-!
# What determines the tip (78.1, single tips): first parts of arcs

`first_part`: two arcs with the same image and the same start have the same first parts.
`through_gam`: the traversal of a lens up to a closed set is the image of an interval of the line.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N78_XoneFin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N29_5Fin (lineArc)
open IGBlueprint.Lib.N42_4Fin (Crs Gam)

/-- The inverse of an injective continuous map on a compact set is continuous. -/
theorem inv_cont {X : Type} [TopologicalSpace X] [T2Space X] {g : ℝ → X} {K : Set ℝ} (hK : IsCompact K) (hg : ContinuousOn g K) (hi : InjOn g K) :
    ContinuousOn (Function.invFunOn g K) (g '' K) := by
  refine continuousOn_iff_isClosed.2 fun t ht => ⟨g '' (t ∩ K),
    ((hK.inter_left ht).image_of_continuousOn (hg.mono inter_subset_right)).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨hy, x, hx, rfl⟩
    rw [mem_preimage, hi.leftInvOn_invFunOn hx] at hy
    exact ⟨mem_image_of_mem _ ⟨hy, hx⟩, mem_image_of_mem _ hx⟩
  · rintro ⟨⟨x, ⟨hxt, hx⟩, rfl⟩, h2⟩
    exact ⟨by rwa [mem_preimage, hi.leftInvOn_invFunOn hx], h2⟩

/-- **Two arcs with the same image and the same start have the same first parts.** -/
theorem first_part {X : Type} [TopologicalSpace X] [T2Space X] {f g : ℝ → X} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc c d)) (fi : InjOn f (Icc a b)) (gi : InjOn g (Icc c d))
    (h : f '' Icc a b = g '' Icc c d) (h0 : f a = g c) {t : ℝ} (ht : t ∈ Icc a b) :
    ∃ s ∈ Icc c d, g s = f t ∧ g '' Icc c s = f '' Icc a t := by
  set φ : ℝ → ℝ := fun x => Function.invFunOn g (Icc c d) (f x) with hφ
  have hm : ∀ x ∈ Icc a b, f x ∈ g '' Icc c d := fun x hx => h ▸ mem_image_of_mem f hx
  have h1 : ∀ x ∈ Icc a b, φ x ∈ Icc c d := fun x hx => Function.invFunOn_mem (hm x hx)
  have h2 : ∀ x ∈ Icc a b, g (φ x) = f x := fun x hx => Function.invFunOn_eq (hm x hx)
  have hc : ContinuousOn φ (Icc a b) := ContinuousOn.comp (t := g '' Icc c d) (inv_cont isCompact_Icc hg gi) hf hm
  have hi : InjOn φ (Icc a b) := fun x hx y hy e => fi hx hy (by rw [← h2 x hx, ← h2 y hy, e])
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have φa : φ a = c := gi (h1 a ha) ⟨le_rfl, hcd⟩ ((h2 a ha).trans h0)
  have hmono : StrictMonoOn φ (Icc a b) := by
    rcases hab.eq_or_lt with e | e
    · subst e; intro x hx y hy hxy; exact absurd (hx.1.trans_lt hxy) (not_lt.2 hy.2)
    · refine hc.strictMonoOn_of_injOn_Icc hab ?_ hi
      rw [φa]; exact (h1 b ⟨hab, le_rfl⟩).1
  refine ⟨φ t, h1 t ht, h2 t ht, ?_⟩
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have h3 : φ '' Icc a t = Icc c (φ t) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨(h1 x (hsub hx)).1, hmono.monotoneOn (hsub hx) ht hx.2⟩
    · have := intermediate_value_Icc ht.1 (hc.mono hsub)
      rwa [φa] at this
  rw [← h3, image_image]
  exact image_congr fun x hx => h2 x (hsub hx)

variable {l : Lens} {b : Passage} {S S' : ℝ}

/-- **The traversal up to a set is the image of a first interval.** -/
theorem through_gam (hv : l.valid) (hb : ProperLine b.pos) (C : Crs l b.pos S S') (F : Set Sph) :
    ∃ V ∈ Icc S S', ((l.traversal b.packedLine).through F).finish = Gam l b.pos V ∧
      ((l.traversal b.packedLine).through F).trace = Gam l b.pos '' Icc S V := by
  have P := N40_4Fin.piece hv hb C ⟨C.lt, le_rfl⟩
  rw [← C.exit] at P
  change N40_4Fin.Pie (l.traversal b.packedLine) _ _ _ at P
  set c := l.traversal b.packedLine
  obtain ⟨V, hV, h1, h2⟩ := first_part (f := c.run) zero_le_one C.lt.le (N1_2.continuousOn_run c) (C.cont hv hb) P.simple (C.inj hv hb)
    P.trace P.start (N15_3G1Cut.firstTime_mem c F)
  exact ⟨V, hV, by rw [N79_1RulPst.through_finish, h1], by rw [N79_1RulPst.through_trace, h2]⟩

end IGBlueprint.Lib.N78_XoneFin
