import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.MetricSpace.Bounded

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Bornology

namespace IGBlueprint.Lib.N23_1

/-- The spine of a periodically lifted boundary and the terminal
slits attached to that spine. -/
def SpineSet (B : ℝ → ℂ) (γ : ℤ → ℝ → ℂ) : Set ℂ := range B ∪ ⋃ j, γ j '' Icc 0 1

/-- A point that can be joined to infinity through a preconnected
portion of the boundary avoiding a prescribed deleted point. -/
def unboundedReach (E : Set ℂ) (q z : ℂ) : Prop :=
  ∃ S : Set ℂ, IsPreconnected S ∧ ¬ IsBounded S ∧ S ⊆ E \ {q} ∧ z ∈ S

/-- Joining an attached arc to a preconnected unbounded set keeps
that arc linked to infinity, provided the joined set misses the deletion. -/
theorem unboundedReach_of_attached {E S A : Set ℂ} {q z p : ℂ}
    (hS : IsPreconnected S) (hSu : ¬ IsBounded S) (hSE : S ⊆ E \ {q})
    (hA : IsPreconnected A) (hAE : A ⊆ E \ {q}) (hpS : p ∈ S) (hpA : p ∈ A)
    (hz : z ∈ A) : unboundedReach E q z := by
  exact ⟨S ∪ A,IsPreconnected.union p hpS hpA hS hA,
    fun h => hSu (h.subset subset_union_left),union_subset hSE hAE,Or.inr hz⟩

/-- For a simple proper spine with disjoint attached terminal slits,
a deletion either leaves every remaining point linked to infinity,
or leaves a single distal slit interval as the only possible exception.
The latter interval contains its terminal tip. -/
theorem spine_deleted_portions {B : ℝ → ℂ} {γ : ℤ → ℝ → ℂ} {a : ℤ → ℝ}
    (hBc : Continuous B) (hBi : Function.Injective B)
    (hBuL : ∀ b : ℝ, ¬ IsBounded (B '' Iio b)) (hBuR : ∀ b : ℝ, ¬ IsBounded (B '' Ioi b))
    (hγc : ∀ j, ContinuousOn (γ j) (Icc 0 1)) (hγi : ∀ j, InjOn (γ j) (Icc 0 1))
    (hroot : ∀ j, γ j 0 = B (a j)) (hai : Function.Injective a)
    (hγB : ∀ j, Disjoint (γ j '' Ioc 0 1) (range B))
    (hpair : Pairwise fun j k => Disjoint (γ j '' Icc 0 1) (γ k '' Icc 0 1))
    {q : ℂ} (hq : q ∈ SpineSet B γ) :
    (∀ z ∈ SpineSet B γ \ {q}, unboundedReach (SpineSet B γ) q z) ∨
    ∃ j : ℤ, ∃ r ∈ Ico (0 : ℝ) 1,
      q = γ j r ∧ IsPreconnected (γ j '' Ioc r 1) ∧
      γ j '' Ioc r 1 ⊆ SpineSet B γ \ {q} ∧
      ∀ z ∈ SpineSet B γ \ {q}, z ∈ γ j '' Ioc r 1 ∨ unboundedReach (SpineSet B γ) q z := by
  let E := SpineSet B γ
  have hB : range B ⊆ E := subset_union_left
  have hγ (j : ℤ) : γ j '' Icc 0 1 ⊆ E := (subset_iUnion (fun i => γ i '' Icc 0 1) j).trans subset_union_right
  have hBpc : IsPreconnected (range B) := isPreconnected_range hBc
  have hBun : ¬ IsBounded (range B) := fun hb => hBuL 0 (hb.subset (image_subset_range _ _))
  have hγpc (j : ℤ) : IsPreconnected (γ j '' Icc 0 1) := isPreconnected_Icc.image _ (hγc j)
  have hdistal (j : ℤ) (r : ℝ) (hr : r ∈ Ico (0 : ℝ) 1) (he : q = γ j r) :
      IsPreconnected (γ j '' Ioc r 1) ∧ γ j '' Ioc r 1 ⊆ E \ {q} := by
    have hsub : Ioc r 1 ⊆ Icc (0 : ℝ) 1 := fun s hs => ⟨hr.1.trans hs.1.le,hs.2⟩
    refine ⟨isPreconnected_Ioc.image _ ((hγc j).mono hsub),?_⟩
    rintro _ ⟨s,hs,rfl⟩
    refine ⟨hγ j ⟨s,hsub hs,rfl⟩,?_⟩
    intro h
    exact hs.1.ne' (hγi j (hsub hs) ⟨hr.1,hr.2.le⟩ (h.trans he))
  by_cases hbq : q ∈ range B
  · obtain ⟨b,hb⟩ := hbq
    have hreachB (v : ℝ) (hv : v ≠ b) : unboundedReach E q (B v) := by
      rcases lt_or_gt_of_ne hv with h | h
      · refine ⟨B '' Iio b,isPreconnected_Iio.image _ hBc.continuousOn,hBuL b,?_,⟨v,h,rfl⟩⟩
        rintro _ ⟨w,hw,rfl⟩
        refine ⟨hB ⟨w,rfl⟩,?_⟩
        intro he
        exact (ne_of_lt hw) (hBi (he.trans hb.symm))
      · refine ⟨B '' Ioi b,isPreconnected_Ioi.image _ hBc.continuousOn,hBuR b,?_,⟨v,h,rfl⟩⟩
        rintro _ ⟨w,hw,rfl⟩
        refine ⟨hB ⟨w,rfl⟩,?_⟩
        intro he
        exact (ne_of_gt hw) (hBi (he.trans hb.symm))
    have hreachTail (j : ℤ) (hj : a j ≠ b) (z : ℂ) (hz : z ∈ γ j '' Icc 0 1) : unboundedReach E q z := by
      obtain ⟨S,hSp,hSu,hSE,hpS⟩ := hreachB (a j) hj
      have hAE : γ j '' Icc 0 1 ⊆ E \ {q} := by
        rintro _ ⟨t,ht,rfl⟩
        refine ⟨hγ j ⟨t,ht,rfl⟩,?_⟩
        intro he
        rcases ht.1.eq_or_lt with he0 | hpos
        · rw [←he0,hroot] at he
          exact hj (hBi (he.trans hb.symm))
        · exact Set.disjoint_left.1 (hγB j) ⟨t,⟨hpos,ht.2⟩,rfl⟩ ⟨b,hb.trans he.symm⟩
      exact unboundedReach_of_attached hSp hSu hSE (hγpc j) hAE hpS ⟨0,by norm_num,hroot j⟩ hz
    by_cases he : ∃ j, a j = b
    · obtain ⟨j,hj⟩ := he
      have hqj : q = γ j 0 := by rw [hroot,hj,hb]
      have ⟨hdc,hdsub⟩ := hdistal j 0 (by norm_num) hqj
      refine Or.inr ⟨j,0,by norm_num,hqj,hdc,hdsub,?_⟩
      rintro z ⟨hz,hzne⟩
      rcases hz with ⟨v,rfl⟩ | hz
      · exact Or.inr (hreachB v (fun he => hzne (he ▸ hb)))
      · obtain ⟨k,t,ht,rfl⟩ := mem_iUnion.1 hz
        by_cases hjk : k = j
        · subst k
          exact Or.inl ⟨t,⟨lt_of_le_of_ne ht.1 (fun e => hzne (e ▸ hqj.symm)),ht.2⟩,rfl⟩
        · exact Or.inr (hreachTail k (fun he => hjk (hai (he.trans hj.symm))) _ ⟨t,ht,rfl⟩)
    · refine Or.inl ?_
      rintro z ⟨hz,hzne⟩
      rcases hz with ⟨v,rfl⟩ | hz
      · exact hreachB v (fun h => hzne (h ▸ hb))
      · obtain ⟨j,hzj⟩ := mem_iUnion.1 hz
        exact hreachTail j (fun h => he ⟨j,h⟩) z hzj
  · obtain ⟨j,r,hr,hrq⟩ := mem_iUnion.1 (show q ∈ ⋃ j, γ j '' Icc 0 1 from (show q ∈ range B ∨ q ∈ ⋃ j, γ j '' Icc 0 1 from hq).resolve_left hbq)
    have hqj : q = γ j r := hrq.symm
    have hBE : range B ⊆ E \ {q} := fun z hz => ⟨hB hz,fun e => hbq (e ▸ hz)⟩
    have hreach (z : ℂ) (hz : z ∈ E \ {q}) : z ∈ γ j '' Ioc r 1 ∨ unboundedReach E q z := by
      rcases hz.1 with hzB | hzT
      · exact Or.inr ⟨range B,hBpc,hBun,hBE,hzB⟩
      · obtain ⟨k,t,ht,rfl⟩ := mem_iUnion.1 hzT
        by_cases hk : k = j
        · subst k
          have hne : t ≠ r := fun e => hz.2 (e.symm ▸ hrq)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · let A := γ j '' Icc 0 t
            have hsub : Icc (0 : ℝ) t ⊆ Icc 0 1 := Icc_subset_Icc_right ht.2
            have hA : IsPreconnected A := isPreconnected_Icc.image _ ((hγc j).mono hsub)
            have hAE : A ⊆ E \ {q} := by
              rintro _ ⟨v,hv,rfl⟩
              refine ⟨hγ j ⟨v,hsub hv,rfl⟩,?_⟩
              intro he
              exact (hv.2.trans_lt hlt).ne (hγi j (hsub hv) hr (he.trans hqj))
            exact Or.inr (unboundedReach_of_attached hBpc hBun hBE hA hAE
              (p := B (a j)) ⟨a j,rfl⟩ ⟨0,⟨le_rfl,ht.1⟩,hroot j⟩ ⟨t,⟨ht.1,le_rfl⟩,rfl⟩)
          · exact Or.inl ⟨t,⟨hgt,ht.2⟩,rfl⟩
        · have hAE : γ k '' Icc 0 1 ⊆ E \ {q} := fun z hz =>
            ⟨hγ k hz,fun e => Set.disjoint_left.1 (hpair hk) hz (e.symm ▸ ⟨r,hr,hrq⟩)⟩
          exact Or.inr (unboundedReach_of_attached hBpc hBun hBE (hγpc k) hAE
            (p := B (a k)) ⟨a k,rfl⟩ ⟨0,by norm_num,hroot k⟩ ⟨t,ht,rfl⟩)
    rcases hr.2.lt_or_eq with hlt | he
    · obtain ⟨hdc,hdsub⟩ := hdistal j r ⟨hr.1,hlt⟩ hqj
      exact Or.inr ⟨j,r,⟨hr.1,hlt⟩,hqj,hdc,hdsub,hreach⟩
    · refine Or.inl fun z hz => (hreach z hz).resolve_left ?_
      rintro ⟨t,ht,-⟩
      exact (not_lt_of_ge (he ▸ ht.2)) ht.1

end IGBlueprint.Lib.N23_1
