import IGBlueprint.Lib.N25_6OpeningNoForce

import IGBlueprint.InteriorTests
set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib

/-- The two compact launch experiments have exact matching base
heights and derivative branches when their genuine launch intervals
are small enough to exclude every nonzero force mark. -/
theorem terminal_launch_matches {o : Opening} {N : Nest} {B : Launch} {k : ℝ}
    (hN : N.valid) (hB : B.valid N)
    (hB0 : B.wall 0=0)
    {ε d : ℝ} (hε : 0<ε) (hd : 0<d)
    (hSource : N.outer.flat⊆Ioo (-ε) ε)
    (hTarget : MapsTo B.wall N.outer.flat (Ioo (-d) d))
    (h₁ : ∀ t∈Ioo (-ε) ε,t≠0→
      t∉o.word.marks∧o.word.heights k t=if t<0 then -lam k else lam k)
    (h₂ : ∀ t∈Ioo (-d) d,t≠0→
      t∉B.word.marks∧B.word.heights k t=if t<0 then -lam k else lam k)
    (harg : ∀ t∈Ioo N.outer.l N.outer.r,Tendsto B.arg (𝓝[points N.outer.inside] (t:ℂ)) (𝓝 0)) :
    o.model.matchesOn N k B := by
  intro t ht
  have ht' : t∈N.outer.flat:=Ioo_subset_Icc_self ht
  have h0flat : (0:ℝ)∈N.outer.flat:=⟨hN.2.2.1.1.le,hN.2.2.1.2.1.le⟩
  have hmono := hB.2.2.2.2.2.2.2.2.1
  have hwall : o.model.wall t=t:=rfl
  rw [hwall]
  have hBsign : ∀ {t : ℝ},t∈N.outer.flat→t<0→B.wall t<0 := fun ht h=>by
    have he:=hmono ht h0flat h
    exact he.trans_eq hB0
  have hBpos : ∀ {t : ℝ},t∈N.outer.flat→0<t→0<B.wall t := fun ht h=>by
    rw [←hB0];exact hmono h0flat ht h
  by_cases ht₀ : t=0
  · subst t
    rw [hB0]
    refine ⟨⟨fun _=>Set.mem_insert _ _,fun _=>Set.mem_insert _ _⟩,⟨0,tendsto_const_nhds,harg 0 ht⟩,?_⟩
    intro h;exact (h (Set.mem_insert _ _)).elim
  · have hBne : B.wall t≠0 := by
      intro he
      exact ht₀ (hmono.injOn ht' h0flat (he.trans hB0.symm))
    obtain ⟨hn,hh⟩:=h₁ t (hSource ht') ht₀
    obtain ⟨hn',hh'⟩:=h₂ (B.wall t) (hTarget ht') hBne
    refine ⟨⟨fun h=>False.elim (hn h),fun h=>False.elim (hn' h)⟩,
      ⟨0,tendsto_const_nhds,harg t ht⟩,fun _=>?_⟩
    rw [show o.model.word.heights k t = o.word.heights k t from rfl,hh,hh']
    by_cases h : t<0
    · rw [if_pos h,if_pos (hBsign ht' h)]
    · have hpos:=lt_of_le_of_ne (le_of_not_gt h) (Ne.symm ht₀)
      rw [if_neg h,if_neg (not_lt_of_ge (hBpos ht' hpos).le)]

end IGBlueprint.Lib.N25_6
