import IGBlueprint.Lib.N30_1Disk

/-! Two simple recorded arcs with a common subarc coincide locally at each
strictly interior point of that subarc. All remaining portions have
positive clearance by compactness. -/

set_option autoImplicit false
noncomputable section

open Set Topology
open InteractingSLE.Foundations.ThetaCurve

namespace IGBlueprint.Lib.N30_1CommonBanks

/-- Near an interior part of an injective compact arc, the arc contains
only that part. -/
theorem exists_local_subarc {w : ℝ → ℂ} (hwc : ContinuousOn w (Icc 0 1))
    (hwi : InjOn w (Icc 0 1)) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    {p : ℂ} (hp : p ∈ w '' Ioo a b) :
    ∃ N : Set ℂ, IsOpen N ∧ p ∈ N ∧
      ∀ z ∈ N, z ∈ arc w ↔ z ∈ w '' Icc a b := by
  let K := w '' Icc 0 a ∪ w '' Icc b 1
  have hK : IsClosed K :=
    ((isCompact_Icc.image_of_continuousOn (hwc.mono (Icc_subset_Icc le_rfl (hab.le.trans hb)))).isClosed).union
    ((isCompact_Icc.image_of_continuousOn (hwc.mono (Icc_subset_Icc (ha.trans hab.le) le_rfl))).isClosed)
  obtain ⟨u,hu,rfl⟩ := hp
  have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨ha.trans hu.1.le,hu.2.le.trans hb⟩
  have hpK : w u ∉ K := by
    rintro (⟨v,hv,he⟩ | ⟨v,hv,he⟩)
    · have he' := hwi ⟨hv.1,hv.2.trans (hab.le.trans hb)⟩ hu' he
      exact hu.1.not_ge (he' ▸ hv.2)
    · have he' := hwi ⟨(ha.trans hab.le).trans hv.1,hv.2⟩ hu' he
      exact hu.2.not_ge (he' ▸ hv.1)
  refine ⟨Kᶜ,hK.isOpen_compl,hpK,fun z hz => ?_⟩
  constructor
  · rintro ⟨v,hv,rfl⟩
    have hvl : a < v := by
      by_contra! hv'
      exact hz (Or.inl ⟨v,⟨hv.1,hv'⟩,rfl⟩)
    have hvr : v < b := by
      by_contra! hv'
      exact hz (Or.inr ⟨v,⟨hv',hv.2⟩,rfl⟩)
    exact ⟨v,⟨hvl.le,hvr.le⟩,rfl⟩
  · exact fun hz => image_mono (Icc_subset_Icc ha hb) hz

/-- The interiors of common simple subarcs have a neighborhood on which
the two full arcs are identical. -/
theorem locally_equal_of_shared_subarc {w v : ℝ → ℂ}
    (hwc : ContinuousOn w (Icc 0 1)) (hwi : InjOn w (Icc 0 1))
    (hvc : ContinuousOn v (Icc 0 1)) (hvi : InjOn v (Icc 0 1))
    {a b a' b' : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (ha' : 0 ≤ a') (hab' : a' < b') (hb' : b' ≤ 1)
    (hshare : w '' Icc a b = v '' Icc a' b')
    {p : ℂ} (hp : p ∈ w '' Ioo a b) (hp' : p ∈ v '' Ioo a' b') :
    ∃ N : Set ℂ, IsOpen N ∧ p ∈ N ∧ ∀ z ∈ N, z ∈ arc w ↔ z ∈ arc v := by
  obtain ⟨U,hU,hpU,hUw⟩ := exists_local_subarc hwc hwi ha hab hb hp
  obtain ⟨V,hV,hpV,hVv⟩ := exists_local_subarc hvc hvi ha' hab' hb' hp'
  refine ⟨U ∩ V,hU.inter hV,⟨hpU,hpV⟩,fun z hz => ?_⟩
  rw [hUw z hz.1,hVv z hz.2,hshare]

/-- Finite common subarc data and finitely many remaining contacts imply
local coincidence at every common point away from a finite exceptional
set of physical values. -/
theorem finite_local_coincidence {w v : ℝ → ℂ}
    (hwc : ContinuousOn w (Icc 0 1)) (hwi : InjOn w (Icc 0 1))
    (hvc : ContinuousOn v (Icc 0 1)) (hvi : InjOn v (Icc 0 1))
    {E : Set ℂ} (hE : E.Finite) {m : ℕ} (a b a' b' : Fin m → ℝ)
    (hparam : ∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ 1 ∧ 0 ≤ a' i ∧ a' i < b' i ∧ b' i ≤ 1)
    (hshare : ∀ i, w '' Icc (a i) (b i) = v '' Icc (a' i) (b' i))
    (hcover : arc w ∩ arc v ⊆ E ∪ ⋃ i, w '' Icc (a i) (b i)) :
    ∃ E' : Set ℂ, E'.Finite ∧
      ∀ p ∈ arc w ∩ arc v, p ∉ E' →
        ∃ N : Set ℂ, IsOpen N ∧ p ∈ N ∧ ∀ z ∈ N, z ∈ arc w ↔ z ∈ arc v := by
  let E' := E ∪ ⋃ i, ({w (a i),w (b i)} ∪ {v (a' i),v (b' i)})
  have hE' : E'.Finite := hE.union (Set.finite_iUnion fun i => (finite_insert.mpr (finite_singleton _)).union (finite_insert.mpr (finite_singleton _)))
  refine ⟨E',hE',fun p hp hpE => ?_⟩
  have hp0 : p ∉ E := fun h => hpE (Or.inl h)
  obtain ⟨i,hi⟩ := mem_iUnion.1 ((hcover hp).resolve_left hp0)
  have hi' : p ∈ v '' Icc (a' i) (b' i) := hshare i ▸ hi
  have hpo : p ∉ ({w (a i),w (b i)} ∪ {v (a' i),v (b' i)}) := fun h => hpE (Or.inr (mem_iUnion.2 ⟨i,h⟩))
  obtain ⟨u,hu,hur⟩ := hi
  obtain ⟨u',hu',hur'⟩ := hi'
  have huI : u ∈ Ioo (a i) (b i) := by
    refine ⟨lt_of_le_of_ne hu.1 ?_,lt_of_le_of_ne hu.2 ?_⟩
    · intro he
      exact hpo (Or.inl (Or.inl ((congrArg w he).trans hur |>.symm)))
    · intro he
      exact hpo (Or.inl (Or.inr (hur.symm.trans (congrArg w he))))
  have huI' : u' ∈ Ioo (a' i) (b' i) := by
    refine ⟨lt_of_le_of_ne hu'.1 ?_,lt_of_le_of_ne hu'.2 ?_⟩
    · intro he
      exact hpo (Or.inr (Or.inl ((congrArg v he).trans hur' |>.symm)))
    · intro he
      exact hpo (Or.inr (Or.inr (hur'.symm.trans (congrArg v he))))
  obtain ⟨ha,hab,hb,ha',hab',hb'⟩ := hparam i
  exact locally_equal_of_shared_subarc hwc hwi hvc hvi ha hab hb ha' hab' hb'
    (hshare i) ⟨u,huI,hur⟩ ⟨u',huI',hur'⟩

end IGBlueprint.Lib.N30_1CommonBanks
