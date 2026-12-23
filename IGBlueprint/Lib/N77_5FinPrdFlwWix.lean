import IGBlueprint.Lib.N77_5FinPrdFlwWin

/-!
# 77.5, the law given the first path: the self-contacts of a held path

`win_exists`: on every lift of a held path the stubs are the parts before `α` and after `β`, and the path comes back to a point only
before `α` or after `β`: a stub does not meet the rest, and the middle runs in a disk (`no_loop`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N77_5FinPrd.Flw

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_5FinPrd IGBlueprint.Lib.N29_5Fin

local notation "𝕀" => unitInterval

variable {a : Passage} {A D X : Curve}

/-- The stubs and the self-contacts on the lift `a` of `X`. -/
structure Win (A D X : Curve) (a : Passage) (α β : ℝ) : Prop where
  lifts : a.lifts X
  hα : α ∈ Ioo (0:ℝ) 1
  hβ : β ∈ Ioo (0:ℝ) 1
  lt : α < β
  tipA : gg a α = A.finish
  tipD : gg a β = D.start
  inner : ∀ u ∈ 𝕀, gg a u ∈ A.trace ↔ u ≤ α
  outer : ∀ u ∈ 𝕀, gg a u ∈ D.trace ↔ β ≤ u
  split : ∀ u ∈ 𝕀, ∀ v ∈ 𝕀, u < v → gg a u = gg a v → v < α ∨ β < u

theorem tips_ne {j : ℤ} {x : DirectedPair} (h : keepsStubs A D j x) :
    (A.finish ≠ pt 0 ∧ A.finish ≠ pole) ∧ D.start ≠ pt 0 ∧ D.start ≠ pole := by
  have h1 := N77_2Fin.proper_of_lift h.2.2.2.2.2.2.2.2.1
  have h2 : pt 0 ∈ x.2.trace := by rw [← h1.1]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have h3 : pole ∈ x.2.trace := by rw [← h1.2.1]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  exact ⟨⟨fun e => h.2.2.2.2.1 (e ▸ h2), fun e => h.2.2.2.2.1 (e ▸ h3)⟩, fun e => h.2.2.2.2.2.1 (e ▸ h2), fun e => h.2.2.2.2.2.1 (e ▸ h3)⟩

theorem win_exists (hd : Disjoint (innerFill A) (outerFill D)) (hh : Held A D X) (ha : a.lifts X) : ∃ α β, Win A D X a α β := by
  obtain ⟨⟨U, f, hf, hU, hmU⟩, j, Y, hk⟩ := hh
  obtain ⟨h1, h2, h3, -⟩ := stub_times hk
  have h5 := outer_eq hk
  have hle := tips_le hd hk
  obtain ⟨⟨a0, a1⟩, d0, d1⟩ := tips_ne hk
  have hX := N77_2Fin.proper_of_lift ha
  dsimp only at h1 h2 h3 h5 hle
  have hAD : ∀ p ∈ A.trace, p ∉ D.trace := fun p hp hp' => disjoint_left.1 hd (trace_fill A hp) (trace_fill' D hp')
  have tA : A.finish ∈ A.trace := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  have tD : D.start ∈ D.trace := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  obtain ⟨α, hα, eα, uα, iα, iα'⟩ := cut_pt ha hk.2.2.1 a0 a1
  obtain ⟨β, hβ, eβ, uβ, iβ, iβ'⟩ := cut_pt ha hk.2.2.2.1 d0 d1
  rw [← h3] at iα
  rw [← h5] at iβ'
  -- a time after the first tip is not on the inner stub, a time before the second tip is not on the outer one
  have oA : ∀ t ∈ Ioc (X.firstTime {A.finish}) 1, X.run t ∉ A.trace := by
    intro t ht hA
    rcases lt_or_ge t (X.firstTime {D.start}) with h6 | h6
    · exact disjoint_left.1 hU (mid_mem hd hk hmU ⟨ht.1, h6⟩) (.inl hA)
    · exact hAD _ hA (h5 ▸ ⟨t, ⟨h6, ht.2⟩, rfl⟩)
  have oD : ∀ t ∈ Ico 0 (X.firstTime {D.start}), X.run t ∉ D.trace := by
    intro t ht hA
    rcases lt_or_ge (X.firstTime {A.finish}) t with h6 | h6
    · exact disjoint_left.1 hU (mid_mem hd hk hmU ⟨h6, ht.2⟩) (.inr hA)
    · exact hAD _ (h3 ▸ ⟨t, ⟨ht.1, h6⟩, rfl⟩) hA
  have rA : X.run (X.firstTime {A.finish}) = A.finish := (N17_2Step.firstTime_spec (eα ▸ gg_mem ha (Ioo_subset_Icc_self hα))).2
  have rD : X.run (X.firstTime {D.start}) = D.start := (N17_2Step.firstTime_spec (eβ ▸ gg_mem ha (Ioo_subset_Icc_self hβ))).2
  have inner : ∀ u ∈ 𝕀, gg a u ∈ A.trace ↔ u ≤ α := by
    intro u hu
    refine ⟨fun h => ?_, fun h => iα ▸ ⟨u, ⟨hu.1, h⟩, rfl⟩⟩
    by_contra hn
    obtain ⟨r, hr, e⟩ : gg a u ∈ X.run '' Icc (X.firstTime {A.finish}) 1 := iα' ▸ ⟨u, ⟨(not_le.1 hn).le, hu.2⟩, rfl⟩
    rcases hr.1.eq_or_lt with h6 | h6
    · exact hn (uα u hu (by rw [← e, ← h6, rA])).le
    · exact oA r ⟨h6, hr.2⟩ (e ▸ h)
  have outer : ∀ u ∈ 𝕀, gg a u ∈ D.trace ↔ β ≤ u := by
    intro u hu
    refine ⟨fun h => ?_, fun h => iβ' ▸ ⟨u, ⟨h, hu.2⟩, rfl⟩⟩
    by_contra hn
    obtain ⟨r, hr, e⟩ : gg a u ∈ X.run '' Icc 0 (X.firstTime {D.start}) := iβ ▸ ⟨u, ⟨hu.1, (not_le.1 hn).le⟩, rfl⟩
    rcases hr.2.eq_or_lt with h6 | h6
    · exact hn (uβ u hu (by rw [← e, h6, rD])).ge
    · exact oD r ⟨hr.1, h6⟩ (e ▸ h)
  have hlt : α < β := by
    by_contra hn
    exact hAD _ tA (eα ▸ (outer α (Ioo_subset_Icc_self hα)).2 (not_lt.1 hn))
  have mid : ∀ u ∈ Ioo α β, gg a u ∈ U := by
    intro u hu
    have huI : u ∈ 𝕀 := ⟨hα.1.le.trans hu.1.le, hu.2.le.trans hβ.2.le⟩
    obtain ⟨r, hr, e⟩ : gg a u ∈ X.run '' Icc (X.firstTime {A.finish}) 1 := iα' ▸ ⟨u, ⟨hu.1.le, huI.2⟩, rfl⟩
    have k1 : X.firstTime {A.finish} < r := hr.1.lt_of_ne fun h6 => hu.1.ne' (uα u huI (by rw [← e, ← h6, rA]))
    have k2 : r < X.firstTime {D.start} := by
      by_contra hn
      exact not_le.2 hu.2 ((outer u huI).1 (e ▸ h5 ▸ ⟨r, ⟨not_lt.1 hn, hr.2⟩, rfl⟩))
    rw [← e]; exact mid_mem hd hk hmU ⟨k1, k2⟩
  have hs0 : pt 0 ∉ U := fun h => disjoint_left.1 hU h (.inl (by
    rw [← gg_zero (a := a)]; exact (inner 0 ⟨le_rfl, zero_le_one⟩).2 hα.1.le))
  have hs1 : pole ∉ U := fun h => disjoint_left.1 hU h (.inr (by
    rw [← gg_one (a := a)]; exact (outer 1 ⟨zero_le_one, le_rfl⟩).2 hβ.2.le))
  refine ⟨α, β, ha, hα, hβ, hlt, eα, eβ, inner, outer, fun u hu v hv huv e => ?_⟩
  by_contra hn
  rw [not_or, not_lt, not_lt] at hn
  have k1 : α < u := by
    by_contra h
    have h6 := (inner v hv).1 (e ▸ (inner u hu).2 (not_lt.1 h))
    have h7 : v = α := le_antisymm h6 hn.1
    exact huv.ne ((uα u hu (e.trans (h7 ▸ eα))).trans h7.symm)
  have k2 : v < β := by
    by_contra h
    have h6 := (outer u hu).1 (e.symm ▸ (outer v hv).2 (not_lt.1 h))
    have h7 : u = β := le_antisymm hn.2 h6
    exact huv.ne (h7.trans (uβ v hv (e.symm.trans (h7 ▸ eβ))).symm)
  have mu : u ∈ Ioo (0:ℝ) 1 := ⟨hα.1.trans k1, (huv.trans k2).trans hβ.2⟩
  have mv : v ∈ Ioo (0:ℝ) 1 := ⟨mu.1.trans huv, k2.trans hβ.2⟩
  have hm := lt_strictMono mu mv huv
  have key := no_loop hf hs0 hs1 (pl' ha.1).cont hm.le (fun r hr => ?_) (OnePoint.coe_injective (by rw [gg_mid mu, gg_mid mv] at e; exact e))
  · exact hm.ne ((pl' ha.1).inj key)
  · obtain ⟨w, hw, rfl⟩ := N29_5Fin.exists_lt r
    rw [← gg_mid hw]
    exact mid w ⟨k1.trans_le (not_lt.1 fun h => not_lt.2 hr.1 (lt_strictMono hw mu h)),
      (not_lt.1 fun h => not_lt.2 hr.2 (lt_strictMono mv hw h) : w ≤ v).trans_lt k2⟩

end IGBlueprint.Lib.N77_5FinPrd.Flw
