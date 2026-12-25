import IGBlueprint.Lib.PrintedP4SharedBase

/-! Two passages which share a first stretch share a largest one before given times. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV.Shared

open IGBlueprint IGBlueprint.Lib.N28_4 IGBlueprint.PrintedIV

/-- The largest common stretch from the two times `s` and `t` which ends no later than `S` and `T`. -/
theorem exists_maximal_match {a b : Passage} (ha : Arcs a) (hb : Arcs b) (haI : a.I.OrdConnected)
    (hbI : b.I.OrdConnected) {s t S T u₀ v₀ : ℝ} (hs : s ∈ a.I) (ht : t ∈ b.I) (hS : S ∈ a.I)
    (hT : T ∈ b.I) (hsS : s < S) (hsu : s < u₀) (hv₀ : v₀ < T) (hM0 : Match a b s t u₀ v₀) :
    ∃ m V, s < m ∧ m ≤ S ∧ V ≤ T ∧ Match a b s t m V ∧
      ∀ u v, u ≤ S → v ≤ T → Match a b s t u v → u ≤ m := by
  have hsa : Icc s S ⊆ a.I := haI.out hs hS
  have hsb : Icc t T ⊆ b.I := hbI.out ht hT
  have hac := arcs_continuousOn ha
  have hbc := arcs_continuousOn hb
  set M : Set ℝ := {u | u ≤ S ∧ ∃ v, v ≤ T ∧ Match a b s t u v} with hM
  obtain ⟨v1, hv1, hM1⟩ := match_left hM0 (x := min u₀ S) (lt_min hsu hsS) (min_le_left _ _)
  have hne : M.Nonempty := ⟨_, min_le_right _ _, v1, hv1.trans hv₀.le, hM1⟩
  have hbdd : BddAbove M := ⟨S, fun u hu => hu.1⟩
  set m := sSup M with hm
  have hmS : m ≤ S := csSup_le hne fun u hu => hu.1
  have hsm : s < m :=
    (lt_min hsu hsS).trans_le (le_csSup hbdd ⟨min_le_right _ _, v1, hv1.trans hv₀.le, hM1⟩)
  have hex : ∀ x, ∃ u, x < m → x < u ∧ u ∈ M := by
    intro x
    by_cases hx : x < m
    · obtain ⟨u, hu, hxu⟩ := exists_lt_of_lt_csSup hne hx
      exact ⟨u, fun _ => ⟨hxu, hu⟩⟩
    · exact ⟨0, fun h' => (hx h').elim⟩
  choose q hq using hex
  have hclock : ∀ u ∈ M, ∃ χ : ℝ → ℝ, StrictMonoOn χ (Icc s u) ∧ ContinuousOn χ (Icc s u) ∧
      χ s = t ∧ EqOn (b.pos ∘ χ) a.pos (Icc s u) ∧ MapsTo χ (Icc s u) (Icc t T) := by
    rintro u ⟨-, v, hvT, hsu, χ, h1, h2, h3, h4, h5⟩
    refine ⟨χ, h1, h2, h3, h5, fun z hz => ⟨?_, ?_⟩⟩
    · exact h3 ▸ h1.monotoneOn (left_mem_Icc.2 hsu.le) hz hz.1
    · exact (h4 ▸ h1.monotoneOn hz (right_mem_Icc.2 hsu.le) hz.2 : χ z ≤ v).trans hvT
  choose! c hcm hcc hcs hce hcr using hclock
  have hagree : ∀ u ∈ M, ∀ u' ∈ M, EqOn (c u) (c u') (Icc s (min u u')) := by
    intro u hu u' hu'
    have h1 : Icc s (min u u') ⊆ Icc s u := Icc_subset_Icc_right (min_le_left _ _)
    have h2 : Icc s (min u u') ⊆ Icc s u' := Icc_subset_Icc_right (min_le_right _ _)
    exact clock_unique' hb (fun z hz => hsb (hcr u hu (h1 hz)))
      ((hcc u hu).mono h1) ((hcc u' hu').mono h2)
      ((hcs u hu).trans (hcs u' hu').symm) ((hce u hu).mono h1) ((hce u' hu').mono h2)
  set Ψ : ℝ → ℝ := fun x => c (q x) x with hΨ
  have hΨc : ∀ u ∈ M, ∀ x ∈ Icc s u, x < m → Ψ x = c u x := by
    intro u hu x hx hxm
    exact hagree _ (hq x hxm).2 u hu ⟨hx.1, le_min (hq x hxm).1.le hx.2⟩
  have hΨm : StrictMonoOn Ψ (Ico s m) := by
    intro x hx y hy hxy
    have hu := (hq y hy.2).2
    have hyu := (hq y hy.2).1
    have hxI : x ∈ Icc s (q y) := ⟨hx.1, (hxy.trans hyu).le⟩
    have hyI : y ∈ Icc s (q y) := ⟨hy.1, hyu.le⟩
    rw [hΨc _ hu x hxI (hxy.trans hy.2), hΨc _ hu y hyI hy.2]
    exact hcm _ hu hxI hyI hxy
  have hΨe : ∀ x ∈ Ico s m, b.pos (Ψ x) = a.pos x := by
    intro x hx
    exact hce _ (hq x hx.2).2 ⟨hx.1, (hq x hx.2).1.le⟩
  have hΨr : ∀ x ∈ Ico s m, Ψ x ∈ Icc t T := by
    intro x hx
    exact hcr _ (hq x hx.2).2 ⟨hx.1, (hq x hx.2).1.le⟩
  have hΨs : Ψ s = t := hcs _ (hq s hsm).2
  have hne' : (Ψ '' Ico s m).Nonempty := ⟨_, s, ⟨le_rfl, hsm⟩, rfl⟩
  have hΨb : BddAbove (Ψ '' Ico s m) := by
    refine ⟨T, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (hΨr x hx).2
  set V := sSup (Ψ '' Ico s m) with hV
  have hVT : V ≤ T := csSup_le hne' (by
    rintro _ ⟨x, hx, rfl⟩
    exact (hΨr x hx).2)
  have htV : t ≤ V := le_csSup hΨb ⟨s, ⟨le_rfl, hsm⟩, hΨs⟩
  have hVb : V ∈ b.I := hsb ⟨htV, hVT⟩
  set φ : ℝ → ℝ := fun x => if x < m then Ψ x else V with hφ
  have hφlt : ∀ x, x < m → φ x = Ψ x := fun x hx => if_pos hx
  have hφm' : φ m = V := if_neg (lt_irrefl m)
  have hbelow : ∀ x ∈ Ico s m, Ψ x < V := by
    intro x hx
    have hmid : (x + m) / 2 ∈ Ico s m := ⟨by linarith [hx.1, hx.2], by linarith [hx.2]⟩
    exact (hΨm hx hmid (by linarith [hx.2])).trans_le (le_csSup hΨb ⟨_, hmid, rfl⟩)
  have hφm : StrictMonoOn φ (Icc s m) := by
    intro x hx y hy hxy
    have hxm : x < m := hxy.trans_le hy.2
    rcases hy.2.lt_or_eq with hym | hym
    · rw [hφlt x hxm, hφlt y hym]
      exact hΨm ⟨hx.1, hxm⟩ ⟨hy.1, hym⟩ hxy
    · rw [hφlt x hxm, hym, hφm']
      exact hbelow x ⟨hx.1, hxm⟩
  have hφc : ContinuousOn φ (Icc s m) := by
    intro x hx
    rcases hx.2.lt_or_eq with hxm | hxm
    · have hu := (hq x hxm).2
      have hxu := (hq x hxm).1
      have hmin : min (q x) m ≤ m := min_le_right _ _
      have hxm' : x < min (q x) m := lt_min hxu hxm
      have h1 : ContinuousWithinAt (c (q x)) (Icc s (q x)) x := hcc _ hu x ⟨hx.1, hxu.le⟩
      have h2 : Icc s (q x) ∈ 𝓝[Icc s m] x := by
        refine mem_nhdsWithin.2 ⟨Iio (min (q x) m), isOpen_Iio, hxm', fun y hy => ?_⟩
        exact ⟨hy.2.1, (le_of_lt hy.1).trans (min_le_left _ _)⟩
      refine (h1.mono_of_mem_nhdsWithin h2).congr_of_eventuallyEq ?_ ?_
      · refine mem_nhdsWithin.2 ⟨Iio (min (q x) m), isOpen_Iio, hxm', fun y hy => ?_⟩
        have hym : y < m := lt_of_lt_of_le hy.1 hmin
        show φ y = c (q x) y
        rw [hφlt y hym]
        exact hΨc _ hu y ⟨hy.2.1, (le_of_lt hy.1).trans (min_le_left _ _)⟩ hym
      · rw [hφlt x hxm]
    · rw [hxm]
      refine Metric.continuousWithinAt_iff.2 fun ε hε => ?_
      obtain ⟨_, ⟨x₀, hx₀, rfl⟩, h'⟩ := exists_lt_of_lt_csSup hne' (show V - ε < V by linarith)
      refine ⟨m - x₀, by linarith [hx₀.2], fun y hy hd' => ?_⟩
      rw [hφm']
      rcases hy.2.lt_or_eq with hym | hym
      · rw [Real.dist_eq, abs_sub_lt_iff] at hd'
        have hx₀y : x₀ < y := by linarith [hd'.2]
        have h1 := hΨm hx₀ ⟨hy.1, hym⟩ hx₀y
        have h2 := hbelow y ⟨hy.1, hym⟩
        rw [hφlt y hym, Real.dist_eq, abs_sub_lt_iff]
        constructor <;> linarith
      · rw [hym, hφm', dist_self]
        exact hε
  have hma : m ∈ a.I := hsa ⟨hsm.le, hmS⟩
  have hposm : b.pos V = a.pos m := by
    haveI : (𝓝[Ico s m] m).NeBot := by
      rw [nhdsWithin_Ico_eq_nhdsLT hsm]
      infer_instance
    have h1 : Tendsto φ (𝓝[Ico s m] m) (𝓝 V) := by
      have := (hφc m (right_mem_Icc.2 hsm.le)).mono (Ico_subset_Icc_self : Ico s m ⊆ Icc s m)
      rw [ContinuousWithinAt, hφm'] at this
      exact this
    have h2 : Tendsto (fun x => b.pos (φ x)) (𝓝[Ico s m] m) (𝓝 (b.pos V)) :=
      (hbc.continuousAt (arcs_mem_nhds hb hVb)).tendsto.comp h1
    have h3 : Tendsto (fun x => b.pos (φ x)) (𝓝[Ico s m] m) (𝓝 (a.pos m)) := by
      refine Tendsto.congr' ?_
        ((hac.continuousAt (arcs_mem_nhds ha hma)).tendsto.mono_left nhdsWithin_le_nhds)
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [hφlt x hx.2, hΨe x hx]
    exact tendsto_nhds_unique h2 h3
  have hφe : EqOn (b.pos ∘ φ) a.pos (Icc s m) := by
    intro x hx
    rcases hx.2.lt_or_eq with hxm | hxm
    · show b.pos (φ x) = a.pos x
      rw [hφlt x hxm]
      exact hΨe x ⟨hx.1, hxm⟩
    · show b.pos (φ x) = a.pos x
      rw [hxm, hφm']
      exact hposm
  have hφs : φ s = t := (hφlt s hsm).trans hΨs
  have hMm : Match a b s t m V := ⟨hsm, φ, hφm, hφc, hφs, hφm', hφe⟩
  have htV' : t < V := hφs ▸ hφm' ▸ hφm (left_mem_Icc.2 hsm.le) (right_mem_Icc.2 hsm.le) hsm
  have haM : Icc s m ⊆ a.I := haI.out hs hma
  have hbM : Icc t V ⊆ b.I := hbI.out ht hVb
  exact ⟨m, V, hsm, hmS, hVT, hMm, fun u v hu hv h => le_csSup hbdd ⟨hu, v, hv, h⟩⟩

end IGBlueprint.PrintedIV.Shared
