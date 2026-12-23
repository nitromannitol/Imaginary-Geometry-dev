import IGBlueprint.Lib.N50_2FinZFul

/-!
# Node 50.2, step `LastStep`: the disks at `p` are disks at close times

`Sm c t p`: at times close to `t` the component of `p` off the past (the future) is small. `Sm.off_right`, `Sm.off_left`: a component of an open
side of `p` stays away from `p`. `Sm.near_right`, `Sm.near_left`: it is a component of the open side at all close times. No probability.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N50_2Fin.LastZ

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N32_3Fin (closed_contour)

variable {p : ℂ} {c : Contour} {t : ℝ} {U : Set ℂ}

/-- **The components of `p` at close times are small.** -/
structure Sm (c : Contour) (t : ℝ) (p : ℂ) : Prop where
  early : ∀ ε > 0, ∃ s < t, connectedComponentIn (c.η '' Iic s)ᶜ p ⊆ ball p ε
  late : ∀ ε > 0, ∃ s, t < s ∧ connectedComponentIn (c.η '' Ici s)ᶜ p ⊆ ball p ε

theorem comp_ne {A : Set ℂ} (h : IsComp A U) : U.Nonempty := by
  obtain ⟨z, hz, rfl⟩ := h
  exact ⟨z, mem_connectedComponentIn hz⟩

theorem comp_sub {A : Set ℂ} (h : IsComp A U) : U ⊆ A := by
  obtain ⟨z, hz, rfl⟩ := h
  exact connectedComponentIn_subset _ _

theorem comp_open {A : Set ℂ} (hA : IsOpen A) (h : IsComp A U) : IsOpen U := by
  obtain ⟨z, hz, rfl⟩ := h
  exact hA.connectedComponentIn

/-- A component off a large closed set stays away from `p` if the component of `p` off a smaller closed set is small. -/
theorem off_of {K : Set ℂ} (hp : p ∈ K)
    (h : ∀ ε > 0, ∃ K' ⊆ K, IsClosed K' ∧ p ∉ K' ∧ connectedComponentIn K'ᶜ p ⊆ ball p ε) (hU : IsComp Kᶜ U) : p ∉ closure U := by
  intro hc
  obtain ⟨w, hw⟩ := comp_ne hU
  have hwp : w ≠ p := fun e => comp_sub hU hw (e ▸ hp)
  obtain ⟨K', h1, h2, h3, h4⟩ := h (dist w p) (dist_pos.2 hwp)
  have h5 : IsOpen (connectedComponentIn K'ᶜ p) := h2.isOpen_compl.connectedComponentIn
  obtain ⟨v, hv, hvU⟩ := mem_closure_iff.1 hc _ h5 (mem_connectedComponentIn h3)
  have h6 : IsPreconnected U := by obtain ⟨z, -, rfl⟩ := hU; exact isPreconnected_connectedComponentIn
  have h7 : U ⊆ connectedComponentIn K'ᶜ v := h6.subset_connectedComponentIn hvU ((comp_sub hU).trans (compl_subset_compl.2 h1))
  rw [← connectedComponentIn_eq hv] at h7
  exact lt_irrefl _ (mem_ball.1 (h4 (h7 hw)))

/-- A component off a closed set which is away from the difference of two closed sets. -/
theorem comp_of {K K' : Set ℂ} (hK : IsClosed K) (h : K' ⊆ K) (hU : IsComp Kᶜ U) (hd : ∀ x ∈ K, x ∉ K' → x ∉ closure U) : IsComp K'ᶜ U := by
  have oU := comp_open hK.isOpen_compl hU
  have sU := comp_sub hU
  obtain ⟨z, hz, rfl⟩ := hU
  have hz' : z ∈ K'ᶜ := fun h1 => hz (h h1)
  refine ⟨z, hz', Subset.antisymm (connectedComponentIn_mono z (compl_subset_compl.2 h)) ?_⟩
  set V := connectedComponentIn Kᶜ z with hV
  -- `V` is open and closed in the complement of `K'`
  have h1 : ∀ x ∈ K'ᶜ, x ∈ closure V → x ∈ V := fun x hx hc => by
    by_cases hxK : x ∈ K
    · exact absurd hc (hd x hxK hx)
    · obtain ⟨y, hy, hyV⟩ := mem_closure_iff.1 hc _ (hK.isOpen_compl.connectedComponentIn (x := x)) (mem_connectedComponentIn hxK)
      have e1 := connectedComponentIn_eq hy
      have e2 := connectedComponentIn_eq hyV
      rw [hV, e2, ← e1]
      exact mem_connectedComponentIn hxK
  have h2 : IsPreconnected (connectedComponentIn K'ᶜ z) := isPreconnected_connectedComponentIn
  refine h2.subset_of_closure_inter_subset oU ⟨z, mem_connectedComponentIn hz', mem_connectedComponentIn hz⟩ ?_
  rintro x ⟨hx1, hx2⟩
  exact h1 x (connectedComponentIn_subset _ _ hx2) hx1

variable (hc : c.proper) (h1 : ∀ s, c.η s = p → s = t) (hp : c.η t = p)

include hc h1 hp

theorem Sm.off_right (h : Sm c t p) (hU : IsComp (c.η '' Iic t)ᶜ U) : p ∉ closure U := by
  refine off_of (K := c.η '' Iic t) ⟨t, self_mem_Iic, hp⟩ (fun ε hε => ?_) hU
  obtain ⟨s, hs, h2⟩ := h.early ε hε
  exact ⟨_, image_mono (Iic_subset_Iic.2 hs.le), closed_contour hc _ isClosed_Iic, fun ⟨r, hr, e⟩ => (h1 r e ▸ hr : t ∈ Iic s).not_gt hs, h2⟩

theorem Sm.off_left (h : Sm c t p) (hU : IsComp (c.η '' Ici t)ᶜ U) : p ∉ closure U := by
  refine off_of (K := c.η '' Ici t) ⟨t, self_mem_Ici, hp⟩ (fun ε hε => ?_) hU
  obtain ⟨s, hs, h2⟩ := h.late ε hε
  exact ⟨_, image_mono (Ici_subset_Ici.2 hs.le), closed_contour hc _ isClosed_Ici, fun ⟨r, hr, e⟩ => (h1 r e ▸ hr : t ∈ Ici s).not_gt hs, h2⟩

/-- **The disks of the future of `p`** are disks of the future at all close earlier times. -/
theorem Sm.near_right (h : Sm c t p) (hU : IsComp (c.η '' Iic t)ᶜ U) : ∃ t₀ < t, ∀ s ∈ Icc t₀ t, IsComp (c.η '' Iic s)ᶜ U := by
  have h2 := h.off_right hc h1 hp hU
  have h3 : ∀ᶠ s in 𝓝 t, c.η s ∉ closure U := by
    refine hc.1.continuousAt.eventually (isClosed_closure.isOpen_compl.mem_nhds ?_)
    rw [hp]; exact h2
  obtain ⟨δ, hδ, h4⟩ := Metric.eventually_nhds_iff.1 h3
  refine ⟨t - δ / 2, by linarith, fun s hs => comp_of (closed_contour hc _ isClosed_Iic) (image_mono (Iic_subset_Iic.2 hs.2)) hU ?_⟩
  rintro _ ⟨r, hr, rfl⟩ hn
  have h5 : s < r := not_le.1 fun h => hn ⟨r, h, rfl⟩
  exact h4 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, mem_Iic.1 hr])

/-- **The disks of the past of `p`** are disks of the past at all close later times. -/
theorem Sm.near_left (h : Sm c t p) (hU : IsComp (c.η '' Ici t)ᶜ U) : ∃ t₀, t < t₀ ∧ ∀ s ∈ Icc t t₀, IsComp (c.η '' Ici s)ᶜ U := by
  have h2 := h.off_left hc h1 hp hU
  have h3 : ∀ᶠ s in 𝓝 t, c.η s ∉ closure U := by
    refine hc.1.continuousAt.eventually (isClosed_closure.isOpen_compl.mem_nhds ?_)
    rw [hp]; exact h2
  obtain ⟨δ, hδ, h4⟩ := Metric.eventually_nhds_iff.1 h3
  refine ⟨t + δ / 2, by linarith, fun s hs => comp_of (closed_contour hc _ isClosed_Ici) (image_mono (Ici_subset_Ici.2 hs.1)) hU ?_⟩
  rintro _ ⟨r, hr, rfl⟩ hn
  have h5 : r < s := not_le.1 fun h => hn ⟨r, h, rfl⟩
  exact h4 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.2, mem_Ici.1 hr])

end IGBlueprint.Lib.N50_2Fin.LastZ
