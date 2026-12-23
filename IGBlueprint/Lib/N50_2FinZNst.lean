import IGBlueprint.Lib.N50_2FinZMrk
import IGBlueprint.Lib.N36_2FinMks

/-!
# Node 50.2, step `LastStep`: small neighbourhoods in the disk of the future

`Lnk` (36.2) links the traversal `A` of a disk `V` of the future with the contour. `Nsc.nst`: small neighbourhoods of the point `p = f v` which the
contour encloses are small neighbourhoods of `v` which `A` encloses. `Nst.nsc`: and back.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real unitInterval

namespace IGBlueprint.Lib.N50_2Fin.LastZ

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N36_2Fin (Lnk fw fw_lt fw_one usr usr_mem usr_inv inv_lt_iff usr_lt_iff)

variable {A : Curve} {f : SphereMap} {c : Contour} {z p v : ℂ} {V : Set Sph} {g : I → I} {e : OpenPartialHomeomorph Sph Sph} {t : ℝ}

theorem fw_usr {s : ℝ} (h : 0 ≤ s) : fw c z (usr s) = pt (c.η (c.through z + s)) := by
  rw [fw_lt (usr_mem h).2, usr_inv h]

/-- The clock of the future. -/
def clk (u : ℝ) : ℝ := u / (1 - u)

theorem usr_clk {u : ℝ} (h1 : u < 1) : usr (clk u) = u := by
  unfold usr clk
  have : 1 - u ≠ 0 := by linarith
  field_simp; ring

theorem clk_nonneg {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 1) : 0 ≤ clk u := div_nonneg h0 (by linarith)

theorem clk_lt {u w : ℝ} (h0 : 0 ≤ u) (h : u < w) (h1 : w < 1) : clk u < clk w := by
  rw [← usr_lt_iff (clk_nonneg h0 (h.trans h1)) (clk_nonneg (h0.trans h.le) h1), usr_clk h1, usr_clk (h.trans h1)]; exact h

theorem clk_le {u w : ℝ} (h0 : 0 ≤ u) (h : u ≤ w) (h1 : w < 1) : clk u ≤ clk w := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  · exact (clk_lt h0 h h1).le

/-- **From the disk to the contour.** -/
theorem Nst.nsc (N : Lnk A f (fw c z) V g) (hV : pole ∉ V) (he : ⇑e = f) (hes : e.source = half) (hv : v ∈ H) (hp : f (pt v) = pt p)
    (h1 : ∀ r, c.η r = p → r = t) (h : Nst A v) : Nsc c t p := by
  have hh : pt v ∈ half := ⟨v, hv, rfl⟩
  have hvs : pt v ∈ e.source := hes ▸ hh
  have key : ∀ O ∈ 𝓝 (pt p), e.source ∩ f ⁻¹' O ∈ 𝓝 (pt v) := fun O hO => by
    refine inter_mem (e.open_source.mem_nhds hvs) ?_
    have := (e.continuousAt hvs).preimage_mem_nhds (t := O) (by rw [he, hp]; exact hO)
    rwa [he] at this
  have sub : ∀ O, f '' (e.source ∩ f ⁻¹' O) ⊆ O := fun O => by rintro _ ⟨z, hz, rfl⟩; exact hz.2
  have tm : ∀ r : I, A.run r = pt v → (g r : ℝ) < 1 ∧ c.through z + clk (g r) = t := fun r hr => by
    have h2 := N.eq r
    rw [hr, hp] at h2
    have h3 : (g r : ℝ) < 1 := lt_of_le_of_ne (g r).2.2 fun e => by rw [e, fw_one] at h2; exact OnePoint.coe_ne_infty _ h2
    rw [fw_lt h3] at h2
    exact ⟨h3, h1 _ (OnePoint.coe_injective h2).symm⟩
  have img : ∀ r : I, A.run r ∈ e.source → (g r : ℝ) < 1 ∧ f (A.run r) = pt (c.η (c.through z + clk (g r))) := fun r hr => by
    have h2 := N.eq r
    have h3 : (g r : ℝ) < 1 := lt_of_le_of_ne (g r).2.2 fun e => by
      rw [e, fw_one] at h2
      exact hV (h2 ▸ N.bij.mapsTo (hes ▸ hr))
    exact ⟨h3, by rw [h2, fw_lt h3]; rfl⟩
  constructor
  · intro O hO
    obtain ⟨s, t', a1, a2, a3⟩ := h.early _ (key O hO)
    obtain ⟨t1, t2⟩ := tm t' a2
    have h4 := a3.map e inter_subset_left
    rw [he, hp] at h4
    have h5 : (g s : ℝ) < g t' := N.mono a1
    refine ⟨c.through z + clk (g s), by rw [← t2]; linarith [clk_lt (g s).2.1 h5 t1], h4.mono ?_ (sub O)⟩
    rintro _ ⟨_, ⟨⟨r, hrs, rfl⟩, hr⟩, rfl⟩
    obtain ⟨i1, i2⟩ := img r hr
    exact ⟨_, add_le_add le_rfl (clk_le (g r).2.1 (N.mono.monotone hrs) (h5.trans t1)), i2.symm⟩
  · intro O hO
    obtain ⟨s, t', a1, a2, a3⟩ := h.late _ (key O hO)
    obtain ⟨t1, t2⟩ := tm t' a2
    have h4 := a3.map e inter_subset_left
    rw [he, hp] at h4
    have h5 : (g t' : ℝ) < g s := N.mono a1
    by_cases hs : (g s : ℝ) < 1
    · refine ⟨c.through z + clk (g s), by rw [← t2]; linarith [clk_lt (g t').2.1 h5 hs], h4.mono ?_ (sub O)⟩
      rintro _ ⟨_, ⟨⟨r, hrs, rfl⟩, hr⟩, rfl⟩
      obtain ⟨i1, i2⟩ := img r hr
      exact ⟨_, add_le_add le_rfl (clk_le (g s).2.1 (N.mono.monotone hrs) i1), i2.symm⟩
    · refine ⟨t + 1, by linarith, h4.mono ?_ (sub O)⟩
      rintro _ ⟨_, ⟨⟨r, hrs, rfl⟩, hr⟩, rfl⟩
      exact absurd (lt_of_le_of_lt (show (g s : ℝ) ≤ g r from N.mono.monotone hrs) (img r hr).1) hs

/-- **From the contour to the disk.** -/
theorem Nsc.nst (N : Lnk A f (fw c z) V g) (he : ⇑e = f) (hes : e.source = half) (het : e.target = V) (hfut : ∀ r, pt (c.η r) ∈ V → c.through z < r)
    (hv : v ∈ H) (hp : f (pt v) = pt p) (hct : c.η t = p) (h : Nsc c t p) : Nst A v := by
  have hh : pt v ∈ half := ⟨v, hv, rfl⟩
  have hvs : pt v ∈ e.source := hes ▸ hh
  have hpV : pt p ∈ V := hp ▸ N.bij.mapsTo hh
  have hsy : e.symm (pt p) = pt v := by rw [← hp, ← he]; exact e.left_inv hvs
  have key : ∀ O ∈ 𝓝 (pt v), e.target ∩ e.symm ⁻¹' O ∈ 𝓝 (pt p) := fun O hO => by
    have hpt : pt p ∈ e.target := het ▸ hpV
    refine inter_mem (e.open_target.mem_nhds hpt) ?_
    exact (e.symm.continuousAt hpt).preimage_mem_nhds (by rw [hsy]; exact hO)
  have sub : ∀ O, e.symm '' (e.target ∩ e.symm ⁻¹' O) ⊆ O := fun O => by rintro _ ⟨z, hz, rfl⟩; exact hz.2
  -- the time of a point of the disk
  have tm : ∀ r, pt (c.η r) ∈ V → ∃ s : I, (g s : ℝ) = usr (r - c.through z) ∧ A.run s = e.symm (pt (c.η r)) := fun r hr => by
    have h0 : 0 ≤ r - c.through z := by linarith [hfut r hr]
    have h2 : fw c z (usr (r - c.through z)) = pt (c.η r) := by rw [fw_usr h0]; congr 2; ring
    obtain ⟨s, hs⟩ := N.ran ⟨usr (r - c.through z), (usr_mem h0).1⟩ (by show fw c z (usr _) ∈ V; rw [h2]; exact hr)
    have h3 : e.symm (pt (c.η r)) ∈ half := hes ▸ e.map_target (het ▸ hr)
    refine ⟨s, by rw [hs], (N.run_iff h3 s).2 ?_⟩
    rw [hs]
    show fw c z (usr _) = _
    rw [h2, ← he, e.right_inv (het ▸ hr)]
  have hT := hfut t (by rw [hct]; exact hpV)
  obtain ⟨t', t1, t2⟩ := tm t (by rw [hct]; exact hpV)
  rw [hct, hsy] at t2
  have h00 : (0 : I) ≠ t' := fun e' => by
    have h3 : A.start = pt v := by rw [← t2, ← e']; rfl
    rw [N.start] at h3
    have := OnePoint.coe_injective h3
    rw [← this] at hv; exact lt_irrefl (0:ℝ) hv
  have h11 : t' ≠ 1 := fun e' => by
    have h3 : A.finish = pt v := by rw [← t2, e']; rfl
    rw [N.finish] at h3
    exact OnePoint.coe_ne_infty _ h3.symm
  constructor
  · intro O hO
    obtain ⟨s, a1, a3⟩ := h.early _ (key O hO)
    have h4 := a3.map e.symm inter_subset_left
    rw [hsy] at h4
    set b := usr (max (s - c.through z) 0) with hb
    have h5 : b < g t' := by
      rw [t1, usr_lt_iff (le_max_right _ _) (by linarith)]
      exact max_lt (by linarith) (by linarith)
    obtain ⟨s₀, hs, h6⟩ : ∃ s₀ < t', b < g s₀ := by
      have h7 : ∀ᶠ x in 𝓝[<] t', b < (g x : ℝ) := (((continuous_subtype_val.comp N.cont).tendsto t').mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds h5)
      have : (𝓝[<] t').NeBot := nhdsLT_neBot_of_exists_lt ⟨0, lt_of_le_of_ne t'.2.1 h00⟩
      obtain ⟨x, hx, hx'⟩ := (h7.and self_mem_nhdsWithin).exists
      exact ⟨x, hx', hx⟩
    refine ⟨s₀, t', hs, t2, h4.mono ?_ (sub O)⟩
    rintro _ ⟨_, ⟨⟨r, hrs, rfl⟩, hr⟩, rfl⟩
    have hrV : pt (c.η r) ∈ V := het ▸ hr
    obtain ⟨x, x1, x2⟩ := tm r hrV
    refine ⟨x, le_of_lt (N.mono.lt_iff_lt.1 ?_), x2⟩
    show (g x : ℝ) < g s₀
    refine lt_of_le_of_lt ?_ h6
    rw [x1, hb]
    have h8 := hfut r hrV
    refine not_lt.1 fun h9 => ?_
    rw [usr_lt_iff (le_max_right _ _) (by linarith)] at h9
    exact absurd ((le_max_left _ _).trans_lt h9) (by have : r ≤ s := hrs; linarith)
  · intro O hO
    obtain ⟨s, a1, a3⟩ := h.late _ (key O hO)
    have h4 := a3.map e.symm inter_subset_left
    rw [hsy] at h4
    have h5 : (g t' : ℝ) < usr (s - c.through z) := by
      rw [t1, usr_lt_iff (by linarith) (by linarith)]; linarith
    obtain ⟨s₀, hs, h6⟩ : ∃ s₀ > t', (g s₀ : ℝ) < usr (s - c.through z) := by
      have h7 : ∀ᶠ x in 𝓝[>] t', (g x : ℝ) < usr (s - c.through z) := (((continuous_subtype_val.comp N.cont).tendsto t').mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds h5)
      have : (𝓝[>] t').NeBot := nhdsGT_neBot_of_exists_gt ⟨1, lt_of_le_of_ne t'.2.2 h11⟩
      obtain ⟨x, hx, hx'⟩ := (h7.and self_mem_nhdsWithin).exists
      exact ⟨x, hx', hx⟩
    refine ⟨s₀, t', hs, t2, h4.mono ?_ (sub O)⟩
    rintro _ ⟨_, ⟨⟨r, hrs, rfl⟩, hr⟩, rfl⟩
    have hrV : pt (c.η r) ∈ V := het ▸ hr
    obtain ⟨x, x1, x2⟩ := tm r hrV
    refine ⟨x, le_of_lt (N.mono.lt_iff_lt.1 ?_), x2⟩
    show (g s₀ : ℝ) < g x
    refine lt_of_lt_of_le h6 ?_
    rw [x1]
    refine not_lt.1 fun h9 => ?_
    rw [usr_lt_iff (by linarith [hfut r hrV]) (by linarith)] at h9
    have : s ≤ r := hrs; linarith

end IGBlueprint.Lib.N50_2Fin.LastZ
