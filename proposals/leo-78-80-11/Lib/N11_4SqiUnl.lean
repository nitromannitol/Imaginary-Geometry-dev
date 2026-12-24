import IGBlueprint.Lib.N11_4RbaTop
import IGBlueprint.Lib.N11_4RchJor
import IGBlueprint.Lib.N11_4Rga
import IGBlueprint.Lib.N77_3FinFac

/-! # Node 11.4, the chart of a face: two connected sets off the face are not linked on its boundary

`unlinked`: `f` is a chart of `O`; `A` (closed) and `B` are connected, disjoint, off `O`. Then their boundary points do not alternate on the line of `f`.
Proof: a half circle over the two points of `A` cuts `O` in two; Janiszewski's theorem for `A` with the half circle, and the complement of `O`. -/

set_option autoImplicit false
open Set Filter Topology Complex

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqi
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4
open IGBlueprint.Lib.N11_4Rch (semi semi_cont semi_zero semi_one semi_im semi_surj inner_conn outer_conn pt_half)

theorem line_lim {b : ℝ} {E : Set ℂ} (h : ∀ᶠ t : ℝ in 𝓝[>] 0, (⟨b, t⟩ : ℂ) ∈ E) : realPt b ∈ closure (pt '' E) := by
  refine mem_closure_of_tendsto (f := fun t : ℝ => pt (⟨b, t⟩ : ℂ)) (b := 𝓝[>] (0 : ℝ)) ?_ (h.mono fun t ht => mem_image_of_mem _ ht)
  have h2 : Continuous fun t : ℝ => (⟨b, t⟩ : ℂ) := by
    have e : (fun t : ℝ => (⟨b, t⟩ : ℂ)) = fun t : ℝ => (b : ℂ) + t * I := by
      ext t; apply Complex.ext <;> simp
    rw [e]; fun_prop
  exact ((pt_cont.comp h2).tendsto' 0 (realPt b) rfl).mono_left nhdsWithin_le_nhds

variable {f : SphereMap} {O : Region}

theorem sq2 (m : ℝ) : Continuous fun z : ℂ => (z.re - m) ^ 2 + z.im ^ 2 :=
  ((continuous_re.sub continuous_const).pow 2).add (continuous_im.pow 2)

theorem line_mem (b : ℝ) : realPt b ∈ closure half := N2_9.realPt_mem_closure_half b

theorem line_not (b : ℝ) : realPt b ∉ half := fun h => lt_irrefl (0 : ℝ) (by simpa [realPt] using pt_half.1 h)

theorem out (hf : Extended f half O) (b : ℝ) : f (realPt b) ∉ O := N77_3Fin.Sup.ext_out hf (line_mem b) (line_not b)

/-- A connected part of the half plane together with a point of the line in its closure. -/
theorem side_conn (hf : Extended f half O) {E : Set ℂ} (hE : IsPreconnected E) (hh : ∀ z ∈ E, 0 < z.im) {b : ℝ}
    (hb : realPt b ∈ closure (pt '' E)) : IsPreconnected (insert (f (realPt b)) (f '' (pt '' E))) := by
  have hs : pt '' E ⊆ half := by rintro _ ⟨z, hz, rfl⟩; exact pt_half.2 (hh z hz)
  have h1 : IsPreconnected (f '' (pt '' E)) := (hE.image _ pt_cont.continuousOn).image _ (hf.2.mono (hs.trans subset_closure))
  refine h1.subset_closure (subset_insert _ _) (insert_subset ?_ subset_closure)
  exact ((hf.2 _ (line_mem b)).mono (hs.trans subset_closure)).mem_closure_image hb

/-- **Two disjoint connected sets off a region are not linked on its boundary.** -/
theorem unlinked (hf : Extended f half O) {A B : Set Sph} (hA : IsClosed A) (hAc : IsPreconnected A) (hAO : Disjoint A O) (hBc : IsPreconnected B)
    (hBO : Disjoint B O) (hAB : Disjoint A B) {y₁ y₂ y₃ y₄ : ℝ} (h12 : y₁ < y₂) (h23 : y₂ < y₃) (h34 : y₃ < y₄) (m1 : f (realPt y₁) ∈ B)
    (m2 : f (realPt y₂) ∈ A) (m3 : f (realPt y₃) ∈ B) (m4 : f (realPt y₄) ∈ A) : False := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (y₂ + y₄) / 2 := ⟨_, rfl⟩
  obtain ⟨ρ, hρd⟩ : ∃ ρ : ℝ, ρ = (y₄ - y₂) / 2 := ⟨_, rfl⟩
  have hρ : 0 < ρ := by rw [hρd]; linarith
  have hma : m - ρ = y₂ := by rw [hm, hρd]; ring
  have hmc : m + ρ = y₄ := by rw [hm, hρd]; ring
  set E₁ : Set ℂ := {z : ℂ | 0 < z.im ∧ (z.re - m) ^ 2 + z.im ^ 2 < ρ ^ 2} with hE₁
  set E₂ : Set ℂ := {z : ℂ | 0 < z.im ∧ ρ ^ 2 < (z.re - m) ^ 2 + z.im ^ 2} with hE₂
  have hin : ∀ {z : ℂ}, 0 < z.im → f (pt z) ∈ O := fun hz => hf.1.2.2.1.mapsTo (pt_half.2 hz)
  -- the half circle
  set S : Set Sph := (fun t => f (pt (semi m ρ t))) '' Icc 0 1 with hS
  have semi_cl : ∀ t ∈ Icc (0 : ℝ) 1, pt (semi m ρ t) ∈ closure half := fun t ht =>
    StrongMarkov.pt_mem_closure_half' (mul_nonneg hρ.le (Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg Real.pi_pos.le ht.1) (by nlinarith [ht.2, Real.pi_pos])))
  have hSc : IsClosed S := (isCompact_Icc.image_of_continuousOn (hf.2.comp (pt_cont.comp (semi_cont m ρ)).continuousOn semi_cl)).isClosed
  have hSO : ∀ p ∈ S, p ∈ A ∨ ∃ z : ℂ, 0 < z.im ∧ (z.re - m) ^ 2 + z.im ^ 2 = ρ ^ 2 ∧ f (pt z) = p := by
    rintro _ ⟨t, ht, rfl⟩
    rcases ht.1.eq_or_lt with rfl | h
    · refine Or.inl ?_
      show f (pt (semi m ρ 0)) ∈ A
      rw [semi_zero, hma]; exact m2
    · rcases ht.2.eq_or_lt with rfl | k
      · refine Or.inl ?_
        show f (pt (semi m ρ 1)) ∈ A
        rw [semi_one, hmc]; exact m4
      · refine Or.inr ⟨_, semi_im hρ ⟨h, k⟩, ?_, rfl⟩
        show (m - ρ * _ - m) ^ 2 + (ρ * _) ^ 2 = _
        linear_combination ρ ^ 2 * Real.sin_sq_add_cos_sq (Real.pi * t)
  have hSon : ∀ z : ℂ, 0 < z.im → f (pt z) ∈ S → (z.re - m) ^ 2 + z.im ^ 2 = ρ ^ 2 := by
    intro z hz h
    rcases hSO _ h with k | ⟨w, hw, e, e'⟩
    · exact absurd (hin hz) (disjoint_left.1 hAO k)
    · rw [← OnePoint.coe_injective (hf.1.2.2.1.injOn (pt_half.2 hw) (pt_half.2 hz) e')]; exact e
  have hOon : ∀ z : ℂ, 0 < z.im → (z.re - m) ^ 2 + z.im ^ 2 = ρ ^ 2 → f (pt z) ∈ S := by
    intro z hz e
    obtain ⟨t, ht, h⟩ := semi_surj hρ hz e
    exact ⟨t, ht, by show f (pt (semi m ρ t)) = _; rw [h]⟩
  have sq : ∀ a : ℝ, Continuous fun t : ℝ => (a - m) ^ 2 + t ^ 2 := fun a => by fun_prop
  have k1 : realPt y₃ ∈ closure (pt '' E₁) := line_lim (by
    have h3 : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), (y₃ - m) ^ 2 + t ^ 2 < ρ ^ 2 :=
      (sq y₃).continuousAt.eventually (gt_mem_nhds (by rw [hm, hρd]; nlinarith))
    filter_upwards [nhdsWithin_le_nhds h3, self_mem_nhdsWithin] with t ht ht' using ⟨ht', ht⟩)
  have k2 : realPt y₁ ∈ closure (pt '' E₂) := line_lim (by
    have h3 : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ρ ^ 2 < (y₁ - m) ^ 2 + t ^ 2 :=
      (sq y₁).continuousAt.eventually (lt_mem_nhds (by rw [hm, hρd]; nlinarith))
    filter_upwards [nhdsWithin_le_nhds h3, self_mem_nhdsWithin] with t ht ht' using ⟨ht', ht⟩)
  have c1 := side_conn hf (inner_conn m ρ) (fun z hz => hz.1) k1
  have c2 := side_conn hf (outer_conn m ρ hρ) (fun z hz => hz.1) k2
  set P : Set Sph := (B ∪ insert (f (realPt y₃)) (f '' (pt '' E₁))) ∪ insert (f (realPt y₁)) (f '' (pt '' E₂)) with hP
  have cP : IsPreconnected P := (hBc.union _ m3 (mem_insert _ _) c1).union _ (Or.inl m1) (mem_insert _ _) c2
  have hBX : Disjoint B (A ∪ S) := disjoint_left.2 fun p hp h => by
    rcases h with h | h
    · exact disjoint_left.1 hAB h hp
    · rcases hSO p h with k | ⟨w, hw, -, rfl⟩
      · exact disjoint_left.1 hAB k hp
      · exact disjoint_left.1 hBO hp (hin hw)
  have hEX : ∀ z : ℂ, 0 < z.im → (z.re - m) ^ 2 + z.im ^ 2 ≠ ρ ^ 2 → f (pt z) ∉ A ∪ S := fun z hz hn h =>
    h.elim (fun k => disjoint_left.1 hAO k (hin hz)) fun k => hn (hSon z hz k)
  have hPX : Disjoint P (A ∪ S) := by
    refine disjoint_left.2 ?_
    rintro p ((h | rfl | ⟨_, ⟨z, hz, rfl⟩, rfl⟩) | rfl | ⟨_, ⟨z, hz, rfl⟩, rfl⟩)
    · exact disjoint_left.1 hBX h
    · exact disjoint_left.1 hBX m3
    · exact hEX z hz.1 hz.2.ne
    · exact disjoint_left.1 hBX m1
    · exact hEX z hz.1 hz.2.ne'
  have hXY : (A ∪ S) ∩ Oᶜ = A := by
    refine Subset.antisymm ?_ fun p hp => ⟨Or.inl hp, disjoint_left.1 hAO hp⟩
    rintro p ⟨h | h, hO⟩
    · exact h
    · rcases hSO p h with k | ⟨w, hw, -, rfl⟩
      · exact k
      · exact absurd (hin hw) hO
  -- the points in the two parts
  obtain ⟨_, ⟨z₁, hz₁, rfl⟩⟩ : (pt '' E₁).Nonempty := closure_nonempty_iff.1 ⟨_, k1⟩
  obtain ⟨_, ⟨z₂, hz₂, rfl⟩⟩ : (pt '' E₂).Nonempty := closure_nonempty_iff.1 ⟨_, k2⟩
  obtain ⟨E, cE, e1, e2, hEd⟩ := N11_4Rba.jan_join (hA.union hSc) hf.1.2.1.1.isClosed_compl (hXY.symm ▸ hAc) cP hf.1.2.1.2.isPreconnected hPX
    disjoint_compl_right (a := f (pt z₁)) (b := f (pt z₂)) (Or.inl (Or.inr (Or.inr ⟨_, ⟨z₁, hz₁, rfl⟩, rfl⟩))) (Or.inr (Or.inr ⟨_, ⟨z₂, hz₂, rfl⟩, rfl⟩))
    (hin hz₁.1) (hin hz₂.1)
  have hEO : E ⊆ O := fun p hp => by_contra fun k => disjoint_left.1 hEd hp (Or.inr k)
  have hin' : ∀ u ∈ closure half, f u ∈ O → u ∈ half := fun u hu h => by_contra fun k => N77_3Fin.Sup.ext_out hf hu k h
  have cE' := N11_4Rga.conn_pre isClosed_closure.isCompact hf.2 cE
    (hEO.trans (hf.1.2.2.1.image_eq.symm.subset.trans (image_mono subset_closure)))
    fun x hx y hy hfx e => hf.1.2.2.1.injOn (hin' y hy (e ▸ hEO hfx)) (hin' x hx (hEO hfx)) e
  have o1 : IsOpen (pt '' E₁) := OnePoint.isOpenEmbedding_coe.isOpenMap _
    ((isOpen_lt continuous_const continuous_im).inter (isOpen_lt (sq2 m) continuous_const))
  have o2 : IsOpen (pt '' E₂) := OnePoint.isOpenEmbedding_coe.isOpenMap _
    ((isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_const (sq2 m)))
  have hc : ∀ z : ℂ, 0 < z.im → pt z ∈ closure half := fun z hz => subset_closure (pt_half.2 hz)
  obtain ⟨_, -, ⟨w, hw, rfl⟩, ⟨w', hw', e⟩⟩ := cE' _ _ o1 o2 (by
    rintro u ⟨hu, huE⟩
    obtain ⟨z, hz, rfl⟩ := hin' u hu (hEO huE)
    rcases lt_trichotomy ((z.re - m) ^ 2 + z.im ^ 2) (ρ ^ 2) with h | h | h
    · exact Or.inl ⟨z, ⟨hz, h⟩, rfl⟩
    · exact absurd (Or.inl (Or.inr (hOon z hz h))) (disjoint_left.1 hEd huE)
    · exact Or.inr ⟨z, ⟨hz, h⟩, rfl⟩) ⟨pt z₁, ⟨hc _ hz₁.1, e1⟩, ⟨z₁, hz₁, rfl⟩⟩ ⟨pt z₂, ⟨hc _ hz₂.1, e2⟩, ⟨z₂, hz₂, rfl⟩⟩
  obtain rfl := OnePoint.coe_injective e
  exact lt_asymm hw.2 hw'.2

end IGBlueprint.Lib.N11_4Sqi
