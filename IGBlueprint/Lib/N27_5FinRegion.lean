import IGBlueprint.Lib.N28_2FinCast
import IGBlueprint.Lib.N27_3FinSide

/-!
# Node 27.5: a countable family of regions with connected complement

`regions`: countably many open sets with connected complement such that every compact set with connected
complement has one of them between itself and each of its bounded open neighborhoods (`exists_region`).
`compl_arc`: the complement of a simple arc inside a larger simple arc is connected.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_5Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin

/-- The complement of the closure of a component of the complement of finitely many rational discs. -/
def region (i : Finset ((ℚ × ℚ) × ℚ) × (ℚ × ℚ)) : Set ℂ :=
  (closure (connectedComponentIn (⋃ c ∈ i.1, ball (ratC c.1) c.2)ᶜ (ratC i.2)))ᶜ

def regions : Set (Set ℂ) := range region

theorem countable_regions : regions.Countable := countable_range _

theorem regions_open {D : Set ℂ} (h : D ∈ regions) : IsOpen D := by
  obtain ⟨i, rfl⟩ := h; exact isClosed_closure.isOpen_compl

theorem regions_compl {D : Set ℂ} (h : D ∈ regions) : IsPreconnected Dᶜ := by
  obtain ⟨i, rfl⟩ := h
  unfold region
  rw [compl_compl]
  exact isPreconnected_connectedComponentIn.closure

theorem exists_region {K U : Set ℂ} (hK : IsCompact K) (hKc : IsPreconnected Kᶜ) (hU : IsOpen U)
    (hKU : K ⊆ U) (hb : Bornology.IsBounded U) : ∃ D ∈ regions, K ⊆ D ∧ D ⊆ U := by
  obtain ⟨N, hN⟩ := hb.subset_ball 0
  obtain ⟨n, hn⟩ := exists_nat_gt N
  set p : ℚ × ℚ := (n, 0) with hp
  have hpn : ‖ratC p‖ = n := by
    have : ratC p = ((n : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [ratC, hp]
    rw [this, Complex.norm_real, Real.norm_natCast]
  have hpK : ∀ x, ‖x‖ = n → x ∉ U := fun x hx h => by
    have := hN h; rw [mem_ball_zero_iff, hx] at this; linarith
  set E : ℕ → Set ℂ := fun j => cthickening (1 / (j + 1)) K with hE
  have hEa : Antitone E := fun i j hij => cthickening_mono (by gcongr) K
  -- points off `U` are joined to `p` off a thickening
  have hcov : ∀ z ∈ closedBall (0 : ℂ) n \ U, ∃ j, z ∈ connectedComponentIn (E j)ᶜ (ratC p) := by
    intro z hz
    have hKo : IsOpen Kᶜ := hK.isClosed.isOpen_compl
    have h1 : IsPathConnected Kᶜ :=
      hKo.isConnected_iff_isPathConnected.1 ⟨⟨z, fun h => hz.2 (hKU h)⟩, hKc⟩
    obtain ⟨γ, hγ⟩ := h1.joinedIn (ratC p) (fun h => hpK _ hpn (hKU h)) z (fun h => hz.2 (hKU h))
    have h2 : IsCompact (range γ) := isCompact_range γ.continuous
    have h3 : Disjoint K (range γ) := disjoint_right.2 (by rintro _ ⟨t, rfl⟩; exact hγ t)
    obtain ⟨δ, hδ, h4⟩ := h3.exists_cthickenings hK h2.isClosed
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hδ
    refine ⟨j, (isPreconnected_range γ.continuous).subset_connectedComponentIn ⟨0, γ.source⟩ ?_
      ⟨1, γ.target⟩⟩
    rintro _ ⟨t, rfl⟩ h5
    exact disjoint_left.1 h4 (cthickening_mono hj.le K h5) (self_subset_cthickening _ (mem_range_self t))
  have hC : IsCompact (closedBall (0 : ℂ) n \ U) := (isCompact_closedBall _ _).diff hU
  obtain ⟨j₀, hj₀⟩ := hC.elim_directed_cover (fun j => connectedComponentIn (E j)ᶜ (ratC p))
    (fun j => (isClosed_cthickening.isOpen_compl).connectedComponentIn)
    (fun z hz => mem_iUnion.2 (hcov z hz))
    (directed_of_isDirected_le fun i j hij => connectedComponentIn_mono _ (compl_subset_compl.2 (hEa hij)))
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨j₁, hj₁⟩ := exists_nat_one_div_lt hδ
  set j := max j₀ j₁ with hjd
  have hj : closedBall (0 : ℂ) n \ U ⊆ connectedComponentIn (E j)ᶜ (ratC p) :=
    hj₀.trans (connectedComponentIn_mono _ (compl_subset_compl.2 (hEa (le_max_left _ _))))
  have hjU : E j ⊆ U := ((hEa (le_max_right _ _)).trans (cthickening_mono hj₁.le K)).trans hδU
  -- a finite cover by rational discs
  have hop : IsOpen (thickening (1 / ((j : ℝ) + 1)) K) := isOpen_thickening
  have hKt : K ⊆ thickening (1 / ((j : ℝ) + 1)) K := self_subset_thickening (by positivity) K
  have h1 : ∀ x ∈ K, ∃ c : (ℚ × ℚ) × ℚ, ball (ratC c.1) c.2 ⊆ thickening (1 / ((j : ℝ) + 1)) K ∧
      x ∈ ball (ratC c.1) c.2 := by
    intro x hx
    obtain ⟨q, ρ, -, h2, -, h3⟩ := exists_ratball hop (hKt hx) (z := x + 1) (by simp)
    exact ⟨(q, ρ), h2, h3⟩
  choose! c hc1 hc2 using h1
  obtain ⟨F, hF, hFc⟩ := hK.elim_nhds_subcover (fun x => ball (ratC (c x).1) (c x).2)
    (fun x hx => isOpen_ball.mem_nhds (hc2 x hx))
  classical
  set F' : Finset ((ℚ × ℚ) × ℚ) := F.image c with hF'
  have hKE : K ⊆ ⋃ c ∈ F', ball (ratC c.1) (c.2 : ℝ) := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hFc hx)
    exact mem_iUnion₂.2 ⟨c y, Finset.mem_image_of_mem _ hy, hxy⟩
  have hEE : (⋃ c ∈ F', ball (ratC c.1) (c.2 : ℝ)) ⊆ E j := by
    refine iUnion₂_subset fun d hd => ?_
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hd
    exact (hc1 y (hF y hy)).trans (thickening_subset_cthickening _ _)
  have hEo : IsOpen (⋃ c ∈ F', ball (ratC c.1) (c.2 : ℝ)) := isOpen_biUnion fun _ _ => isOpen_ball
  refine ⟨region (F', p), ⟨_, rfl⟩, fun x hx h => ?_, fun x hx => ?_⟩
  · have h2 : closure (connectedComponentIn (⋃ c ∈ F', ball (ratC c.1) (c.2 : ℝ))ᶜ (ratC p)) ⊆
        (⋃ c ∈ F', ball (ratC c.1) (c.2 : ℝ))ᶜ :=
      closure_minimal (connectedComponentIn_subset _ _) hEo.isClosed_compl
    exact h2 h (hKE hx)
  · by_contra hxU
    refine hx (subset_closure ?_)
    have hsub := compl_subset_compl.2 hEE
    rcases le_total ‖x‖ n with h2 | h2
    · exact connectedComponentIn_mono _ hsub (hj ⟨by simpa using h2, hxU⟩)
    · -- a radial path to the circle
      have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
      rcases h2.eq_or_lt with h3 | h3
      · exact connectedComponentIn_mono _ hsub (hj ⟨by simpa using h3.ge, hxU⟩)
      have hx0 : 0 < ‖x‖ := hn0.trans_lt h3
      have hnorm : ∀ t : ℝ, 0 ≤ t → ‖((t / ‖x‖ : ℝ) : ℂ) * x‖ = t := fun t ht => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        exact div_mul_cancel₀ _ hx0.ne'
      set R : Set ℂ := (fun t : ℝ => ((t / ‖x‖ : ℝ) : ℂ) * x) '' Icc n ‖x‖ with hR
      have hRc : IsPreconnected R := isPreconnected_Icc.image _ (by fun_prop)
      have hRE : R ⊆ (⋃ c ∈ F', ball (ratC c.1) (c.2 : ℝ))ᶜ := by
        rintro _ ⟨t, ht, rfl⟩ h4
        have h5 := hN (hjU (hEE h4))
        rw [mem_ball_zero_iff, hnorm t (hn0.trans ht.1)] at h5
        linarith [ht.1]
      have h6 : ((n / ‖x‖ : ℝ) : ℂ) * x ∈
          connectedComponentIn (⋃ c ∈ F', ball (ratC c.1) (c.2 : ℝ))ᶜ (ratC p) :=
        connectedComponentIn_mono _ hsub (hj ⟨by
          rw [mem_closedBall_zero_iff, hnorm _ hn0], hpK _ (hnorm _ hn0)⟩)
      have h7 : x ∈ R := ⟨‖x‖, ⟨h2, le_rfl⟩, by simp [hx0.ne']⟩
      rw [connectedComponentIn_eq h6]
      exact hRc.subset_connectedComponentIn ⟨n, ⟨le_rfl, h2⟩, rfl⟩ hRE h7

/-- The complement of a real segment is connected. -/
theorem compl_segment (α β : ℝ) : IsPreconnected {z : ℂ | z.im = 0 ∧ α ≤ z.re ∧ z.re ≤ β}ᶜ := by
  have c1 : IsPreconnected {z : ℂ | 0 < z.im} := (convex_halfSpace_im_gt 0).isPreconnected
  have c2 : IsPreconnected {z : ℂ | z.im < 0} := (convex_halfSpace_im_lt 0).isPreconnected
  have c3 : IsPreconnected {z : ℂ | z.re < α} := (convex_halfSpace_re_lt α).isPreconnected
  have c4 : IsPreconnected {z : ℂ | β < z.re} := (convex_halfSpace_re_gt β).isPreconnected
  have h1 := c1.union (⟨α - 1, 1⟩ : ℂ) (by simp) (by simp) c3
  have h2 := h1.union (⟨α - 1, -1⟩ : ℂ) (Or.inr (by simp)) (by simp) c2
  have h3 := h2.union (⟨β + 1, 1⟩ : ℂ) (Or.inl (Or.inl (by simp))) (by simp) c4
  refine (congrArg IsPreconnected ?_).mp h3
  ext z
  simp only [mem_union, mem_ofPred_eq, mem_compl_iff, not_and_or, not_le]
  constructor
  · rintro (((h | h) | h) | h)
    exacts [Or.inl h.ne', Or.inr (Or.inl h), Or.inl h.ne, Or.inr (Or.inr h)]
  · rintro (h | h | h)
    · rcases lt_or_gt_of_ne h with h | h
      exacts [Or.inl (Or.inr h), Or.inl (Or.inl (Or.inl h))]
    exacts [Or.inl (Or.inl (Or.inr h)), Or.inr h]

/-- **The complement of a part of a simple arc is connected.** -/
theorem compl_arc {α : ℝ → ℂ} {p q u v : ℝ} (hpu : p < u) (huv : u ≤ v) (hvq : v < q)
    (hc : ContinuousOn α (Icc p q)) (hi : InjOn α (Icc p q)) : IsPreconnected (α '' Icc u v)ᶜ := by
  have hpq : 0 < q - p := by linarith
  set τ : ℝ → ℝ := fun r => p + (q - p) * r with hτ
  have hm : MapsTo τ (Icc 0 1) (Icc p q) := fun r hr =>
    ⟨by have := mul_nonneg hpq.le hr.1; show p ≤ p + _; linarith,
      by have := mul_le_mul_of_nonneg_left hr.2 hpq.le; show p + _ ≤ q; linarith⟩
  have hτi : Function.Injective τ := fun r r' h => mul_left_cancel₀ hpq.ne' (add_left_cancel h)
  obtain ⟨F, L, -, hmo, him⟩ := N27_3Fin.exists_flat_arc (w := α ∘ τ)
    (hc.comp (by fun_prop) hm) (hi.comp hτi.injOn hm)
  set u' := (u - p) / (q - p) with hu'
  set v' := (v - p) / (q - p) with hv'
  have hτu : τ u' = u := by show p + (q - p) * ((u - p) / (q - p)) = u; field_simp; ring
  have hτv : τ v' = v := by show p + (q - p) * ((v - p) / (q - p)) = v; field_simp; ring
  have h0u : 0 < u' := div_pos (by linarith) hpq
  have hv1 : v' < 1 := (div_lt_one hpq).2 (by linarith)
  have huv' : u' ≤ v' := div_le_div_of_nonneg_right (by linarith) hpq.le
  have hsub : Icc u' v' ⊆ Ioo 0 1 := fun r hr => ⟨h0u.trans_le hr.1, hr.2.trans_lt hv1⟩
  have hcF : ContinuousOn (fun r => (F ((α ∘ τ) r)).re) (Icc u' v') :=
    Complex.continuous_re.comp_continuousOn (F.continuous.comp_continuousOn
      ((hc.comp (by fun_prop) hm).mono (hsub.trans Ioo_subset_Icc_self)))
  have himg : F '' (α '' Icc u v) = {z : ℂ | z.im = 0 ∧ (F (α u)).re ≤ z.re ∧ z.re ≤ (F (α v)).re} := by
    have e1 : α '' Icc u v = (α ∘ τ) '' Icc u' v' := by
      rw [image_comp]; congr 1
      ext r
      refine ⟨fun hr => ⟨(r - p) / (q - p), ⟨?_, ?_⟩, ?_⟩, ?_⟩
      · exact div_le_div_of_nonneg_right (by linarith [hr.1]) hpq.le
      · exact div_le_div_of_nonneg_right (by linarith [hr.2]) hpq.le
      · show p + (q - p) * ((r - p) / (q - p)) = r; field_simp; ring
      · rintro ⟨x, hx, rfl⟩
        rw [← hτu, ← hτv]
        exact ⟨add_le_add_right (mul_le_mul_of_nonneg_left hx.1 hpq.le) p,
          add_le_add_right (mul_le_mul_of_nonneg_left hx.2 hpq.le) p⟩
    rw [e1]
    ext z
    constructor
    · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
      have h1 := hmo.monotoneOn (hsub ⟨le_rfl, huv'⟩) (hsub hr) hr.1
      have h2 := hmo.monotoneOn (hsub hr) (hsub ⟨huv', le_rfl⟩) hr.2
      simp only [Function.comp, hτu, hτv] at h1 h2
      exact ⟨him r (hsub hr), h1, h2⟩
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨r, hr, h4⟩ := intermediate_value_Icc huv' hcF (show z.re ∈ Icc _ _ from
        ⟨by simpa [hτu] using h2, by simpa [hτv] using h3⟩)
      exact ⟨_, ⟨r, hr, rfl⟩, Complex.ext h4 ((him r (hsub hr)).trans h1.symm)⟩
  have h1 := compl_segment (F (α u)).re (F (α v)).re
  rw [← himg, ← image_compl_eq F.bijective] at h1
  exact (F.isHomeomorph.isInducing.isPreconnected_image).1 h1

end IGBlueprint.Lib.N27_5Fin
