import IGBlueprint.Lib.N5_4WindowCut
import IGBlueprint.Lib.N3_2FullBranch
import IGBlueprint.Lib.N5_4ObservationChart

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open SupercriticalConformalCovariance (IsConformalBijection)

namespace IGBlueprint.Lib.N5_4

open N37_3Mu

/-- Every proper compact prefix in the normalized Jordan domain
avoids the inner edge of a member of the rational sheared family. -/
theorem exists_sheared_prefix {G : SphereMap} {V : Set ℂ} {c : Curve} {s d : ℝ}
    (hG0 : G (pt 0) = pt 0) (hGc : ContinuousOn G (closure half))
    (hGi : InjOn G (closure half)) (hGim : G '' closure half = pt '' closure V)
    (hG : IsConformalBijection (localCoord G) H V)
    (h0 : c.start = pt 0) (hs : 0 ≤ s) (hd : 0 < d)
    (hpre : ∀ u ∈ Ioc 0 s, c.run u ∈ pt '' V)
    (hsc : s ≤ 1) :
    ∃ p : ℚ × ℚ × ℕ × ℕ, GoodM (Ioo (-d) d) p.1 p.2.1 p.2.2.1 ∧
      ∀ u ∈ Icc 0 s, c.run u ∉ G '' (pNest p).inner.edge.trace := by
  let K := closure half
  let R := c.run '' Icc 0 s
  let J := InverseOn G K
  let Z := value '' (J '' R)
  have hRc : IsCompact R := isCompact_Icc.image (N17_2Window.continuous_run c)
  have hR : R ⊆ G '' K := by
    rintro _ ⟨u,hu,rfl⟩
    rcases hu.1.eq_or_lt with rfl | hu0
    · exact ⟨pt 0,by exact N1_1.pt_mem_cl (by simp),hG0.trans h0.symm⟩
    · rw [hGim]
      exact image_mono subset_closure (hpre u ⟨hu0,hu.2⟩)
  obtain ⟨hfin,-,-⟩ := coord_on_closed_half hGc hGi hGim
  have hJc : ContinuousOn J (G '' K) := N14_1.continuousOn_inverseOn isClosed_closure.isCompact hGc hGi
  have hJ0 : J (pt 0) = pt 0 := by
    have hpt0 : pt 0 ∈ K := N1_1.pt_mem_cl (by simp)
    have h := N14_1.inverseOn_spec (show pt 0 ∈ G '' K from ⟨pt 0,hpt0,hG0⟩)
    exact hGi h.1 hpt0 (h.2.trans hG0.symm)
  have hJpos (u : ℝ) (hu : u ∈ Ioc 0 s) : J (c.run u) ∈ half := by
    obtain ⟨z,hz,hze⟩ := hpre u hu
    obtain ⟨w,hw,hwe⟩ := hG.2.surjOn hz
    have he : G (pt w) = c.run u := by rw [hfin w (show 0 ≤ w.im from (show 0 < w.im from hw).le),hwe,hze]
    have hwK : pt w ∈ K := subset_closure (mem_image_of_mem pt hw)
    have hh := N14_1.inverseOn_spec (show c.run u ∈ G '' K from ⟨pt w,hwK,he⟩)
    change InverseOn G K (c.run u) ∈ half
    rw [hGi hh.1 hwK (hh.2.trans he.symm)]
    exact mem_image_of_mem pt hw
  have hJfin : J '' R ⊆ range pt := by
    rintro _ ⟨_,⟨u,hu,rfl⟩,rfl⟩
    rcases hu.1.eq_or_lt with rfl | hpos
    · rw [show c.run 0 = pt 0 from h0,hJ0]
      exact mem_range_self 0
    · exact (image_subset_range pt H) (hJpos u ⟨hpos,hu.2⟩)
  have hZc : IsCompact Z := (hRc.image_of_continuousOn (hJc.mono hR)).image_of_continuousOn (by
    intro z hz
    obtain ⟨w,rfl⟩ := hJfin hz
    exact (N1_1.continuousAt_value w).continuousWithinAt)
  have hZ (z : ℂ) (hz : z ∈ Z) : 0 < z.im ∨ z.im = 0 ∧ z.re ∈ Icc (-d/2) (d/2) := by
    obtain ⟨_,⟨_,⟨u,hu,rfl⟩,rfl⟩,rfl⟩ := hz
    rcases hu.1.eq_or_lt with rfl | hpos
    · rw [show c.run 0 = pt 0 from h0,hJ0]
      right
      change (0:ℂ).im = 0 ∧ (0:ℂ).re ∈ Icc (-d/2) (d/2)
      simp only [Complex.zero_im,Complex.zero_re,true_and]
      constructor <;> linarith
    · obtain ⟨w,hw,he⟩ := hJpos u ⟨hpos,hu.2⟩
      rw [← he]
      exact Or.inl hw
  obtain ⟨m,r,R₀,k,hgood,hsmall⟩ := exists_params hZc (by linarith : -d/2 < 0)
    (half_pos hd) hZ isOpen_Ioo ordConnected_Ioo
    (by constructor <;> linarith : -d/2 ∈ Ioo (-d) d)
    (by constructor <;> linarith : d/2 ∈ Ioo (-d) d)
  let p : ℚ × ℚ × ℕ × ℕ := (m,r,R₀,k)
  have hp : GoodM (Ioo (-d) d) p.1 p.2.1 p.2.2.1 := hgood
  have hN := (pNest_valid (p := p) hp).1
  refine ⟨p,hp,fun u hu hn => ?_⟩
  obtain ⟨y,hy,hye⟩ := hn
  have hyK : y ∈ K := by
    have hcap := N4_1.inside_le_hWin hN.1
    have hycl : y ∈ closure (onSphere (pNest p).inner.inside) :=
      frontier_subset_closure (by rw [hN.1.2.2.2.2.2.2.1]; exact Or.inl hy)
    exact closure_mono (image_mono hcap) hycl
  have hRmem : c.run u ∈ R := ⟨u,hu,rfl⟩
  have hJ := N14_1.inverseOn_spec (hR hRmem)
  have hyJ : J (c.run u) = y := hGi hJ.1 hyK (hJ.2.trans hye.symm)
  have hyfin : y ∈ range pt := hyJ ▸ hJfin (mem_image_of_mem J hRmem)
  obtain ⟨z,rfl⟩ := hyfin
  exact off_sheared_edge (p := p) hp (hsmall z (by
    exact ⟨J (c.run u),mem_image_of_mem J hRmem,by rw [hyJ]; rfl⟩)) hy

/-- The receiving real point is outside every cap with flat confined
to the small launch collar. -/
theorem receiving_off_cap {N : Nest} (hN : N.valid) {G : SphereMap} {d e x : ℝ}
    (hflat : N.outer.flat ⊆ Ioo (-d) d)
    (hGH : MapsTo G half half)
    (hreal : ∀ t ∈ Ioo (-d) d, G (realPt t) = realPt (localCoord G t).re)
    (hsmall : ∀ t ∈ Ioo (-d) d, (localCoord G t).re ∈ Ioo (-e) e)
    (hx : e ≤ x) :
    realPt x ∉ G '' closure (onSphere N.inner.inside) := by
  rintro ⟨z,hz,hze⟩
  have hnp : z ≠ pole := fun h => hN.1.2.2.2.2.2.2.2 (h ▸ hz)
  obtain ⟨w,rfl⟩ := OnePoint.ne_infty_iff_exists.1 hnp
  rcases closure_pt hN.1 hz with hw | ⟨hw,hwr⟩
  · have hh : realPt x ∈ half := hze ▸ hGH (mem_image_of_mem pt hw)
    obtain ⟨y,hy,hye⟩ := hh
    have he : y = (x:ℂ) := OnePoint.coe_injective hye
    rw [he] at hy
    have hh : 0 < (x:ℂ).im := hy
    simpa using hh
  · have hwt : w = (w.re:ℂ) := Complex.ext (by simp) (by simp [hw])
    have hwi : w.re ∈ Ioo (-d) d := hflat
      (Ioo_subset_Icc_self (N4_1.flat_mem_outer hN hwr))
    rw [hwt] at hze
    change G (realPt w.re) = realPt x at hze
    rw [hreal _ hwi] at hze
    have he : (localCoord G w.re).re = x := Complex.ofReal_injective (OnePoint.coe_injective hze)
    exact (hsmall _ hwi).2.not_ge (he.symm ▸ hx)

end IGBlueprint.Lib.N5_4
