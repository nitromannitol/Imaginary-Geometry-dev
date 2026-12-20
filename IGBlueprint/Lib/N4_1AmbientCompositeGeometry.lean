import IGBlueprint.Lib.N4_1ProtectedChartGeometry
import IGBlueprint.Lib.N4_1CompositeConjugation

/-! For an actual protected retargeted chart, every original point in
its initial domain is active exactly when its image point is active.
The actual centered Loewner coordinates are related by the same chart
used for the mixed innovation bracket. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
open scoped NNReal ENNReal
open InteractingSLE QuantumZipper ConformalImage Zhan.Retarget
namespace IGBlueprint.Lib.N4_1

variable {W : ℝ → ℝ} {T : ℝ≥0} {a l r : ℝ} {K : Set ℂ} {φ : ℂ → ℂ}

theorem ProtectedChartGeometry.ambient_hull_read (g : ProtectedChartGeometry W T a l r K φ)
    {t : ℝ≥0} (ht : t ≤ T) :
    let C := clk (rate a (fun t => W t) g.vk) t
    fwdHull g.U (g.s C) = (φ ∘ Sec7.targetChange a) '' fwdHull W t := by
  intro C
  have hRate := (g.pull.sep.isSep_of_lt (ENNReal.coe_lt_coe.2 g.hTS)).isRate g.pull.pos
  have htI : (t:ℝ) ∈ Icc 0 (T:ℝ) := ⟨t.coe_nonneg,NNReal.coe_le_coe.2 ht⟩
  have hCI : C ∈ Icc 0 (clk (rate a (fun t => W t) g.vk) T) :=
    ⟨hRate.clk_nonneg htI,(hRate.clk_le_clk htI ⟨T.coe_nonneg,le_rfl⟩).2 htI.2⟩
  have h := (actual_passive_conjugation g.hTS g.pull g.Veq g.Vhull ht).1
  rw [g.imageHull C hCI,h,image_image]
  rfl

theorem ProtectedChartGeometry.ambient_active_iff (g : ProtectedChartGeometry W T a l r K φ)
    (hφ : IsMapOut K φ) {t : ℝ≥0} (ht : t ≤ T) {z : ℂ} (hz : z ∈ H)
    (hzK : Sec7.targetChange a z ∉ K) :
    let C := clk (rate a (fun t => W t) g.vk) t
    z ∈ H \ fwdHull W t ↔ (φ ∘ Sec7.targetChange a) z ∈ H \ fwdHull g.U (g.s C) := by
  intro C
  have hψH := Sec7.targetChange_mem_H g.pull.pos hz
  have hψ : Sec7.targetChange a z ∈ H \ K := ⟨hψH,hzK⟩
  have hRate := (g.pull.sep.isSep_of_lt (ENNReal.coe_lt_coe.2 g.hTS)).isRate g.pull.pos
  have htI : (t:ℝ) ∈ Icc 0 (T:ℝ) := ⟨t.coe_nonneg,NNReal.coe_le_coe.2 ht⟩
  have hCI : C ∈ Icc 0 (clk (rate a (fun t => W t) g.vk) T) :=
    ⟨hRate.clk_nonneg htI,(hRate.clk_le_clk htI ⟨T.coe_nonneg,le_rfl⟩).2 htI.2⟩
  have hVh := (actual_passive_conjugation g.hTS g.pull g.Veq g.Vhull ht).1
  have hK : Disjoint K (fwdHull g.V C) := g.disjoint.mono subset_closure
    ((QuantumZipper.fwdHull_mono.1 hCI.2).trans subset_closure)
  have he := g.ambient_hull_read ht
  change fwdHull g.U (g.s C) = _ at he
  rw [he]
  refine ⟨fun h => ⟨hφ.1.2.mapsTo hψ,?_⟩,fun h => ⟨hz,?_⟩⟩
  · rintro ⟨y,hy,hye⟩
    have hyH := QuantumZipper.fwdHull_mono.2 t hy
    have hyV : Sec7.targetChange a y ∈ fwdHull g.V C := by rw [hVh]; exact ⟨y,hy,rfl⟩
    have hyK : Sec7.targetChange a y ∈ H \ K :=
      ⟨Sec7.targetChange_mem_H g.pull.pos hyH,fun hk => Set.disjoint_left.1 hK hk hyV⟩
    have hret := hφ.1.2.injOn hyK hψ hye
    have he := (Sec7.bijOn_targetChange_H g.pull.pos).injOn hyH hz hret
    exact h.2 (he ▸ hy)
  · intro hz'
    exact h.2 ⟨z,hz',rfl⟩

theorem ProtectedChartGeometry.ambient_centered_read (g : ProtectedChartGeometry W T a l r K φ)
    {t : ℝ≥0} (ht : t ≤ T) {z : ℂ} (hz : z ∈ H \ fwdHull W t)
    (hzK : Sec7.targetChange a z ∉ K) :
    let C := clk (rate a (fun t => W t) g.vk) t
    let F := reflectMapOut (mapOut (obstacle g.V K C)) ∘ mobC a (fun t => W t) g.vk t
    fwdMap g.U (g.s C) (φ (Sec7.targetChange a z)) =
      F (fwdMap W t z+(W t:ℂ))-F (W t:ℂ) := by
  intro C F
  have hread := actual_composite_conjugation g.Vcont g.hTS g.pull g.Veq g.Vhull g.conjugation ht z hz hzK
  have hdr := (g.driver t ⟨t.coe_nonneg,NNReal.coe_le_coe.2 ht⟩).1
  change gmap g.U (g.s C) (φ (Sec7.targetChange a z)) = F (gmap W t z) at hread
  change F (W t:ℂ) = (g.U (g.s C):ℂ) at hdr
  change fwdMap g.U (g.s C) (φ (Sec7.targetChange a z)) = F (gmap W t z)-F (W t:ℂ)
  rw [← hread,hdr]
  unfold gmap
  ring

theorem ProtectedChartGeometry.ambient_deriv_read (g : ProtectedChartGeometry W T a l r K φ)
    (hW : Continuous W) (hφ : IsMapOut K φ)
    {t : ℝ≥0} (ht : t ≤ T) {z : ℂ} (hz : z ∈ H \ fwdHull W t)
    (hzK : Sec7.targetChange a z ∉ K)
    (hnear : ∀ᶠ y in 𝓝 z, Sec7.targetChange a y ∉ K)
    {d₀ d : ℂ} (hinit : HasDerivAt (φ ∘ Sec7.targetChange a) d₀ z)
    (hF : HasDerivAt
      (reflectMapOut (mapOut (obstacle g.V K (clk (rate a (fun t => W t) g.vk) t))) ∘
        mobC a (fun t => W t) g.vk t) d (gmap W t z)) :
    let C := clk (rate a (fun t => W t) g.vk) t
    deriv (fwdMap g.U (g.s C)) (φ (Sec7.targetChange a z))*d₀ = d*deriv (fwdMap W t) z := by
  intro C
  let F := reflectMapOut (mapOut (obstacle g.V K C)) ∘ mobC a (fun t => W t) g.vk t
  have hRate := (g.pull.sep.isSep_of_lt (ENNReal.coe_lt_coe.2 g.hTS)).isRate g.pull.pos
  have htI : (t:ℝ) ∈ Icc 0 (T:ℝ) := ⟨t.coe_nonneg,NNReal.coe_le_coe.2 ht⟩
  have hCI : C ∈ Icc 0 (clk (rate a (fun t => W t) g.vk) T) :=
    ⟨hRate.clk_nonneg htI,(hRate.clk_le_clk htI ⟨T.coe_nonneg,le_rfl⟩).2 htI.2⟩
  have hs0 : 0 ≤ g.s C := by rw [← g.szero]; exact g.smono.monotoneOn ⟨le_rfl,hCI.1.trans hCI.2⟩ hCI hCI.1
  have hy := (g.ambient_active_iff hφ ht hz.1 hzK).1 hz
  have hOld := (FwdHolo.hasDerivAt_fwdMap hW t.coe_nonneg hz).differentiableAt.hasDerivAt
  have hNew := (FwdHolo.hasDerivAt_fwdMap g.Ucont hs0 hy).differentiableAt.hasDerivAt
  have he : (fun y => gmap g.U (g.s C) (φ (Sec7.targetChange a y))) =ᶠ[𝓝 z]
      (fun y => F (gmap W t y)) := by
    filter_upwards [hnear,(FwdHolo.isOpen_compl_fwdHull hW t.coe_nonneg).mem_nhds hz] with y hK hy
    exact actual_composite_conjugation g.Vcont g.hTS g.pull g.Veq g.Vhull g.conjugation ht y hy hK
  have hA := (hNew.add_const (g.U (g.s C):ℂ)).comp z hinit
  have hB := hF.comp z (hOld.add_const (W t:ℂ))
  exact hA.deriv.symm.trans (he.deriv_eq.trans hB.deriv)

end IGBlueprint.Lib.N4_1
