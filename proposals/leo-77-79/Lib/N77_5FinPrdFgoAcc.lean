import IGBlueprint.Lib.N77_5FinPrdFgoClk
import IGBlueprint.Lib.N77_3FinSuh
import IGBlueprint.Lib.N77_3FinFac

/-!
# 77.5, geometry given the first path: the two accesses

`near_ends`: the points of the model of a ribbon, read in its chart, come to the two ends of the half-plane. `access_fac`: the access is the
value of the factor of the two charts.
-/

set_option autoImplicit false
noncomputable section

attribute [-instance] IGBlueprint.curveTopology

open Set Filter Topology

namespace IGBlueprint.Lib.N77_5FinPrd.Fgo

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_5FinPrd
open IGBlueprint.Lib.N13_1Fin (Sem)

local notation "𝕀" => unitInterval

/-- **The model near its ends**, in the chart of the ribbon, along any clock `t`. -/
theorem near_ends {C : Ribbon} (hC : C.valid) (he : endsFull C) {σ₁ σ₂ : ℝ} (h12 : σ₁ < σ₂) {t : ℝ → ℝ}
    (ht : ∀ σ ∈ Ioo σ₁ σ₂, t σ ∈ Ioo (0 : ℝ) 1) (t0 : Tendsto t (𝓝[>] σ₁) (𝓝 0)) (t1 : Tendsto t (𝓝[<] σ₂) (𝓝 1)) :
    ∃ y : ℝ → Sph, (∀ σ ∈ Ioo σ₁ σ₂, y σ ∈ half ∧ C.chart (y σ) = C.model.run (t σ)) ∧
      Tendsto y (𝓝[>] σ₁) (𝓝 (pt 0)) ∧ Tendsto y (𝓝[<] σ₂) (𝓝 pole) := by
  obtain ⟨-, -, c, hc, hch, hcm⟩ := he
  obtain ⟨φ, hφ, hr⟩ := N62_7Fin.map_clock hc (hC.1.1.2.mono hch.2.2)
  rw [hcm] at hr
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have strict : StrictMonoOn φ (Icc 0 1) := by
    intro a ha b hb hab
    refine lt_of_le_of_ne (hφ.mono ha hb hab.le) fun e => ?_
    have same : ∀ s ∈ Icc a b, C.chart (c.run s) = C.chart (c.run a) := fun s hs => by
      have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨ha.1.trans hs.1, hs.2.trans hb.2⟩
      rw [← hr s hsI, ← hr a ha, le_antisymm (e ▸ hφ.mono hsI hb hs.2) (hφ.mono ha hsI hs.1)]
    have cl : ∀ s ∈ Icc a b, c.run s ∈ closure half := fun s hs => hch.2.2 ⟨s, ⟨ha.1.trans hs.1, hs.2.trans hb.2⟩, rfl⟩
    by_cases hp : C.chart (c.run a) ∈ C.outer
    · have inn : ∀ s ∈ Icc a b, c.run s ∈ half := fun s hs => by
        by_contra hn
        exact N77_3Fin.Sup.ext_out hC.1.1 (cl s hs) hn (by rw [same s hs]; exact hp)
      have h1 := hC.1.1.1.2.2.1.injOn (inn b ⟨hab.le, le_rfl⟩) (inn a ⟨le_rfl, hab.le⟩) (same b ⟨hab.le, le_rfl⟩)
      exact hab.ne' (hc hb ha h1)
    · refine N77_3Fin.no_const hC.1.1 hc hch ha.1 (show a < (a + b) / 2 by linarith) (by linarith [hb.2]) (p := C.chart (c.run a))
        fun s hs => ?_
      have hs' : s ∈ Icc a b := ⟨hs.1, by linarith [hs.2]⟩
      exact ⟨fun h => hp (by rw [← same s hs']; exact hC.1.1.1.2.2.1.mapsTo h), same s hs'⟩
  choose! u hu hue using fun σ (hσ : σ ∈ Ioo σ₁ σ₂) => hφ.surj (Ioo_subset_Icc_self (ht σ hσ))
  have hcr := N17_2Window.continuous_run c
  refine ⟨fun σ => c.run (u σ), fun σ hσ => ?_, ?_, ?_⟩
  · have h1 : C.chart (c.run (u σ)) = C.model.run (t σ) := by rw [← hr _ (hu σ hσ), hue σ hσ]
    refine ⟨?_, h1⟩
    by_contra hn
    refine N77_3Fin.Sup.ext_out hC.1.1 (hch.2.2 ⟨_, hu σ hσ, rfl⟩) hn ?_
    rw [h1]
    exact hC.2.1 (hC.2.2.2.2.2.2.2 ⟨_, ht σ hσ, rfl⟩)
  · have h2 : Tendsto u (𝓝[>] σ₁) (𝓝 0) := by
      refine tendsto_order.2 ⟨fun y hy => ?_, fun y hy => ?_⟩
      · filter_upwards [Ioo_mem_nhdsGT h12] with σ hσ using hy.trans_le (hu σ hσ).1
      · have hm : min y 1 ∈ Icc (0 : ℝ) 1 := ⟨le_min hy.le zero_le_one, min_le_right _ _⟩
        have h3 : 0 < φ (min y 1) := by rw [← hφ.zero]; exact strict i0 hm (lt_min hy one_pos)
        filter_upwards [Ioo_mem_nhdsGT h12, t0.eventually_lt_const h3] with σ hσ h4
        rw [← hue σ hσ] at h4
        exact ((strict.lt_iff_lt (hu σ hσ) hm).1 h4).trans_le (min_le_left _ _)
    have h3 := (hcr.tendsto 0).comp h2
    rwa [show c.run 0 = pt 0 from hch.1] at h3
  · have h2 : Tendsto u (𝓝[<] σ₂) (𝓝 1) := by
      refine tendsto_order.2 ⟨fun y hy => ?_, fun y hy => ?_⟩
      · have hm : max y 0 ∈ Icc (0 : ℝ) 1 := ⟨le_max_right _ _, max_le hy.le zero_le_one⟩
        have h3 : φ (max y 0) < 1 := by rw [← hφ.one]; exact strict hm i1 (max_lt hy one_pos)
        filter_upwards [Ioo_mem_nhdsLT h12, t1.eventually_const_lt h3] with σ hσ h4
        rw [← hue σ hσ] at h4
        exact (le_max_left _ _).trans_lt ((strict.lt_iff_lt hm (hu σ hσ)).1 h4)
      · filter_upwards [Ioo_mem_nhdsLT h12] with σ hσ using (hu σ hσ).2.trans_lt hy
    have h3 := (hcr.tendsto 1).comp h2
    rwa [show c.run 1 = pole from hch.2.1] at h3

/-- **The access is the value of the factor.** -/
theorem access_fac {B : Ribbon} {f φ : SphereMap} {G : Region} (hf : Extended f half G) (hφ : Sem φ)
    (hfac : ∀ z ∈ closure half, f (φ z) = B.chart z) {u : Sph} (hu : u ∈ closure half) : B.access f u (φ u) := by
  have e : InverseOn f half ∘ B.chart =ᶠ[𝓝[half] u] φ := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have h2 : InverseOn f half (B.chart x) ∈ half ∧ f (InverseOn f half (B.chart x)) = B.chart x :=
      Classical.epsilon_spec (⟨φ x, hφ.up hx, hfac x (subset_closure hx)⟩ : ∃ y, y ∈ half ∧ f y = B.chart x)
    exact hf.1.2.2.1.injOn h2.1 (hφ.up hx) (h2.2.trans (hfac x (subset_closure hx)).symm)
  unfold Ribbon.access
  rw [tendsto_congr' e]
  exact (hφ.cont u hu).mono_left (nhdsWithin_mono u subset_closure)

end IGBlueprint.Lib.N77_5FinPrd.Fgo
