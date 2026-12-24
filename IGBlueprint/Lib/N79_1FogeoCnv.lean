import IGBlueprint.Lib.N29_7FinLoc
import IGBlueprint.Lib.N29_7FinChart
import IGBlueprint.Lib.N29_8FinZeta
import IGBlueprint.Lib.N29_8FinMean
import IGBlueprint.Lib.N21_3FinFar

/-!
# `GeoStep` of 79.1, part 3: limits of the inverse cover map

`Dm e`: the logarithms of the outside of the trace at the time 1. `psi e`: the inverse of the cover map there, with values in the half plane.
`conv`: along a filter with a base of connected sets, the inverse cover map converges as soon as the point in the log plane converges.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N79_1Fogeo

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_6Fin IGBlueprint.Lib.N29_7Fin

variable {e : PlaneRay}

/-- The logarithms of the outside of the stub. -/
def Dm (e : PlaneRay) : Set ℂ := {w | cexp w ∈ e.exterior 1}

/-- The inverse of the cover map. -/
def psi (e : PlaneRay) : ℂ → ℂ := Function.invFunOn (Psi e 1) H

theorem psi_mem (hg : e.generated) {w : ℂ} (hw : w ∈ Dm e) : psi e w ∈ H ∧ Psi e 1 (psi e w) = w := by
  obtain ⟨z, hz, hze⟩ := N29_8Fin.Psi_surj hg 1 hw
  exact ⟨Function.invFunOn_mem ⟨z, hz, hze⟩, Function.invFunOn_eq ⟨z, hz, hze⟩⟩

theorem mem_Dm (hg : e.generated) {y : ℂ} (hy : y ∈ H) : Psi e 1 y ∈ Dm e := (N29_8Fin.ext_Psi hg 1 hy).1

theorem psi_Psi (hg : e.generated) {y : ℂ} (hy : y ∈ H) : psi e (Psi e 1 y) = y := (Psi_inj hg 1).leftInvOn_invFunOn hy

theorem psi_cont (hg : e.generated) {w : ℂ} (hw : w ∈ Dm e) : ContinuousAt (psi e) w :=
  (SmallGammaGeodesics.CC.hasDerivAt_leftInv H_open (Psi_diff hg 1) (Psi_inj hg 1) (fun _ hz => psi_Psi hg hz)
    (y := w) ⟨_, (psi_mem hg hw).1, (psi_mem hg hw).2⟩).continuousAt

theorem not_trace {z : ℂ} (hz : z ∈ e.exterior 1) : z ∉ e.trace 1 := fun h =>
  connectedComponentIn_subset _ _ (show pt z ∈ unboundedComp (e.trace 1) from hz) ⟨z, h, rfl⟩

/-- The real points go to the trace. -/
theorem real_trace (hg : e.generated) {x : ℝ} (hv : Vis e 1 (x : ℂ)) : cexp (Psi e 1 (x : ℂ)) ∈ e.trace 1 := by
  obtain ⟨z, hz, h⟩ := inv_mem_trace hg 1 x
  rw [inv_cpt hg hv] at h
  rwa [OnePoint.coe_injective h]

theorem im_pos_of (hg : e.generated) {y : ℂ} (hv : Vis e 1 y) (h : Psi e 1 y ∈ Dm e) : y ∈ H := by
  rcases hv.1.lt_or_eq with h1 | h1
  · exact h1
  · exfalso
    have h2 : ((y.re : ℝ) : ℂ) = y := Complex.ext (by simp) (by simpa using h1)
    rw [← h2] at hv h
    exact not_trace h (real_trace hg hv)

theorem im_zero_of (hg : e.generated) {y : ℂ} (hv : Vis e 1 y) (h : Psi e 1 y ∉ Dm e) : ((y.re : ℝ) : ℂ) = y := by
  have h1 : y.im = 0 := by
    by_contra h0
    exact h (mem_Dm hg (lt_of_le_of_ne hv.1 (Ne.symm h0)))
  exact Complex.ext (by simp) (by simpa using h1.symm)

/-- The cover map is constant on no interval. -/
theorem not_const (hg : e.generated) {x y : ℝ} (hxy : x < y) (w : ℂ) : ¬ ∀ u ∈ Ioo x y, Vis e 1 (u : ℂ) ∧ Psi e 1 (u : ℂ) = w := fun h =>
  ArcNonconstancy.not_const_on_arc (gen_disk hg 1).1 hxy (pt (cexp w)) fun u hu => by
    have h1 := inv_cpt hg (h u hu).1
    rw [(h u hu).2] at h1
    exact h1

variable {α : Type*} [TopologicalSpace α]

/-- **Convergence of the inverse cover map.** -/
theorem conv (hg : e.generated) {L : Filter α} [L.NeBot] (hb : ∀ U ∈ L, ∃ V ∈ L, V ⊆ U ∧ IsPreconnected V) {z : α → ℂ} {w : ℂ}
    (hz : Tendsto z L (𝓝 w)) {U₀ : Set α} (hU : U₀ ∈ L) (hzc : ContinuousOn z U₀) (hzD : ∀ q ∈ U₀, z q ∈ Dm e) :
    ∃ y, Tendsto (fun q => psi e (z q)) L (𝓝 y) ∧ Vis e 1 y ∧ Psi e 1 y = w := by
  set g : α → ℂ := fun q => psi e (z q) with hgd
  have hgc : ContinuousOn g U₀ := fun q hq => (psi_cont hg (hzD q hq)).comp_continuousWithinAt (hzc q hq)
  have hgH : ∀ q ∈ U₀, g q ∈ H ∧ Psi e 1 (g q) = z q := fun q hq => psi_mem hg (hzD q hq)
  -- every ultrafilter has a limit
  have hu : ∀ 𝒰 : Ultrafilter α, (𝒰 : Filter α) ≤ L → ∃ y, Tendsto g 𝒰 (𝓝 y) ∧ Vis e 1 y ∧ Psi e 1 y = w := fun 𝒰 h𝒰 => by
    have h1 : ∀ᶠ q in (𝒰 : Filter α), q ∈ U₀ := h𝒰 hU
    obtain ⟨y, a1, a2, a3⟩ := factor_conv hg (𝒰 := 𝒰.map g) (g := id) (w := w) (s := 1)
      (by rw [Ultrafilter.coe_map, eventually_map]; exact h1.mono fun q hq => (hgH q hq).1)
      (by
        rw [Ultrafilter.coe_map, tendsto_map'_iff]
        exact (hz.mono_left h𝒰).congr' (h1.mono fun q hq => (hgH q hq).2.symm))
    refine ⟨y, ?_, a2, a3⟩
    rwa [Ultrafilter.coe_map, tendsto_map'_iff, Function.id_comp] at a1
  by_cases hw : w ∈ Dm e
  · refine ⟨psi e w, (psi_cont hg hw).tendsto.comp hz, vis_of_pos hg 1 (psi_mem hg hw).1, (psi_mem hg hw).2⟩
  have hreal : ∀ {y : ℂ}, Vis e 1 y → Psi e 1 y = w → ((y.re : ℝ) : ℂ) = y := fun h1 h2 => im_zero_of hg h1 (by rw [h2]; exact hw)
  have huniq : ∀ (𝒰 𝒱 : Ultrafilter α) (_ : (𝒰 : Filter α) ≤ L) (_ : (𝒱 : Filter α) ≤ L) (y₁ y₂ : ℂ), Tendsto g 𝒰 (𝓝 y₁) →
      Tendsto g 𝒱 (𝓝 y₂) → Vis e 1 y₁ → Vis e 1 y₂ → Psi e 1 y₁ = w → Psi e 1 y₂ = w → ¬ y₁.re < y₂.re := by
    intro 𝒰 𝒱 h𝒰 h𝒱 y₁ y₂ t1 t2 v1 v2 e1 e2 hlt
    refine not_const hg hlt w fun x hx => ?_
    have hN : (L ⊓ 𝓟 {q | (g q).re = x}).NeBot := by
      rw [inf_principal_neBot_iff]
      intro U hUL
      obtain ⟨V, hV, hVU, hVc⟩ := hb (U ∩ U₀) (Filter.inter_mem hUL hU)
      have b1 : ∀ᶠ q in (𝒰 : Filter α), (g q).re < x := ((Complex.continuous_re.tendsto _).comp t1).eventually (gt_mem_nhds hx.1)
      have b2 : ∀ᶠ q in (𝒱 : Filter α), x < (g q).re := ((Complex.continuous_re.tendsto _).comp t2).eventually (lt_mem_nhds hx.2)
      obtain ⟨q₁, c1, c2⟩ := (b1.and (h𝒰 hV)).exists
      obtain ⟨q₂, c3, c4⟩ := (b2.and (h𝒱 hV)).exists
      obtain ⟨q, hq, hqx⟩ := hVc.intermediate_value c2 c4
        (Complex.continuous_re.comp_continuousOn (hgc.mono fun q hq => (hVU hq).2)) ⟨c1.le, c3.le⟩
      exact ⟨q, (hVU hq).1, hqx⟩
    obtain ⟨y, d1, d2, d3⟩ := hu (Ultrafilter.of (L ⊓ 𝓟 {q | (g q).re = x})) ((Ultrafilter.of_le _).trans inf_le_left)
    have d4 : Tendsto (fun q => (g q).re) (Ultrafilter.of (L ⊓ 𝓟 {q | (g q).re = x}) : Filter α) (𝓝 x) :=
      tendsto_const_nhds.congr' (((Ultrafilter.of_le _).trans inf_le_right) (mem_principal_self _) |> fun h =>
        Filter.mem_of_superset h fun q hq => hq.symm)
    have d5 : y.re = x := tendsto_nhds_unique ((Complex.continuous_re.tendsto _).comp d1) d4
    have d6 := hreal d2 d3
    rw [d5] at d6
    rw [d6]
    exact ⟨d2, d3⟩
  obtain ⟨y, h1, h2, h3⟩ := hu (Ultrafilter.of L) (Ultrafilter.of_le _)
  refine ⟨y, (tendsto_iff_ultrafilter _ _ _).2 fun 𝒰 h𝒰 => ?_, h2, h3⟩
  obtain ⟨y', h1', h2', h3'⟩ := hu 𝒰 h𝒰
  have h4 : y'.re = y.re := le_antisymm (not_lt.1 (huniq _ _ (Ultrafilter.of_le _) h𝒰 y y' h1 h1' h2 h2' h3 h3'))
    (not_lt.1 (huniq _ _ h𝒰 (Ultrafilter.of_le _) y' y h1' h1 h2' h2 h3' h3))
  rwa [← hreal h2 h3, ← h4, hreal h2' h3']

/-- **A connected set off the trace which reaches far out lies in the outside.** -/
theorem outside_of {P : Set ℂ} (hP : IsPreconnected P) (h0 : ∀ z ∈ P, z ∉ e.trace 1) {z₀ : ℂ} (hz : z₀ ∈ P)
    (hf : z₀ ∈ e.exterior 1) : P ⊆ e.exterior 1 := by
  intro z hzP
  have h1 : IsPreconnected (pt '' P) := hP.image _ OnePoint.continuous_coe.continuousOn
  have h2 : pt '' P ⊆ (pt '' e.trace 1)ᶜ := by
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, he⟩
    exact h0 u hu (OnePoint.coe_injective he ▸ hv)
  have h3 : unboundedComp (e.trace 1) = connectedComponentIn (pt '' e.trace 1)ᶜ (pt z₀) := connectedComponentIn_eq hf
  show pt z ∈ unboundedComp (e.trace 1)
  rw [h3]
  exact h1.subset_connectedComponentIn ⟨z₀, hz, rfl⟩ h2 ⟨z, hzP, rfl⟩

end IGBlueprint.Lib.N79_1Fogeo
