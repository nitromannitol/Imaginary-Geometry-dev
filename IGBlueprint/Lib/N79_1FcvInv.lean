import IGBlueprint.Lib.N79_1FogeoCnv

/-!
# `HeightStep` of 79.1, part 1: limits of the inverse cover map at any time

The lemmas of `N79_1FogeoCnv` at the time `s` in the place of the time `1`: `Ds e s` are the logarithms of the outside of the trace at the time `s`, `pse e s` is the
inverse of the cover map there, and `conv_at` says that it converges as soon as the point in the log plane converges.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N79_1Fcv

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_6Fin IGBlueprint.Lib.N29_7Fin

variable {e : PlaneRay} {s : ℝ}

def Ds (e : PlaneRay) (s : ℝ) : Set ℂ := {w | cexp w ∈ e.exterior s}

/-- The inverse of the cover map. -/
def pse (e : PlaneRay) (s : ℝ) : ℂ → ℂ := Function.invFunOn (Psi e s) H

theorem pse_mem (hg : e.generated) {w : ℂ} (hw : w ∈ Ds e s) : pse e s w ∈ H ∧ Psi e s (pse e s w) = w := by
  obtain ⟨z, hz, hze⟩ := N29_8Fin.Psi_surj hg s hw
  exact ⟨Function.invFunOn_mem ⟨z, hz, hze⟩, Function.invFunOn_eq ⟨z, hz, hze⟩⟩

theorem mem_Ds (hg : e.generated) {y : ℂ} (hy : y ∈ H) : Psi e s y ∈ Ds e s := (N29_8Fin.ext_Psi hg s hy).1

theorem pse_Psi (hg : e.generated) {y : ℂ} (hy : y ∈ H) : pse e s (Psi e s y) = y := (Psi_inj hg s).leftInvOn_invFunOn hy

theorem pse_cont (hg : e.generated) {w : ℂ} (hw : w ∈ Ds e s) : ContinuousAt (pse e s) w :=
  (SmallGammaGeodesics.CC.hasDerivAt_leftInv H_open (Psi_diff hg s) (Psi_inj hg s) (fun _ hz => pse_Psi hg hz)
    (y := w) ⟨_, (pse_mem hg hw).1, (pse_mem hg hw).2⟩).continuousAt

theorem not_trace_at {z : ℂ} (hz : z ∈ e.exterior s) : z ∉ e.trace s := fun h =>
  connectedComponentIn_subset _ _ (show pt z ∈ unboundedComp (e.trace s) from hz) ⟨z, h, rfl⟩

/-- The real points go to the trace. -/
theorem real_trace_at (hg : e.generated) {x : ℝ} (hv : Vis e s (x : ℂ)) : cexp (Psi e s (x : ℂ)) ∈ e.trace s := by
  obtain ⟨z, hz, h⟩ := inv_mem_trace hg s x
  rw [inv_cpt hg hv] at h
  rwa [OnePoint.coe_injective h]

theorem im_pos_at (hg : e.generated) {y : ℂ} (hv : Vis e s y) (h : Psi e s y ∈ Ds e s) : y ∈ H := by
  rcases hv.1.lt_or_eq with h1 | h1
  · exact h1
  · exfalso
    have h2 : ((y.re : ℝ) : ℂ) = y := Complex.ext (by simp) (by simpa using h1)
    rw [← h2] at hv h
    exact not_trace_at h (real_trace_at hg hv)

theorem im_zero_at (hg : e.generated) {y : ℂ} (hv : Vis e s y) (h : Psi e s y ∉ Ds e s) : ((y.re : ℝ) : ℂ) = y := by
  have h1 : y.im = 0 := by
    by_contra h0
    exact h (mem_Ds hg (lt_of_le_of_ne hv.1 (Ne.symm h0)))
  exact Complex.ext (by simp) (by simpa using h1.symm)

/-- The cover map is constant on no interval. -/
theorem not_const_at (hg : e.generated) {x y : ℝ} (hxy : x < y) (w : ℂ) : ¬ ∀ u ∈ Ioo x y, Vis e s (u : ℂ) ∧ Psi e s (u : ℂ) = w := fun h =>
  ArcNonconstancy.not_const_on_arc (gen_disk hg s).1 hxy (pt (cexp w)) fun u hu => by
    have h1 := inv_cpt hg (h u hu).1
    rw [(h u hu).2] at h1
    exact h1

variable {α : Type*} [TopologicalSpace α]

/-- **Convergence of the inverse cover map.** -/
theorem conv_at (hg : e.generated) {L : Filter α} [L.NeBot] (hb : ∀ U ∈ L, ∃ V ∈ L, V ⊆ U ∧ IsPreconnected V) {z : α → ℂ} {w : ℂ}
    (hz : Tendsto z L (𝓝 w)) {U₀ : Set α} (hU : U₀ ∈ L) (hzc : ContinuousOn z U₀) (hzD : ∀ q ∈ U₀, z q ∈ Ds e s) :
    ∃ y, Tendsto (fun q => pse e s (z q)) L (𝓝 y) ∧ Vis e s y ∧ Psi e s y = w := by
  set g : α → ℂ := fun q => pse e s (z q) with hgd
  have hgc : ContinuousOn g U₀ := fun q hq => (pse_cont hg (hzD q hq)).comp_continuousWithinAt (hzc q hq)
  have hgH : ∀ q ∈ U₀, g q ∈ H ∧ Psi e s (g q) = z q := fun q hq => pse_mem hg (hzD q hq)
  -- every ultrafilter has a limit
  have hu : ∀ 𝒰 : Ultrafilter α, (𝒰 : Filter α) ≤ L → ∃ y, Tendsto g 𝒰 (𝓝 y) ∧ Vis e s y ∧ Psi e s y = w := fun 𝒰 h𝒰 => by
    have h1 : ∀ᶠ q in (𝒰 : Filter α), q ∈ U₀ := h𝒰 hU
    obtain ⟨y, a1, a2, a3⟩ := factor_conv hg (𝒰 := 𝒰.map g) (g := id) (w := w) (s := s)
      (by rw [Ultrafilter.coe_map, eventually_map]; exact h1.mono fun q hq => (hgH q hq).1)
      (by
        rw [Ultrafilter.coe_map, tendsto_map'_iff]
        exact (hz.mono_left h𝒰).congr' (h1.mono fun q hq => (hgH q hq).2.symm))
    refine ⟨y, ?_, a2, a3⟩
    rwa [Ultrafilter.coe_map, tendsto_map'_iff, Function.id_comp] at a1
  by_cases hw : w ∈ Ds e s
  · refine ⟨pse e s w, (pse_cont hg hw).tendsto.comp hz, vis_of_pos hg s (pse_mem hg hw).1, (pse_mem hg hw).2⟩
  have hreal : ∀ {y : ℂ}, Vis e s y → Psi e s y = w → ((y.re : ℝ) : ℂ) = y := fun h1 h2 => im_zero_at hg h1 (by rw [h2]; exact hw)
  have huniq : ∀ (𝒰 𝒱 : Ultrafilter α) (_ : (𝒰 : Filter α) ≤ L) (_ : (𝒱 : Filter α) ≤ L) (y₁ y₂ : ℂ), Tendsto g 𝒰 (𝓝 y₁) →
      Tendsto g 𝒱 (𝓝 y₂) → Vis e s y₁ → Vis e s y₂ → Psi e s y₁ = w → Psi e s y₂ = w → ¬ y₁.re < y₂.re := by
    intro 𝒰 𝒱 h𝒰 h𝒱 y₁ y₂ t1 t2 v1 v2 e1 e2 hlt
    refine not_const_at (s := s) hg hlt w fun x hx => ?_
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

theorem pse_diff (hg : e.generated) {w : ℂ} (hw : w ∈ Ds e s) : DifferentiableAt ℂ (pse e s) w :=
  (SmallGammaGeodesics.CC.hasDerivAt_leftInv H_open (Psi_diff hg s) (Psi_inj hg s) (fun _ hz => pse_Psi hg hz)
    (y := w) ⟨_, (pse_mem hg hw).1, (pse_mem hg hw).2⟩).differentiableAt

end IGBlueprint.Lib.N79_1Fcv
