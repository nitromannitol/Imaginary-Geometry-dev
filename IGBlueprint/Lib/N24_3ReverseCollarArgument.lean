import IGBlueprint.Lib.N24_3PhysicalLiftHistory
import IGBlueprint.Lib.N24_3ReverseChart

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib N21_3

/-- Exact cancellation at a unit circle point, using only an
interior collar germ and the continuous closed forward and backward
argument reads. -/
theorem reverse_closed_argument_of_collar {A : ℂ→ℂ} {b d : ℂ→ℝ}
    {q : ℂ} (hq : ‖q‖=1) (hAq : ‖A q‖=1)
    {U V : Set ℂ} (hU : IsOpen U) (hV : IsOpen V) (hqU : q∈U) (hAqV : A q∈V)
    (hA : ContinuousOn A (closure D)) (hAD : MapsTo A D D)
    (hb : ContinuousOn (closedArgument b) (closure D∩U))
    (hd : ContinuousOn (closedArgument d) (closure D∩V))
    (hneg : ∀ z∈D∩U,A z∈V→ d (A z)= -b z) :
    closedArgument d (A q)= -closedArgument b q := by
  let z := N20_2.rseq q
  have hlim : Tendsto z atTop (𝓝 q) := N20_2.tendsto_rseq q
  have hzD (n : ℕ) : z n∈D := N20_2.rseq_mem hq n
  have hzC (n : ℕ) : z n∈closure D := subset_closure (hzD n)
  have hqC : q∈closure D := N20_2.mem_closure_D hq
  have hAqC : A q∈closure D := N20_2.mem_closure_D hAq
  have hzlim : Tendsto z atTop (𝓝[closure D] q) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim,Eventually.of_forall hzC⟩
  have hAlim : Tendsto (A∘z) atTop (𝓝 (A q)) := (hA q hqC).tendsto.comp hzlim
  have hzU := hlim.eventually (hU.mem_nhds hqU)
  have hzV := hAlim.eventually (hV.mem_nhds hAqV)
  have hbLim : Tendsto (fun n=>closedArgument b (z n)) atTop (𝓝 (closedArgument b q)) :=
    (hb q ⟨hqC,hqU⟩).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hlim,hzU.mono fun n hn=>⟨hzC n,hn⟩⟩)
  have hdLim : Tendsto (fun n=>closedArgument d (A (z n))) atTop (𝓝 (closedArgument d (A q))) :=
    (hd (A q) ⟨hAqC,hAqV⟩).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hAlim,hzV.mono fun n hn=>⟨subset_closure (hAD (hzD n)),hn⟩⟩)
  have he : (fun n=>closedArgument d (A (z n)))=ᶠ[atTop]
      fun n=> -closedArgument b (z n) := by
    filter_upwards [hzU,hzV] with n hnu hnv
    simp only [closedArgument,if_pos (hzD n),if_pos (hAD (hzD n))]
    exact hneg _ ⟨hzD n,hnu⟩ hnv
  exact tendsto_nhds_unique hdLim (hbLim.neg.congr' he.symm)

/-- Continuity of the real absolute argument on the closed portion
of an actual analytic collar. -/
theorem physical_closed_argument_continuous {e e' : PlaneRay} {s t : ℝ}
    (he : reciprocalDisk (e.trace s) s (e.inv s))
    (he' : reciprocalDisk (e'.trace t) t (e'.inv t))
    {c : InteriorChart} (hc : c.good) (W : ℂ≃ₜℂ)
    {O : Set ℂ} (hO : IsOpen O) (hOU : O⊆points c.U) (hWF : EqOn W c.f O)
    {A : ℂ→ℂ} (hA : MapsTo A D D)
    (hchart : ∀ z∈D,e'.inv t (pt (A z))=W.onePointCongr (e.inv s (pt z)))
    {r : ℝ} (hr : 0< r) (hr1 : r<1)
    (hd : DifferentiableOn ℂ (reflectedTransition A) {z : ℂ|r<‖z‖ ∧ ‖z‖< r⁻¹})
    (hi : InjOn (reflectedTransition A) {z : ℂ|r<‖z‖ ∧ ‖z‖< r⁻¹})
    (hn : ∀ z∈{z : ℂ|r<‖z‖ ∧ ‖z‖< r⁻¹},reflectedTransition A z≠0)
    (hclear : ∀ z∈D∩{z : ℂ|r<‖z‖ ∧ ‖z‖< r⁻¹},e.inv s (pt z)∈pt '' O) :
    ContinuousOn (closedArgument (relativeArgument e e' s t W (totalChartArgument c) A))
      (closure D∩{z : ℂ|r<‖z‖ ∧ ‖z‖< r⁻¹}) := by
  let V := {z : ℂ|r<‖z‖ ∧ ‖z‖< r⁻¹}
  have hV : IsOpen V := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hV0 (z : ℂ) (hz : z∈V) : z≠0 := norm_pos_iff.1 (hr.trans hz.1)
  have hd0 (z : ℂ) (hz : z∈V) : deriv (reflectedTransition A) z≠0 :=
    QuantumZipper.CA.deriv_ne_zero_of_injOn hV hd hi hz
  have hOV : W '' O⊆points c.V := by
    rintro z ⟨x,hx,rfl⟩
    rw [hWF hx]
    exact (chart_bijections hc).1.2.mapsTo (hOU hx)
  have ha : ContinuousOn (totalChartArgument c) (W '' O) :=
    (hc.2.2.2.2.2.2.1.mono hOV).congr (fun z hz=>totalChartArgument_eq c (hOV hz))
  obtain ⟨hb,harg⟩ := relative_argument_collar_spec he he' W hO (hc.2.2.2.1.mono hOU) hWF
    ha (fun x hx=>chart_argument_inverse_deriv hc (hOU hx)) hA hchart hr hr1 hd hi hclear
  exact (closedArgument_spec hV
    (((hd.div differentiableOn_id hV0).pow 2).div (hd.deriv hV) hd0)
    (fun z hz=>div_ne_zero (pow_ne_zero _ (div_ne_zero (hn z hz) (hV0 z hz))) (hd0 z hz))
    hb harg).1

end IGBlueprint.Lib.N24_3
