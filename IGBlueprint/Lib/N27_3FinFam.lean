import IGBlueprint.Lib.N27_3FinPairDef
import IGBlueprint.Lib.N4_6LiftCode
import IGBlueprint.Lib.N29_2ChartPullback
import IGBlueprint.Lib.N29_7FinPhase

/-!
# Node 27.3: the field in a chart which depends on a parameter

`exists_read_family`: for charts of the half-plane which are measurable in a parameter there is one choice of
the argument of the derivative for which the field in the chart is jointly measurable. `exists_turn`: the
argument of the divided differences which goes with a given argument of the derivative.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_3Fin

open IGBlueprint

/-- **The field in a random chart.** -/
theorem exists_read_family {S : Type} [MeasurableSpace S] {Φ : S → ℂ → ℂ} (hΦ : ∀ u, Measurable fun s => Φ s u)
    {G : Set S} (hG : MeasurableSet G) {U : Window}
    (h : ∀ s ∈ G, DifferentiableOn ℂ (Φ s) H ∧ InjOn (Φ s) H ∧ MapsTo (Φ s) H (points U)) (σ : ℝ) :
    ∃ a : S → ℂ → ℝ, (∀ s ∈ G, Lift H (Φ s) (a s)) ∧ ∀ V : Window, points V ⊆ H →
      ∃ 𝒳 : S × Fld U → Fld V, Measurable 𝒳 ∧ ∀ s ∈ G, ∀ f, 𝒳 (s, f) = coordField V (Φ s) (a s) σ f := by
  classical
  have hHo : IsOpen (H : Set ℂ) := QuantumZipper.isOpen_H
  have hHm : MeasurableSet (H : Set ℂ) := hHo.measurableSet
  -- the charts on the good parameters
  let F : G → ℂ → ℂ := fun s z => if z ∈ H then Φ s z else 0
  have hFe : ∀ (s : G), EqOn (F s) (Φ s) H := fun s z hz => ite_eq_left hz
  have hFd : ∀ s : G, DifferentiableOn ℂ (F s) H := fun s => (h s s.2).1.congr (hFe s)
  have hFi : ∀ s : G, InjOn (F s) H := fun s => (h s s.2).2.1.congr (hFe s).symm
  have hF : Measurable fun p : G × ℂ => F p.1 p.2 := by
    let A : Set (G × ℂ) := Prod.snd ⁻¹' H
    refine measurable_of_restrict_of_restrict_compl (s := A) (measurable_snd hHm) ?_ ?_
    · have h1 : Measurable fun p : H × G => F p.2 p.1 := by
        refine measurable_uncurry_of_continuous_of_measurable (u := fun (z : H) (s : G) => F s z)
          (fun s => continuousOn_iff_continuous_domRestrict.1 (hFd s).continuousOn) fun z => ?_
        have : (fun s : G => F s z) = fun s : G => Φ s z := funext fun s => ite_eq_left z.2
        rw [this]; exact (hΦ z).comp measurable_subtype_coe
      have h2 : Measurable fun p : A => ((⟨p.1.2, p.2⟩ : H), p.1.1) :=
        ((measurable_snd.comp measurable_subtype_coe).subtype_mk).prodMk (measurable_fst.comp measurable_subtype_coe)
      exact h1.comp h2
    · have : (Aᶜ : Set (G × ℂ)).domRestrict (fun p => F p.1 p.2) = fun _ => 0 := funext fun p => ite_eq_right p.2
      rw [this]; exact measurable_const
  obtain ⟨θ, hθ, hL⟩ := N4_6LiftCode.exists_physical_lift_code hF
  have hlift : ∀ s : G, Lift H (Φ s) fun z => θ (s, z) := fun s => by
    obtain ⟨h1, h2⟩ := hL s (hFd s) (hFi s)
    refine ⟨h1, fun z hz => ?_⟩
    have h3 : F s =ᶠ[𝓝 z] Φ s := eventuallyEq_of_mem (hHo.mem_nhds hz) (hFe s)
    rw [← h3.deriv_eq]; exact h2 z hz
  refine ⟨fun s z => if hs : s ∈ G then θ (⟨s, hs⟩, z) else 0, fun s hs => ?_, fun V hV => ?_⟩
  · have : (fun z => if hs : s ∈ G then θ (⟨s, hs⟩, z) else 0) = fun z => θ (⟨s, hs⟩, z) :=
      funext fun z => dite_eq_left hs
    show Lift H (Φ s) (fun z => if hs : s ∈ G then θ (⟨s, hs⟩, z) else 0)
    rw [this]; exact hlift ⟨s, hs⟩
  have h1 : Measurable fun p : Fld U × G => pullAdd V (Φ p.2) (fun z => -σ * θ (p.2, z)) p.1 :=
    N29_2.measurable_pullAdd_chartFamily (fun s : G => Φ s) (fun (s : G) z => -σ * θ (s, z))
      (fun s => (h s s.2).1.mono hV) (fun s => (h s s.2).2.1.mono hV) (fun s => (h s s.2).2.2.mono_left hV)
      (fun z _ => (hΦ z).comp measurable_subtype_coe)
      (fun s => (continuousOn_const.mul (hlift s).1).mono hV)
      (fun z _ => measurable_const.mul (hθ.comp measurable_prodMk_right))
  refine ⟨fun p => if hs : p.1 ∈ G then pullAdd V (Φ p.1) (fun z => -σ * θ (⟨p.1, hs⟩, z)) p.2 else 0, ?_,
    fun s hs f => ?_⟩
  · refine measurable_of_restrict_of_restrict_compl (s := Prod.fst ⁻¹' G) (measurable_fst hG) ?_ ?_
    · have h2 : Measurable fun p : (Prod.fst ⁻¹' G : Set (S × Fld U)) => (p.1.2, (⟨p.1.1, p.2⟩ : G)) :=
        (measurable_snd.comp measurable_subtype_coe).prodMk (measurable_fst.comp measurable_subtype_coe).subtype_mk
      have h3 := h1.comp h2
      have : (Prod.fst ⁻¹' G : Set (S × Fld U)).domRestrict (fun p : S × Fld U => if hs : p.1 ∈ G then
          pullAdd V (Φ p.1) (fun z => -σ * θ (⟨p.1, hs⟩, z)) p.2 else 0) =
          (fun p : Fld U × G => pullAdd V (Φ p.2) (fun z => -σ * θ (p.2, z)) p.1) ∘
            fun p : (Prod.fst ⁻¹' G : Set (S × Fld U)) => (p.1.2, (⟨p.1.1, p.2⟩ : G)) :=
        funext fun p => dite_eq_left p.2
      rw [this]; exact h3
    · have : ((Prod.fst ⁻¹' G : Set (S × Fld U))ᶜ).domRestrict (fun p : S × Fld U => if hs : p.1 ∈ G then
          pullAdd V (Φ p.1) (fun z => -σ * θ (⟨p.1, hs⟩, z)) p.2 else 0) = fun _ => 0 :=
        funext fun p => dite_eq_right p.2
      rw [this]; exact measurable_const
  · show (if hs : s ∈ G then _ else _) = _
    rw [dite_eq_left hs]
    unfold coordField
    congr 1
    funext z
    show -σ * θ (⟨s, hs⟩, z) = -σ * (if hs : s ∈ G then θ (⟨s, hs⟩, z) else 0)
    rw [dite_eq_left hs]

/-- **The argument of the divided differences** of a chart of the half-plane, with the given diagonal. -/
theorem exists_turn {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f H) (hi : InjOn f H) {a : ℂ → ℝ} (ha : Lift H f a) :
    ∃ t : ℂ → ℂ → ℝ, PairLift H f t ∧ ∀ u ∈ H, Tendsto (t u) (𝓝[≠] u) (𝓝 (a u)) := by
  have hHo : IsOpen (H : Set ℂ) := QuantumZipper.isOpen_H
  have hHc : Convex ℝ (H : Set ℂ) := N27_1Fin.convex_H
  have hI : Complex.I ∈ H := by show 0 < Complex.I.im; simp
  obtain ⟨L, hL⟩ := N29_5Fin.exists_pairLift hHc hHo ⟨_, hI⟩ Subset.rfl subset_closure hd hd.continuousOn hi
  obtain ⟨Θ, hΘ, hΘa, hΘe⟩ := N29_7Fin.turn_diag hd hi hL
  have hdiag : ContinuousOn (fun u => Θ (u, u)) H := hΘ.comp (by fun_prop) fun u hu => ⟨hu, hu⟩
  have hint : ∀ u ∈ H, ∃ j : ℤ, a u - Θ (u, u) = j * fullTurn := fun u hu =>
    N27_1Fin.argOf_diff (ha.2 u hu) (by have := hΘa (u, u) ⟨hu, hu⟩; rwa [dslope_same] at this)
  obtain ⟨m, hm⟩ := hint _ hI
  have hall : ∀ u ∈ H, a u = Θ (u, u) + m * fullTurn := fun u hu => by
    have h1 := N29_1.connected_turn_constant hHc.isPreconnected (ha.1.sub hdiag) hint hu hI
    beta_reduce at h1
    have h2 : a u - Θ (u, u) = m * fullTurn := h1.trans hm
    linarith
  refine ⟨fun z w => L z w + m * fullTurn, ⟨hL.1.add continuousOn_const, fun z hz w hw hne => ?_⟩, fun u hu => ?_⟩
  · obtain ⟨h1, h2⟩ := hL.2 z hz w hw hne
    exact ⟨argOf_add_turn h1 m, by show L z w + _ = L w z + _; rw [h2]⟩
  · rw [hall u hu]
    refine Tendsto.add_const _ ?_
    have h1 : Tendsto (fun w => Θ (u, w)) (𝓝[≠] u) (𝓝 (Θ (u, u))) := by
      have h2 : ContinuousAt Θ (u, u) := hΘ.continuousAt ((hHo.prod hHo).mem_nhds ⟨hu, hu⟩)
      have h3 : Tendsto (fun w => (u, w)) (𝓝[≠] u) (𝓝 (u, u)) :=
        ((by fun_prop : Continuous fun w : ℂ => (u, w)).tendsto u).mono_left nhdsWithin_le_nhds
      exact h2.tendsto.comp h3
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hHo.mem_nhds hu)] with w hw hwH
    exact (hΘe (u, w) ⟨hu, hwH⟩ (Ne.symm hw)).symm

end IGBlueprint.Lib.N27_3Fin
