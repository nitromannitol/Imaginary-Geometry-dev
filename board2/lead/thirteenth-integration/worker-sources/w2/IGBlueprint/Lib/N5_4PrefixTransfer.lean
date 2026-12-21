import IGBlueprint.Lib.N5_4PrefixLanding
import IGBlueprint.Lib.N5_4PreparedCorridor

/-! A common proper-prefix comparison on a coupling transfers the
positive reference landing via a compact measurable terminal event. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N5_4

theorem positive_of_measurable_prefixes {Ω : Type} [MeasurableSpace Ω]
    {μ ν : Measure Curve} {P : Measure Ω} {C D : Ω → Curve}
    (hC : Measurable C) (hD : Measurable D)
    (hμ : P.map C = μ) (hν : P.map D ≪ ν)
    {K A : Set Sph} {L J : Set ℝ} {T U : Region} {F : SphereMap}
    (hK : IsCompact K) (hKn : K.Nonempty) (hKL : K ⊆ realPt '' L)
    (hKhalf : K ⊆ closure half) (hA : IsClosed A)
    (hL : 0 ∉ L) (hJ : 0 ∉ J)
    (hFc : ContinuousOn F (closure half)) (hFi : InjOn F (closure half))
    (hF0 : F (pt 0) = pt 0) (hFH : MapsTo F half half)
    (hFT : F '' closure half ⊆ T)
    (hKJ : F '' K ⊆ realPt '' J)
    (hpos : Positive μ {c | CLQ K A ∅ c})
    (hgeom : ∀ᵐ c ∂μ, c.start = pt 0 ∧ c.trace ⊆ closure half)
    (hpre : ∀ᵐ z ∂P, CLQ K A ∅ (C z) →
      ∀ t ∈ Ioc (0 : ℝ) 1, ((C z).map F).run t ∈ F '' K →
        ((C z).map F).run '' Ioo 0 t ⊆ half →
        ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 t) ∧
          (∀ n, u n ∈ Ioo 0 t ∧ (((C z).map F).part 0 (u n)).Prefix (D z))) :
    Positive ν {c | ConfinedLanding c J T U True} := by
  let K' := F '' K
  let FT := F '' closure half
  let L₀ := realPt ⁻¹' K
  let J₀ := realPt ⁻¹' K'
  have hK' : IsCompact K' := hK.image_of_continuousOn (hFc.mono hKhalf)
  have hFTc : IsCompact FT := isClosed_closure.isCompact.image_of_continuousOn hFc
  have hKL₀ : K ⊆ realPt '' L₀ := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := hKL hz
    exact ⟨x,hz,rfl⟩
  have hL₀ : 0 ∉ L₀ := by
    intro h
    obtain ⟨x,hx,he⟩ := hKL (show realPt 0 ∈ K from h)
    exact hL (Complex.ofReal_injective (OnePoint.coe_injective he) ▸ hx)
  have hFJ₀ : MapsTo F (realPt '' L₀) (realPt '' J₀) := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,he⟩ := hKJ (mem_image_of_mem F (show realPt x ∈ K from hx))
    refine ⟨y,?_,he⟩
    change realPt y ∈ K'
    rw [he]
    exact mem_image_of_mem F (show realPt x ∈ K from hx)
  have hJ₀ : 0 ∉ J₀ := by
    intro hz
    obtain ⟨x,hx,he⟩ := hKJ (show realPt 0 ∈ K' from hz)
    exact hJ (Complex.ofReal_injective (OnePoint.coe_injective he) ▸ hx)
  let S := {c : Curve | CLQ K A ∅ c}
  let S' := {c : Curve | CLQ K' FT ∅ c}
  have hSm : MeasurableSet S := measurableSet_CLQ K A ∅ hA
  have hS'm : MeasurableSet S' := measurableSet_CLQ K' FT ∅ hFTc.isClosed
  have hgeomP := ae_of_ae_map (μ := P) hC.aemeasurable
    (by rw [hμ]; exact hgeom)
  have himp : C ⁻¹' S ≤ᵐ[P] D ⁻¹' S' := by
    filter_upwards [hgeomP,hpre] with z hz hpr hS
    obtain ⟨t,ht,hland,hT,-,hdir⟩ := map_direct_landing hz.2 hz.1 hFc hFi hFH
      (subset_rfl : F '' closure half ⊆ FT) hL₀ hFJ₀
      (by
        obtain ⟨s,hs,hl,-,hu,-⟩ := confinedLanding_of_clq hK.isClosed hKn hKL₀ hA
          (subset_univ A) isOpen_empty subset_rfl hS
        refine ⟨s,hs,hl,subset_univ _,hu,?_⟩
        intro _ y hy
        obtain ⟨v,hv,he⟩ := hy
        rw [← he]
        by_contra hn
        exact hu v hv hn)
    have hland' : ((C z).map F).run t ∈ K' := by
      obtain ⟨x,hx,he⟩ := hland
      rw [← he]
      exact hx
    have hstart : ((C z).map F).start = pt 0 := by
      rw [N17_2Chart.map_eq isClosed_closure.isCompact hz.2 hFc,N4_3Rep.start_ofRaw]
      change F ((C z).rep 0) = pt 0
      rw [← N1_2.run_eq_rep (C z) (0:unitInterval)]
      exact (congrArg F hz.1).trans hF0
    have hne : ((C z).map F).run 0 ≠ ((C z).map F).run t := by
      rw [show ((C z).map F).run 0 = pt 0 from hstart]
      intro he
      obtain ⟨x,hx,hxe⟩ := hland
      exact hJ₀ (Complex.ofReal_injective (OnePoint.coe_injective (hxe.trans he.symm)) ▸ hx)
    obtain ⟨u,hu,hpref⟩ := hpr hS t ht hland' (hdir trivial)
    have hconf := direct_of_prefix_limits ht hu (fun n => (hpref n).2) hne hland hT (hdir trivial)
    exact clq_of (by rintro _ ⟨x,hx,rfl⟩; exact hx) subset_rfl subset_rfl isOpen_empty hconf
  obtain ⟨B,hBm,hBS,hBp⟩ := hpos
  have hSp : 0 < μ S := hBp.trans_le (measure_mono hBS)
  have hS'P : 0 < P (D ⁻¹' S') := by
    have hle := measure_mono_ae himp
    rw [← Measure.map_apply hC hSm,hμ] at hle
    exact hSp.trans_le hle
  have hS'ν : 0 < ν S' := by
    rw [← Measure.map_apply hD hS'm] at hS'P
    exact pos_iff_ne_zero.2 fun h0 => hS'P.ne' (hν h0)
  refine ⟨S',hS'm,fun c hc => ?_,hS'ν⟩
  obtain ⟨t,ht,hl,htrace,hreal,-⟩ := confinedLanding_of_clq hK'.isClosed
    (hKn.image F) hKJ hFTc.isClosed hFT isOpen_empty (subset_rfl : (∅ : Set Sph) ⊆ ∅) hc
  have hdirect (s : ℝ) (hs : s ∈ Ioo 0 t) : c.run s ∈ half := by
    by_contra hn
    exact hreal s hs hn
  refine ⟨t,ht,hl,htrace,fun s hs hn => (hn (hdirect s hs)).elim,?_⟩
  intro _ y hy
  obtain ⟨s,hs,he⟩ := hy
  rw [← he]
  exact hdirect s hs

theorem positive_of_coupled_prefixes {μ ν : Measure Curve} {P : Measure (Curve × Curve)}
    (hμ : P.map Prod.fst = μ) (hν : P.map Prod.snd ≪ ν)
    {K A : Set Sph} {L J : Set ℝ} {T U : Region} {F : SphereMap}
    (hK : IsCompact K) (hKn : K.Nonempty) (hKL : K ⊆ realPt '' L)
    (hKhalf : K ⊆ closure half) (hA : IsClosed A)
    (hL : 0 ∉ L) (hJ : 0 ∉ J)
    (hFc : ContinuousOn F (closure half)) (hFi : InjOn F (closure half))
    (hF0 : F (pt 0) = pt 0) (hFH : MapsTo F half half)
    (hFT : F '' closure half ⊆ T)
    (hKJ : F '' K ⊆ realPt '' J)
    (hpos : Positive μ {c | CLQ K A ∅ c})
    (hgeom : ∀ᵐ c ∂μ, c.start = pt 0 ∧ c.trace ⊆ closure half)
    (hpre : ∀ᵐ z ∂P, CLQ K A ∅ z.1 →
      ∀ t ∈ Ioc (0 : ℝ) 1, (z.1.map F).run t ∈ F '' K →
        (z.1.map F).run '' Ioo 0 t ⊆ half →
        ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 t) ∧
          (∀ n, u n ∈ Ioo 0 t ∧ ((z.1.map F).part 0 (u n)).Prefix z.2)) :
    Positive ν {c | ConfinedLanding c J T U True} :=
  positive_of_measurable_prefixes measurable_fst measurable_snd hμ hν hK hKn hKL
    hKhalf hA hL hJ hFc hFi hF0 hFH hFT hKJ hpos hgeom hpre

end IGBlueprint.Lib.N5_4
