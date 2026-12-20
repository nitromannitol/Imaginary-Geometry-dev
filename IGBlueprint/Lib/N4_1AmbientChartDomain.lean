import IGBlueprint.Lib.N4_1CompositeSymmetry
import IGBlueprint.Lib.N4_5X
import IGBlueprint.Lib.N4_1AmbientImageNeighborhood
import IGBlueprint.Lib.N4_1AmbientCorrectionBound

/-! The upper domain of the moving composite chart is globally
univalent. Its reflected local image neighborhoods consequently control
all active points of the original domain. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric QuantumZipper InteractingSLE ConformalImage Zhan.Retarget
open scoped NNReal ComplexConjugate
namespace IGBlueprint.Lib.N4_1

theorem ambient_composite_upper {a t : ℝ} (ha : 0<a) {w vk : ℝ≥0 → ℝ}
    {E : Set ℂ} (hE : IsHPHull E) :
    let D := H ∩ (mobC a w vk t) ⁻¹' Eᶜ
    let F := reflectMapOut (mapOut E) ∘ mobC a w vk t
    MapsTo F D H ∧ InjOn F D := by
  intro D F
  have hmap : MapsTo (mobC a w vk t) D (H \ E) := fun z hz =>
    ⟨mobC_mem_H ha t hz.1,hz.2⟩
  have hmapout := (ConformalImage.isMapOut_mapOut hE).1.2
  have he (z : ℂ) (hz : z∈D) : F z=mapOut E (mobC a w vk t z) :=
    reflectMapOut_of_pos _ (hmap hz).1
  refine ⟨fun z hz => by rw [he z hz]; exact hmapout.mapsTo (hmap hz),?_⟩
  intro z hz q hq h
  rw [he z hz,he q hq] at h
  have hn (z : ℂ) (hz : z∈D) : z≠(vk t.toNNReal:ℂ) := by
    intro he
    have hpos : 0<z.im := hz.1
    rw [he,ofReal_im] at hpos
    exact (lt_irrefl _ hpos).elim
  exact mobC_injOn ha w vk t (hn z hz) (hn q hq)
    (hmapout.injOn (hmap hz) (hmap hq) h)

theorem ambient_composite_ball_bound {a t : ℝ} (ha : 0<a) {w vk : ℝ≥0 → ℝ}
    {E : Set ℂ} (hE : IsHPHull E) {x r d K A : ℝ}
    (hr : 0<r) (hd : 0<d) (hK : 0≤K) (hA : 0≤A)
    (hclear : ∀ z∈ball (x:ℂ) r, mobC a w vk t z∉E)
    (hhol : DifferentiableOn ℂ (reflectMapOut (mapOut E) ∘ mobC a w vk t) (ball (x:ℂ) r))
    (hinj : InjOn (reflectMapOut (mapOut E) ∘ mobC a w vk t) (ball (x:ℂ) r))
    {b : ℝ} (hb : d≤b) (hbA : |b|≤A)
    (hder : deriv (reflectMapOut (mapOut E) ∘ mobC a w vk t) (x:ℂ)=(b:ℂ))
    (hsmall : ∀ z∈ball (x:ℂ) r, ‖driverCorrection (reflectMapOut (mapOut E) ∘ mobC a w vk t) (x:ℂ) z‖≤K) :
    let D := H ∩ (mobC a w vk t) ⁻¹' Eᶜ
    let F := reflectMapOut (mapOut E) ∘ mobC a w vk t
    ∀ z∈D, F (x:ℂ)≠F z ∧ ‖driverCorrection F (x:ℂ) z‖≤K+(A/(r*d/4)+1/r) := by
  intro D F z hz
  have hD := ambient_composite_upper ha (w:=w) (vk:=vk) (t:=t) hE
  have hsub : ball (x:ℂ) r ∩ H ⊆ D := fun q hq => ⟨hq.2,hclear q hq.1⟩
  have hconj (q : ℂ) (hq : q∈ball (x:ℂ) r) : F (conj q)=conj (F q) := by
    by_cases hq0 : q.im=0
    · have he : conj q=q := by apply Complex.ext <;> simp [hq0]
      have hcont := hhol.continuousOn.continuousAt (isOpen_ball.mem_nhds hq)
      have hc : ContinuousAt (fun z => F (conj z)) q :=
        (show ContinuousAt F (conj q) by rwa [he]).comp continuous_conj.continuousAt
      have hc' : ContinuousAt (fun z => conj (F z)) q := continuous_conj.continuousAt.comp hcont
      have hlim : ∀ᶠ z in 𝓝[H] q, F (conj z)=conj (F z) := by
        filter_upwards [self_mem_nhdsWithin] with z hz
        exact composite_chart_conj_off ha w vk t _ (show 0<z.im from hz).ne'
      haveI : NeBot (𝓝[H] q) := by
        have hqreal : ((q.re:ℝ):ℂ)=q := by apply Complex.ext <;> simp [hq0]
        rw [←hqreal]
        exact N4_5X.nhdsWithin_QH_neBot _
      exact tendsto_nhds_unique (hc.continuousWithinAt.congr' hlim) hc'.continuousWithinAt
    · exact composite_chart_conj_off ha w vk t _ hq0
  have hreal : (F (x:ℂ)).im=0 := by
    have hc := hconj (x:ℂ) (mem_ball_self hr)
    rw [conj_ofReal] at hc
    have he := congrArg Complex.im hc
    rw [conj_im] at he
    linarith
  have hne : F (x:ℂ)≠F z := by
    intro he
    have hp : 0<(F z).im := hD.1 hz
    rw [←he,hreal] at hp
    exact (lt_irrefl _ hp).elim
  have hxz : (x:ℂ)≠z := by
    intro he
    have hp : 0<z.im := hz.1
    rw [←he,ofReal_im] at hp
    exact (lt_irrefl _ hp).elim
  have hnorm : d≤‖deriv F (x:ℂ)‖ := by rw [hder,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hd.trans_le hb)]; exact hb
  have hcover := ambient_image_halfball hr hd hhol hinj hnorm (fun q hq => hD.1 (hsub hq)) hconj
  have hcover' : ball (F (x:ℂ)) (r*d/4) ∩ H ⊆ F '' (ball (x:ℂ) r ∩ D) :=
    hcover.trans (image_mono fun q hq => ⟨hq.1,hsub hq⟩)
  refine ⟨hne,ambient_correction_bound hr (by positivity) hK hA hxz hne hder hbA (fun h => hsmall z (by rwa [mem_ball,dist_eq_norm])) ?_⟩
  exact fun h => ambient_inverse_neighborhood_separation hD.2 hz (hD.1 hz) hcover' h

end IGBlueprint.Lib.N4_1
