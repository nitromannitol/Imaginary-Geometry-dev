import IGBlueprint.Lib.N9_3FinRedraw
import IGBlueprint.Lib.N9_4FinLoop

/-!
# Node 9.4: the disk form of a chart of the half-plane

`kap ζ`: the Moebius map of the closed half-plane onto the closed unit disk that sends `ζ` to `0` and
the pole to `1`. `disk_form`: a chart in disk coordinates, normalized at an interior point.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped ComplexConjugate ComplexOrder

namespace IGBlueprint.Lib.N9_4Fin

open IGBlueprint
open IGBlueprint.Lib.N7_3Fin

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

/-- The Moebius map with `ζ ↦ 0` and `∞ ↦ 1`. -/
def kap (ζ : ℂ) (p : Sph) : ℂ := p.elim 1 (fun z : ℂ => (z - ζ) / (z - conj ζ))

@[simp] theorem kap_pole (ζ : ℂ) : kap ζ pole = 1 := rfl
theorem kap_pt (ζ z : ℂ) : kap ζ (pt z) = (z - ζ) / (z - conj ζ) := rfl

/-- The inverse of `kap`. -/
def kin (ζ : ℂ) (w : ℂ) : Sph := if w = 1 then pole else pt ((ζ - conj ζ * w) / (1 - w))

theorem mem_shut {z : ℂ} : pt z ∈ closure half ↔ 0 ≤ z.im := by
  constructor
  · exact N1_1.mem_closure_half
  · intro h
    rcases h.eq_or_lt with h | h
    · have : pt z = realPt z.re := by
        show pt z = pt (z.re : ℂ)
        congr 1
        exact Complex.ext rfl (by simp [← h])
      rw [this]
      exact realPt_mem _
    · exact subset_closure (N17_2Chart.mem_half.2 h)

theorem den_ne {ζ z : ℂ} (hζ : 0 < ζ.im) (hz : 0 ≤ z.im) : z - conj ζ ≠ 0 := fun h => by
  have := congrArg Complex.im h
  simp at this
  linarith

theorem num_ne {ζ : ℂ} (hζ : 0 < ζ.im) : ζ - conj ζ ≠ 0 := den_ne hζ hζ.le

theorem kap_ne_one {ζ z : ℂ} (hζ : 0 < ζ.im) (hz : 0 ≤ z.im) : kap ζ (pt z) ≠ 1 := by
  rw [kap_pt, Ne, div_eq_one_iff_eq (den_ne hζ hz)]
  intro h
  exact num_ne hζ (by linear_combination -h)

theorem kin_kap {ζ : ℂ} (hζ : 0 < ζ.im) {p : Sph} (hp : p ∈ closure half) : kin ζ (kap ζ p) = p := by
  induction p using OnePoint.rec with
  | infty => exact ite_eq_left rfl
  | coe z =>
    have hz : 0 ≤ z.im := mem_shut.1 hp
    have h1 := kap_ne_one hζ hz
    have h2 := den_ne hζ hz
    have h3 := num_ne hζ
    show kin ζ (kap ζ (pt z)) = pt z
    rw [kin, ite_eq_right h1, kap_pt]
    congr 1
    have h4 : 1 - (z - ζ) / (z - conj ζ) = (ζ - conj ζ) / (z - conj ζ) := by field_simp; ring
    rw [h4]
    field_simp
    ring

theorem kin_im {ζ w : ℂ} (hw : w ≠ 1) :
    ((ζ - conj ζ * w) / (1 - w)).im = ζ.im * (1 - ‖w‖ ^ 2) / ‖1 - w‖ ^ 2 := by
  have h : ‖1 - w‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 (sub_ne_zero.2 hw.symm))
  rw [Complex.sq_norm, Complex.normSq_apply] at h ⊢
  rw [Complex.div_im, Complex.sq_norm]
  simp only [Complex.normSq_apply]
  field_simp
  simp
  ring

theorem kap_kin {ζ w : ℂ} (hζ : 0 < ζ.im) : kap ζ (kin ζ w) = w := by
  by_cases hw : w = 1
  · rw [kin, ite_eq_left hw, kap_pole, hw]
  · have h1 : (1 : ℂ) - w ≠ 0 := sub_ne_zero.2 (Ne.symm hw)
    have h3 := num_ne hζ
    rw [kin, ite_eq_right hw, kap_pt]
    have h4 : (ζ - conj ζ * w) / (1 - w) - conj ζ = (ζ - conj ζ) / (1 - w) := by field_simp; ring
    have h5 : (ζ - conj ζ * w) / (1 - w) - ζ = w * (ζ - conj ζ) / (1 - w) := by field_simp; ring
    rw [h4, h5]
    field_simp

theorem kin_shut {ζ w : ℂ} (hζ : 0 < ζ.im) (hw : w ∈ closedBall (0 : ℂ) 1) : kin ζ w ∈ closure half := by
  by_cases h1 : w = 1
  · rw [kin, ite_eq_left h1]; exact N17_2Chart.pole_mem
  · rw [kin, ite_eq_right h1, mem_shut, kin_im h1]
    rw [mem_closedBall_zero_iff] at hw
    have : ‖w‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hw
    exact div_nonneg (mul_nonneg hζ.le (by linarith)) (by positivity)

theorem kin_half {ζ w : ℂ} (hζ : 0 < ζ.im) (hw : w ∈ ball (0 : ℂ) 1) : kin ζ w ∈ half := by
  rw [mem_ball_zero_iff] at hw
  have h1 : w ≠ 1 := by rintro rfl; simp at hw
  rw [kin, ite_eq_right h1, N17_2Chart.mem_half, kin_im h1]
  have h2 : ‖w‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg _) hw two_ne_zero
  have h3 : 0 < ‖1 - w‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm h1))
  exact div_pos (mul_pos hζ (by linarith)) (by positivity)

theorem kap_shut {ζ : ℂ} (hζ : 0 < ζ.im) {p : Sph} (hp : p ∈ closure half) :
    kap ζ p ∈ closedBall (0 : ℂ) 1 := by
  induction p using OnePoint.rec with
  | infty => show kap ζ pole ∈ _; simp
  | coe z =>
    have hz : 0 ≤ z.im := mem_shut.1 hp
    by_contra h
    rw [mem_closedBall_zero_iff, not_le] at h
    have h1 := kap_ne_one hζ hz
    have h2 := kin_kap hζ hp
    change kin ζ (kap ζ (pt z)) = pt z at h2
    rw [kin, ite_eq_right h1] at h2
    have h3 := congrArg Complex.im (OnePoint.coe_injective h2)
    rw [kin_im h1] at h3
    have h4 : 1 < ‖kap ζ (pt z)‖ ^ 2 := one_lt_pow₀ h two_ne_zero
    have h5 : 0 < ‖1 - kap ζ (pt z)‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm h1))
    have h6 : ζ.im * (1 - ‖kap ζ (pt z)‖ ^ 2) / ‖1 - kap ζ (pt z)‖ ^ 2 < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hζ (by linarith)) (by positivity)
    linarith

theorem kap_half {ζ : ℂ} (hζ : 0 < ζ.im) {p : Sph} (hp : p ∈ half) : kap ζ p ∈ ball (0 : ℂ) 1 := by
  obtain ⟨z, hz, rfl⟩ := hp
  have hz' : 0 < z.im := hz
  have h0 := kap_shut hζ (subset_closure (N17_2Chart.mem_half.2 hz'))
  rw [mem_closedBall_zero_iff] at h0
  rw [mem_ball_zero_iff]
  refine h0.lt_of_ne fun h => ?_
  have h1 := kap_ne_one hζ hz'.le
  have h2 := kin_kap hζ (subset_closure (N17_2Chart.mem_half.2 hz'))
  rw [kin, ite_eq_right h1] at h2
  have h3 := congrArg Complex.im (OnePoint.coe_injective h2)
  rw [kin_im h1, h] at h3
  simp at h3
  linarith

theorem kap_inj {ζ : ℂ} (hζ : 0 < ζ.im) : InjOn (kap ζ) (closure half) := fun p hp q hq h => by
  rw [← kin_kap hζ hp, h, kin_kap hζ hq]

/-- `kap` is continuous in both variables. -/
theorem kap_cont {ζ : ℂ} (hζ : 0 < ζ.im) {q : Sph} (hq : q ∈ closure half) :
    Tendsto (fun y : ℂ × Sph => kap y.1 y.2) (𝓝 ζ ×ˢ 𝓝[closure half] q) (𝓝 (kap ζ q)) := by
  induction q using OnePoint.rec with
  | infty =>
    show Tendsto _ _ (𝓝 (kap ζ pole))
    rw [kap_pole, Metric.tendsto_nhds]
    intro ε hε
    have h1 : ∀ᶠ y : ℂ × Sph in 𝓝 ζ ×ˢ 𝓝[closure half] (OnePoint.infty : Sph), ‖y.1‖ < ‖ζ‖ + 1 :=
      tendsto_fst.eventually (p := fun x : ℂ => ‖x‖ < ‖ζ‖ + 1)
        ((continuous_norm.tendsto ζ).eventually (gt_mem_nhds (lt_add_one _)))
    have h2 : ∀ᶠ y : ℂ × Sph in 𝓝 ζ ×ˢ 𝓝[closure half] (OnePoint.infty : Sph),
        ∀ z : ℂ, y.2 = pt z → (‖ζ‖ + 1) + 2 * (‖ζ‖ + 1) / ε < ‖z‖ := by
      refine tendsto_snd.eventually (p := fun x : Sph => ∀ z : ℂ, x = pt z →
        (‖ζ‖ + 1) + 2 * (‖ζ‖ + 1) / ε < ‖z‖) (nhdsWithin_le_nhds ?_)
      have h3 : (((↑) : ℂ → Sph) '' closedBall (0 : ℂ) ((‖ζ‖ + 1) + 2 * (‖ζ‖ + 1) / ε))ᶜ ∈
          𝓝 (OnePoint.infty : Sph) :=
        (OnePoint.isOpen_compl_image_coe.2 ⟨isClosed_closedBall, isCompact_closedBall _ _⟩).mem_nhds
          (by rintro ⟨w, -, hw⟩; exact OnePoint.coe_ne_infty _ hw)
      refine mem_of_superset h3 fun p hp z hz => ?_
      by_contra hc
      exact hp ⟨z, mem_closedBall_zero_iff.2 (not_lt.1 hc), hz.symm⟩
    filter_upwards [h1, h2] with y h3 h4
    obtain ⟨ξ, p⟩ := y
    induction p using OnePoint.rec with
    | infty => show dist (kap ξ pole) 1 < ε; simpa using hε
    | coe z =>
      have h5 := h4 z rfl
      have h3' : ‖ξ‖ < ‖ζ‖ + 1 := h3
      show dist (kap ξ (pt z)) 1 < ε
      have h6 : 2 * (‖ζ‖ + 1) / ε < ‖z - conj ξ‖ := by
        have := norm_sub_norm_le z (conj ξ)
        rw [Complex.norm_conj] at this
        linarith
      have hpos : 0 < 2 * (‖ζ‖ + 1) / ε := by positivity
      have h7 : z - conj ξ ≠ 0 := norm_pos_iff.1 (hpos.trans h6)
      have h8 : kap ξ (pt z) - 1 = (conj ξ - ξ) / (z - conj ξ) := by
        rw [kap_pt]; field_simp; ring
      rw [dist_eq_norm, h8, norm_div, div_lt_iff₀ (hpos.trans h6)]
      calc ‖conj ξ - ξ‖ ≤ ‖conj ξ‖ + ‖ξ‖ := norm_sub_le _ _
        _ < 2 * (‖ζ‖ + 1) := by rw [Complex.norm_conj]; linarith
        _ = ε * (2 * (‖ζ‖ + 1) / ε) := by field_simp
        _ ≤ ε * ‖z - conj ξ‖ := mul_le_mul_of_nonneg_left h6.le hε.le
  | coe z =>
    have hz : 0 ≤ z.im := mem_shut.1 hq
    have h1 : 𝓝[closure half] ((z : ℂ) : Sph) ≤ map ((↑) : ℂ → Sph) (𝓝 z) := by
      rw [← OnePoint.nhds_coe_eq]
      exact nhdsWithin_le_nhds
    have h2 : Tendsto (fun y : ℂ × ℂ => (y.2 - y.1) / (y.2 - conj y.1)) (𝓝 ζ ×ˢ 𝓝 z)
        (𝓝 ((z - ζ) / (z - conj ζ))) := by
      rw [← nhds_prod_eq]
      have : ContinuousAt (fun y : ℂ × ℂ => (y.2 - y.1) / (y.2 - conj y.1)) (ζ, z) :=
        (by fun_prop : ContinuousAt (fun y : ℂ × ℂ => y.2 - y.1) (ζ, z)).div
          (((continuous_snd.sub (Complex.continuous_conj.comp continuous_fst))).continuousAt)
          (den_ne hζ hz)
      exact this
    have h3 : (𝓝 ζ) ×ˢ map ((↑) : ℂ → Sph) (𝓝 z) = map (fun y : ℂ × ℂ => (y.1, (y.2 : Sph))) (𝓝 ζ ×ˢ 𝓝 z) := by
      have := prod_map_map_eq (f₁ := 𝓝 ζ) (f₂ := 𝓝 z) (m₁ := id) (m₂ := ((↑) : ℂ → Sph))
      rw [map_id] at this
      exact this
    have h4 : Tendsto (fun y : ℂ × Sph => kap y.1 y.2) ((𝓝 ζ) ×ˢ map ((↑) : ℂ → Sph) (𝓝 z))
        (𝓝 (kap ζ (z : Sph))) := by
      rw [h3, tendsto_map'_iff]
      exact h2
    exact h4.mono_left (prod_mono_right _ h1)

theorem kap_continuousOn {ζ : ℂ} (hζ : 0 < ζ.im) : ContinuousOn (kap ζ) (closure half) := fun _ hq =>
  (kap_cont hζ hq).comp (tendsto_const_nhds.prodMk tendsto_id)

/-- The inverse of a continuous injective map of a compact set is continuous. -/
theorem inv_cont {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] {K : Set X}
    (hK : IsCompact K) {f : X → Y} (hf : ContinuousOn f K) {g : Y → X} {S : Set Y}
    (h1 : MapsTo g S K) (h2 : ∀ y ∈ S, f (g y) = y) (h3 : ∀ x ∈ K, g (f x) = x) :
    ContinuousOn g S := by
  refine continuousOn_iff_isClosed.2 fun C hC => ?_
  refine ⟨f '' (K ∩ C), ((hK.inter_right hC).image_of_continuousOn (hf.mono inter_subset_left)).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨hy, hS⟩
    exact ⟨⟨g y, ⟨h1 hS, hy⟩, h2 y hS⟩, hS⟩
  · rintro ⟨⟨x, ⟨hx, hxC⟩, rfl⟩, hS⟩
    exact ⟨show g (f x) ∈ C by rwa [h3 x hx], hS⟩

theorem kin_continuousOn {ζ : ℂ} (hζ : 0 < ζ.im) : ContinuousOn (kin ζ) (closedBall (0 : ℂ) 1) :=
  inv_cont (isClosed_closure (s := half)).isCompact (kap_continuousOn hζ) (fun _ h => kin_shut hζ h)
    (fun _ _ => kap_kin hζ) fun _ h => kin_kap hζ h

/-- A chart in disk coordinates, normalized at the point `w`. -/
structure DForm (f : SphereMap) (w ζ β : ℂ) (Φ : ℂ → ℂ) : Prop where
  im : 0 < ζ.im
  unit : ‖ζ‖ = 1
  rot : ‖β‖ = 1
  cont : ContinuousOn Φ (closedBall 0 1)
  diff : DifferentiableOn ℂ Φ (ball 0 1)
  inj : InjOn Φ (closedBall 0 1)
  zero : Φ 0 = 0
  pos : 0 < deriv Φ 0
  eq : ∀ q ∈ closure half, Φ (β * kap ζ q) = kap w (f q)

theorem disk_form {f : SphereMap} (hf : Emb f) {w : ℂ} (hw : 0 < w.im) (hm : pt w ∈ f '' half) :
    ∃ a : ℝ, 0 < a ∧ ∃ ζ β Φ, DForm (f ∘ N17_2Chart.aff a 0) w ζ β Φ := by
  obtain ⟨_, ⟨z, hz, rfl⟩, hzw⟩ := hm
  have hz' : 0 < z.im := hz
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz'
  have ha : 0 < ‖z‖ := norm_pos_iff.2 hz0
  set g := f ∘ N17_2Chart.aff ‖z‖ 0 with hg
  have hge : Emb g := hf.comp (Emb.aff ha 0)
  set ζ : ℂ := (‖z‖ : ℂ)⁻¹ * z with hζd
  have hζ : 0 < ζ.im := by
    have : ζ = ((‖z‖⁻¹ : ℝ) : ℂ) * z := by rw [hζd]; push_cast; rfl
    rw [this, Complex.im_ofReal_mul]
    positivity
  have hu : ‖ζ‖ = 1 := by
    rw [hζd, norm_mul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ ha.ne']
  have hgζ : g (pt ζ) = pt w := by
    rw [hg, Function.comp_apply, N17_2Chart.aff_pt, ← hzw]
    congr 2
    rw [hζd]
    have : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    field_simp
    simp
  -- the unrotated map
  set Ψ : ℂ → ℂ := fun u => kap w (g (kin ζ u)) with hΨ
  have hΨc : ContinuousOn Ψ (closedBall 0 1) :=
    (kap_continuousOn hw).comp (hge.cont.comp (kin_continuousOn hζ) fun u hu => kin_shut hζ hu)
      fun u hu => hge.maps (kin_shut hζ hu)
  have hΨi : InjOn Ψ (closedBall 0 1) := fun u hu v hv h => by
    have h1 := hge.inj (kin_shut hζ hu) (kin_shut hζ hv)
      (kap_inj hw (hge.maps (kin_shut hζ hu)) (hge.maps (kin_shut hζ hv)) h)
    rw [← kap_kin (w := u) hζ, h1, kap_kin hζ]
  have hΨ0 : Ψ 0 = 0 := by
    have h1 : kin ζ 0 = pt ζ := by rw [kin, ite_eq_right zero_ne_one]; simp
    show kap w (g (kin ζ 0)) = 0
    rw [h1, hgζ, kap_pt, sub_self, zero_div]
  have hΨd : DifferentiableOn ℂ Ψ (ball 0 1) := by
    set r : ℂ → ℂ := fun u => (ζ - conj ζ * u) / (1 - u) with hr
    have hne : ∀ u ∈ ball (0 : ℂ) 1, (1 : ℂ) - u ≠ 0 := fun u hu h => by
      rw [mem_ball_zero_iff, ← sub_eq_zero.1 h] at hu
      simp at hu
    have hne' : ∀ u ∈ ball (0 : ℂ) 1, u ≠ 1 := fun u hu h => hne u hu (by rw [h, sub_self])
    have hrd : DifferentiableOn ℂ r (ball 0 1) :=
      DifferentiableOn.div (by fun_prop) (by fun_prop) hne
    have hrm : MapsTo r (ball 0 1) H := fun u hu => by
      have := kin_half hζ hu
      rw [kin, ite_eq_right (hne' u hu)] at this
      exact N17_2Chart.mem_half.1 this
    have hm2 : DifferentiableOn ℂ (fun z : ℂ => (z - w) / (z - conj w)) H :=
      DifferentiableOn.div (by fun_prop) (by fun_prop) fun z hz => den_ne hw (le_of_lt hz)
    refine (hm2.comp (hge.diff.comp hrd hrm) fun u hu => hge.mapsH (hrm hu)).congr fun u hu => ?_
    show kap w (g (kin ζ u)) = _
    rw [kin, ite_eq_right (hne' u hu)]
    show kap w (g (pt (r u))) = _
    rw [hge.pt_eq (hrm hu), kap_pt]
    rfl
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := by simp
  have hder : deriv Ψ 0 ≠ 0 :=
    QuantumZipper.CA.Koebe.deriv_ne_zero_of_injOn isOpen_ball hΨd
      (hΨi.mono ball_subset_closedBall) h0
  set d := deriv Ψ 0 with hd
  set β : ℂ := d / ‖d‖ with hβ
  have hdn : (‖d‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.2 hder)
  have hβu : ‖β‖ = 1 := by
    rw [hβ, norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hder)]
  have hβc : conj β * β = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hβu]; simp
  have hrot : ∀ {r : Set ℂ}, (r = ball 0 1 ∨ r = closedBall 0 1) → MapsTo (fun u => conj β * u) r r := by
    rintro r (rfl | rfl) u hu
    · rw [mem_ball_zero_iff] at hu ⊢
      rwa [norm_mul, Complex.norm_conj, hβu, one_mul]
    · rw [mem_closedBall_zero_iff] at hu ⊢
      rwa [norm_mul, Complex.norm_conj, hβu, one_mul]
  refine ⟨‖z‖, ha, ζ, β, fun u => Ψ (conj β * u), hζ, hu, hβu, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hΨc.comp (by fun_prop) (hrot (.inr rfl))
  · exact hΨd.comp (by fun_prop) (hrot (.inl rfl))
  · intro u hu v hv h
    have h1 := hΨi (hrot (.inr rfl) hu) (hrot (.inr rfl) hv) h
    have h2 : conj β ≠ 0 := left_ne_zero_of_mul_eq_one hβc
    exact mul_left_cancel₀ h2 h1
  · simpa using hΨ0
  · have h1 : HasDerivAt Ψ d (conj β * 0) := by
      rw [mul_zero]
      exact (hΨd.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
    have h2 : HasDerivAt (fun u : ℂ => conj β * u) (conj β) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul (conj β)
    have h3 := (h1.comp (0 : ℂ) h2).deriv
    have h4 : d * conj β = ‖d‖ := by
      rw [hβ, map_div₀, Complex.conj_ofReal, ← mul_div_assoc, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
      field_simp
      push_cast
      ring
    change 0 < deriv (Ψ ∘ fun u => conj β * u) 0
    rw [h3, h4]
    exact_mod_cast norm_pos_iff.2 hder
  · intro q hq
    show kap w (g (kin ζ (conj β * (β * kap ζ q)))) = _
    rw [← mul_assoc, hβc, one_mul, kin_kap hζ hq]

end IGBlueprint.Lib.N9_4Fin
