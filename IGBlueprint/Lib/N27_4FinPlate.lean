import IGBlueprint.Lib.N27_4FinLine
import IGBlueprint.Lib.N29_4FinTail
import InteractingSLE.Spec.Restart.ChartMeas

/-!
# Node 27.4: charts with lifts, and the first-contact chart

`Plate G α`: a conformal self-map of the half-plane, continuous on the closed half-plane and proper,
with a continuous argument `α` of its derivative. `Tame`: near a real point `x` it is real on the
real line and `α` is small. Both are stable under composition. The chart of a first contact is a
plate, tame at all far real points (`contact_plate`), and its boundary line is known
(`contact_banked`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_4Fin

open IGBlueprint InteractingSLE InteractingSLE.Restart
open QuantumZipper (Hbar)

structure Plate (G : ℂ → ℂ) (α : ℂ → ℝ) : Prop where
  cont : ContinuousOn G Hbar
  hol : DifferentiableOn ℂ G QuantumZipper.H
  inj : InjOn G QuantumZipper.H
  up : MapsTo G QuantumZipper.H QuantumZipper.H
  far : Tendsto (fun z => ‖G z‖) (Bornology.cobounded ℂ ⊓ 𝓟 Hbar) atTop
  lift : Lift QuantumZipper.H G α

theorem Plate.maps {G : ℂ → ℂ} {α : ℂ → ℝ} (h : Plate G α) : MapsTo G Hbar Hbar := by
  intro z hz
  rw [← closure_upper] at hz ⊢
  exact h.up.closure_of_continuousOn (by rw [closure_upper]; exact h.cont) hz

/-- Near `x` the map is real on the real line and the argument is below `δ`. -/
def Tame (G : ℂ → ℂ) (α : ℂ → ℝ) (x δ : ℝ) : Prop :=
  (∀ᶠ t : ℝ in 𝓝 x, (G t).im = 0) ∧ ∀ᶠ z in 𝓝[QuantumZipper.H] (x : ℂ), |α z| < δ

theorem argOf_comp {G F : ℂ → ℂ} {z : ℂ} {a b : ℝ} (hG : DifferentiableAt ℂ G (F z))
    (hF : DifferentiableAt ℂ F z) (ha : ArgOf a (deriv G (F z))) (hb : ArgOf b (deriv F z)) :
    ArgOf (a + b) (deriv (G ∘ F) z) := by
  rw [deriv_comp z hG hF]
  exact N27_2.arg_mul ha hb

theorem Plate.comp {G F : ℂ → ℂ} {α β : ℂ → ℝ} (hG : Plate G α) (hF : Plate F β) :
    Plate (G ∘ F) (fun z => α (F z) + β z) := by
  have hH := QuantumZipper.isOpen_H
  refine ⟨hG.cont.comp hF.cont hF.maps, hG.hol.comp hF.hol hF.up, hG.inj.comp hF.inj hF.up,
    hG.up.comp hF.up, ?_, ?_, fun z hz => ?_⟩
  · refine hG.far.comp (f := F) (tendsto_inf.2 ⟨?_, tendsto_principal.2 ?_⟩)
    · exact tendsto_norm_atTop_iff_cobounded.1 hF.far
    · filter_upwards [mem_inf_of_right (mem_principal_self Hbar)] with z hz using hF.maps hz
  · exact (hG.lift.1.comp (hF.hol.continuousOn) hF.up).add hF.lift.1
  · exact argOf_comp ((hG.hol _ (hF.up hz)).differentiableAt (hH.mem_nhds (hF.up hz)))
      ((hF.hol z hz).differentiableAt (hH.mem_nhds hz)) (hG.lift.2 _ (hF.up hz)) (hF.lift.2 z hz)

theorem Tame.comp {G F : ℂ → ℂ} {α β : ℂ → ℝ} (hF : Plate F β) {x y δ δ' : ℝ} (hx : Tame F β x δ')
    (hy : Tame G α y δ) (h : F x = y) : Tame (G ∘ F) (fun z => α (F z) + β z) x (δ + δ') := by
  have hc : ContinuousWithinAt F Hbar x := hF.cont x (real_mem_Hbar x)
  constructor
  · have h1 : Tendsto (fun t : ℝ => (F t).re) (𝓝 x) (𝓝 y) := by
      have h2 : ContinuousAt (fun t : ℝ => F t) x := by
        have h3 : ContinuousOn (fun t : ℝ => F t) univ :=
          hF.cont.comp Complex.continuous_ofReal.continuousOn fun t _ => real_mem_Hbar t
        exact h3.continuousAt univ_mem
      have h4 := (Complex.continuous_re.continuousAt.comp h2).tendsto
      simp only [Function.comp_def, h, Complex.ofReal_re] at h4
      exact h4
    filter_upwards [hx.1, h1.eventually hy.1] with t h2 h3
    have h4 : F t = ((F t).re : ℂ) := Complex.ext rfl (by simp [h2])
    show (G (F t)).im = 0
    rw [h4]; exact h3
  · have h1 : Tendsto F (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝[QuantumZipper.H] (y : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · rw [← h]
        exact hc.tendsto.mono_left (nhdsWithin_mono _ fun z hz => (show (0:ℝ) < z.im from hz).le)
      · filter_upwards [self_mem_nhdsWithin] with z hz using hF.up hz
    filter_upwards [hx.2, h1.eventually hy.2] with z h2 h3
    exact (abs_add_le _ _).trans_lt (add_lt_add h3 h2)

/-! ### The chart of a first contact -/

theorem not_fill_of_near {K : Set ℂ} (hK : IsClosed K) {S : Set ℂ} (hS : IsPreconnected S)
    (hSK : S ⊆ QuantumZipper.H \ K) {w w' : ℂ} (hw : w ∈ S) (hw' : w' ∈ S)
    (h : w ∈ QuantumZipper.H \ fillH K) : w' ∈ QuantumZipper.H \ fillH K := by
  refine ⟨(hSK hw').1, fun hf => h.2 ⟨(hSK hw).1, Or.inr ?_⟩⟩
  rcases hf.2 with h1 | h1
  · rw [hK.closure_eq] at h1; exact absurd h1 (hSK hw').2
  · rw [hK.closure_eq] at h1 ⊢
    have h2 := hS.subset_connectedComponentIn hw' hSK hw
    rwa [← connectedComponentIn_eq h2]

/-- **The boundary of the unbounded domain of a compact set joined to two real points.** -/
theorem boundary_cases {K : Set ℂ} (hK : IsClosed K) {ζ : ℝ → ℂ} {T : ℝ} (hT : 0 ≤ T)
    (hc : ContinuousOn ζ (Icc 0 T)) (hH : MapsTo ζ (Icc 0 T) Hbar) (hKe : ζ '' Icc 0 T = K)
    {x y : ℝ} (hx : ζ 0 = x) (hy : ζ T = y) {z : ℂ} (hz : z ∈ closure (QuantumZipper.H \ fillH K))
    (hn : z ∉ QuantumZipper.H \ fillH K) : z ∈ K ∨ z.im = 0 ∧ z.re ∉ uIcc x y := by
  by_cases hzK : z ∈ K
  · exact Or.inl hzK
  refine Or.inr ?_
  have hzb : 0 ≤ z.im := by
    have : z ∈ Hbar := by rw [← closure_upper]; exact closure_mono sdiff_subset hz
    exact this
  obtain ⟨r, hr, hrK⟩ := Metric.isOpen_iff.1 hK.isOpen_compl z hzK
  have hS : IsPreconnected (QuantumZipper.H ∩ ball z r) :=
    (convex_upper.inter (convex_ball _ _)).isPreconnected
  have hSK : QuantumZipper.H ∩ ball z r ⊆ QuantumZipper.H \ K := fun w hw => ⟨hw.1, hrK hw.2⟩
  obtain ⟨w, hw, hwr⟩ := Metric.mem_closure_iff.1 hz r hr
  have hwS : w ∈ QuantumZipper.H ∩ ball z r := ⟨hw.1, by rwa [mem_ball, dist_comm]⟩
  have hz0 : z.im = 0 := by
    by_contra h0
    have : 0 < z.im := lt_of_le_of_ne hzb (Ne.symm h0)
    exact hn (not_fill_of_near hK hS hSK hwS ⟨this, mem_ball_self hr⟩ hw)
  refine ⟨hz0, fun hmem => ?_⟩
  have hzr : z = (z.re : ℂ) := Complex.ext rfl (by simp [hz0])
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hTT : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  have hxK : (x : ℂ) ∈ K := by rw [← hKe, ← hx]; exact ⟨0, h0T, rfl⟩
  have hyK : (y : ℂ) ∈ K := by rw [← hKe, ← hy]; exact ⟨T, hTT, rfl⟩
  have hnx : z.re ≠ x := fun h => hzK (by rw [hzr, h]; exact hxK)
  have hny : z.re ≠ y := fun h => hzK (by rw [hzr, h]; exact hyK)
  have hcl : z ∈ closure (fillH K) := by
    rw [hzr, ← hKe]
    have hzK' : ((z.re : ℝ) : ℂ) ∉ ζ '' Icc 0 T := by rw [hKe, ← hzr]; exact hzK
    rcases mem_uIcc.1 hmem with h | h
    · exact YuanCharacterisation.mem_closure_fillH_of_lt_of_lt hc hH h0T hTT (by rw [hx]; simp)
        (by rw [hy]; simp) (by rw [hx]; simpa using lt_of_le_of_ne h.1 hnx.symm)
        (by rw [hy]; simpa using lt_of_le_of_ne h.2 hny) hzK'
    · exact YuanCharacterisation.mem_closure_fillH_of_lt_of_lt hc hH hTT h0T (by rw [hy]; simp)
        (by rw [hx]; simp) (by rw [hy]; simpa using lt_of_le_of_ne h.1 hny.symm)
        (by rw [hx]; simpa using lt_of_le_of_ne h.2 hnx) hzK'
  obtain ⟨v, hv, hvr⟩ := Metric.mem_closure_iff.1 hcl r hr
  exact (not_fill_of_near hK hS hSK hwS ⟨hv.1, by rwa [mem_ball, dist_comm]⟩ hw).2 hv

/-- The inverse chart onto the unbounded domain of `K`. -/
structure Outer (ψ : ℂ → ℂ) (K : Set ℂ) : Prop where
  bij : BijOn ψ QuantumZipper.H (QuantumZipper.H \ fillH K)
  hol : DifferentiableOn ℂ ψ QuantumZipper.H
  cont : ContinuousOn ψ Hbar
  off : ∀ w ∉ QuantumZipper.H, ψ w ∉ QuantumZipper.H \ fillH K
  near : ∃ M : ℝ, ∀ w ∈ Hbar, ‖ψ w - w‖ ≤ M

theorem Outer.far {ψ : ℂ → ℂ} {K : Set ℂ} (h : Outer ψ K) :
    Tendsto (fun z => ‖ψ z‖) (Bornology.cobounded ℂ ⊓ 𝓟 Hbar) atTop := by
  obtain ⟨M, hM⟩ := h.near
  have h1 : Tendsto (fun z : ℂ => ‖z‖ - M) (Bornology.cobounded ℂ ⊓ 𝓟 Hbar) atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_norm_cobounded_atTop.mono_left inf_le_left)
  refine tendsto_atTop_mono' _ ?_ h1
  filter_upwards [mem_inf_of_right (mem_principal_self Hbar)] with z hz
  have h2 := norm_sub_norm_le z (ψ z)
  rw [norm_sub_rev] at h2
  linarith [hM z hz]

/-- The boundary line of the outer domain. -/
theorem outer_banked {ψ : ℂ → ℂ} {e : Side} {Γ Δ : ℝ≥0 → ℂ} {s₀ t₀ : ℝ≥0} {xa xb : ℝ}
    (h : Outer ψ (Γ '' Icc 0 s₀ ∪ Δ '' Icc 0 t₀)) (hx : 0 < e.sign * (xb - xa)) (hΓ0 : Γ 0 = xa)
    (hΔ0 : Δ 0 = xb) (hΓc : ContinuousOn Γ (Icc 0 s₀)) (hΔc : ContinuousOn Δ (Icc 0 t₀))
    (hΓi : InjOn Γ (Icc 0 s₀)) (hΔi : InjOn Δ (Icc 0 t₀)) (hΓu : ∀ s ∈ Ioc 0 s₀, 0 < (Γ s).im)
    (hΔu : ∀ t ∈ Ioc 0 t₀, 0 < (Δ t).im) (hm : Γ s₀ = Δ t₀)
    (hf : ∀ s ≤ s₀, ∀ t ≤ t₀, Γ s = Δ t → s = s₀ ∧ t = t₀) :
    Banked ψ (glue (back Δ t₀ xb e.sign) (back Γ s₀ xa (-e.sign))) := by
  have he : e.sign ≠ 0 := by cases e <;> simp [Side.sign]
  have hee : e.sign * e.sign = 1 := by cases e <;> simp [Side.sign]
  have hR := ray_back he hΔ0 hΔc hΔi hΔu
  have hL := ray_back (neg_ne_zero.2 he) hΓ0 hΓc hΓi hΓu
  have h0 : back Δ t₀ xb e.sign 0 = back Γ s₀ xa (-e.sign) 0 := by rw [back_zero, back_zero, hm]
  have hΓb : ∀ s ∈ Icc 0 s₀, 0 ≤ (Γ s).im := fun s hs => by
    rcases eq_or_lt_of_le hs.1 with h1 | h1
    · rw [← h1, hΓ0]; simp
    · exact (hΓu s ⟨h1, hs.2⟩).le
  have hΔb : ∀ s ∈ Icc 0 t₀, 0 ≤ (Δ s).im := fun s hs => by
    rcases eq_or_lt_of_le hs.1 with h1 | h1
    · rw [← h1, hΔ0]; simp
    · exact (hΔu s ⟨h1, hs.2⟩).le
  have hreal : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → back Δ t₀ xb e.sign s = back Γ s₀ xa (-e.sign) t →
      s = 0 ∧ t = 0 := by
    intro s t hs ht hst
    rcases le_or_gt s t₀ with h1 | h1 <;> rcases le_or_gt t s₀ with h2 | h2
    · rw [back_le h1, back_le h2] at hst
      have h3 := hf _ (by rw [Real.toNNReal_le_iff_le_coe]; linarith) _
        (by rw [Real.toNNReal_le_iff_le_coe]; linarith) hst.symm
      have h4 : (s₀ : ℝ) - t = s₀ := by
        have := congrArg NNReal.toReal h3.1
        rwa [Real.coe_toNNReal _ (by linarith)] at this
      have h5 : (t₀ : ℝ) - s = t₀ := by
        have := congrArg NNReal.toReal h3.2
        rwa [Real.coe_toNNReal _ (by linarith)] at this
      constructor <;> linarith
    · rw [back_ge hΓ0 h2.le, back_le h1] at hst
      have h3 : (Δ ((t₀ : ℝ) - s).toNNReal).im = 0 := by rw [hst, Complex.ofReal_im]
      rcases h1.eq_or_lt with h4 | h4
      · rw [h4, sub_self, Real.toNNReal_zero, hΔ0] at hst
        have h5 := Complex.ofReal_injective hst
        have h6 : e.sign * (xb - xa) = -(e.sign * e.sign) * (t - s₀) := by rw [h5]; ring
        rw [h6, hee] at hx
        linarith
      · exact absurd h3 (hΔu _ ⟨Real.toNNReal_pos.2 (by linarith), by
          rw [Real.toNNReal_le_iff_le_coe]; linarith⟩).ne'
    · rw [back_ge hΔ0 h1.le, back_le h2] at hst
      have h3 : (Γ ((s₀ : ℝ) - t).toNNReal).im = 0 := by rw [← hst, Complex.ofReal_im]
      rcases h2.eq_or_lt with h4 | h4
      · rw [h4, sub_self, Real.toNNReal_zero, hΓ0] at hst
        have h5 := Complex.ofReal_injective hst
        have h6 : e.sign * (xb - xa) = -(e.sign * e.sign) * (s - t₀) := by rw [← h5]; ring
        rw [h6, hee] at hx
        linarith
      · exact absurd h3 (hΓu _ ⟨Real.toNNReal_pos.2 (by linarith), by
          rw [Real.toNNReal_le_iff_le_coe]; linarith⟩).ne'
    · rw [back_ge hΔ0 h1.le, back_ge hΓ0 h2.le] at hst
      have h5 := Complex.ofReal_injective hst
      have h6 : e.sign * (xb - xa) = -(e.sign * e.sign) * (s - t₀ + (t - s₀)) := by
        have : xb - xa = -e.sign * (t - s₀) - e.sign * (s - t₀) := by linarith
        rw [this]; ring
      rw [h6, hee] at hx
      linarith
  obtain ⟨g1, g2, g3⟩ := glue_line hR hL h0 hreal
  set K := Γ '' Icc 0 s₀ ∪ Δ '' Icc 0 t₀ with hKdef
  have hKc : IsClosed K := (isCompact_Icc.image_of_continuousOn hΓc).isClosed.union
    (isCompact_Icc.image_of_continuousOn hΔc).isClosed
  have hKH : ∀ z ∈ K, z ∉ QuantumZipper.H \ fillH K := fun z hz hn =>
    hn.2 ⟨hn.1, Or.inl (subset_closure hz)⟩
  have hΓr : ∀ s ∈ Icc 0 s₀, Γ s ∈ range (glue (back Δ t₀ xb e.sign) (back Γ s₀ xa (-e.sign))) :=
    fun s hs => ⟨-(s₀ - s), by
      rw [glue_neg (by have : (s : ℝ) ≤ s₀ := hs.2; linarith), neg_neg, back_time]⟩
  have hΔr : ∀ s ∈ Icc 0 t₀, Δ s ∈ range (glue (back Δ t₀ xb e.sign) (back Γ s₀ xa (-e.sign))) :=
    fun s hs => ⟨t₀ - s, by
      rw [glue_nonneg h0 (by have : (s : ℝ) ≤ t₀ := hs.2; linarith), back_time]⟩
  refine ⟨h.cont, h.hol, h.bij.injOn, h.far, g1, g2, g3, ?_, ?_⟩
  · rintro z hz ⟨t, ht⟩
    have hD := h.bij.mapsTo hz
    have hreal' : ∀ {r : ℝ}, ψ z = (r : ℂ) → False := fun hr => by
      have : (0 : ℝ) < (ψ z).im := hD.1
      rw [hr, Complex.ofReal_im] at this
      exact lt_irrefl _ this
    rcases le_or_gt t 0 with h1 | h1
    · rw [glue_neg h1] at ht
      rcases le_or_gt (-t) s₀ with h2 | h2
      · rw [back_le h2] at ht
        exact hKH _ (Or.inl ⟨_, ⟨bot_le, by rw [Real.toNNReal_le_iff_le_coe]; linarith⟩, ht⟩) hD
      · rw [back_ge hΓ0 h2.le] at ht; exact hreal' ht.symm
    · rw [glue_pos h1] at ht
      rcases le_or_gt t t₀ with h2 | h2
      · rw [back_le h2] at ht
        exact hKH _ (Or.inr ⟨_, ⟨bot_le, by rw [Real.toNNReal_le_iff_le_coe]; linarith⟩, ht⟩) hD
      · rw [back_ge hΔ0 h2.le] at ht; exact hreal' ht.symm
  · intro x
    have hxn : (x : ℂ) ∉ QuantumZipper.H := fun hh => by
      have : (0 : ℝ) < ((x : ℂ)).im := hh
      simp at this
    have hcl : ψ x ∈ closure (QuantumZipper.H \ fillH K) := by
      have h1 := h.bij.mapsTo.closure_of_continuousOn (by rw [closure_upper]; exact h.cont)
      exact h1 (by rw [closure_upper]; exact real_mem_Hbar x)
    have hsum : (0 : ℝ) ≤ (s₀ : ℝ) + t₀ := add_nonneg s₀.2 t₀.2
    have hj := boundary_cases hKc hsum (ζ := joinPath Γ s₀ Δ t₀) (continuousOn_joinPath hΓc hΔc hm)
      (mapsTo_joinPath (fun s hs => hΓb s hs) (fun s hs => hΔb s hs)) (image_joinPath hm)
      (x := xa) (y := xb) (by rw [joinPath_zero, hΓ0])
      (by rw [joinPath_end hm, hΔ0]) hcl (h.off _ hxn)
    rcases hj with (⟨s, hs, hs'⟩ | ⟨s, hs, hs'⟩) | ⟨h1, h2⟩
    · rw [← hs']; exact hΓr s hs
    · rw [← hs']; exact hΔr s hs
    · have hz : ψ x = ((ψ x).re : ℂ) := Complex.ext rfl (by simp [h1])
      set r := (ψ x).re with hr
      rw [hz]
      by_cases h3 : 0 < e.sign * (r - xb)
      · refine ⟨t₀ + e.sign * (r - xb), ?_⟩
        rw [glue_pos (by linarith [t₀.2]), back_ge hΔ0 (by linarith), add_sub_cancel_left,
          ← mul_assoc, hee, one_mul, add_sub_cancel]
      · have h4 : 0 < -e.sign * (r - xa) := by
          rw [mem_uIcc, not_or, not_and_or, not_and_or] at h2
          cases e <;> simp [Side.sign] at hx h3 h2 ⊢
          · rcases h2.2 with h5 | h5 <;> linarith
          · rcases h2.1 with h5 | h5 <;> linarith
        refine ⟨-(s₀ + -e.sign * (r - xa)), ?_⟩
        rw [glue_neg (by linarith [s₀.2]), neg_neg, back_ge hΓ0 (by linarith), add_sub_cancel_left,
          ← mul_assoc, neg_mul_neg, hee, one_mul, add_sub_cancel]

end IGBlueprint.Lib.N27_4Fin
