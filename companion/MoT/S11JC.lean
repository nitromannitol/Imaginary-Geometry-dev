import MoT.S11JB
import MoT.S11JDef

/-! # 11-J, the boundary correspondence of the left chart

`corr_left`: the extension `G` maps `(-∞,0)` onto itself and `[0,∞)` onto the chord, `G(u(t)) = η(t)`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Bornology Metric QuantumZipper QuantumZipper.CA QuantumZipper.CA.Uniformizer
open scoped NNReal

namespace MoT.S11J

variable {η : ℝ → ℂ}

theorem neBot_real (x : ℝ) : (𝓝[H] (x : ℂ)).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.1 (by rw [Car.closure_H_eq_Hbar]; exact Car.ofReal_mem_Hbar x)

/-- A continuous injective map of `[0,∞)` into the plane which tends to `∞` is a closed embedding. -/
theorem closedEmb {f : ℝ≥0 → ℂ} (hc : Continuous f) (hi : Function.Injective f) (hinf : Tendsto (fun x => ‖f x‖) atTop atTop) :
    IsClosedEmbedding f := by
  have hp : IsProperMap f := by
    rw [isProperMap_iff_tendsto_cocompact]
    refine ⟨hc, ?_⟩
    rw [← Metric.cobounded_eq_cocompact (α := ℂ), ← tendsto_norm_atTop_iff_cobounded]
    rwa [cocompact_eq_atTop]
  exact IsClosedEmbedding.of_continuous_injective_isClosedMap hc hi hp.isClosedMap

/-- Two rays, one inside the other, with the same beginning: the change of parameter. -/
theorem exists_param {f g : ℝ≥0 → ℂ} (hf : Continuous f) (hfi : Function.Injective f) (hfinf : Tendsto (fun x => ‖f x‖) atTop atTop)
    (hg : Continuous g) (hgi : Function.Injective g) (hginf : Tendsto (fun x => ‖g x‖) atTop atTop) (h0 : g 0 = f 0)
    (hsub : range g ⊆ range f) : ∃ e : ℝ≥0 ≃o ℝ≥0, ∀ t, g (e t) = f t := by
  have hE := closedEmb hf hfi hfinf
  choose τ hτ using fun x => hsub (mem_range_self x)
  have hτc : Continuous τ := by
    rw [hE.isInducing.continuous_iff]
    exact hg.congr fun x => (hτ x).symm
  have hτi : Function.Injective τ := fun a b h => hgi (by rw [← hτ a, ← hτ b, h])
  have hτ0 : τ 0 = 0 := hfi (by rw [hτ, h0])
  have hmono : StrictMono τ := by
    rcases hτc.strictMono_of_inj hτi with h | h
    · exact h
    · have := h (zero_lt_one : (0 : ℝ≥0) < 1)
      rw [hτ0] at this; exact absurd this not_lt_zero
  have hub : ∀ y, ∃ x, y ≤ τ x := by
    intro y
    by_contra hcon
    push Not at hcon
    obtain ⟨C, hC⟩ := (isCompact_Icc.image hf).isBounded.exists_norm_le (s := f '' Icc 0 y)
    obtain ⟨x, hx⟩ := (hginf.eventually_gt_atTop C).exists
    have := hC _ ⟨τ x, ⟨zero_le, (hcon x).le⟩, hτ x⟩
    linarith
  have hsurj : Function.Surjective τ := fun y => by
    obtain ⟨x, hx⟩ := hub y
    exact mem_range_of_exists_le_of_exists_ge hτc ⟨0, by rw [hτ0]; exact zero_le⟩ ⟨x, hx⟩
  refine ⟨(hmono.orderIsoOfSurjective τ hsurj).symm, fun t => ?_⟩
  rw [← hτ]
  exact congrArg f ((hmono.orderIsoOfSurjective τ hsurj).apply_symm_apply t)

theorem corr_left (hη : IsSimpleChord η) {p : ℝ} (hp : 0 < p) {F : ℂ → ℂ}
    (hF : Chart (leftComponent η) (-1) (-p) F) :
    ∃ G : ℂ → ℂ, EqOn G F H ∧ ContinuousOn G Hbar ∧ InjOn G Hbar ∧ G 0 = 0 ∧ G (-1) = -p ∧
      (fun x : ℝ => G x) '' Iio 0 = (fun x : ℝ => (x : ℂ)) '' Iio 0 ∧
      ∃ u : ℝ → ℝ, ContinuousOn u (Ici 0) ∧ StrictMonoOn u (Ici 0) ∧ u 0 = 0 ∧ Tendsto u atTop atTop ∧
        ∀ t, 0 ≤ t → G (u t) = η t := by
  obtain ⟨G, hGF, hGc, hGi, hGr⟩ := ext_exists hη hF.diff hF.bij hF.infty
  have hxb : ∀ x : ℝ, (x : ℂ) ∈ Hbar := Car.ofReal_mem_Hbar
  have hlim : ∀ x : ℝ, Tendsto F (𝓝[H] (x : ℂ)) (𝓝 (G x)) := fun x =>
    Car.tendsto_nhdsWithin_H_of_extension hGF hGc (hxb x)
  have hG0 : G 0 = 0 := by
    have := neBot_real 0
    have h1 := hlim 0
    rw [Complex.ofReal_zero] at this h1
    exact tendsto_nhds_unique h1 hF.zero
  have hG1 : G (-1) = -p := by
    have := neBot_real (-1)
    have h1 := tendsto_nhds_unique (hlim (-1)) hF.unit
    simpa using h1
  set g : ℝ → ℂ := fun x => G x with hg
  have hgc : Continuous g := 
    hGc.comp_continuous Complex.continuous_ofReal hxb
  have hgi : Function.Injective g := fun a b h => by exact_mod_cast hGi (hxb a) (hxb b) h
  have hg0 : g 0 = 0 := by simp [hg, hG0]
  -- `G → ∞` at the real `∞`
  have hginf : Tendsto (fun x => ‖g x‖) (cobounded ℝ) atTop := by
    rw [Filter.tendsto_atTop]
    intro C
    have h1 : ∀ᶠ z in cobounded ℂ ⊓ 𝓟 H, C ≤ ‖F z‖ :=
      (tendsto_norm_atTop_iff_cobounded.2 hF.infty).eventually_ge_atTop C
    rw [eventually_inf_principal, ← comap_norm_atTop, eventually_comap] at h1
    obtain ⟨M, hM⟩ := eventually_atTop.1 h1
    have h2 : ∀ᶠ x : ℝ in cobounded ℝ, M + 1 ≤ ‖x‖ := tendsto_norm_cobounded_atTop.eventually_ge_atTop _
    filter_upwards [h2] with x hx
    have := neBot_real x
    refine ge_of_tendsto (hlim x).norm ?_
    have h3 : ∀ᶠ z : ℂ in 𝓝 (x : ℂ), M < ‖z‖ :=
      continuous_norm.continuousAt.eventually_const_lt (by
        show M < ‖(x : ℂ)‖
        rw [Complex.norm_real]; linarith)
    filter_upwards [nhdsWithin_le_nhds h3, self_mem_nhdsWithin] with z hz hzH
    exact hM _ hz.le z rfl hzH
  -- the two closed sets
  set N : Set ℂ := {z | z.im = 0 ∧ z.re ≤ 0} with hN
  have hNc : IsClosed N := (isClosed_eq Complex.continuous_im continuous_const).inter
    (isClosed_le Complex.continuous_re continuous_const)
  have hCc := isClosed_chord hη
  have hNC : ∀ z, z ∈ N → z ∈ chordSet η → z = 0 := fun z h1 h2 => eq_zero_of_mem_chordSet_of_im_nonpos hη h2 h1.1.le
  have hcov : ∀ x, g x ∈ N ∨ g x ∈ chordSet η := fun x => (hGr x).imp
    (fun ⟨y, hy, h⟩ => by rw [show g x = y from h]; exact ⟨by simp, by simpa using hy⟩) id
  have hsplit : ∀ S : Set ℝ, IsPreconnected S → (0 : ℝ) ∉ S → g '' S ⊆ N ∨ g '' S ⊆ chordSet η := by
    intro S hS h0
    refine isPreconnected_iff_subset_of_disjoint_closed.1 (hS.image g hgc.continuousOn) N _ hNc hCc ?_ ?_
    · rintro _ ⟨x, -, rfl⟩; exact hcov x
    · refine eq_empty_of_forall_notMem ?_
      rintro _ ⟨⟨x, hx, rfl⟩, h1, h2⟩
      exact h0 ((hgi ((hNC _ h1 h2).trans hg0.symm)) ▸ hx)
  have hneg : g '' Iio 0 ⊆ N := by
    refine (hsplit _ isPreconnected_Iio (by simp)).resolve_right fun h => ?_
    have h1 := h ⟨-1, by norm_num, rfl⟩
    have h2 : g (-1) = -p := by simp [hg, hG1]
    have h3 := hNC (g (-1)) (by rw [h2]; exact ⟨by simp, by simpa using hp.le⟩) h1
    rw [h2, neg_eq_zero] at h3
    exact hp.ne' (by exact_mod_cast h3)
  have hreal : ∀ z ∈ N, z = ((z.re : ℝ) : ℂ) := fun z hz => Complex.ext (by simp) (by simp [hz.1])
  have hpos : g '' Ioi 0 ⊆ chordSet η := by
    refine (hsplit _ isPreconnected_Ioi (by simp)).resolve_left fun h => ?_
    have hall : ∀ x, g x ∈ N := fun x => by
      rcases lt_trichotomy x 0 with h1 | rfl | h1
      · exact hneg ⟨x, h1, rfl⟩
      · rw [hg0]; exact ⟨rfl, le_rfl⟩
      · exact h ⟨x, h1, rfl⟩
    have hbc : Continuous fun x => (g x).re := Complex.continuous_re.comp hgc
    have hbi : Function.Injective fun x => (g x).re := fun a b h => hgi (by
      rw [hreal _ (hall a), hreal _ (hall b)]; exact congrArg _ h)
    have hb0 : (g 0).re = 0 := by rw [hg0]; rfl
    have hb1 : (g (-1)).re < (g 0).re := by rw [hb0]; simp [hg, hG1, hp]
    rcases hbc.strictMono_of_inj hbi with h1 | h1
    · have := h1 (zero_lt_one : (0 : ℝ) < 1)
      have h2 := (hall 1).2
      simp only at this; linarith
    · have := h1 (show (-1 : ℝ) < 0 by norm_num)
      simp only at this; linarith
  refine ⟨G, hGF, hGc, hGi, hG0, hG1, ?_, ?_⟩
  · -- the negative ray
    have hne : ∀ x < 0, (g x).re < 0 := fun x hx => by
      have h1 := hneg ⟨x, hx, rfl⟩
      refine lt_of_le_of_ne h1.2 fun h2 => hx.ne (hgi ?_)
      rw [hreal _ h1, h2, hg0]; simp
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨(g x).re, hne x hx, (hreal _ (hneg ⟨x, hx, rfl⟩)).symm⟩
    · rintro _ ⟨y, hy, rfl⟩
      have hy' : y < 0 := hy
      have h1 : ∀ᶠ x : ℝ in atBot, |y| ≤ ‖g x‖ :=
        (hginf.mono_left (by rw [IsOrderBornology.cobounded_eq]; exact le_sup_left)).eventually_ge_atTop _
      obtain ⟨x, hx, hx0⟩ := (h1.and (eventually_lt_atBot 0)).exists
      have h2 := hreal _ (hneg ⟨x, hx0, rfl⟩)
      rw [h2, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (hne x hx0), abs_of_neg hy'] at hx
      have hbc : ContinuousOn (fun x => (g x).re) (Icc x 0) := (Complex.continuous_re.comp hgc).continuousOn
      obtain ⟨v, hv, hvy⟩ := intermediate_value_Icc hx0.le hbc (show y ∈ Icc (g x).re (g 0).re by
        rw [hg0]; exact ⟨by linarith, hy'.le⟩)
      have hv0 : v < 0 := lt_of_le_of_ne hv.2 fun h => by
        rw [h] at hvy; simp [hg0] at hvy; linarith
      refine ⟨v, hv0, ?_⟩
      have := hreal _ (hneg ⟨v, hv0, rfl⟩)
      rw [show (g v).re = y from hvy] at this
      exact this
  · -- the curve
    have hηc : Continuous fun t : ℝ≥0 => η t := hη.2.1.comp_continuous NNReal.continuous_coe fun t => t.2
    have hηi : Function.Injective fun t : ℝ≥0 => η t := fun a b h => NNReal.coe_injective (hη.2.2.1 a.2 b.2 h)
    have hηinf : Tendsto (fun t : ℝ≥0 => ‖η t‖) atTop atTop := hη.2.2.2.2.comp (NNReal.tendsto_coe_atTop.2 tendsto_id)
    have hsub : range (fun t : ℝ≥0 => g t) ⊆ range fun t : ℝ≥0 => η t := by
      rintro _ ⟨x, rfl⟩
      have h1 : g x ∈ chordSet η := by
        rcases (show 0 ≤ x from zero_le).eq_or_lt with rfl | h1
        · simp only [NNReal.coe_zero, hg0]; exact ⟨0, mem_Ici.2 le_rfl, hη.1⟩
        · exact hpos ⟨x, by exact_mod_cast h1, rfl⟩
      obtain ⟨t, ht, h2⟩ := h1
      exact ⟨⟨t, ht⟩, h2⟩
    obtain ⟨e, he⟩ := exists_param hηc hηi hηinf (hgc.comp NNReal.continuous_coe) (hgi.comp NNReal.coe_injective)
      ((hginf.mono_left (by rw [IsOrderBornology.cobounded_eq]; exact le_sup_right)).comp (NNReal.tendsto_coe_atTop.2 tendsto_id))
      (by simp [hg0, hη.1]) hsub
    refine ⟨fun t => (e t.toNNReal : ℝ), ?_, ?_, ?_, ?_, ?_⟩
    · exact (NNReal.continuous_coe.comp (e.continuous.comp continuous_real_toNNReal)).continuousOn
    · intro a ha b hb hab
      exact NNReal.coe_lt_coe.2 (e.strictMono ((Real.toNNReal_lt_toNNReal_iff_of_nonneg ha).2 hab))
    · have h0 : e 0 = 0 := e.map_bot
      simp [h0]
    · exact NNReal.tendsto_coe_atTop.2 (e.tendsto_atTop.comp tendsto_real_toNNReal_atTop)
    · intro t ht
      have := he t.toNNReal
      simp only [Function.comp_apply] at this
      rw [Real.coe_toNNReal t ht] at this
      exact this

end MoT.S11J
