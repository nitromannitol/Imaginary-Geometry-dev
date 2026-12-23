import IGBlueprint.Lib.N15_1Pocket
import IGBlueprint.Lib.N15_7FinGap
import IGBlueprint.Lib.N6_6

/-!
# Node 17.1: the component chart of IG I and the chart of a chamber

`chart_scale`: the inverse of a component chart of IG I, Theorem 1.4, is the chart of the chamber read
from its exit, up to a dilation.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal
open QuantumZipper.CA (realMobius exists_realMobius_of_bijOn_H realMobius_mem_H univalentOPH
  univalentOPH_apply_symm_apply univalentOPH_symm_apply_apply differentiableOn_univalentOPH_symm)

namespace IGBlueprint.Lib.N17_1Fin

local notation "QH" => QuantumZipper.H

open IGBlueprint IGBlueprint.Lib InteractingSLE InteractingSLE.Theorem14

/-- Two maps of `ℍ` onto one region differ by a real Möbius map. -/
theorem exists_mobius {f : SphereMap} {V : Set ℂ} {x y : Sph} (hf : StripChart f (pt '' V) x y)
    {g : ℂ → ℂ} (hgd : DifferentiableOn ℂ g QH) (hgb : BijOn g QH V) :
    ∃ a b c d : ℝ, 0 < a * d - b * c ∧ ∀ z ∈ QH, pt (g z) = f (pt (realMobius a b c d z)) := by
  obtain ⟨⟨⟨⟨-, -, hfb, -, hfd⟩, hfc⟩, -, -⟩, hinj⟩ := hf
  have hHo : IsOpen QH := isOpen_lt continuous_const Complex.continuous_im
  have hm : ∀ {z : ℂ}, z ∈ QH → pt z ∈ half := fun hz => ⟨_, hz, rfl⟩
  have hval : ∀ z ∈ QH, ∃ w ∈ V, f (pt z) = pt w := fun z hz => by
    obtain ⟨w, hw, e⟩ := hfb.mapsTo (hm hz); exact ⟨w, hw, e.symm⟩
  have hlc : ∀ z ∈ QH, f (pt z) = pt (localCoord f z) ∧ localCoord f z ∈ V := fun z hz => by
    obtain ⟨w, hw, e⟩ := hval z hz
    have : localCoord f z = w := by simp only [localCoord, Function.comp_apply, e]; rfl
    rw [this]; exact ⟨e, hw⟩
  have hd : DifferentiableOn ℂ (localCoord f) QH := fun z hz =>
    (hfd z (hm hz) (by rw [(hlc z hz).1]; exact OnePoint.coe_ne_infty _)).differentiableWithinAt
  have hi : InjOn (localCoord f) QH := fun z hz w hw he => by
    have : f (pt z) = f (pt w) := by rw [(hlc z hz).1, (hlc w hw).1, he]
    exact OnePoint.coe_injective (hfb.injOn (hm hz) (hm hw) this)
  have hs : localCoord f '' QH = V := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩; exact (hlc z hz).2
    · intro hw
      obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := hfb.surjOn (mem_image_of_mem pt hw)
      exact ⟨z, hz, OnePoint.coe_injective ((hlc z hz).1.symm.trans e)⟩
  set e := univalentOPH hHo hd hi
  have hmem : ∀ z ∈ QH, g z ∈ localCoord f '' QH := fun z hz => hs.symm ▸ hgb.mapsTo hz
  have hh : ∀ z ∈ QH, localCoord f (e.symm (g z)) = g z := fun z hz =>
    univalentOPH_apply_symm_apply hHo hd hi (hmem z hz)
  have hhH : ∀ z ∈ QH, e.symm (g z) ∈ QH := fun z hz =>
    (univalentOPH hHo hd hi).map_target (hmem z hz)
  have hhd : DifferentiableOn ℂ (fun z => e.symm (g z)) QH :=
    (differentiableOn_univalentOPH_symm hHo hd hi).comp hgd fun z hz => hmem z hz
  have hbij : BijOn (fun z => e.symm (g z)) QH QH := by
    refine ⟨fun z hz => hhH z hz, fun z hz w hw he => ?_, fun w hw => ?_⟩
    · exact hgb.injOn hz hw (by rw [← hh z hz, ← hh w hw]; exact congrArg _ he)
    · obtain ⟨z, hz, h⟩ := hgb.surjOn (hlc w hw).2
      refine ⟨z, hz, ?_⟩
      show e.symm (g z) = w
      rw [h]; exact univalentOPH_symm_apply_apply hHo hd hi hw
  obtain ⟨a, b, c, d, hdet, hM⟩ := exists_realMobius_of_bijOn_H hhd hbij
  refine ⟨a, b, c, d, hdet, fun z hz => ?_⟩
  rw [← hM hz, (hlc _ (hhH z hz)).1, hh z hz]

/-- The boundary values of the inverse chart. -/
theorem mobius_value {f : SphereMap} (hfc : ContinuousOn f (closure half)) {g : ℂ → ℂ} {a b c d : ℝ}
    (hdet : 0 < a * d - b * c) (hg : ∀ z ∈ QH, pt (g z) = f (pt (realMobius a b c d z))) {t : ℝ}
    (hden : c * t + d ≠ 0) {p : ℂ} (hp : Tendsto g (𝓝[QH] (t : ℂ)) (𝓝 p)) :
    pt p = f (realPt ((a * t + b) / (c * t + d))) := by
  have := N6_6.neBot_real t
  have hL : ∀ᶠ z in 𝓝[QH] (t : ℂ), z ∈ QH := self_mem_nhdsWithin
  have hM : Tendsto (realMobius a b c d) (𝓝[QH] (t : ℂ)) (𝓝 (((a * t + b) / (c * t + d) : ℝ) : ℂ)) := by
    rw [← N6_6.realMobius_ofReal]
    exact (N6_6.continuousAt_realMobius hden).tendsto.mono_left nhdsWithin_le_nhds
  have h1 := N6_6.tendsto_chart hfc hM (hL.mono fun z hz => realMobius_mem_H hdet hz)
  refine tendsto_nhds_unique (((OnePoint.continuous_coe.tendsto p).comp hp).congr' ?_) h1
  filter_upwards [hL] with z hz
  exact hg z hz

/-- A real Möbius map with a pole at `0` tends to `∞` there. -/
theorem mobius_pole {f : SphereMap} (hfc : ContinuousOn f (closure half)) {g : ℂ → ℂ} {a b c : ℝ}
    (hdet : 0 < a * 0 - b * c) (hg : ∀ z ∈ QH, pt (g z) = f (pt (realMobius a b c 0 z)))
    {p : ℂ} (hp : Tendsto g (𝓝[QH] (0 : ℂ)) (𝓝 p)) : pt p = f pole := by
  have := N6_6.neBot_real 0
  rw [Complex.ofReal_zero] at this
  have hL : ∀ᶠ z in 𝓝[QH] (0 : ℂ), z ∈ QH := self_mem_nhdsWithin
  have hb : b ≠ 0 := by rintro rfl; simp at hdet
  have hc : c ≠ 0 := by rintro rfl; simp at hdet
  have hM : Tendsto (fun z => pt (realMobius a b c 0 z)) (𝓝[QH] (0 : ℂ)) (𝓝 pole) := by
    have h0 : Tendsto (fun z : ℂ => ((c : ℂ) * z) / ((a : ℂ) * z + b)) (𝓝[QH] 0) (𝓝 0) := by
      have h2 : ContinuousAt (fun z : ℂ => ((c : ℂ) * z) / ((a : ℂ) * z + b)) 0 :=
        ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa using hb)
      have h3 := h2.tendsto
      simp only [mul_zero, zero_div] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    have hne : ∀ᶠ z in 𝓝[QH] (0 : ℂ), ((c : ℂ) * z) / ((a : ℂ) * z + b) ≠ 0 := by
      have h4 : ∀ᶠ z in 𝓝[QH] (0 : ℂ), (a : ℂ) * z + b ≠ 0 := by
        have h5 : ContinuousAt (fun z : ℂ => (a : ℂ) * z + b) 0 := by fun_prop
        exact (h5.eventually_ne (by simpa using hb)).filter_mono nhdsWithin_le_nhds
      filter_upwards [hL, h4] with z hz h4
      exact div_ne_zero (mul_ne_zero (by exact_mod_cast hc) fun h => by
        rw [h] at hz; exact lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from hz)) h4
    have h6 : Tendsto (fun z : ℂ => (((c : ℂ) * z) / ((a : ℂ) * z + b))⁻¹) (𝓝[QH] 0)
        (Bornology.cobounded ℂ) :=
      (Filter.tendsto_inv₀_nhdsNE_zero).comp (tendsto_nhdsWithin_iff.2 ⟨h0, hne⟩)
    rw [Metric.cobounded_eq_cocompact, ← coclosedCompact_eq_cocompact] at h6
    refine (OnePoint.tendsto_coe_infty.comp h6).congr fun z => ?_
    show pt ((((c : ℂ) * z) / ((a : ℂ) * z + b))⁻¹) = pt _
    rw [inv_div]
    simp [realMobius]
  have h1 : Tendsto (fun z => f (pt (realMobius a b c 0 z))) (𝓝[QH] (0 : ℂ)) (𝓝 (f pole)) :=
    (hfc pole N17_2Chart.pole_mem).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hM, hL.mono fun z hz => subset_closure ⟨_, realMobius_mem_H hdet hz, rfl⟩⟩)
  refine tendsto_nhds_unique (((OnePoint.continuous_coe.tendsto p).comp hp).congr' ?_) h1
  filter_upwards [hL] with z hz
  exact hg z hz

/-- **The component chart is the chart of the chamber up to a dilation.** -/
theorem chart_scale {R L V : Set ℂ} {f : SphereMap} {x y : Sph} (hf : StripChart f (pt '' V) x y)
    (hV : IsOpen V) (hR : IsClosed R) (hL : IsClosed L) (hVR : ∀ z ∈ V, z ∉ R)
    (hcom : ∀ z, z ∈ insert pole (pt '' R) → z ∈ insert pole (pt '' L) → z ∈ frontier (pt '' V) → z = x ∨ z = y) {ch : InteractingSLE.Chart}
    (hc : IsComponentChart R L V ch) {p₀ : ℂ} (h0 : Tendsto ch.2.1 (𝓝[QH] 0) (𝓝 p₀)) (hp₀ : pt p₀ = x) :
    ∃ β : ℝ, 0 < β ∧ ∀ z ∈ QH, pt (ch.2.1 z) = f (pt (β * z)) := by
  have hgd := GW3Word.differentiableOn_inv_of_isComponentChart hc hV
  obtain ⟨-, hmF, hmI, hinv, hlim, -, -⟩ := hc
  have hgb : BijOn ch.2.1 QH V := hinv.symm.bijOn hmI hmF
  obtain ⟨a, b, c, d, hdet, hg⟩ := exists_mobius hf hgd hgb
  have hfc : ContinuousOn f (closure half) := hf.1.1.2
  have hf0 : f (pt 0) = x := hf.1.2.1
  have hf1 : f pole = y := hf.1.2.2
  have hinj := hf.2
  have hz : ∀ t : ℝ, realPt t ∈ closure half := N9_8.realPt_mem_closure_half
  have hr0 : pt 0 = realPt 0 := by simp [realPt]
  have h00 : pt 0 ∈ closure half := by rw [hr0]; exact hz 0
  have hd : d ≠ 0 := by
    rintro rfl
    have h1 := mobius_pole hfc hdet hg h0
    rw [hp₀, ← hf0] at h1
    exact OnePoint.coe_ne_infty _ (hinj h00 N17_2Chart.pole_mem h1)
  have hv : ∀ {t : ℝ}, c * t + d ≠ 0 → ∀ {p : ℂ}, Tendsto ch.2.1 (𝓝[QH] (t : ℂ)) (𝓝 p) →
      pt p = f (realPt ((a * t + b) / (c * t + d))) := fun h _ hp => mobius_value hfc hdet hg h hp
  have hb : b = 0 := by
    have h1 := hv (t := 0) (by simpa using hd) (by simpa using h0)
    rw [hp₀, ← hf0, hr0] at h1
    have h2 := N9_8.realPt_injective (hinj (hz _) (hz _) h1)
    simp only [mul_zero, zero_add] at h2
    exact (div_eq_zero_iff.1 h2.symm).resolve_right hd
  subst hb
  have ha : a ≠ 0 := by rintro rfl; simp at hdet
  have hc0 : c = 0 := by
    by_contra hc0
    set α := a / c with hα
    have hα0 : α ≠ 0 := div_ne_zero ha hc0
    -- the limit value at `∞`
    have hlimf : ∀ l : Filter ℝ, Tendsto (fun y : ℝ => y⁻¹) l (𝓝 0) → (∀ᶠ y in l, y ≠ 0) →
        Tendsto (fun t : ℝ => f (realPt ((a * t + 0) / (c * t + d)))) l (𝓝 (f (realPt α))) := by
      intro l hl hl0
      have hr := N15_1.tendsto_mobius_real (m1 := a) (m2 := 0) (m4 := d) hc0 hl hl0
      have hrc : Tendsto (fun t : ℝ => realPt ((a * t + 0) / (c * t + d))) l
          (𝓝[closure half] (realPt α)) :=
        tendsto_nhdsWithin_iff.2 ⟨((OnePoint.continuous_coe.comp Complex.continuous_ofReal).tendsto _).comp hr,
          Eventually.of_forall fun y => hz _⟩
      exact (hfc _ (hz _)).tendsto.comp hrc
    have hnz : ∀ t : ℝ, |d / c| < |t| → c * t + d ≠ 0 := fun t ht h => by
      have : t = -(d / c) := by field_simp; linarith
      rw [this, abs_neg] at ht; exact lt_irrefl _ ht
    have hmemS : ∀ (S : Set ℂ) (_ : IsClosed S) (l : Filter ℝ) [l.NeBot],
        Tendsto (fun y : ℝ => y⁻¹) l (𝓝 0) → (∀ᶠ y in l, |d / c| < |y|) →
        (∀ᶠ t in l, ∀ p, Tendsto ch.2.1 (𝓝[QH] ((t : ℝ) : ℂ)) (𝓝 p) → p ∈ S) →
        f (realPt α) ∈ insert pole (pt '' S) := by
      intro S hS l _ h1 h2 h3
      have hcl : IsClosed (insert pole (pt '' S)) := by
        have h4 := (OnePoint.isOpen_image_coe (s := Sᶜ)).2 hS.isOpen_compl
        have h5 : insert pole (pt '' S) = (pt '' Sᶜ)ᶜ := by
          ext z
          induction z using OnePoint.rec with
          | infty => simp [pole, pt]
          | coe z => simp [pole, pt]
        rw [h5]; exact h4.isClosed_compl
      refine hcl.mem_of_tendsto (hlimf l h1 (h2.mono fun t ht h => ?_)) ?_
      · rw [h, abs_zero] at ht; exact absurd ht (not_lt.2 (abs_nonneg _))
      · filter_upwards [h2, h3] with t h2 h3
        obtain ⟨p, hp, -⟩ := hlim t
        rw [← hv (hnz t h2) hp]
        exact Or.inr ⟨p, h3 p hp, rfl⟩
    have huniq : ∀ {t : ℝ} {p q : ℂ}, Tendsto ch.2.1 (𝓝[QH] (t : ℂ)) (𝓝 p) →
        Tendsto ch.2.1 (𝓝[QH] (t : ℂ)) (𝓝 q) → p = q := fun {t} _ _ h h' => by
      have := N6_6.neBot_real t
      exact tendsto_nhds_unique h h'
    have h1 := hmemS R hR atTop tendsto_inv_atTop_zero
      ((eventually_gt_atTop |d / c|).mono fun t ht => ht.trans_le (le_abs_self t))
      ((eventually_gt_atTop 0).mono fun t ht p hp => by
        obtain ⟨p', hp', h, -⟩ := hlim t
        rw [huniq hp hp']; exact h ht)
    have h2 := hmemS L hL atBot tendsto_inv_atBot_zero
      ((eventually_lt_atBot (-|d / c|)).mono fun t ht => by
        rw [abs_of_neg (by linarith [abs_nonneg (d / c)] : t < 0)]; linarith)
      ((eventually_lt_atBot 0).mono fun t ht p hp => by
        obtain ⟨p', hp', -, h⟩ := hlim t
        rw [huniq hp hp']; exact h ht)
    have h3 : f (realPt α) ∈ frontier (pt '' V) := by
      have h4 := hfc.image_closure (mem_image_of_mem f (hz α))
      rw [hf.1.1.1.2.2.1.image_eq] at h4
      rw [IsOpen.frontier_eq (show IsOpen (pt '' V) from OnePoint.isOpenMap_coe V hV)]
      refine ⟨h4, ?_⟩
      rintro ⟨q, hq, e⟩
      rcases h1 with h | ⟨q', hq', e'⟩
      · exact OnePoint.coe_ne_infty q (e.trans h)
      · exact hVR q hq (OnePoint.coe_injective (e'.trans e.symm) ▸ hq')
    have hnx : f (realPt α) ≠ x := fun h => hα0 (N9_8.realPt_injective
      ((hinj (hz _) h00 (h.trans hf0.symm)).trans hr0))
    have hny : f (realPt α) ≠ y := fun h => OnePoint.coe_ne_infty _
      (hinj (hz _) N17_2Chart.pole_mem (h.trans hf1.symm))
    exact (hcom _ h1 h2 h3).elim hnx hny
  subst hc0
  have had : 0 < a * d := by simpa using hdet
  refine ⟨a / d, div_pos_iff.2 (mul_pos_iff.1 had), fun z hz' => ?_⟩
  rw [hg z hz']
  congr 2
  simp only [realMobius]
  push_cast
  ring

end IGBlueprint.Lib.N17_1Fin
