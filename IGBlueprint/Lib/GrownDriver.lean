import IGBlueprint.Lib.ArcNonconstancy
import IGBlueprint.Lib.N30_1FinKoebeReflect

/-! The corner of the inner edge at which a slit map reads a given point.

`m` is a conformal map of the ring `a < |z| < 1` into a domain `U` which is uniformized by `v` from the disc. The inner
circle goes into a set `Z` outside `U` (the stub with its slit), the outer circle and the rest of `U` into a closed set
`F` away from `Z`. Then every point `v (cis θ)` of `Z` is the value of `m` at an inner point `z₀` at which `v⁻¹ ∘ m`
tends to `cis θ`. -/

open Complex Set Metric Filter
open scoped Real Topology

namespace IGBlueprint.Lib.GrownDriver
open IGBlueprint.Lib.N30_1FinKoebe (Ann)

theorem isOpen_ann (a b : ℝ) : IsOpen (Ann a b) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem exists_corner (a θ : ℝ) (m : ℂ → Sph) (v : SphereMap) (U : Region) (Z F : Set Sph)
    (ha0 : 0 < a) (ha1 : a < 1)
    (hmc : ContinuousOn m {z : ℂ | a ≤ ‖z‖ ∧ ‖z‖ ≤ 1})
    (hmi : InjOn m (Ann a 1)) (hmU : MapsTo m (Ann a 1) U) (hmp : ∀ z ∈ Ann a 1, m z ≠ pole)
    (hmd : DifferentiableOn ℂ (fun z => value (m z)) (Ann a 1))
    (hv : Extended v disc U) (hUZ : Disjoint U Z) (hF : IsClosed F) (hFZ : Disjoint F Z)
    (hin : ∀ z : ℂ, ‖z‖ = a → m z ∈ Z) (hout : ∀ z : ℂ, ‖z‖ = 1 → m z ∈ F)
    (hrest : U \ m '' Ann a 1 ⊆ F) (htip : v (cpt θ) ∈ Z) :
    ∃ z0 : ℂ, ‖z0‖ = a ∧ m z0 = v (cpt θ) ∧
      Tendsto (fun z => value (InverseOn v disc (m z))) (𝓝[Ann a 1] z0) (𝓝 (cis θ)) ∧
      ∀ z : ℕ → ℂ, (∀ n, z n ∈ Ann a 1) →
        Tendsto (fun n => value (InverseOn v disc (m (z n)))) atTop (𝓝 (cis θ)) → Tendsto z atTop (𝓝 z0) := by
  classical
  set G : ℂ → ℂ := fun z => value (InverseOn v disc (m z)) with hG
  set C : Set ℂ := {z : ℂ | a ≤ ‖z‖ ∧ ‖z‖ ≤ 1} with hC
  have hsubC : Ann a 1 ⊆ C := fun z hz => ⟨hz.1.le, hz.2.le⟩
  have hbij : BijOn v disc U := hv.1.2.2.1
  -- `G z` is the preimage of `m z` in the disc
  have hGv : ∀ z ∈ Ann a 1, G z ∈ ball (0 : ℂ) 1 ∧ v (pt (G z)) = m z := by
    intro z hz
    obtain ⟨p, hp, hpv⟩ := hbij.surjOn (hmU hz)
    have hex : ∃ x ∈ disc, v x = m z := ⟨p, hp, hpv⟩
    obtain ⟨h1, h2⟩ : InverseOn v disc (m z) ∈ disc ∧ v (InverseOn v disc (m z)) = m z :=
      Classical.epsilon_spec (p := fun x => x ∈ disc ∧ v x = m z) hex
    obtain ⟨y, hy, hye⟩ := h1
    have hGy : G z = y := by simp only [hG, ← hye]; rfl
    rw [hGy]
    exact ⟨hy, by rw [hye]; exact h2⟩
  have hGinj : InjOn G (Ann a 1) := by
    intro z hz w hw h
    refine hmi hz hw ?_
    rw [← (hGv z hz).2, ← (hGv w hw).2, h]
  -- holomorphy: `G` is the inverse of `value ∘ v` after `value ∘ m`
  set V : Set ℂ := {y | y ∈ ball (0 : ℂ) 1 ∧ v (pt y) ≠ pole} with hV
  have hpD : ∀ y ∈ ball (0 : ℂ) 1, pt y ∈ disc := fun y hy => mem_image_of_mem pt hy
  have hVo : IsOpen V := by
    have hc : ContinuousOn (fun y : ℂ => v (pt y)) (ball 0 1) :=
      hv.1.2.2.2.1.comp OnePoint.continuous_coe.continuousOn fun y hy => hpD y hy
    exact hc.isOpen_inter_preimage isOpen_ball isClosed_singleton.isOpen_compl
  set f : ℂ → ℂ := fun y => value (v (pt y)) with hf
  have hfd : DifferentiableOn ℂ f V := fun y hy =>
    (hv.1.2.2.2.2 y (hpD y hy.1) hy.2).differentiableWithinAt
  have hptval : ∀ p : Sph, p ≠ pole → pt (value p) = p := by
    intro p hp
    induction p using OnePoint.rec with
    | infty => exact absurd rfl hp
    | coe z => rfl
  have hfi : InjOn f V := by
    intro y hy w hw h
    have e : v (pt y) = v (pt w) := by
      rw [← hptval _ hy.2, ← hptval _ hw.2]
      exact congrArg pt h
    exact OnePoint.coe_injective (hbij.injOn (hpD y hy.1) (hpD w hw.1) e)
  have hGV : ∀ z ∈ Ann a 1, G z ∈ V ∧ f (G z) = value (m z) := by
    intro z hz
    obtain ⟨h1, h2⟩ := hGv z hz
    refine ⟨⟨h1, by rw [h2]; exact hmp z hz⟩, ?_⟩
    simp only [hf, h2]
  have hGd : DifferentiableOn ℂ G (Ann a 1) := by
    set e := QuantumZipper.CA.univalentOPH hVo hfd hfi with he
    have hsd : DifferentiableOn ℂ e.symm (f '' V) :=
      QuantumZipper.CA.differentiableOn_univalentOPH_symm hVo hfd hfi
    have hmaps : MapsTo (fun z => value (m z)) (Ann a 1) (f '' V) := fun z hz =>
      ⟨G z, (hGV z hz).1, (hGV z hz).2⟩
    refine (hsd.comp hmd hmaps).congr fun z hz => ?_
    show G z = e.symm (value (m z))
    rw [← (hGV z hz).2]
    exact (QuantumZipper.CA.univalentOPH_symm_apply_apply hVo hfd hfi (hGV z hz).1).symm
  have hvc : ContinuousOn (fun y : ℂ => v (pt y)) (closedBall 0 1) := by
    refine hv.2.comp OnePoint.continuous_coe.continuousOn fun y hy => ?_
    have : y ∈ closure (ball (0 : ℂ) 1) := by rwa [closure_ball _ one_ne_zero]
    exact map_mem_closure OnePoint.continuous_coe this (mapsTo_image _ _)
  have hvb : ∀ y ∈ ball (0 : ℂ) 1, v (pt y) ∈ U := fun y hy => hbij.mapsTo (hpD y hy)
  have hCk : IsCompact C := by
    refine (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)) ?_
    exact fun z hz => mem_closedBall_zero_iff.mpr hz.2
  -- `|G| → 1` at the inner circle
  have hproper : ∀ ε > (0 : ℝ), ∃ t > a, ∀ z ∈ Ann a 1, ‖z‖ < t → 1 - ε < ‖G z‖ := by
    intro ε hε
    by_contra hcon
    push Not at hcon
    have hseq : ∀ n : ℕ, ∃ z ∈ Ann a 1, ‖z‖ < a + 1 / (n + 1) ∧ ‖G z‖ ≤ 1 - ε := fun n =>
      hcon _ (lt_add_of_pos_right a (by positivity))
    choose z hz hzn hzG using hseq
    have hε1 : 0 ≤ 1 - ε := le_trans (norm_nonneg _) (hzG 0)
    obtain ⟨z0, hz0, φ, hφ, hzt⟩ := hCk.tendsto_subseq fun n => hsubC (hz n)
    obtain ⟨y, hy, ψ, hψ, hyt⟩ := (isCompact_closedBall (0 : ℂ) (1 - ε)).tendsto_subseq
      (x := fun n => G (z (φ n))) fun n => mem_closedBall_zero_iff.mpr (hzG _)
    have hzt' : Tendsto (fun n => z (φ (ψ n))) atTop (𝓝 z0) := hzt.comp hψ.tendsto_atTop
    have hz0a : ‖z0‖ = a := by
      refine le_antisymm ?_ hz0.1
      have h1 : Tendsto (fun n => ‖z (φ (ψ n))‖) atTop (𝓝 ‖z0‖) := hzt'.norm
      have h2 : Tendsto (fun n : ℕ => a + 1 / ((n : ℝ) + 1)) atTop (𝓝 (a + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      rw [add_zero] at h2
      refine le_of_tendsto_of_tendsto' h1 h2 fun n => (hzn _).le.trans ?_
      have : n ≤ φ (ψ n) := (hψ.id_le n).trans (hφ.id_le _)
      have h3 : (n : ℝ) + 1 ≤ (φ (ψ n) : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ this
      exact add_le_add le_rfl (one_div_le_one_div_of_le (by positivity) h3)
    have hy1 : y ∈ ball (0 : ℂ) 1 := closedBall_subset_ball (by linarith) hy
    have h1 : Tendsto (fun n => m (z (φ (ψ n)))) atTop (𝓝 (m z0)) :=
      (hmc z0 hz0).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hzt', Eventually.of_forall fun n => hsubC (hz _)⟩)
    have h2 : Tendsto (fun n => m (z (φ (ψ n)))) atTop (𝓝 (v (pt y))) := by
      have hc : ContinuousAt (fun y : ℂ => v (pt y)) y :=
        hvc.continuousAt (mem_of_superset (isOpen_ball.mem_nhds hy1) ball_subset_closedBall)
      refine (hc.tendsto.comp hyt).congr fun n => ?_
      exact (hGv _ (hz _)).2
    have h3 := tendsto_nhds_unique h1 h2
    exact disjoint_left.mp hUZ (hvb y hy1) (h3 ▸ hin z0 hz0a)
  -- reflect in the inner circle
  have hhalf : ∃ t > a, t < 1 ∧ ∀ z ∈ Ann a 1, ‖z‖ < t → 1 / 2 < ‖G z‖ := by
    obtain ⟨t, ht, h⟩ := hproper (1 / 2) (by norm_num)
    refine ⟨min t ((a + 1) / 2), lt_min ht (by linarith), lt_of_le_of_lt (min_le_right _ _) (by linarith),
      fun z hz hzt => ?_⟩
    have := h z hz (lt_of_lt_of_le hzt (min_le_left _ _))
    linarith
  obtain ⟨t, hta, ht1, hthalf⟩ := hhalf
  set q : ℝ := t / a with hq
  have hq1 : 1 < q := (one_lt_div ha0).mpr hta
  have hscale : ∀ ζ : ℂ, ‖(a : ℂ) * ζ‖ = a * ‖ζ‖ := fun ζ => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha0.le]
  have hmaps : ∀ ζ ∈ Ann 1 q, (a : ℂ) * ζ ∈ Ann a 1 ∧ ‖(a : ℂ) * ζ‖ < t := by
    intro ζ hζ
    have h1 : a * ‖ζ‖ < t := by
      have := mul_lt_mul_of_pos_left hζ.2 ha0
      rwa [hq, mul_div_cancel₀ _ ha0.ne'] at this
    have h2 : a < a * ‖ζ‖ := lt_mul_of_one_lt_right ha0 hζ.1
    rw [← hscale] at h1 h2
    exact ⟨⟨h2, h1.trans ht1⟩, h1⟩
  set u : ℂ → ℂ := fun ζ => (G ((a : ℂ) * ζ))⁻¹ with hu
  have hG0 : ∀ ζ ∈ Ann 1 q, G ((a : ℂ) * ζ) ≠ 0 := by
    intro ζ hζ h0
    have := hthalf _ (hmaps ζ hζ).1 (hmaps ζ hζ).2
    rw [h0, norm_zero] at this
    linarith
  have hud : DifferentiableOn ℂ u (Ann 1 q) :=
    (hGd.comp (differentiable_id.const_mul (a : ℂ)).differentiableOn fun ζ hζ => (hmaps ζ hζ).1).inv hG0
  have hui : InjOn u (Ann 1 q) := by
    intro ζ hζ ξ hξ h
    have := hGinj (hmaps ζ hζ).1 (hmaps ξ hξ).1 (inv_injective h)
    exact mul_left_cancel₀ (by exact_mod_cast ha0.ne') this
  have hubig : ∀ ζ ∈ Ann 1 q, (1 : ℝ) < ‖u ζ - 0‖ := by
    intro ζ hζ
    have h1 : ‖G ((a : ℂ) * ζ)‖ < 1 := mem_ball_zero_iff.mp (hGv _ (hmaps ζ hζ).1).1
    rw [sub_zero, hu, norm_inv, one_lt_inv₀ (norm_pos_iff.mpr (hG0 ζ hζ))]
    exact h1
  have hunear : ∀ ε > 0, ∃ s > 1, ∀ ζ ∈ Ann 1 s, ‖u ζ - 0‖ < 1 + ε := by
    intro ε hε
    have h1ε : (1 : ℝ) / (1 + ε) < 1 := by
      rw [div_lt_one (by linarith)]; linarith
    obtain ⟨s, hs, h⟩ := hproper (1 - 1 / (1 + ε)) (by linarith)
    refine ⟨min (s / a) q, lt_min ((one_lt_div ha0).mpr hs) hq1, fun ζ hζ => ?_⟩
    have hζq : ζ ∈ Ann 1 q := ⟨hζ.1, hζ.2.trans_le (min_le_right _ _)⟩
    have hs' : ‖(a : ℂ) * ζ‖ < s := by
      rw [hscale]
      have := mul_lt_mul_of_pos_left (hζ.2.trans_le (min_le_left _ _)) ha0
      rwa [mul_div_cancel₀ _ ha0.ne'] at this
    have h' := h _ (hmaps ζ hζq).1 hs'
    have h'' : 1 / (1 + ε) < ‖G ((a : ℂ) * ζ)‖ := by linarith
    have hpos : (0 : ℝ) < 1 / (1 + ε) := by positivity
    rw [sub_zero, hu, norm_inv]
    have := inv_strictAnti₀ hpos h''
    rwa [one_div, inv_inv] at this
  obtain ⟨w, hwd, hwi, hweq, -⟩ := IGBlueprint.Lib.N30_1FinKoebe.goalReflect q u 0 1 hq1 one_pos hud hui
    hubig hunear
  -- a sequence with `G → cis θ`, and its limit point on the inner circle
  have hcis : ‖cis θ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hcl : cis θ ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.mpr hcis.le
  have hnear : ∀ n : ℕ, ∃ y ∈ ball (0 : ℂ) 1, dist y (cis θ) < 1 / (n + 1) ∧ v (pt y) ∉ F := by
    intro n
    have hF0 : v (pt (cis θ)) ∉ F := fun h => disjoint_left.mp hFZ h htip
    have hev : ∀ᶠ y in 𝓝[ball (0 : ℂ) 1] (cis θ), v (pt y) ∉ F :=
      ((hvc (cis θ) hcl).mono ball_subset_closedBall).eventually (hF.isOpen_compl.mem_nhds hF0)
    have : NeBot (𝓝[ball (0 : ℂ) 1] (cis θ)) := by
      refine mem_closure_iff_nhdsWithin_neBot.mp ?_
      rw [closure_ball _ one_ne_zero]
      exact hcl
    have h2 : ∀ᶠ y in 𝓝[ball (0 : ℂ) 1] (cis θ), dist y (cis θ) < 1 / (n + 1) :=
      nhdsWithin_le_nhds (ball_mem_nhds _ (by positivity))
    obtain ⟨y, hy1, hy2, hy3⟩ := (hev.and (h2.and self_mem_nhdsWithin)).exists
    exact ⟨y, hy3, hy2, hy1⟩
  choose y hy hyn hyF using hnear
  have hyt : Tendsto y atTop (𝓝 (cis θ)) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun n => dist_nonneg) (fun n => (hyn n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat)
  have hzex : ∀ n, ∃ z ∈ Ann a 1, m z = v (pt (y n)) := by
    intro n
    by_contra h
    exact hyF n (hrest ⟨hvb _ (hy n), fun ⟨z, hz, hzm⟩ => h ⟨z, hz, hzm⟩⟩)
  choose z hz hzm using hzex
  have hGz : ∀ n, G (z n) = y n := by
    intro n
    have h := (hGv _ (hz n)).2
    rw [hzm] at h
    exact OnePoint.coe_injective (hbij.injOn (hpD _ (hGv _ (hz n)).1) (hpD _ (hy n)) h)
  obtain ⟨z0, hz0, φ, hφ, hzt⟩ := hCk.tendsto_subseq fun n => hsubC (hz n)
  have hmz : Tendsto (fun n => m (z (φ n))) atTop (𝓝 (m z0)) :=
    (hmc z0 hz0).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hzt, Eventually.of_forall fun n => hsubC (hz _)⟩)
  have hmv : Tendsto (fun n => m (z (φ n))) atTop (𝓝 (v (pt (cis θ)))) := by
    have hc : Tendsto (fun n => v (pt (y (φ n)))) atTop (𝓝 (v (pt (cis θ)))) :=
      (hvc (cis θ) hcl).tendsto.comp (tendsto_nhdsWithin_iff.mpr
        ⟨hyt.comp hφ.tendsto_atTop, Eventually.of_forall fun n => ball_subset_closedBall (hy _)⟩)
    exact hc.congr fun n => (hzm _).symm
  have hlim : m z0 = v (cpt θ) := tendsto_nhds_unique hmz hmv
  have hz0a : ‖z0‖ = a := by
    rcases eq_or_lt_of_le hz0.1 with h | h
    · exact h.symm
    exfalso
    rcases eq_or_lt_of_le hz0.2 with h1 | h1
    · exact disjoint_left.mp hFZ (hout z0 h1) (hlim ▸ htip)
    · exact disjoint_left.mp hUZ (hmU ⟨h, h1⟩) (hlim ▸ htip)
  refine ⟨z0, hz0a, hlim, ?_⟩
  -- the limit of `G` at `z0`
  set ζ0 : ℂ := z0 / a with hζ0
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
  have haz : (a : ℂ) * ζ0 = z0 := mul_div_cancel₀ _ ha'
  have hζ1 : ‖ζ0‖ = 1 := by
    rw [hζ0, norm_div, Complex.norm_real, Real.norm_of_nonneg ha0.le, hz0a, div_self ha0.ne']
  have hζ0m : ζ0 ∈ Ann q⁻¹ q := ⟨hζ1.symm ▸ inv_lt_one_of_one_lt₀ hq1, hζ1.symm ▸ hq1⟩
  have hwc : ContinuousAt w ζ0 := hwd.continuousOn.continuousAt ((isOpen_ann _ _).mem_nhds hζ0m)
  have hwz : Tendsto (fun z : ℂ => w (z / a)) (𝓝 z0) (𝓝 (w ζ0)) :=
    hwc.tendsto.comp ((continuous_id.div_const (a : ℂ)).tendsto z0)
  have hGw : (fun z : ℂ => (w (z / a))⁻¹) =ᶠ[𝓝[Ann a 1] z0] G := by
    have h1 : ∀ᶠ z in 𝓝[Ann a 1] z0, ‖z‖ < t :=
      nhdsWithin_le_nhds (continuous_norm.continuousAt.eventually (gt_mem_nhds (show ‖z0‖ < t by rw [hz0a]; exact hta)))
    filter_upwards [h1, self_mem_nhdsWithin] with z hzt' hzA
    have hn : ‖z / (a : ℂ)‖ = ‖z‖ / a := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ha0.le]
    have hzq : z / (a : ℂ) ∈ Ann 1 q := by
      refine ⟨?_, ?_⟩
      · rw [hn, one_lt_div ha0]; exact hzA.1
      · rw [hn, hq]; exact div_lt_div_of_pos_right hzt' ha0
    rw [hweq hzq, hu]
    simp only [mul_div_cancel₀ _ ha', inv_inv]
  -- its value is `cis θ`
  have hzt' : Tendsto (fun n => z (φ n)) atTop (𝓝[Ann a 1] z0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hzt, Eventually.of_forall fun n => hz _⟩
  have h1 : Tendsto (fun n => G (z (φ n))) atTop (𝓝 (cis θ)) :=
    (hyt.comp hφ.tendsto_atTop).congr fun n => (hGz _).symm
  have h2 : Tendsto (fun n => w (z (φ n) / a)) atTop (𝓝 (w ζ0)) := hwz.comp hzt
  have hw0 : w ζ0 ≠ 0 := by
    intro h0
    -- `w = 1 / G` with `|G| < 1` near `z0`
    have : ∀ᶠ n in atTop, (1 : ℝ) ≤ ‖w (z (φ n) / a)‖ := by
      filter_upwards [hzt'.eventually hGw] with n hn
      have hlt : ‖G (z (φ n))‖ < 1 := mem_ball_zero_iff.mp (hGv _ (hz _)).1
      rw [← hn, norm_inv] at hlt
      rcases eq_or_lt_of_le (norm_nonneg (w (z (φ n) / a))) with h | h
      · have hw : w (z (φ n) / a) = 0 := norm_eq_zero.mp h.symm
        have : G (z (φ n)) = 0 := by rw [← hn, hw, inv_zero]
        have hh := hthalf (z (φ n)) (hz _)
        exfalso
        have hev : ∀ᶠ k in atTop, ‖z (φ k)‖ < t :=
          hzt.norm.eventually (gt_mem_nhds (show ‖z0‖ < t by rw [hz0a]; exact hta))
        obtain ⟨k, hk1, hk2⟩ := (hev.and (hzt'.eventually hGw)).exists
        have h3 := h2.norm
        rw [h0, norm_zero] at h3
        have h4 : ∀ᶠ k in atTop, ‖w (z (φ k) / a)‖ < 1 := h3.eventually (gt_mem_nhds one_pos)
        have h5 : ∀ᶠ k in atTop, (1 : ℝ) / 2 < ‖y (φ k)‖ := by
          have := (hyt.comp hφ.tendsto_atTop).norm
          rw [hcis] at this
          exact this.eventually (lt_mem_nhds (by norm_num))
        obtain ⟨j, ⟨hj1, hj2⟩, hj3⟩ := ((h4.and h5).and (hzt'.eventually hGw)).exists
        have hj4 : (w (z (φ j) / a))⁻¹ = y (φ j) := hj3.trans (hGz _)
        have hj5 : ‖y (φ j)‖ < 1 := mem_ball_zero_iff.mp (hy _)
        rw [← hj4, norm_inv] at hj5 hj2
        rcases eq_or_lt_of_le (norm_nonneg (w (z (φ j) / a))) with h6 | h6
        · rw [← h6, inv_zero] at hj2; linarith
        · exact absurd hj5 (not_lt.mpr ((one_le_inv₀ h6).mpr hj1.le))
      · exact ((inv_lt_one₀ h).mp hlt).le
    have h3 := h2.norm
    rw [h0, norm_zero] at h3
    exact absurd (ge_of_tendsto h3 this) (by norm_num)
  have h3 : Tendsto (fun z : ℂ => (w (z / a))⁻¹) (𝓝[Ann a 1] z0) (𝓝 (w ζ0)⁻¹) :=
    (hwz.inv₀ hw0).mono_left nhdsWithin_le_nhds
  have h4 : Tendsto G (𝓝[Ann a 1] z0) (𝓝 (w ζ0)⁻¹) := h3.congr' hGw
  have h5 : (w ζ0)⁻¹ = cis θ := tendsto_nhds_unique (h4.comp hzt') h1
  refine ⟨h5 ▸ h4, fun x hx hGx => ?_⟩
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨x1, hx1, ψ, hψ, hxt⟩ := hCk.tendsto_subseq fun n => hsubC (hx (ns n))
  refine ⟨ψ, ?_⟩
  suffices x1 = z0 from this ▸ hxt
  have hGx' : Tendsto (fun n => G (x (ns (ψ n)))) atTop (𝓝 (cis θ)) :=
    hGx.comp (hns.comp hψ.tendsto_atTop)
  have hmx : Tendsto (fun n => m (x (ns (ψ n)))) atTop (𝓝 (m x1)) :=
    (hmc x1 hx1).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hxt, Eventually.of_forall fun n => hsubC (hx _)⟩)
  have hmx' : Tendsto (fun n => m (x (ns (ψ n)))) atTop (𝓝 (v (pt (cis θ)))) := by
    have hc : Tendsto (fun n => v (pt (G (x (ns (ψ n)))))) atTop (𝓝 (v (pt (cis θ)))) :=
      (hvc (cis θ) hcl).tendsto.comp (tendsto_nhdsWithin_iff.mpr
        ⟨hGx', Eventually.of_forall fun n => ball_subset_closedBall (hGv _ (hx _)).1⟩)
    exact hc.congr fun n => (hGv _ (hx _)).2
  have hx1m : m x1 = v (cpt θ) := tendsto_nhds_unique hmx hmx'
  have hx1a : ‖x1‖ = a := by
    rcases eq_or_lt_of_le hx1.1 with h | h
    · exact h.symm
    exfalso
    rcases eq_or_lt_of_le hx1.2 with h' | h'
    · exact disjoint_left.mp hFZ (hout x1 h') (hx1m ▸ htip)
    · exact disjoint_left.mp hUZ (hmU ⟨h, h'⟩) (hx1m ▸ htip)
  set ζ1 : ℂ := x1 / a with hζ1d
  have haz1 : (a : ℂ) * ζ1 = x1 := mul_div_cancel₀ _ ha'
  have hζ11 : ‖ζ1‖ = 1 := by
    rw [hζ1d, norm_div, Complex.norm_real, Real.norm_of_nonneg ha0.le, hx1a, div_self ha0.ne']
  have hζ1m : ζ1 ∈ Ann q⁻¹ q := ⟨hζ11.symm ▸ inv_lt_one_of_one_lt₀ hq1, hζ11.symm ▸ hq1⟩
  have hGwx : ∀ᶠ n in atTop, (w (x (ns (ψ n)) / a))⁻¹ = G (x (ns (ψ n))) := by
    have hxt' : Tendsto (fun n => x (ns (ψ n))) atTop (𝓝[Ann a 1] x1) :=
      tendsto_nhdsWithin_iff.mpr ⟨hxt, Eventually.of_forall fun n => hx _⟩
    have h1 : ∀ᶠ z in 𝓝[Ann a 1] x1, ‖z‖ < t :=
      nhdsWithin_le_nhds (continuous_norm.continuousAt.eventually
        (gt_mem_nhds (show ‖x1‖ < t by rw [hx1a]; exact hta)))
    refine hxt'.eventually (p := fun z => (w (z / a))⁻¹ = G z) ?_
    filter_upwards [h1, self_mem_nhdsWithin] with z hzt2 hzA
    have hn : ‖z / (a : ℂ)‖ = ‖z‖ / a := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ha0.le]
    have hzq : z / (a : ℂ) ∈ Ann 1 q := by
      refine ⟨?_, ?_⟩
      · rw [hn, one_lt_div ha0]; exact hzA.1
      · rw [hn, hq]; exact div_lt_div_of_pos_right hzt2 ha0
    rw [hweq hzq, hu]
    simp only [mul_div_cancel₀ _ ha', inv_inv]
  have hwx : Tendsto (fun n => w (x (ns (ψ n)) / a)) atTop (𝓝 (w ζ1)) :=
    (hwd.continuousOn.continuousAt ((isOpen_ann _ _).mem_nhds hζ1m)).tendsto.comp (hxt.div_const (a : ℂ))
  have hwx' : Tendsto (fun n => w (x (ns (ψ n)) / a)) atTop (𝓝 (cis θ)⁻¹) := by
    have hne : cis θ ≠ 0 := Complex.exp_ne_zero _
    refine (hGx'.inv₀ hne).congr' (hGwx.mono fun n hn => ?_)
    show (G (x (ns (ψ n))))⁻¹ = _
    rw [← hn, inv_inv]
  have hw1 : w ζ1 = w ζ0 := by
    rw [tendsto_nhds_unique hwx hwx', ← h5, inv_inv]
  have := hwi hζ1m hζ0m hw1
  rw [← haz1, this, haz]

end IGBlueprint.Lib.GrownDriver
