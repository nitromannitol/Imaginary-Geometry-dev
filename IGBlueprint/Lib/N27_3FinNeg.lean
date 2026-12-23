import IGBlueprint.Lib.N27_3FinCross
import IGBlueprint.Lib.N27_4FinGate
import IGBlueprint.Lib.N29_5FinLog
import InteractingSLE.Spec.Sec7.Lemma71EPath
import InteractingSLE.Spec.Sec7.Lemma76ESide
import InteractingSLE.Spec.Restart.ClockGeom

/-!
# Node 27.3: a crossing seen in a physical straightening

The library states a crossing in the chart of the first contact, by ordered completions. Here it is
read in a straightening of the receiver near the contact: the incoming path has points strictly to
the left arbitrarily soon after the contact.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_3Fin

open IGBlueprint
open InteractingSLE
open InteractingSLE.Supp9B (IsProperCurve leftSide rightSide)
open InteractingSLE.Restart (IsPathGood)

variable {η₁ η₂ : ℝ≥0 → ℂ} {ζ₁ ζ₂ : ℝ≥0∞} {s₀ t₀ : ℝ≥0} {x₁ x₂ : ℝ}

/-- The active domain of two good paths at a contact. -/
theorem active_eq (hp₁ : IsPathGood η₁ ζ₁ x₁) (hp₂ : IsPathGood η₂ ζ₂ x₂) (hs : (s₀ : ℝ≥0∞) ≤ ζ₁)
    (ht : (t₀ : ℝ≥0∞) ≤ ζ₂) :
    IsCompact (η₁ '' Icc 0 s₀ ∪ η₂ '' Icc 0 t₀) ∧ IsOpen (activeDomain η₁ s₀ η₂ t₀) ∧
      activeDomain η₁ s₀ η₂ t₀ ⊆ H ∧ activeDomain η₁ s₀ η₂ t₀ =
        H \ fillH (η₁ '' Icc 0 s₀ ∪ η₂ '' Icc 0 t₀) := by
  have hK := (Sec7.IsPathGood.isCompact_image hp₁ hs).union (Sec7.IsPathGood.isCompact_image hp₂ ht)
  have e := Sec7.Lemma76E.activeDomain_eq_of_isPathGood hp₁ hp₂ hs ht
  refine ⟨hK, ?_, ?_, e⟩
  · rw [e]; exact isOpen_H_diff_fillH hK.isBounded
  · rw [e]; exact sdiff_subset

/-- **The inverse of an active chart is continuous at the contact.** -/
theorem inverse_tendsto (hp₁ : IsPathGood η₁ ζ₁ x₁) (hp₂ : IsPathGood η₂ ζ₂ x₂)
    (hf : IsFirstContact η₁ ζ₁ η₂ ζ₂ s₀ t₀) (hcl : η₁ s₀ ∈ closure (activeDomain η₁ s₀ η₂ t₀))
    {φ : ℂ → ℂ} (hφ : IsActiveChart (activeDomain η₁ s₀ η₂ t₀) (η₁ s₀) φ) :
    Tendsto (Function.invFunOn φ (activeDomain η₁ s₀ η₂ t₀)) (𝓝[H] 0)
      (𝓝[activeDomain η₁ s₀ η₂ t₀] (η₁ s₀)) := by
  obtain ⟨hs, ht, hst, hmin⟩ := hf
  obtain ⟨hK, hDo, hDH, hDe⟩ := active_eq hp₁ hp₂ hs ht
  set D := activeDomain η₁ s₀ η₂ t₀ with hD
  have hs' : ∀ {r : ℝ≥0}, r ≤ s₀ → (r : ℝ≥0∞) ≤ ζ₁ := fun h => (ENNReal.coe_le_coe.2 h).trans hs
  have ht' : ∀ {r : ℝ≥0}, r ≤ t₀ → (r : ℝ≥0∞) ≤ ζ₂ := fun h => (ENNReal.coe_le_coe.2 h).trans ht
  obtain ⟨φ', ψ', lift, hC⟩ := Restart.exists_isFirstContactChart
    (Sec7.IsPathGood.continuousOn_Icc hp₁ hs) (Sec7.IsPathGood.continuousOn_Icc hp₂ ht)
    (fun r hr => Sec7.IsPathGood.im_nonneg hp₁ (hs' hr.2))
    (fun r hr => Sec7.IsPathGood.im_nonneg hp₂ (ht' hr.2)) hp₁.seed hp₂.seed hst
    (fun r hr he => hr.ne (hp₁.1 (hs' hr.le) hs he))
    (fun r hr he => hr.ne (hp₂.1 (ht' hr.le) ht (he.trans hst))) hcl
  obtain ⟨hφ', hbij, hinv, -, -, -, -, hψc, hψ0, -, -⟩ := hC
  -- points of `D` near the contact and near infinity
  obtain ⟨z, hzD, hz⟩ := mem_closure_iff_seq_limit.1 hcl
  have hzl : Tendsto z atTop (𝓝[D] (η₁ s₀)) := tendsto_nhdsWithin_iff.2 ⟨hz, Eventually.of_forall hzD⟩
  have hub : ∀ n : ℕ, ∃ w ∈ D, (n : ℝ) ≤ ‖w‖ := by
    intro n
    by_contra! h
    have hbd : Bornology.IsBounded D := (Metric.isBounded_ball (x := (0 : ℂ)) (r := n)).subset
      fun w hw => by simpa using h w hw
    obtain ⟨w, hw⟩ : D.Nonempty := ⟨_, hzD 0⟩
    have hw' : w ∈ unboundedPart (H \ (η₁ '' Icc 0 s₀ ∪ η₂ '' Icc 0 t₀)) := hw
    refine hw'.2 (hbd.subset fun v hv => ?_)
    have h1 := connectedComponentIn_subset _ _ hv
    refine ⟨h1, ?_⟩
    have h3 := hw'.2
    rwa [connectedComponentIn_eq hv] at h3
  choose w hwD hwn using hub
  have hwl : Tendsto w atTop (Bornology.cobounded ℂ ⊓ 𝓟 D) := by
    refine tendsto_inf.2 ⟨?_, tendsto_principal.2 (Eventually.of_forall hwD)⟩
    exact tendsto_norm_atTop_iff_cobounded.1
      (tendsto_atTop_mono hwn tendsto_natCast_atTop_atTop)
  have hinf : ∀ {g : ℂ → ℂ}, IsActiveChart D (η₁ s₀) g → Tendsto (fun n => ‖g (w n)‖) atTop atTop :=
    fun hg => tendsto_norm_atTop_iff_cobounded.2 (hg.2.2.2.comp hwl)
  obtain ⟨a, ha, he⟩ := Sec7.Lemma71E.exists_pos_eqOn_mul_of_tendsto hDo
    (φ₁ := φ) (φ₂ := φ') ⟨hφ.2.1, hφ.1⟩ ⟨hφ'.2.1, hφ'.1⟩ hzD hwD (hφ.2.2.1.comp hzl)
    (hφ'.2.2.1.comp hzl) (hinf hφ) (hinf hφ')
  -- the inverse is a rescaling of the good one
  have haH : ∀ v ∈ H, (a : ℂ) * v ∈ H := fun v hv => by
    show 0 < ((a : ℂ) * v).im
    rw [Complex.im_ofReal_mul]; exact mul_pos ha hv
  have hψ : ∀ v ∈ H, Function.invFunOn φ D v = ψ' (a * v) := by
    intro v hv
    have h1 := hφ.1.surjOn hv
    have h2 : Function.invFunOn φ D v ∈ D := Function.invFunOn_mem h1
    have h3 : φ (Function.invFunOn φ D v) = v := Function.invFunOn_eq h1
    refine hφ'.1.injOn h2 (hbij.mapsTo (haH v hv)) ?_
    rw [hinv _ (haH v hv), he h2]
    simp only [h3]
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h1 : Tendsto (fun v : ℂ => (a : ℂ) * v) (𝓝[H] 0) (𝓝[QuantumZipper.Hbar] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun v : ℂ => (a : ℂ) * v) (𝓝 0) (𝓝 ((a : ℂ) * 0)) :=
          Continuous.tendsto (by fun_prop) 0
        rw [mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with v hv
        exact le_of_lt (show 0 < ((a : ℂ) * v).im from haH v hv)
    have h0 : (0 : ℂ) ∈ QuantumZipper.Hbar := by simp [QuantumZipper.Hbar]
    have h2 := (hψc 0 h0).tendsto.comp h1
    rw [hψ0] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with v hv
    exact (hψ v hv).symm
  · filter_upwards [self_mem_nhdsWithin] with v hv
    exact Function.invFunOn_mem (hφ.1.surjOn hv)

/-- **The incoming path has points strictly on the other side right after a crossing.** -/
theorem left_of_crosses (hp₁ : IsPathGood η₁ ζ₁ x₁) (hp₂ : IsPathGood η₂ ζ₂ x₂)
    (hf : IsFirstContact η₁ ζ₁ η₂ ζ₂ s₀ t₀) (hs : (s₀ : ℝ≥0∞) < ζ₁) (ht : (t₀ : ℝ≥0∞) < ζ₂)
    (hH : η₁ s₀ ∈ H) (hC : CrossesFromRightAt η₁ ζ₁ s₀ η₂ ζ₂ t₀)
    (hno : ∀ a a' : ℝ≥0, s₀ ≤ a → a < a' → (a' : ℝ≥0∞) ≤ ζ₁ →
      ¬ η₁ '' Ioo a a' ⊆ η₂ '' {t : ℝ≥0 | t₀ ≤ t ∧ (t : ℝ≥0∞) < ζ₂}) :
    ∃ f : Flattening, PairLift univ f.F f.L ∧
      (∃ d, Straight f.F (fun x : ℝ => η₂ x.toNNReal) t₀ d) ∧
      ∃ᶠ v in 𝓝[>] (s₀ : ℝ), 0 < (f.F (η₁ v.toNNReal)).im := by
  obtain ⟨φ, hφ, γ₁, γ₂, h₁, h₂, hord⟩ := hC
  obtain ⟨hK, hDo, hDH, hDe⟩ := active_eq hp₁ hp₂ hf.1 hf.2.1
  have hst := hf.2.2.1
  have hnr := Sec7.IsFirstContact.no_return hp₁.1 hp₂.1 hf
  have hcl : η₁ s₀ ∈ closure (activeDomain η₁ s₀ η₂ t₀) := by
    have := (h₁ 0 (by simpa using hs)).1; simpa using this
  have hψt := inverse_tendsto hp₁ hp₂ hf hcl hφ
  set D := activeDomain η₁ s₀ η₂ t₀ with hD
  set ψ := Function.invFunOn φ D with hψ
  have hψφ : ∀ z ∈ D, ψ (φ z) = z := fun z hz => hφ.1.injOn.leftInvOn_invFunOn hz
  have hφψ : ∀ w ∈ H, φ (ψ w) = w := fun w hw => Function.invFunOn_eq (hφ.1.surjOn hw)
  have hψD : ∀ w ∈ H, ψ w ∈ D := fun w hw => Function.invFunOn_mem (hφ.1.surjOn hw)
  have hψd : DifferentiableOn ℂ ψ H := by
    have := SmallGammaGeodesics.CC.differentiableOn_leftInv hDo hφ.2.1 hφ.1.injOn hψφ
    rwa [hφ.1.image_eq] at this
  have hψi : InjOn ψ H := fun w hw w' hw' he => by rw [← hφψ w hw, he, hφψ w' hw']
  have hHc : Convex ℝ (H : Set ℂ) := convex_halfSpace_im_gt 0
  obtain ⟨ℓ, hℓ⟩ := N29_5Fin.exists_pairLift hHc isOpen_H ⟨Complex.I, by show 0 < Complex.I.im; simp⟩
    Subset.rfl subset_closure hψd hψd.continuousOn hψi
  have hφc : ∀ z ∈ D, Tendsto φ (𝓝[D] z) (𝓝 (φ z)) := fun z hz => (hφ.2.1.continuousOn z hz).tendsto
  -- a good window after the contact on both paths
  have ht0 : 0 < t₀ := pos_of_ne_zero fun h => by
    rw [hst, h] at hH; exact absurd hp₂.seed (ne_of_gt hH)
  have win : ∀ {η : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} {x : ℝ} {r : ℝ≥0}, IsPathGood η ζ x → (r : ℝ≥0∞) < ζ →
      η r ∈ H → ∃ U : ℝ≥0, 0 < U ∧ ((r + U : ℝ≥0) : ℝ≥0∞) < ζ ∧ ∀ v ≤ U, η (r + v) ∈ H := by
    intro η ζ x r hp hr hη
    have hc := Restart.RetAux79.isPathGood_continuousAt hp hr
    have h1 : ∀ᶠ v in 𝓝 r, η v ∈ H := hc.eventually (isOpen_H.mem_nhds hη)
    have h2 : ∀ᶠ v : ℝ≥0 in 𝓝 r, (v : ℝ≥0∞) < ζ :=
      ENNReal.continuous_coe.continuousAt.eventually (gt_mem_nhds hr)
    have h3 : Tendsto (fun v : ℝ≥0 => r + v) (𝓝 0) (𝓝 r) := by
      have : Tendsto (fun v : ℝ≥0 => r + v) (𝓝 0) (𝓝 (r + 0)) := Continuous.tendsto (by fun_prop) 0
      rwa [add_zero] at this
    obtain ⟨U, hU, hUs⟩ := NNReal.nhds_zero_basis.eventually_iff.1 (h3.eventually (h1.and h2))
    have hUH : U / 2 < U := NNReal.half_lt_self hU.ne'
    exact ⟨U / 2, half_pos hU, (hUs (mem_Iio.2 hUH)).2, fun v hv => (hUs (mem_Iio.2 (hv.trans_lt hUH))).1⟩
  obtain ⟨U, hU, hUζ, hUH⟩ := win hp₁ hs hH
  obtain ⟨V, hV, hVζ, hVH⟩ := win hp₂ ht (hst ▸ hH)
  have hle₁ : ∀ {v : ℝ≥0}, v ≤ U → ((s₀ + v : ℝ≥0) : ℝ≥0∞) < ζ₁ := fun h =>
    (ENNReal.coe_le_coe.2 (add_le_add le_rfl h)).trans_lt hUζ
  have hle₂ : ∀ {v : ℝ≥0}, v ≤ V → ((t₀ + v : ℝ≥0) : ℝ≥0∞) < ζ₂ := fun h =>
    (ENNReal.coe_le_coe.2 (add_le_add le_rfl h)).trans_lt hVζ
  have hD₁ : ∀ v : ℝ≥0, 0 < v → v ≤ U → η₁ (s₀ + v) ∈ D := fun v h0 h => by
    rw [hDe]
    refine Restart.mem_H_diff_fillH_of_mem_closure hK.isClosed (hUH v h)
      (hnr.1 _ (lt_add_of_pos_right _ h0) (hle₁ h).le) ?_
    exact hDe ▸ (h₁ v (hle₁ h)).1
  have hD₂ : ∀ v : ℝ≥0, 0 < v → v ≤ V → η₂ (t₀ + v) ∈ D := fun v h0 h => by
    rw [hDe]
    refine Restart.mem_H_diff_fillH_of_mem_closure hK.isClosed (hVH v h)
      (hnr.2 _ (lt_add_of_pos_right _ h0) (hle₂ h).le) ?_
    exact hDe ▸ (h₂ v (hle₂ h)).1
  have hγ₁ : ∀ v : ℝ≥0, 0 < v → v ≤ U → γ₁ v = φ (η₁ (s₀ + v)) := fun v h0 h => by
    have hne : (𝓝[D] (η₁ (s₀ + v))).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (h₁ v (hle₁ h)).1
    exact tendsto_nhds_unique (h₁ v (hle₁ h)).2 (hφc _ (hD₁ v h0 h))
  have hγ₂ : ∀ v : ℝ≥0, 0 < v → v ≤ V → γ₂ v = φ (η₂ (t₀ + v)) := fun v h0 h => by
    have hne : (𝓝[D] (η₂ (t₀ + v))).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (h₂ v (hle₂ h)).1
    exact tendsto_nhds_unique (h₂ v (hle₂ h)).2 (hφc _ (hD₂ v h0 h))
  have hγ₂0 : γ₂ 0 = 0 := by
    have hne : (𝓝[D] (η₁ s₀)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
    have h3 := (h₂ 0 (hle₂ zero_le)).2
    rw [add_zero, ← hst] at h3
    exact tendsto_nhds_unique h3 hφ.2.2.1
  obtain ⟨γ₂', γ₁', hc₂, hc₁, hsub⟩ := hord U V hUζ hVζ
  have hpc := Supp9B.isProperCurve_of_isProperCompletion hc₂
  have hag₂ : ∀ v ≤ V, γ₂' v = γ₂ v := hc₂.2.2.2.2
  have hag₁ : ∀ v ≤ U, γ₁' v = γ₁ v := hc₁.2.2.2.2
  have h00 : γ₂' 0 = 0 := by rw [hag₂ 0 zero_le, hγ₂0]
  -- the receiver straightened near the contact
  set α : ℝ → ℂ := fun x => η₂ x.toNNReal with hα
  have hVr : (0 : ℝ) < V := NNReal.coe_pos.2 hV
  have ht0r : (0 : ℝ) < t₀ := NNReal.coe_pos.2 ht0
  have hαt : α t₀ = η₂ t₀ := by simp [hα]
  have hle : ∀ x : ℝ, x ≤ (t₀ : ℝ) + V → ((x.toNNReal : ℝ≥0) : ℝ≥0∞) ≤ ζ₂ := fun x hx => by
    refine le_trans (ENNReal.coe_le_coe.2 ?_) (hle₂ le_rfl).le
    rw [Real.toNNReal_le_iff_le_coe]; push_cast; exact hx
  have hαc : ContinuousOn α (Icc 0 ((t₀ : ℝ) + V)) :=
    hp₂.continuousOn.comp continuous_real_toNNReal.continuousOn fun x hx => hle x hx.2
  have hαi : InjOn α (Icc 0 ((t₀ : ℝ) + V)) := fun x hx y hy he =>
    (Real.toNNReal_eq_toNNReal_iff hx.1 hy.1).1 (hp₂.1 (hle x hx.2) (hle y hy.2) he)
  obtain ⟨f, d, hP, hS, hdt, hdV⟩ : ∃ (f : Flattening) (d : ℝ), PairLift univ f.F f.L ∧
      Straight f.F α t₀ d ∧ d < t₀ ∧ d < V := by
    set δ : ℝ := min t₀ V / 2 with hδ
    have hδ0 : 0 < δ := half_pos (lt_min ht0r hVr)
    have hδ1 : δ < t₀ := (half_lt_self (lt_min ht0r hVr)).trans_le (min_le_left _ _)
    have hδ2 : δ < V := (half_lt_self (lt_min ht0r hVr)).trans_le (min_le_right _ _)
    let τ : ℝ → ℝ := fun x => t₀ - δ + 2 * δ * x
    have hτm : MapsTo τ (Icc 0 1) (Icc 0 ((t₀ : ℝ) + V)) := fun x hx => by
      have h1 : 0 ≤ 2 * δ * x := mul_nonneg (by linarith) hx.1
      have h2 : 2 * δ * x ≤ 2 * δ := by nlinarith [hx.2]
      exact ⟨by show 0 ≤ (t₀ : ℝ) - δ + 2 * δ * x; linarith,
        by show (t₀ : ℝ) - δ + 2 * δ * x ≤ t₀ + V; linarith⟩
    have hτi : Function.Injective τ := fun x y h => by
      have h1 : 2 * δ * (x - y) = 0 := by
        have h' : (t₀ : ℝ) - δ + 2 * δ * x = t₀ - δ + 2 * δ * y := h
        linarith
      exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left (by linarith))
    have hτ2 : τ (1 / 2) = t₀ := by show (t₀ : ℝ) - δ + 2 * δ * (1 / 2) = t₀; ring
    obtain ⟨f, hP, h0, N, hN, hm, hr⟩ := N30_1Fin.exists_flattening_arc (w := α ∘ τ)
      (hαc.comp (by fun_prop) hτm) (hαi.comp hτi.injOn hτm) (t := 1 / 2) ⟨by norm_num, by norm_num⟩
    obtain ⟨ρ, hρ, hρN⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hN
    set d : ℝ := min (2 * δ * ρ) δ with hd
    have hd0 : 0 < d := lt_min (by positivity) hδ0
    have hback : ∀ u ∈ Icc ((t₀ : ℝ) - d) (t₀ + d), (u - t₀) / (2 * δ) + 1 / 2 ∈ N ∧
        τ ((u - t₀) / (2 * δ) + 1 / 2) = u := fun u hu => by
      constructor
      · refine hρN ?_
        rw [mem_closedBall, Real.dist_eq, add_sub_cancel_right, abs_div, abs_of_pos (by linarith : 0 < 2 * δ),
          div_le_iff₀ (by linarith), abs_le]
        have := min_le_left (2 * δ * ρ) δ
        constructor <;> nlinarith [hu.1, hu.2]
      · show (t₀ : ℝ) - δ + 2 * δ * ((u - t₀) / (2 * δ) + 1 / 2) = u
        field_simp; ring
    refine ⟨f, d, hP, ⟨hd0, ?_, fun u hu v hv huv => ?_, fun u hu => ?_⟩,
      (min_le_right _ _).trans_lt hδ1, (min_le_right _ _).trans_lt hδ2⟩
    · rw [← hτ2]; exact h0
    · have h1 := hm (hback u hu).1 (hback v hv).1
        (by gcongr)
      simp only [Function.comp, (hback u hu).2, (hback v hv).2] at h1
      exact h1
    · have h1 := hr _ (hback u hu).1
      simp only [Function.comp, (hback u hu).2] at h1
      exact h1
  have hd0 := hS.pos
  -- the chart path is the receiver
  have hback : ∀ x : ℝ, 0 < x → x ≤ V → ψ (γ₂' x.toNNReal) = α (t₀ + x) ∧ γ₂' x.toNNReal ∈ H := by
    intro x hx hxV
    have h1 : 0 < x.toNNReal := Real.toNNReal_pos.2 hx
    have h2 : x.toNNReal ≤ V := Real.toNNReal_le_iff_le_coe.2 hxV
    have h3 := hD₂ _ h1 h2
    have h4 : ((t₀ : ℝ) + x).toNNReal = t₀ + x.toNNReal := by
      rw [Real.toNNReal_add ht0r.le hx.le, Real.toNNReal_coe]
    rw [hag₂ _ h2, hγ₂ _ h1 h2, hψφ _ h3]
    exact ⟨by simp only [hα, h4], hφ.1.mapsTo h3⟩
  have hnotK : ∀ z ∈ D, z ∉ η₂ '' Icc 0 t₀ := fun z hz h => by
    rw [hDe] at hz
    exact hz.2 ⟨hz.1, Or.inl (subset_closure (Or.inr h))⟩
  have hleft := left_of_leftSide hpc h00 hd0 (fun u h0 hu => by
      have := (hback u (NNReal.coe_pos.2 h0) (hu.trans hdV).le).2
      rwa [Real.toNNReal_coe] at this) hℓ hψd.continuousOn hP ?_ ?_
  rotate_left
  · -- points on the real line are on the receiver
    have harc := hS.on_arc (hαc.mono fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    have h1 : Tendsto ψ (𝓝[H] 0) (𝓝 (α t₀)) := by
      rw [hαt, ← hst]; exact hψt.mono_right nhdsWithin_le_nhds
    filter_upwards [h1.eventually harc, self_mem_nhdsWithin] with w hw hwH h0
    obtain ⟨x, hx, hxe⟩ := hw h0
    have hx0 : (t₀ : ℝ) < x := by
      by_contra! h
      refine hnotK _ (hψD w hwH) ⟨x.toNNReal, ⟨zero_le, ?_⟩, hxe⟩
      exact Real.toNNReal_le_iff_le_coe.2 h
    refine ⟨(x - t₀).toNNReal, ?_⟩
    obtain ⟨h2, h3⟩ := hback (x - t₀) (by linarith) (by linarith [hx.2])
    rw [← hφψ _ h3, h2, add_sub_cancel, hxe, hφψ w hwH]
  · -- the receiver is straight after the contact
    intro u h0 hu
    have h0r : (0 : ℝ) < u := NNReal.coe_pos.2 h0
    set d' : ℝ := min (u : ℝ) (d - u) / 2 with hd'
    have hm := lt_min h0r (sub_pos.2 hu)
    have hd'0 : 0 < d' := half_pos hm
    have h1 : d' < u := (half_lt_self hm).trans_le (min_le_left _ _)
    have h2 : d' < d - u := (half_lt_self hm).trans_le (min_le_right _ _)
    have key : ∀ x ∈ Icc ((u : ℝ) - d') (u + d'), ψ (closedLine γ₂' x) = α (t₀ + x) := fun x hx => by
      rw [closedLine_pos (by linarith [hx.1])]
      exact (hback x (by linarith [hx.1]) (by linarith [hx.2])).1
    have hmem : ∀ x ∈ Icc ((u : ℝ) - d') (u + d'), (t₀ : ℝ) + x ∈ Icc ((t₀ : ℝ) - d) (t₀ + d) :=
      fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have huI : (u : ℝ) ∈ Icc ((u : ℝ) - d') (u + d') := ⟨by linarith, by linarith⟩
    have e : closedLine γ₂' (u : ℝ) = γ₂' u := by
      rw [closedLine_pos (NNReal.coe_nonneg u), Real.toNNReal_coe]
    have h3 : (f.F (ψ (γ₂' u))).im = 0 := by
      rw [← e, key _ huI]; exact hS.real _ (hmem _ huI)
    refine ⟨d', ⟨hd'0, by simp only [e, sub_self], fun x hx y hy hxy => ?_, fun x hx => ?_⟩, h3⟩
    · simp only [key x hx, key y hy, Complex.sub_re]
      exact sub_lt_sub_right (hS.mono (hmem x hx) (hmem y hy) (by linarith)) _
    · rw [key x hx, Complex.sub_im, h3, sub_zero]; exact hS.real _ (hmem x hx)
  obtain ⟨r, hr, hsmall⟩ := small_times hpc (by rw [h00]; rfl) hVr
  refine ⟨f, hP, ⟨d, hS⟩, fun hev => ?_⟩
  -- otherwise an initial piece runs along the receiver
  have hUr : (0 : ℝ) < U := NNReal.coe_pos.2 hU
  have hv : ∀ v : ℝ, v ∈ Ioc (s₀ : ℝ) (s₀ + U) → ∃ u : ℝ≥0, 0 < u ∧ u ≤ U ∧ v.toNNReal = s₀ + u := by
    intro v hv
    refine ⟨(v - s₀).toNNReal, Real.toNNReal_pos.2 (by linarith [hv.1]),
      Real.toNNReal_le_iff_le_coe.2 (by linarith [hv.2]), ?_⟩
    rw [← Real.toNNReal_coe (r := s₀), ← Real.toNNReal_add (NNReal.coe_nonneg _) (by
      rw [Real.toNNReal_coe]; linarith [hv.1])]
    simp
  have hwin : Ioc (s₀ : ℝ) (s₀ + U) ∈ 𝓝[>] (s₀ : ℝ) := Ioc_mem_nhdsGT (by linarith)
  have htend : Tendsto (fun v : ℝ => φ (η₁ v.toNNReal)) (𝓝[>] (s₀ : ℝ)) (𝓝[H] 0) := by
    have hD' : ∀ᶠ v in 𝓝[>] (s₀ : ℝ), η₁ v.toNNReal ∈ D := by
      filter_upwards [hwin] with v hv'
      obtain ⟨u, h1, h2, h3⟩ := hv v hv'
      rw [h3]; exact hD₁ u h1 h2
    refine tendsto_nhdsWithin_iff.2 ⟨hφ.2.2.1.comp (tendsto_nhdsWithin_iff.2 ⟨?_, hD'⟩),
      hD'.mono fun v hv => hφ.1.mapsTo hv⟩
    have h1 : ContinuousAt (fun v : ℝ => η₁ v.toNNReal) (s₀ : ℝ) := by
      refine ContinuousAt.comp (g := η₁) ?_ continuous_real_toNNReal.continuousAt
      rw [Real.toNNReal_coe]; exact Restart.RetAux79.isPathGood_continuousAt hp₁ hs
    have h2 := h1.tendsto
    rw [Real.toNNReal_coe] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have hball : ∀ᶠ w : ℂ in 𝓝[H] (0 : ℂ), ‖w‖ < r := by
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) hr)] with w hw
    simpa using hw
  have hall : ∀ᶠ v in 𝓝[>] (s₀ : ℝ), η₁ v.toNNReal ∈
      η₂ '' {t : ℝ≥0 | t₀ ≤ t ∧ (t : ℝ≥0∞) < ζ₂} := by
    filter_upwards [hev, htend.eventually hleft, htend.eventually hball,
      htend.eventually self_mem_nhdsWithin, hwin] with v h1 h2 h3 h4 h5
    obtain ⟨u, h6, h7, h8⟩ := hv v h5
    rw [h8] at h1 h2 h3 h4 ⊢
    have h9 : φ (η₁ (s₀ + u)) ∈ closedLeftSide γ₂' := by
      rw [← hγ₁ u h6 h7, ← hag₁ u h7]; exact hsub ⟨u, rfl⟩
    rcases h9 with h9 | ⟨x, hx⟩ | ⟨-, h9⟩
    · rw [hψφ _ (hD₁ u h6 h7)] at h2
      exact absurd (h2 h9) h1
    · have h10 : (x : ℝ) < V := hsmall x (by rw [h00, sub_zero, hx]; exact h3)
      have h11 : x ≤ V := by exact_mod_cast h10.le
      have h12 : 0 < x := pos_of_ne_zero fun h => by
        rw [h, h00] at hx
        rw [← hx] at h4
        exact lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from h4)
      rw [hag₂ x h11, hγ₂ x h12 h11] at hx
      exact ⟨t₀ + x, ⟨le_self_add, hle₂ h11⟩, hφ.1.injOn (hD₂ x h12 h11) (hD₁ u h6 h7) hx⟩
    · rw [h00] at h9
      exact absurd h4 (not_lt.2 h9)
  obtain ⟨b, hb, hbs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hall.and hwin)
  have hb' : (s₀ : ℝ) < b := hb
  set b' : ℝ := min b (s₀ + U) with hb'd
  have hsb : (s₀ : ℝ) < b' := lt_min hb' (by linarith)
  refine hno s₀ b'.toNNReal le_rfl (Real.lt_toNNReal_iff_coe_lt.2 hsb) ?_ ?_
  · refine le_trans (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 ?_)) hUζ.le
    push_cast; exact min_le_right _ _
  · rintro _ ⟨a, ha, rfl⟩
    have h1 : (a : ℝ) < b' := Real.lt_toNNReal_iff_coe_lt.1 ha.2
    have := (hbs ⟨NNReal.coe_lt_coe.2 ha.1, h1.trans_le (min_le_left _ _)⟩).1
    rwa [Real.toNNReal_coe] at this

end IGBlueprint.Lib.N27_3Fin
