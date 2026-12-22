import IGBlueprint.Lib.N27_4FinRider
import IGBlueprint.S27OrderData
import IGBlueprint.Lib.N6_3Cut
import IGBlueprint.Lib.N6_3Nest

/-!
# Node 27.4: preparing the cap of a landing

`Kit`: the clocks, the two-point lift and the values of a wedge at a contact together with the future
of the incoming line in its own coordinate, in a small scale `c`. `exists_kit` constructs them.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_4Fin

open IGBlueprint
open QuantumZipper (Hbar)
open IGBlueprint.Lib.N6_3Nest (cdisk cdisk_sub_closure halfDisk_sub_cdisk isCompact_cdisk)

variable {e : Side} {Γ Δ Γ' Δ' : ℝ≥0 → ℂ} {s₁ t₁ : ℝ≥0} {xb : ℝ} {W : ℂ → ℂ} {α : ℂ → ℝ}
  {q : ℝ≥0 → ℂ} {κ : ℝ≥0 → ℝ≥0} {a b : Passage} {ζ ξ : ℝ≥0∞} {τ σ : ℝ → ℝ≥0}

/-- The future of the incoming line, read in the coordinate of the wedge. -/
structure Fut (W : ℂ → ℂ) (Δ : ℝ≥0 → ℂ) (t₁ : ℝ≥0) (q : ℝ≥0 → ℂ) (κ : ℝ≥0 → ℝ≥0) : Prop where
  cont : Continuous q
  zero : q 0 = 0
  up : ∀ s, q s ∈ Hbar
  far : Tendsto (fun s => ‖q s‖) atTop atTop
  mono : StrictMono κ
  start : κ 0 = t₁
  onto : ∀ t ≥ t₁, ∃ s, κ s = t
  read : ∀ s, W (q s) = Δ (κ s)

theorem Fut.exit (h : Fut W Δ t₁ q κ) {c : ℝ} (hc : 0 < c) :
    ∃ s : ℝ≥0, 0 < s ∧ ‖q s‖ = c ∧ ∀ r < s, ‖q r‖ < c := by
  have hn : Continuous fun s => ‖q s‖ := h.cont.norm
  let S := {s : ℝ≥0 | c ≤ ‖q s‖}
  have hS : IsClosed S := isClosed_le continuous_const hn
  have hne : S.Nonempty := (h.far.eventually (eventually_ge_atTop c)).exists
  have h1 : sInf S ∈ S := hS.csInf_mem hne (OrderBot.bddBelow _)
  have h2 : ∀ r < sInf S, ‖q r‖ < c := fun r hr => not_le.1 fun h3 => notMem_of_lt_csInf hr (OrderBot.bddBelow _) h3
  have h0 : 0 < sInf S := by
    refine lt_of_le_of_ne bot_le fun h3 => ?_
    have h4 : c ≤ ‖q (sInf S)‖ := h1
    rw [← h3, h.zero, norm_zero] at h4
    exact absurd h4 (not_le.2 hc)
  refine ⟨sInf S, h0, le_antisymm ?_ h1, h2⟩
  have : (𝓝[<] (sInf S)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, h0⟩
  exact le_of_tendsto (hn.continuousWithinAt.tendsto (s := Iio (sInf S)))
    (eventually_nhdsWithin_of_forall fun r hr => (h2 r hr).le)

theorem closure_halfDisk_sub {r : ℝ} : closure (halfDisk r) ⊆ cdisk r :=
  closure_minimal (halfDisk_sub_cdisk r) (isCompact_cdisk r).isClosed

theorem scale_mem {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : z ∈ cdisk 2) : (c : ℂ) * z ∈ Hbar := by
  show (0 : ℝ) ≤ ((c : ℂ) * z).im
  rw [Complex.im_ofReal_mul]; exact mul_nonneg hc.le hz.1

theorem mem_opp_ray {x : ℝ} (hx : x ∈ e.opp.ray) : ∃ t > 0, x = -(e.sign * t) ∧ |x| = t := by
  have h1 : 0 < e.opp.sign * x := hx
  cases e
  · refine ⟨x, by simpa [Side.opp, Side.sign] using h1, by simp [Side.sign], abs_of_pos ?_⟩
    simpa [Side.opp, Side.sign] using h1
  · refine ⟨-x, by simpa [Side.opp, Side.sign] using h1, by simp [Side.sign], abs_of_neg ?_⟩
    simpa [Side.opp, Side.sign] using h1

theorem opp_ray_of {t : ℝ} (ht : 0 < t) : -(e.sign * t) ∈ e.opp.ray := by
  show 0 < e.opp.sign * _
  cases e <;> simpa [Side.opp, Side.sign] using ht

theorem mem_ray {x : ℝ} (hx : x ∈ e.ray) : ∃ t > 0, x = e.sign * t ∧ |x| = t := by
  refine ⟨e.sign * x, hx, by rw [← mul_assoc, side_sq, one_mul], ?_⟩
  rw [← side_abs e x, abs_of_pos hx]

theorem ray_of {t : ℝ} (ht : 0 < t) : e.sign * t ∈ e.ray := by
  show 0 < e.sign * (e.sign * t)
  rw [← mul_assoc, side_sq, one_mul]; exact ht

/-- The first part of a curve, reparametrised. -/
theorem ofFun_reparam {f g : ℝ → ℂ} (hg : ContinuousOn g (Icc 0 1)) {ψ : ℝ → ℝ}
    (hm : MonotoneOn ψ (Icc 0 1)) (hs : ψ '' Icc 0 1 = Icc 0 1) (h : ∀ u ∈ Icc (0 : ℝ) 1, f u = g (ψ u)) :
    Curve.ofFun (fun u => pt (f u)) = Curve.ofFun fun u => pt (g u) := by
  have hmap : ∀ u ∈ Icc (0 : ℝ) 1, ψ u ∈ Icc (0 : ℝ) 1 := fun u hu => hs ▸ mem_image_of_mem ψ hu
  let φ : unitInterval → unitInterval := fun u => ⟨ψ u, hmap u u.2⟩
  have hφm : Monotone φ := fun u v huv => hm u.2 v.2 huv
  have hφs : Function.Surjective φ := fun w => by
    obtain ⟨u, hu, hw⟩ : (w : ℝ) ∈ ψ '' Icc 0 1 := by rw [hs]; exact w.2
    exact ⟨⟨u, hu⟩, Subtype.ext hw⟩
  have hφ : Continuous φ := hφm.continuous_of_surjective hφs
  have h0 : φ 0 = 0 := by
    obtain ⟨u, hu⟩ := hφs 0
    exact le_antisymm ((hφm (show 0 ≤ u from bot_le)).trans hu.le) bot_le
  have h1 : φ 1 = 1 := by
    obtain ⟨u, hu⟩ := hφs 1
    exact le_antisymm le_top (hu.symm.le.trans (hφm (show u ≤ 1 from le_top)))
  let Q : RawCurve := ⟨fun u => pt (g u), OnePoint.continuous_coe.comp (continuousOn_iff_continuous_domRestrict.1 hg)⟩
  let P : RawCurve := Q.comp ⟨φ, hφ⟩
  rw [N1_2.ofFun_eq_ofRaw (q := P) fun u => by rw [h u u.2]; rfl,
    N1_2.ofFun_eq_ofRaw (q := Q) fun u => rfl]
  exact N6_3.ofRaw_comp_mono hφ hφm h0 h1 fun u => rfl

/-- The clocks and values used for the cap. -/
structure Kit (e : Side) (Γ Δ : ℝ≥0 → ℂ) (s₁ t₁ : ℝ≥0) (W : ℂ → ℂ) (α : ℂ → ℝ)
    (κ : ℝ≥0 → ℝ≥0) (q : ℝ≥0 → ℂ) (a b : Passage) (ζ ξ : ℝ≥0∞) (τ σ : ℝ → ℝ≥0) (S T : ℝ≥0) (c : ℝ)
    (V : ℝ ≃o ℝ) (L : ℂ → ℂ → ℝ) (Y : ℝ) (ua ub : ℝ≥0 → ℝ) (sx S₂ : ℝ≥0) (κi : ℝ≥0 → ℝ≥0) : Prop where
  hV0 : V 0 = 0
  hm : Γ s₁ = Δ t₁
  hs₁ : 0 < s₁
  ht₁ : 0 < t₁
  hΓi : Function.Injective Γ
  hΔi : Function.Injective Δ
  hc : 0 < c
  hS : (S : ℝ≥0∞) < ζ
  hT : (T : ℝ≥0∞) < ξ
  hY0 : 0 < Y
  hcY : 2 * c < Y
  hL : PairLift Hbar W L
  hdiag : ∀ z ∈ QuantumZipper.H, Tendsto (L z) (𝓝[≠] z) (𝓝 (α z))
  hturn : L ((e.sign * Y : ℝ) : ℂ) 0 =
    (W 0 - W ((e.sign * Y : ℝ) : ℂ)).arg - (0 - ((e.sign * Y : ℝ) : ℂ)).arg
  hua : ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ → ua t ∈ Ico (0 : ℝ) 1 ∧ τ (ua t) = t
  hub : ∀ t : ℝ≥0, (t : ℝ≥0∞) < ξ → ub t ∈ Ico (0 : ℝ) 1 ∧ σ (ub t) = t
  hub' : ∀ v ∈ Ico (0 : ℝ) 1, ub (σ v) = v
  hubm : ∀ s t : ℝ≥0, (t : ℝ≥0∞) < ξ → (s < t → ub s < ub t) ∧ (s ≤ t → ub s ≤ ub t)
  hubc : ContinuousOn ub {t | (t : ℝ≥0∞) < ξ}
  hsx0 : 0 < sx
  hsx : ‖q sx‖ = c
  hsxl : ∀ r < sx, ‖q r‖ < c
  hκi : ∀ t ≥ t₁, κ (κi t) = t
  hW0 : W 0 = Δ t₁
  hWi : InjOn W Hbar
  hVp : ∀ {t : ℝ}, 0 < t → 0 < V t
  hVn : ∀ {t : ℝ}, 0 ≤ t → V (-t) ≤ 0
  hneg : ∀ {t : ℝ}, 0 ≤ t → W ((-(e.sign * t) : ℝ) : ℂ) = Γ ((s₁ : ℝ) + -V (-t)).toNNReal
  hVY : V Y = t₁
  hpos : ∀ {t : ℝ}, 0 < t → t ≤ Y →
    V t ≤ t₁ ∧ W ((e.sign * t : ℝ) : ℂ) = Δ ((t₁ : ℝ) - V t).toNNReal
  hS₂r : (S₂ : ℝ) = s₁ + -V (-(2 * c))
  hS₂S : S₂ < S
  hs₁S₂ : s₁ < S₂
  hκT : κ sx ≤ T
  ht₁κ : t₁ < κ sx
  h1S : (s₁ : ℝ≥0∞) < ζ
  h2S : (S₂ : ℝ≥0∞) < ζ
  h1T : (t₁ : ℝ≥0∞) < ξ
  h2T : (κ sx : ℝ≥0∞) < ξ
  hap : ∀ v ∈ Ico (0 : ℝ) 1, τ v ≤ S → a.pos v = Γ (τ v)
  hbp : ∀ v ∈ Ico (0 : ℝ) 1, σ v ≤ T → b.pos v = Δ (σ v)
  hub00 : ub 0 = 0
  hgateA : ∀ s : ℝ≥0, 0 < s → s ≤ S → a.gateArc (ua s)
  hgateB : b.gateArc (ub (κ sx))
  hi0 : 0 < ub t₁
  ho0 : 0 < ua s₁
  hif : ub t₁ < ub (κ sx)
  hbi : b.pos (ub t₁) = Δ t₁
  hao : a.pos (ua s₁) = Γ s₁
  hback : ∀ w : ℝ≥0, w ≤ t₁ → W ((e.sign * V.symm (t₁ - w) : ℝ) : ℂ) = Δ w
  hahead : ∀ w : ℝ≥0, s₁ ≤ w → W ((-(e.sign * -V.symm (s₁ - w)) : ℝ) : ℂ) = Γ w
  hsymm0 : V.symm 0 = 0

theorem exists_kit (h : Wedge e Γ Δ xb W α s₁ t₁) (hF : Fut W Δ t₁ q κ) (hm : Γ s₁ = Δ t₁)
    (hs₁ : 0 < s₁) (ht₁ : 0 < t₁) (hΔ0 : Δ 0 = xb) (hΓi : Function.Injective Γ)
    (hΔi : Function.Injective Δ) (hΓu : ∀ s > 0, 0 < (Γ s).im) (hΔu : ∀ t > 0, 0 < (Δ t).im)
    (ha : Rides a Γ' ζ τ) (hb : Rides b Δ' ξ σ) {S T : ℝ≥0} (hS : (S : ℝ≥0∞) < ζ) (hT : (T : ℝ≥0∞) < ξ)
    (hΓ' : ∀ s ≤ S, Γ' s = Γ s) (hΔ' : ∀ t ≤ T, Δ' t = Δ t) {c : ℝ} (hc : 0 < c)
    (hcY : ∀ Y : ℝ, W ((e.sign * Y : ℝ) : ℂ) = xb → 2 * c < Y)
    (hcS : W ((-(e.sign * (2 * c)) : ℝ) : ℂ) ∈ Γ '' Iio S)
    (hcT : ∀ s, (∀ r < s, ‖q r‖ < c) → κ s ≤ T) :
    ∃ V L Y ua ub sx S₂ κi, Kit e Γ Δ s₁ t₁ W α κ q a b ζ ξ τ σ S T c V L Y ua ub sx S₂ κi := by
  obtain ⟨V, hV0, hV⟩ := h.clock
  obtain ⟨L, Y, hY0, hWY, hL, hdiag, hturn⟩ := h.turn hm hΔ0 ht₁
  have hcY := hcY Y hWY
  obtain ⟨ua, hua, hua', huam, huac⟩ := ha.back
  obtain ⟨ub, hub, hub', hubm, hubc⟩ := hb.back
  obtain ⟨sx, hsx0, hsx, hsxl⟩ := hF.exit hc
  choose! κi hκi using hF.onto
  have hW0 : W 0 = Δ t₁ := by rw [← hF.zero, hF.read, hF.start]
  have hWi := bank_inj h.bank
  have ht₁' : (0 : ℝ) < t₁ := ht₁
  have hs₁' : (0 : ℝ) < s₁ := hs₁
  have h2c : 0 < 2 * c := by positivity
  have hcc : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  -- values on the two rays
  have hVp : ∀ {t : ℝ}, 0 < t → 0 < V t := fun ht => by rw [← hV0]; exact V.strictMono ht
  have hVn : ∀ {t : ℝ}, 0 ≤ t → V (-t) ≤ 0 := fun ht => by
    rw [← hV0]; exact V.monotone (neg_nonpos.2 ht)
  have hneg : ∀ {t : ℝ}, 0 ≤ t → W ((-(e.sign * t) : ℝ) : ℂ) = Γ ((s₁ : ℝ) + -V (-t)).toNNReal := by
    intro t ht
    rw [show -(e.sign * t) = e.sign * -t by ring, hV, rim_le (hVn ht)]
  have hVY : V Y = t₁ := by
    have h1 : W ((e.sign * V.symm t₁ : ℝ) : ℂ) = xb := by
      rw [hV, OrderIso.apply_symm_apply, rim_pos hm ht₁'.le, back_ge hΔ0 le_rfl, sub_self, mul_zero, add_zero]
    have h2 := hWi (real_mem_Hbar _) (real_mem_Hbar _) (h1.trans hWY.symm)
    have h3 := mul_left_cancel₀ (side_ne e) (Complex.ofReal_injective h2)
    rw [← h3, OrderIso.apply_symm_apply]
  have hpos : ∀ {t : ℝ}, 0 < t → t ≤ Y → V t ≤ t₁ ∧ W ((e.sign * t : ℝ) : ℂ) = Δ ((t₁ : ℝ) - V t).toNNReal := by
    intro t ht htY
    have h1 : V t ≤ t₁ := by rw [← hVY]; exact V.monotone htY
    exact ⟨h1, by rw [hV, rim_pos hm (hVp ht).le, back_le h1]⟩
  -- times
  obtain ⟨S₂, hS₂r⟩ : ∃ s : ℝ≥0, (s : ℝ) = s₁ + -V (-(2 * c)) :=
    ⟨_, Real.coe_toNNReal _ (add_nonneg s₁.coe_nonneg (neg_nonneg.2 (hVn h2c.le)))⟩
  have hS₂S : S₂ < S := by
    obtain ⟨s, hs, hs'⟩ := hcS
    rw [hneg h2c.le, ← hS₂r, Real.toNNReal_coe] at hs'
    exact hΓi hs' ▸ hs
  have hs₁S₂ : s₁ < S₂ := by
    rw [← NNReal.coe_lt_coe, hS₂r]
    have : V (-(2 * c)) < 0 := by rw [← hV0]; exact V.strictMono (by linarith)
    linarith
  have hlt : ∀ {s : ℝ≥0}, s ≤ S → (s : ℝ≥0∞) < ζ := fun hs => (ENNReal.coe_le_coe.2 hs).trans_lt hS
  have hlt' : ∀ {t : ℝ≥0}, t ≤ T → (t : ℝ≥0∞) < ξ := fun ht => (ENNReal.coe_le_coe.2 ht).trans_lt hT
  have hκT : κ sx ≤ T := hcT sx hsxl
  have ht₁κ : t₁ < κ sx := by rw [← hF.start]; exact hF.mono hsx0
  have hTt₁ : t₁ ≤ T := ht₁κ.le.trans hκT
  have h1S := hlt (hs₁S₂.trans hS₂S).le
  have h2S := hlt hS₂S.le
  have h1T := hlt' hTt₁
  have h2T := hlt' hκT
  have hap : ∀ v ∈ Ico (0 : ℝ) 1, τ v ≤ S → a.pos v = Γ (τ v) := fun v hv hvS => by
    rw [ha.pos v hv, hΓ' _ hvS]
  have hbp : ∀ v ∈ Ico (0 : ℝ) 1, σ v ≤ T → b.pos v = Δ (σ v) := fun v hv hvT => by
    rw [hb.pos v hv, hΔ' _ hvT]
  have hua0 : ∀ {s : ℝ≥0}, 0 < s → (s : ℝ≥0∞) < ζ → 0 < ua s := fun hs hs' => by
    have := (huam 0 _ hs').1 hs
    rwa [← ha.zero, hua' 0 (left_mem_Ico.2 one_pos)] at this
  have hub00 : ub 0 = 0 := by rw [← hb.zero, hub' 0 (left_mem_Ico.2 one_pos)]
  have hub0 : ∀ {s : ℝ≥0}, 0 < s → (s : ℝ≥0∞) < ξ → 0 < ub s := fun hs hs' => by
    have := (hubm 0 _ hs').1 hs
    rwa [hub00] at this
  have hgateA : ∀ s : ℝ≥0, 0 < s → s ≤ S → a.gateArc (ua s) := by
    intro s hs hsS
    have h1 := hua s (hlt hsS)
    refine ⟨hua0 hs (hlt hsS), h1.1.2, ha.posInj.mono (Icc_subset_Ico_right h1.1.2), ?_⟩
    intro v hv
    have hv' : v ∈ Ico (0 : ℝ) 1 := ⟨hv.1.le, hv.2.trans_lt h1.1.2⟩
    have h2 : τ v ≤ s := by rw [← h1.2]; exact (ha.mono.le_iff_le hv' h1.1).2 hv.2
    have h3 : 0 < τ v := by
      rw [← ha.zero]; exact (ha.mono.lt_iff_lt (left_mem_Ico.2 one_pos) hv').2 hv.1
    show (0 : ℝ) < (a.pos v).im
    rw [hap v hv' (h2.trans hsS)]
    exact hΓu _ h3
  have hgateB : b.gateArc (ub (κ sx)) := by
    have h1 := hub _ h2T
    refine ⟨hub0 (ht₁.trans ht₁κ) h2T, h1.1.2,
      hb.posInj.mono (Icc_subset_Ico_right h1.1.2), ?_⟩
    intro v hv
    have hv' : v ∈ Ico (0 : ℝ) 1 := ⟨hv.1.le, hv.2.trans_lt h1.1.2⟩
    have h2 : σ v ≤ κ sx := by rw [← h1.2]; exact (hb.mono.le_iff_le hv' h1.1).2 hv.2
    have h3 : 0 < σ v := by
      rw [← hb.zero]; exact (hb.mono.lt_iff_lt (left_mem_Ico.2 one_pos) hv').2 hv.1
    show (0 : ℝ) < (b.pos v).im
    rw [hbp v hv' (h2.trans hκT)]
    exact hΔu _ h3
  have hiu := hub _ h1T
  have hou := hua _ h1S
  have hfu := hub _ h2T
  have hi0 : 0 < ub t₁ := hub0 ht₁ h1T
  have ho0 : 0 < ua s₁ := hua0 hs₁ h1S
  have hif : ub t₁ < ub (κ sx) := (hubm _ _ h2T).1 ht₁κ
  have hbi : b.pos (ub t₁) = Δ t₁ := by rw [hbp _ hiu.1 (hiu.2.le.trans hTt₁), hiu.2]
  have hao : a.pos (ua s₁) = Γ s₁ := by
    rw [hap _ hou.1 (hou.2.le.trans (hs₁S₂.trans hS₂S).le), hou.2]
  have hback : ∀ w : ℝ≥0, w ≤ t₁ → W ((e.sign * V.symm (t₁ - w) : ℝ) : ℂ) = Δ w := by
    intro w hw
    have hw' : (w : ℝ) ≤ t₁ := hw
    rw [hV, OrderIso.apply_symm_apply, rim_pos hm (by linarith), back_time]
  have hahead : ∀ w : ℝ≥0, s₁ ≤ w → W ((-(e.sign * -V.symm (s₁ - w)) : ℝ) : ℂ) = Γ w := by
    intro w hw
    have hw' : (s₁ : ℝ) ≤ w := hw
    have h1 : V.symm (s₁ - w) ≤ 0 := by rw [OrderIso.symm_apply_le, hV0]; linarith
    rw [hneg (by linarith), neg_neg, OrderIso.apply_symm_apply]
    congr 1
    rw [show (s₁ : ℝ) + -(s₁ - w) = w by ring, Real.toNNReal_coe]
  have hsymm0 : V.symm 0 = 0 := by rw [← hV0, OrderIso.symm_apply_apply, hV0]
  exact ⟨V, L, Y, ua, ub, sx, S₂, κi, { hV0 := hV0, hm := hm, hs₁ := hs₁, ht₁ := ht₁, hΓi := hΓi, hΔi := hΔi, hc := hc, hS := hS, hT := hT, hY0 := hY0, hcY := hcY, hL := hL, hdiag := hdiag, hturn := hturn, hua := hua, hub := hub, hub' := hub', hubm := hubm, hubc := hubc, hsx0 := hsx0, hsx := hsx, hsxl := hsxl, hκi := hκi, hW0 := hW0, hWi := hWi, hVp := hVp, hVn := hVn, hneg := hneg, hVY := hVY, hpos := hpos, hS₂r := hS₂r, hS₂S := hS₂S, hs₁S₂ := hs₁S₂, hκT := hκT, ht₁κ := ht₁κ, h1S := h1S, h2S := h2S, h1T := h1T, h2T := h2T, hap := hap, hbp := hbp, hub00 := hub00, hgateA := hgateA, hgateB := hgateB, hi0 := hi0, ho0 := ho0, hif := hif, hbi := hbi, hao := hao, hback := hback, hahead := hahead, hsymm0 := hsymm0 }⟩

end IGBlueprint.Lib.N27_4Fin
