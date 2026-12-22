import IGBlueprint.Lib.N27_4FinKit

/-!
# Node 27.4: the cap of a landing

`exists_cap`: a wedge at a contact, together with the future of the incoming line in its own
coordinate, gives in every small scale `c` a valid record cap. The segment read by the cap is the
rescaled future up to its first exit.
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
  {q : ℝ≥0 → ℂ} {κ : ℝ≥0 → ℝ≥0} {a b : Passage} {ζ ξ : ℝ≥0∞} {τ σ : ℝ → ℝ≥0} {S T : ℝ≥0} {c : ℝ}
  {V : ℝ ≃o ℝ} {L : ℂ → ℂ → ℝ} {Y : ℝ} {ua ub : ℝ≥0 → ℝ} {sx S₂ : ℝ≥0} {κi : ℝ≥0 → ℝ≥0}

/-- The cap in the scale `c`. -/
def theCap (W : ℂ → ℂ) (α : ℂ → ℝ) (L : ℂ → ℂ → ℝ) (ua ub : ℝ≥0 → ℝ) (s₁ t₁ tx : ℝ≥0) (c : ℝ) :
    RecordCap where
  chart := { r := 2, f := fun z => W (c * z), turn := fun z w => L (c * z) (c * w) }
  arg := fun z => α (c * z)
  old := ua s₁
  incoming := ub t₁
  finish := ub tx

namespace Kit

theorem c_ne (K : Kit e Γ Δ s₁ t₁ W α κ q a b ζ ξ τ σ S T c V L Y ua ub sx S₂ κi) : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 K.hc.ne'

theorem mem_bar (K : Kit e Γ Δ s₁ t₁ W α κ q a b ζ ξ τ σ S T c V L Y ua ub sx S₂ κi) : ∀ z ∈ closure (halfDisk 2), (c : ℂ) * z ∈ Hbar := fun _ hz =>
  scale_mem K.hc (closure_halfDisk_sub hz)

theorem mem_up (K : Kit e Γ Δ s₁ t₁ W α κ q a b ζ ξ τ σ S T c V L Y ua ub sx S₂ κi) : ∀ z ∈ halfDisk 2, (c : ℂ) * z ∈ QuantumZipper.H := fun z hz => by
  show (0 : ℝ) < ((c : ℂ) * z).im
  rw [Complex.im_ofReal_mul]; exact mul_pos K.hc hz.1

theorem inj_cap (K : Kit e Γ Δ s₁ t₁ W α κ q a b ζ ξ τ σ S T c V L Y ua ub sx S₂ κi) : InjOn (fun z => W (c * z)) (closure (halfDisk 2)) := fun z hz w hw hzw =>
  mul_left_cancel₀ K.c_ne (K.hWi (K.mem_bar z hz) (K.mem_bar w hw) hzw)

theorem c_inv (K : Kit e Γ Δ s₁ t₁ W α κ q a b ζ ξ τ σ S T c V L Y ua ub sx S₂ κi) (p : ℂ) : (c : ℂ) * (((c⁻¹ : ℝ) : ℂ) * p) = p := by
  rw [Complex.ofReal_inv, mul_inv_cancel_left₀ K.c_ne]

theorem scaled (K : Kit e Γ Δ s₁ t₁ W α κ q a b ζ ξ τ σ S T c V L Y ua ub sx S₂ κi) : ∀ p ∈ Hbar, ∀ ρ : ℝ, ‖p‖ ≤ ρ * c → ((c⁻¹ : ℝ) : ℂ) * p ∈ cdisk ρ := by
  intro p hp ρ hpc
  refine ⟨?_, ?_⟩
  · rw [Complex.im_ofReal_mul]; exact mul_nonneg (inv_nonneg.2 K.hc.le) hp
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 K.hc),
      inv_mul_le_iff₀ K.hc, mul_comm]
    exact hpc

theorem cap_inv (K : Kit e Γ Δ s₁ t₁ W α κ q a b ζ ξ τ σ S T c V L Y ua ub sx S₂ κi) (tx : ℝ≥0) : ∀ p ∈ Hbar, ‖p‖ ≤ 2 * c →
    (theCap W α L ua ub s₁ t₁ tx c).chart.inv (W p) = ((c⁻¹ : ℝ) : ℂ) * p := by
  intro p hp hpc
  have hmem : ((c⁻¹ : ℝ) : ℂ) * p ∈ closure (halfDisk 2) ∧
      (fun z => W (c * z)) (((c⁻¹ : ℝ) : ℂ) * p) = W p :=
    ⟨cdisk_sub_closure two_pos (K.scaled p hp 2 hpc), by
      show W (c * (((c⁻¹ : ℝ) : ℂ) * p)) = W p
      rw [K.c_inv]⟩
  have hsp := Classical.epsilon_spec (p := fun z => z ∈ closure (halfDisk 2) ∧ W (c * z) = W p)
    ⟨_, hmem⟩
  exact K.inj_cap hsp.1 hmem.1 (hsp.2.trans hmem.2.symm)

theorem fut_pos (K : Kit e Γ Δ s₁ t₁ W α κ q a b ζ ξ τ σ S T c V L Y ua ub sx S₂ κi) (hF : Fut W Δ t₁ q κ) (hb : Rides b Δ' ξ σ) :
    ∀ v ∈ Icc (ub t₁) (ub (κ sx)), v ∈ Ico (0 : ℝ) 1 ∧ t₁ ≤ σ v ∧ σ v ≤ κ sx ∧
      b.pos v = W (q (κi (σ v))) ∧ κ (κi (σ v)) = σ v := by
  intro v hv
  have hiu := K.hub _ K.h1T
  have hfu := K.hub _ K.h2T
  have hv' : v ∈ Ico (0 : ℝ) 1 := ⟨K.hi0.le.trans hv.1, hv.2.trans_lt hfu.1.2⟩
  have h1 : t₁ ≤ σ v := by rw [← hiu.2]; exact (hb.mono.le_iff_le hiu.1 hv').2 hv.1
  have h2 : σ v ≤ κ sx := by rw [← hfu.2]; exact (hb.mono.le_iff_le hv' hfu.1).2 hv.2
  exact ⟨hv', h1, h2, by rw [hF.read, K.hκi _ h1, K.hbp v hv' (h2.trans K.hκT)], K.hκi _ h1⟩

/-- The segment of the cap. -/
theorem cap_segment (K : Kit e Γ Δ s₁ t₁ W α κ q a b ζ ξ τ σ S T c V L Y ua ub sx S₂ κi) (hF : Fut W Δ t₁ q κ) (hb : Rides b Δ' ξ σ) :
    (theCap W α L ua ub s₁ t₁ (κ sx) c).segment b =
      Curve.ofFun fun u => pt (((c⁻¹ : ℝ) : ℂ) * q ((sx : ℝ) * u).toNNReal) := by
  have hub := K.hub
  have hubm := K.hubm
  have hsx0 := K.hsx0
  have hsx := K.hsx
  have hsxl := K.hsxl
  have hκi := K.hκi
  have h2T := K.h2T
  have hif := K.hif
  have hd : 0 < ub (κ sx) - ub t₁ := sub_pos.2 hif
  have hv : ∀ u ∈ Icc (0 : ℝ) 1, ub t₁ + u * (ub (κ sx) - ub t₁) ∈ Icc (ub t₁) (ub (κ sx)) :=
    fun u hu => ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  have hsx' : (0 : ℝ) < sx := hsx0
  let ψ : ℝ → ℝ := fun u => κi (σ (ub t₁ + u * (ub (κ sx) - ub t₁))) / sx
  have hle : ∀ u ∈ Icc (0 : ℝ) 1, κi (σ (ub t₁ + u * (ub (κ sx) - ub t₁))) ≤ sx := fun u hu => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := K.fut_pos hF hb _ (hv u hu)
    rw [← hF.mono.le_iff_le, h5]; exact h3
  have hψ : ∀ u : ℝ, (sx : ℝ) * ψ u = κi (σ (ub t₁ + u * (ub (κ sx) - ub t₁))) := fun u =>
    mul_div_cancel₀ _ hsx'.ne'
  show Curve.ofFun (fun u => pt ((theCap W α L ua ub s₁ t₁ (κ sx) c).chart.inv (b.pos (ub t₁ + u * (ub (κ sx) - ub t₁))))) = _
  refine ofFun_reparam (f := fun u => (theCap W α L ua ub s₁ t₁ (κ sx) c).chart.inv (b.pos (ub t₁ + u * (ub (κ sx) - ub t₁))))
    (g := fun u : ℝ => ((c⁻¹ : ℝ) : ℂ) * q ((sx : ℝ) * u).toNNReal) (ψ := ψ) ?_ ?_ ?_ ?_
  · exact (continuous_const.mul (hF.cont.comp (continuous_real_toNNReal.comp
      (continuous_const.mul continuous_id)))).continuousOn
  · intro u hu v hv' huv
    obtain ⟨h1, h2, h3, h4, h5⟩ := K.fut_pos hF hb _ (hv u hu)
    obtain ⟨g1, g2, g3, g4, g5⟩ := K.fut_pos hF hb _ (hv v hv')
    refine div_le_div_of_nonneg_right ?_ hsx'.le
    rw [NNReal.coe_le_coe, ← hF.mono.le_iff_le, h5, g5]
    exact hb.mono.monotoneOn h1 g1 (by nlinarith)
  · refine Subset.antisymm ?_ fun w hw => ?_
    · rintro _ ⟨u, hu, rfl⟩
      exact ⟨div_nonneg (NNReal.coe_nonneg _) hsx'.le, (div_le_one hsx').2 (hle u hu)⟩
    · obtain ⟨r, hr⟩ : ∃ r : ℝ≥0, (r : ℝ) = w * sx := ⟨⟨w * sx, mul_nonneg hw.1 hsx'.le⟩, rfl⟩
      have hrs : r ≤ sx := by rw [← NNReal.coe_le_coe, hr]; nlinarith [hw.2]
      have h1 : κ r ≤ κ sx := hF.mono.monotone hrs
      have h2 : t₁ ≤ κ r := by rw [← hF.start]; exact hF.mono.monotone bot_le
      have h3 := hub _ ((ENNReal.coe_le_coe.2 h1).trans_lt h2T)
      have h4 : ub t₁ ≤ ub (κ r) := (hubm _ _ ((ENNReal.coe_le_coe.2 h1).trans_lt h2T)).2 h2
      have h5 : ub (κ r) ≤ ub (κ sx) := (hubm _ _ h2T).2 h1
      refine ⟨(ub (κ r) - ub t₁) / (ub (κ sx) - ub t₁),
        ⟨div_nonneg (sub_nonneg.2 h4) hd.le, (div_le_one hd).2 (by linarith)⟩, ?_⟩
      show (κi (σ (ub t₁ + (ub (κ r) - ub t₁) / (ub (κ sx) - ub t₁) * (ub (κ sx) - ub t₁))) : ℝ) / sx = w
      rw [div_mul_cancel₀ _ hd.ne', add_sub_cancel, h3.2, hF.mono.injective (hκi _ h2), hr,
        mul_div_cancel_right₀ _ hsx'.ne']
  · intro u hu
    obtain ⟨h1, h2, h3, h4, h5⟩ := K.fut_pos hF hb _ (hv u hu)
    show (theCap W α L ua ub s₁ t₁ (κ sx) c).chart.inv _ = ((c⁻¹ : ℝ) : ℂ) * q ((sx : ℝ) * ψ u).toNNReal
    rw [hψ, Real.toNNReal_coe, h4]
    refine K.cap_inv _ _ (hF.up _) ?_
    rcases (hle u hu).lt_or_eq with h6 | h6
    · linarith [hsxl _ h6, K.hc]
    · rw [h6, hsx]; linarith [K.hc]

/-- The contacts read by the cap. -/
theorem cap_covers (K : Kit e Γ Δ s₁ t₁ W α κ q a b ζ ξ τ σ S T c V L Y ua ub sx S₂ κi) (h : Wedge e Γ Δ xb W α s₁ t₁) (hF : Fut W Δ t₁ q κ)
    (ha : Rides a Γ' ζ τ) (hb : Rides b Δ' ξ σ) {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) (hst : a.pos s = b.pos t) (hag : Γ' (τ s) = Γ (τ s)) {r : ℝ≥0}
    (hr : σ t = κ r) (hr' : ∀ r' ≤ r, ‖q r'‖ < c) :
    (theCap W α L ua ub s₁ t₁ (κ sx) c).covers a b s t := by
  have hm := K.hm
  have hΓi := K.hΓi
  have hΔi := K.hΔi
  have hc := K.hc
  have hsx := K.hsx
  have hW0 := K.hW0
  have hbp := K.hbp
  have hiu := K.hub _ K.h1T
  have hou := K.hua _ K.h1S
  have hfu := K.hub _ K.h2T
  have hrsx : r < sx := not_le.1 fun hle => (hr' sx hle).ne hsx
  have hκr : κ r < κ sx := hF.mono hrsx
  have ht₁r : t₁ ≤ κ r := by rw [← hF.start]; exact hF.mono.monotone bot_le
  have hs' := Ioo_subset_Ico_self hs
  have ht' := Ioo_subset_Ico_self ht
  have h1 : a.pos s = Γ (τ s) := by rw [ha.pos s hs', hag]
  have h2 : b.pos t = W (q r) := by rw [hbp t ht' (by rw [hr]; exact hκr.le.trans K.hκT), hr, hF.read]
  have h3 : (q r).im = 0 := by
    refine le_antisymm (not_lt.1 fun h3 => h.avoid (q r) h3 (τ s) ?_) (hF.up r)
    rw [← h1, hst, h2]
  obtain ⟨x, hx⟩ : ∃ x : ℝ, q r = x := ⟨(q r).re, Complex.ext rfl (by rw [h3, Complex.ofReal_im])⟩
  have hxc : |x| < c := by
    have := hr' r le_rfl
    rwa [hx, Complex.norm_real, Real.norm_eq_abs] at this
  have h4 : s₁ ≤ τ s := by
    have h5 : Γ (τ s) = W x := by rw [← h1, hst, h2, hx]
    rcases neg_or_pos e x with rfl | ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
    · rw [Complex.ofReal_zero, hW0, ← hm] at h5
      exact (hΓi h5).ge
    · rw [side_abs, abs_of_pos hu] at hxc
      obtain ⟨h6, h7⟩ := K.hpos hu (by linarith [K.hcY, hc])
      have h8 : W ((e.sign * u : ℝ) : ℂ) = Δ (κ r) := by rw [← hx, hF.read]
      have h9 := congrArg NNReal.toReal (hΔi (h7.symm.trans h8))
      rw [Real.coe_toNNReal _ (by linarith)] at h9
      have h10 : (t₁ : ℝ) ≤ κ r := ht₁r
      linarith [K.hVp hu]
    · rw [K.hneg hu.le] at h5
      rw [hΓi h5]
      exact le_ahead (neg_nonneg.2 (K.hVn hu.le))
  refine ⟨?_, ⟨?_, ?_⟩, hst, ?_⟩
  · show ua s₁ ≤ s
    rw [← ha.mono.le_iff_le hou.1 hs', hou.2]; exact h4
  · show ub t₁ ≤ t
    rw [← hb.mono.le_iff_le hiu.1 ht', hiu.2, hr]; exact ht₁r
  · show t < ub (κ sx)
    rw [← hb.mono.lt_iff_lt ht' hfu.1, hfu.2, hr]; exact hκr
  · refine ⟨((c⁻¹ * x : ℝ) : ℂ), ⟨c⁻¹ * x, ?_, rfl⟩, ?_⟩
    · show -1 < c⁻¹ * x ∧ c⁻¹ * x < 1
      rw [← abs_lt, abs_mul, abs_of_pos (inv_pos.2 hc), inv_mul_lt_iff₀ hc, mul_one]
      exact hxc
    · show W (c * ((c⁻¹ * x : ℝ) : ℂ)) = _
      rw [Complex.ofReal_mul, K.c_inv, ← hx, ← h2, hst]

end Kit

end IGBlueprint.Lib.N27_4Fin
