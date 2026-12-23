import IGBlueprint.Lib.N72_8FinRidTim
import IGBlueprint.Lib.N72_8FinRidMrk

/-!
# Node 72.8, `Goi.TwinStep`: the two strands go on together

`Link.next`: the two linked strands agree through the map between their planes beyond the common tip. At a common good time just before the tip both rests are samples of the rigid
carrier, and their fields agree through the coordinate change of `N72_8FinRidTrn` in a half disc whose size does not depend on that time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real ComplexConjugate ComplexOrder

namespace IGBlueprint.Lib.N72_8Fin.Rid

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N43_1Fin (Rst tr)
open IGBlueprint.Lib.N62_4 (openingWord)
open IGBlueprint.Lib.N62_8Fin (Sample Rigid Reads later)
open IGBlueprint.Lib.N27_4Fin (zipMap zipArg)
open QuantumZipper (Hbar)

variable {C : Set Sample} {k : ℝ} {v w : Word} {X Y Z Z' : Stage} {h₁ h₂ : HField} {Ψ : ℂ → ℂ} {α : ℂ → ℝ} {s₀ s₁ δ s ρ : ℝ} {μ : ℝ → ℝ}

namespace Link

variable (h : Link C k v w X Y h₁ h₂ Ψ α s₀ s₁ δ μ)
include h

/-- A time after `s` on the clock of the rest. -/
theorem rest_time (hs : s ∈ Icc s₀ s₁) (q : ℝ≥0) : s.toNNReal + q = (s + q).toNNReal := by
  rw [Real.toNNReal_add (h.lowX.trans_le hs.1).le q.coe_nonneg, Real.toNNReal_coe]

theorem rest_timeY (hs : s ∈ Icc s₀ s₁) (q : ℝ≥0) : (μ s).toNNReal + q = (μ s + q).toNNReal := by
  rw [Real.toNNReal_add (h.posY hs).le q.coe_nonneg, Real.toNNReal_coe]

/-- **The rest of `X` goes to the rest of `Y`**, on their clocks. -/
theorem rest_run (hs : s ∈ Icc s₀ s₁) (hf : Fits X s₁ δ s ρ) (R : Rst X Z s.toNNReal) (R' : Rst Y Z' (μ s).toNNReal) {q : ℝ} (hq : q ∈ Ioc s s₁) (hn : ‖Z.η (q - s).toNNReal‖ < ρ) :
    lchg Ψ X Y μ s (Z.η (q - s).toNNReal) = Z'.η (μ q - μ s).toNNReal ∧ (((μ q - μ s).toNNReal : ℝ≥0) : ℝ≥0∞) < Z'.life := by
  have hU := h.link_over hs hf
  have hq' : q ∈ Icc s₀ s₁ := ⟨hs.1.trans hq.1.le, hq.2⟩
  have hμ : μ s < μ q := h.mono hs hq' hq.1
  have e1 : ((q - s).toNNReal : ℝ) = q - s := Real.coe_toNNReal _ (by linarith [hq.1])
  have e2 : ((μ q - μ s).toNNReal : ℝ) = μ q - μ s := Real.coe_toNNReal _ (by linarith)
  have t1 : s.toNNReal + (q - s).toNNReal = q.toNNReal := by rw [h.rest_time hs, e1, add_sub_cancel]
  have t2 : (μ s).toNNReal + (μ q - μ s).toNNReal = (μ q).toNNReal := by rw [h.rest_timeY hs, e2, add_sub_cancel]
  have hl : (((μ q - μ s).toNNReal : ℝ≥0) : ℝ≥0∞) < Z'.life := by
    have := h.ltY hq'
    rw [← t2, ENNReal.coe_add, add_comm] at this
    rw [R'.life]; exact lt_tsub_iff_right.2 this
  refine ⟨?_, hl⟩
  have hr := h.run q hq'
  have z1 : Z.η (q - s).toNNReal ∈ H := (R.future (Real.toNNReal_pos.2 (by linarith [hq.1])) (by rw [t1]; exact h.ltX hq') (by rw [t1]; exact h.up hr.1)).1
  have z2 : Z'.η (μ q - μ s).toNNReal ∈ H := (R'.future (Real.toNNReal_pos.2 (by linarith)) (by rw [t2]; exact h.ltY hq') (by
    rw [t2]; show tr Y (μ q) ∈ H; rw [hr.2]; exact h.maps hr.1)).1
  have zb := mem_ball_zero_iff.2 hn
  refine (h.plY hs).inj (N59_1Fin.trans_mem hU zb z1) z2 ?_
  rw [loc_trans_eq (h.link_loc hs hf) (h.plY hs) hU zb (N59_1Fin.H_sub z1), h.fst_run hs R ⟨hq.1.le, hq.2⟩, zip_rest h.rY R' hl.le, t2]
  rfl

/-- **The coordinate change fixes the root.** -/
theorem lchg_zero (hs : s ∈ Ico s₀ s₁) (hρ : 0 < ρ) (hf : Fits X s₁ δ s ρ) (R : Rst X Z s.toNNReal) (R' : Rst Y Z' (μ s).toNNReal) : lchg Ψ X Y μ s 0 = 0 := by
  have hs' : s ∈ Icc s₀ s₁ := Ico_subset_Icc_self hs
  have hU := h.link_over hs' hf
  have hηc : Continuous Z.η := N2_5.continuous_eta_of_generated R.gb
  have hηc' : Continuous Z'.η := N2_5.continuous_eta_of_generated R'.gb
  have c0 : ContinuousAt (lchg Ψ X Y μ s) 0 := ((loc_trans_diff (h.link_loc hs' hf) (h.plY hs') hU).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hρ))).continuousAt
  have l1 : Tendsto (fun q : ℝ => Z.η (q - s).toNNReal) (𝓝[>] s) (𝓝 0) := by
    have h1 : Continuous fun q : ℝ => Z.η (q - s).toNNReal := by fun_prop
    have h2 := h1.tendsto s
    rw [sub_self, Real.toNNReal_zero, R.gb.1.1] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have l2 : Tendsto (fun q : ℝ => Z'.η (μ q - μ s).toNNReal) (𝓝[>] s) (𝓝 0) := by
    have h1 : ContinuousWithinAt μ (Ioo s s₁) s := (h.cont s hs').mono fun q hq => ⟨hs.1.trans hq.1.le, hq.2.le⟩
    have h2 : Tendsto μ (𝓝[>] s) (𝓝 (μ s)) := by rw [← nhdsWithin_Ioo_eq_nhdsGT hs.2]; exact h1
    have h3 : Continuous fun x : ℝ => Z'.η (x - μ s).toNNReal := by fun_prop
    have h4 := h3.tendsto (μ s)
    rw [sub_self, Real.toNNReal_zero, R'.gb.1.1] at h4
    exact h4.comp h2
  refine tendsto_nhds_unique ((c0.tendsto.comp l1).congr' ?_) l2
  filter_upwards [l1.eventually (ball_mem_nhds 0 hρ), Ioo_mem_nhdsGT hs.2] with q hq hq'
  exact (h.rest_run hs' hf R R' ⟨hq'.1, hq'.2.le⟩ (mem_ball_zero_iff.1 hq)).1

/-- There is no mark of the rest of `X` in the half disc. -/
theorem no_mark (hs : s ∈ Icc s₀ s₁) (hf : Fits X s₁ δ s ρ) {e : Side} {y : ℝ} (hy : y ∈ (X.reword v s.toNNReal).sites e) (hn : |y| < ρ) : False := by
  have h1 := mark_real h.rX (h.posX hs) (h.ltX hs) hy
  have h2 : 0 < (zipMap X s.toNNReal y).im := h.up (hf y (N59_1Fin.real_mem y) (by rwa [Complex.norm_real, Real.norm_eq_abs]))
  exact h2.ne' h1

/-- There is no mark of the rest of `Y` in the image of the half disc. -/
theorem no_markY (hs : s ∈ Icc s₀ s₁) (hf : Fits X s₁ δ s ρ) {e : Side} {y u : ℝ} (hy : y ∈ (Y.reword w (μ s).toNNReal).sites e) (hn : |u| < ρ) (hu : y = (lchg Ψ X Y μ s u).re) : False := by
  have hU := h.link_over hs hf
  have hL := h.link_loc hs hf
  have hB := h.plY hs
  have ub : (u : ℂ) ∈ ball (0 : ℂ) ρ := real_ball.2 hn
  have h1 := mark_real h.rY (Real.toNNReal_pos.2 (h.posY hs)) (h.ltY hs) hy
  have h2 : lchg Ψ X Y μ s u = y := by rw [hu]; exact N59_1Fin.real_of (loc_trans_real hL hB hU ub)
  rw [← h2, loc_trans_eq hL hB hU ub (N59_1Fin.real_mem u)] at h1
  have h3 : 0 < (fst' Ψ X s u).im := h.maps (hf u (N59_1Fin.real_mem u) (by rwa [Complex.norm_real, Real.norm_eq_abs]))
  exact h3.ne' h1

/-- **The rests of the two strands agree** through the coordinate change, up to the radius `ρ / 2`. -/
theorem rests_go (hR : Rigid k C) (hC : ∀ p ∈ C, Reads k p.1 p.2.2) (hs : s ∈ Ico s₀ s₁) (hρ : 0 < ρ) (hf : Fits X s₁ δ s ρ) (G₁ : Good C k v X h₁ s.toNNReal)
    (G₂ : Good C k w Y h₂ (μ s).toNNReal) : ∃ t₁ ∈ Ioo (0 : ℝ) 1, ∃ σ : ℝ → ℝ, σ 0 = 0 ∧ ContinuousOn σ (Icc 0 t₁) ∧ StrictMonoOn σ (Icc 0 t₁) ∧ MapsTo σ (Icc 0 t₁) (Ico 0 1) ∧
      (∀ u ∈ Icc 0 t₁, ∃ z : ℂ, 0 ≤ z.im ∧ ‖z‖ < ρ ∧ (later X v s.toNNReal).path.run u = pt z ∧ (later Y w (μ s).toNNReal).path.run (σ u) = pt (lchg Ψ X Y μ s z)) ∧
      ∃ z : ℂ, (later X v s.toNNReal).path.run t₁ = pt z ∧ ρ / 2 ≤ ‖z‖ := by
  have hs' : s ∈ Icc s₀ s₁ := Ico_subset_Icc_self hs
  have hU := h.link_over hs' hf
  have hL := h.link_loc hs' hf
  have hB := h.plY hs'
  obtain ⟨R, m₁⟩ := G₁
  obtain ⟨R', m₂⟩ := G₂
  have h0 := h.lchg_zero hs hρ hf R R'
  have hd := loc_trans_diff hL hB hU
  have hi := loc_trans_inj hL hB hU
  have hr : ∀ x : ℝ, (x : ℂ) ∈ ball (0 : ℂ) ρ → (lchg Ψ X Y μ s x).im = 0 ∧ 0 < deriv (lchg Ψ X Y μ s) x := fun x hx =>
    ⟨loc_trans_real hL hB hU hx, loc_trans_deriv hL hB hU hx⟩
  have hH : MapsTo (lchg Ψ X Y μ s) (halfDisk ρ) H := fun z hz => N59_1Fin.trans_mem hU hz.2 hz.1
  have hl' := loc_trans_lift hL hB hU
  have hD : halfDisk ρ ⊆ ball (0 : ℂ) ρ ∩ H := fun z hz => ⟨hz.2, hz.1⟩
  have hl : Lift (halfDisk ρ) (lchg Ψ X Y μ s) (lturn Ψ α X Y μ s) := ⟨hl'.1.mono hD, fun z hz => hl'.2 z (hD hz)⟩
  have n₁ : ∀ e, (0 : ℝ) ∉ (X.reword v s.toNNReal).sites e := fun e he => h.no_mark hs' hf he (by rwa [abs_zero])
  have n₂ : ∀ e, (0 : ℝ) ∉ (Y.reword w (μ s).toNNReal).sites e := fun e he => h.no_markY hs' hf he (u := 0) (by rwa [abs_zero]) (by
    rw [Complex.ofReal_zero, h0, Complex.zero_re])
  obtain ⟨ϑ, t1, t2, t3⟩ := exists_theta hρ hd hi hr
  have hfld := field_theta (hC _ m₁) (hC _ m₂) (by rw [cum_none (n₁ _), cum_none (n₂ _)]) hρ hd hi h0 (fun z hz => (loc_im_sign hL hB hU hz).2.1) hH hr hl t1 t2 t3
    (h.link_field hs' hf)
  rw [N4_6Lifted.liftedFuture_eq R.ga R.gb R.Wa R.Wb R.a0 R.b0 R.pos R.lt R.life R.shift] at m₁
  rw [N4_6Lifted.liftedFuture_eq R'.ga R'.gb R'.Wa R'.Wb R'.a0 R'.b0 R'.pos R'.lt R'.life R'.shift] at m₂
  exact hR _ _ _ _ _ _ m₁ m₂ (opening_none n₁ n₂) (lchg Ψ X Y μ s) ϑ ρ hρ hd hi h0 hH t1 t2 (fun x hx => ⟨(hr x (real_ball.2 hx)).1, t3 x (real_ball.2 hx)⟩)
    (fun e y hy hn => (h.no_mark hs' hf hy hn).elim) (fun e y hy u hu hyu => (h.no_markY hs' hf hy hu hyu).elim) hfld (ρ / 2) ⟨by positivity, by linarith⟩

/-- **The two strands go on together** beyond the common tip. -/
theorem next (hR : Rigid k C) (hC : ∀ p ∈ C, Reads k p.1 p.2.2) (hw : w.ready) : ∃ b > 0, ∃ q q' : ℝ → ℝ, ContinuousOn q (Icc 0 b) ∧ StrictMonoOn q (Icc 0 b) ∧ q 0 = s₁ ∧
    ContinuousOn q' (Icc 0 b) ∧ StrictMonoOn q' (Icc 0 b) ∧ q' 0 = μ s₁ ∧ ∀ u ∈ Icc 0 b, tr X (q u) ∈ ball (tr X s₁) δ ∧ tr Y (q' u) = Ψ (tr X (q u)) := by
  obtain ⟨ρ, hρ, d₁, hd₁, hfit⟩ := h.near_fits
  obtain ⟨d₂, hd₂, hsm⟩ := rest_small h.rX h.highX (show 0 < ρ / 2 by positivity)
  obtain ⟨s, hs, hsd, G₁, G₂⟩ := h.common hw (lt_min hd₁ hd₂)
  have hs' : s ∈ Icc s₀ s₁ := Ioo_subset_Icc_self hs
  have hf := hfit s ⟨by linarith [min_le_left d₁ d₂], hs.2⟩
  have h0s : 0 < s := h.lowX.trans hs.1
  have m1 : s₁ ∈ Icc s₀ s₁ := ⟨h.lt.le, le_rfl⟩
  have R := G₁.1
  have R' := G₂.1
  obtain ⟨t₁, ht₁, σ, -, σc, σm, σI, hrun, z₁, e₁, hz₁⟩ := h.rests_go hR hC (Ioo_subset_Ico_self hs) hρ hf G₁ G₂
  obtain ⟨τ, D, hτ⟩ := rst_clock h.rX R
  obtain ⟨τ', D', hτ'⟩ := rst_clock h.rY R'
  set Z := later X v s.toNNReal with hZ
  set Z' := later Y w (μ s).toNNReal with hZ'
  have hU := h.link_over hs' hf
  have hL := h.link_loc hs' hf
  have hB := h.plY hs'
  have hsub : Icc 0 t₁ ⊆ Ico (0 : ℝ) 1 := fun u hu => ⟨hu.1, hu.2.trans_lt ht₁.2⟩
  -- the clocks agree through the coordinate change
  have key : ∀ u ∈ Icc 0 t₁, Z.η (τ u) ∈ Hbar ∧ ‖Z.η (τ u)‖ < ρ ∧ Z'.η (τ' (σ u)) = lchg Ψ X Y μ s (Z.η (τ u)) := fun u hu => by
    obtain ⟨z, a1, a2, a3, a4⟩ := hrun u hu
    rw [hτ u (hsub hu)] at a3
    rw [hτ' _ (σI hu)] at a4
    have a5 : Z.η (τ u) = z := OnePoint.coe_injective a3
    rw [a5]
    exact ⟨a1, a2, OnePoint.coe_injective a4⟩
  set T := (s₁ - s).toNNReal with hT
  have hcT : (T : ℝ) = s₁ - s := Real.coe_toNNReal _ (by linarith [hs.2])
  have hup : ∀ q ∈ Ioc s s₁, tr X q ∈ H := fun q hq => h.up (h.run q ⟨hs.1.le.trans hq.1.le, hq.2⟩).1
  have hsmall : ∀ u : ℝ≥0, s + u ≤ s₁ → ‖Z.η u‖ < ρ / 2 := hsm s ⟨by linarith [min_le_right d₁ d₂], hs.2⟩ h0s Z R hup
  have ht1 : t₁ ∈ Icc 0 t₁ := ⟨ht₁.1.le, le_rfl⟩
  have hTt : T < τ t₁ := by
    by_contra hn
    have h1 := hsmall (τ t₁) (by have := NNReal.coe_le_coe.2 (not_lt.1 hn); rw [hcT] at this; linarith)
    rw [hτ t₁ (hsub ht1)] at e₁
    rw [show Z.η (τ t₁) = z₁ from OnePoint.coe_injective e₁] at h1
    linarith
  obtain ⟨u₀, hu₀, eT⟩ := D.surj T ((ENNReal.coe_lt_coe.2 hTt).trans (D.lt t₁ (hsub ht1)))
  have hu1 : u₀ < t₁ := by
    by_contra hn
    have := D.mono.monotoneOn (hsub ht1) hu₀ (not_lt.1 hn)
    rw [eT] at this; exact absurd hTt (not_lt.2 this)
  have hu0 : u₀ ∈ Icc 0 t₁ := ⟨hu₀.1, hu1.le⟩
  -- the time of the tip on the clock of `Y`
  have eT' : ((τ' (σ u₀) : ℝ≥0) : ℝ) = μ s₁ - μ s := by
    obtain ⟨b1, b2⟩ := h.rest_run hs' hf R R' (q := s₁) ⟨hs.2, le_rfl⟩ ((hsmall T (by rw [hcT]; linarith)).trans (by linarith))
    have b3 := (key u₀ hu0).2.2
    rw [eT, b1] at b3
    rw [rst_inj h.rY R' (D'.lt _ (σI hu0)) b2 b3]
    exact Real.coe_toNNReal _ (sub_nonneg.2 (h.mono.monotoneOn hs' m1 hs.2.le))
  have hsh : MapsTo (fun x => u₀ + x) (Icc 0 (t₁ - u₀)) (Icc 0 t₁) := fun x hx => ⟨by linarith [hx.1, hu₀.1], by linarith [hx.2]⟩
  have hcsh : ContinuousOn (fun x : ℝ => u₀ + x) (Icc 0 (t₁ - u₀)) := by fun_prop
  refine ⟨t₁ - u₀, by linarith, fun x => s + τ (u₀ + x), fun x => μ s + τ' (σ (u₀ + x)), ?_, ?_, ?_, ?_, ?_, ?_, fun x hx => ?_⟩
  · exact continuousOn_const.add (NNReal.continuous_coe.comp_continuousOn ((D.cont.mono hsub).comp hcsh hsh))
  · intro x hx y hy hxy
    have := NNReal.coe_lt_coe.2 (D.mono (hsub (hsh hx)) (hsub (hsh hy)) (show u₀ + x < u₀ + y by linarith))
    show s + _ < s + _
    linarith
  · show s + (τ (u₀ + 0) : ℝ) = s₁
    rw [add_zero, eT, hcT]; ring
  · exact continuousOn_const.add (NNReal.continuous_coe.comp_continuousOn (D'.cont.comp (σc.comp hcsh hsh) fun x hx => σI (hsh hx)))
  · intro x hx y hy hxy
    have := NNReal.coe_lt_coe.2 (D'.mono (σI (hsh hx)) (σI (hsh hy)) (σm (hsh hx) (hsh hy) (show u₀ + x < u₀ + y by linarith)))
    show μ s + _ < μ s + _
    linarith
  · show μ s + (τ' (σ (u₀ + 0)) : ℝ) = μ s₁
    rw [add_zero, eT']; ring
  · have hx' := hsh hx
    obtain ⟨c1, c2, c3⟩ := key _ hx'
    have d1 : tr X (s + τ (u₀ + x)) = zipMap X s.toNNReal (Z.η (τ (u₀ + x))) := by
      rw [zip_rest h.rX R (D.lt _ (hsub hx')).le, h.rest_time hs']; rfl
    have d2 : tr Y (μ s + τ' (σ (u₀ + x))) = zipMap Y (μ s).toNNReal (Z'.η (τ' (σ (u₀ + x)))) := by
      rw [zip_rest h.rY R' (D'.lt _ (σI hx')).le, h.rest_timeY hs']; rfl
    show tr X (s + τ (u₀ + x)) ∈ _ ∧ tr Y (μ s + τ' (σ (u₀ + x))) = Ψ (tr X (s + τ (u₀ + x)))
    rw [d1, d2, c3, loc_trans_eq hL hB hU (mem_ball_zero_iff.2 c2) c1]
    exact ⟨hf _ c1 c2, rfl⟩

end Link

end IGBlueprint.Lib.N72_8Fin.Rid
