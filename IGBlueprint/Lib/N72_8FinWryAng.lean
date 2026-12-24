import IGBlueprint.Lib.N72_8FinRidMee
import IGBlueprint.Lib.N69_2FinStaGrm
import IGBlueprint.Lib.N72_8FinRidDefs

/-!
# Node 72.8, `WallRay`: the angle of a ride

`ride_turn`: if a simple curve rides at one time on strands of two angles in one field, then the two angles differ by a number of turns. The rests of the two strands at a common good time
are samples of the carrier; their fields agree up to the constant of the angles, and the heights at the root fix this constant up to turns.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real ComplexConjugate ComplexOrder

namespace IGBlueprint.Lib.N72_8Fin.Wry

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N43_1Fin (Rst tr)
open IGBlueprint.Lib.N62_8Fin (Sample Rigid Reads bv_shift cap_pts later)
open IGBlueprint.Lib.N59_2Fin (RH LocalRead points_half isOpen_uh)
open QuantumZipper (Hbar)
open Goi (Ride Rides)
open Rid

/-- **The constant is a number of turns**: if the fields of two samples agree through `P` up to the constant `e`, then `e` is a number of turns. (Proof: ADAPTED COPY of `Rid.field_theta`.) -/
theorem field_turn {k : ℝ} {w₁ w₂ : Word} {g₁ g₂ : HField} {P : ℂ → ℂ} {R e : ℝ} (hR₁ : Reads k w₁ g₁) (hR₂ : Reads k w₂ g₂) (hcum : w₁.cum .right 0 = w₂.cum .right 0) (hR : 0 < R)
    (hd : DifferentiableOn ℂ P (ball 0 R)) (hi : InjOn P (ball 0 R)) (h0 : P 0 = 0) (hsg : ∀ z ∈ ball (0 : ℂ) R, z.im < 0 → (P z).im < 0) (hH : MapsTo P (halfDisk R) H)
    (hr : ∀ x : ℝ, (x : ℂ) ∈ ball (0 : ℂ) R → (P x).im = 0 ∧ 0 < deriv P x) {β : ℂ → ℝ} (hl : Lift (halfDisk R) P β) {ϑ : ℂ → ℂ} (hϑ : DifferentiableOn ℂ ϑ (ball 0 R))
    (he : ∀ z ∈ ball (0 : ℂ) R, Complex.exp (ϑ z) = deriv P z) (hϑr : ∀ x : ℝ, (x : ℂ) ∈ ball (0 : ℂ) R → (ϑ x).im = 0)
    (hf : restrictField (hCap R) g₁ = shift (coordField (hCap R) P β (chi k) g₂) e) : ∃ n : ℤ, e = chi k * (n * (2 * π)) := by
  have h00 : ((0 : ℝ) : ℂ) = 0 := Complex.ofReal_zero
  have hne : ∀ z ∈ ball (0 : ℂ) R, deriv P z ≠ 0 := fun z hz => QuantumZipper.CA.Koebe.deriv_ne_zero_of_injOn isOpen_ball hd hi hz
  have harg : ∀ z ∈ ball (0 : ℂ) R, ArgOf (ϑ z).im (deriv P z) := fun z hz => by
    refine ⟨hne z hz, ?_⟩
    rw [← he z hz, Complex.norm_exp, cis, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    apply Complex.ext <;> simp
  have hϑc : ContinuousOn (fun z => (ϑ z).im) (ball (0 : ℂ) R) := Complex.continuous_im.comp_continuousOn hϑ.continuousOn
  have hsub : halfDisk R ⊆ ball (0 : ℂ) R := fun z hz => hz.2
  have hDc : IsPreconnected (halfDisk R) := ((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected
  set z0 : ℂ := (R / 2 : ℝ) * Complex.I with hz0
  have hz0D : z0 ∈ halfDisk R := by
    refine ⟨show 0 < z0.im by simp [hz0, hR], ?_⟩
    rw [mem_ball_zero_iff, hz0, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  obtain ⟨n, hn⟩ := N4_1Gap.argOf_turns (hl.2 z0 hz0D) (harg z0 (hsub hz0D))
  have key : ∀ z ∈ halfDisk R, β z = (ϑ z).im + n * (2 * π) := fun z hz => by
    have h4 := N4_1Gap.lifts_sub_const hDc hl.1 (hϑc.mono hsub) (fun z hz => ⟨hl.2 z hz, harg z (hsub hz)⟩) hz hz0D
    rw [hn] at h4
    linarith
  -- a small disc with a derivative of positive real part
  have hdd : DifferentiableOn ℂ (deriv P) (ball 0 R) := hd.deriv isOpen_ball
  have hpos : 0 < (deriv P 0).re := by
    have := (hr 0 (by rw [h00]; exact mem_ball_self hR)).2
    rw [h00, Complex.lt_def] at this; exact this.1
  obtain ⟨δ, hδ, hre⟩ := Metric.eventually_nhds_iff.1 ((Complex.continuous_re.continuousAt.comp
    (hdd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hR))).continuousAt).eventually (lt_mem_nhds hpos))
  set r := min R δ with hrd
  have hr0 : 0 < r := lt_min hR hδ
  have hB : ball ((0 : ℝ) : ℂ) r ⊆ ball (0 : ℂ) R := by rw [h00]; exact ball_subset_ball (min_le_left _ _)
  have hre' : ∀ z ∈ ball ((0 : ℝ) : ℂ) r, 0 < (deriv P z).re := fun z hz => hre (by rw [h00] at hz; exact (mem_ball.1 hz).trans_le (min_le_right _ _))
  have hRH : RH P 0 r := ⟨hd.mono hB, fun x hx => (hr x (hB hx)).1⟩
  have hcg := N59_2Fin.continuousOn_arg_deriv hRH hre'
  have key2 : ∀ z ∈ ball ((0 : ℝ) : ℂ) r, (ϑ z).im = Complex.arg (deriv P z) := fun z hz => by
    have h4 := N4_1Gap.lifts_sub_const (convex_ball _ _).isPreconnected (hϑc.mono hB) hcg (fun z hz => ⟨harg z (hB hz), N59_2Fin.argOf_principal (hne z (hB hz))⟩) hz (mem_ball_self hr0)
    rw [hϑr 0 (hB (mem_ball_self hr0)), N59_2Fin.arg_deriv_real hRH hre' 0 (mem_ball_self hr0)] at h4
    linarith
  -- the number of turns, by the heights at the root
  obtain ⟨ε₁, hε₁, r₁⟩ := N69_2Fin.read_root hR₁
  obtain ⟨ε₂, hε₂, r₂⟩ := N69_2Fin.read_root hR₂
  obtain ⟨Ψ, r', ρ, hr', -, hg⟩ := N59_2Fin.exists_germ hr0 hRH (fun z hz h => hsg z (hB hz) h) hre'
  have hq : (P ((0 : ℝ) : ℂ)).re = 0 := by rw [h00, h0]; rfl
  rw [hq] at hg
  obtain ⟨ε₃, hε₃, r₃⟩ := N59_2Fin.read_transfer (F' := P) (L' := β) r₂ hε₂ hg hr' hr0 n (fun z _ => rfl) fun z hz => by
    rw [key z ⟨hz.2, hB hz.1⟩, key2 z hz.1, zero_add]
  set ε := min (min ε₁ ε₃) R with hεd
  have hε : 0 < ε := lt_min (lt_min hε₁ hε₃) hR
  have q₁ := (r₁.shrink ((min_le_left _ _).trans (min_le_left _ _) : ε ≤ ε₁)).2.2.2 .right
  have q₃ := (r₃.shrink ((min_le_left _ _).trans (min_le_right _ _) : ε ≤ ε₃)).2.2.2 .right
  have hUp := points_half 0 ε
  have hUr : win (ball ((0 : ℝ) : ℂ) ε ∩ H) ≤ hCap R := fun z hz => by
    have h1 : z ∈ points (win (ball ((0 : ℝ) : ℂ) ε ∩ H)) := hz
    rw [hUp, h00] at h1
    have h2 : z ∈ points (hCap R) := by rw [cap_pts]; exact ⟨h1.2, ball_subset_ball (min_le_right _ _) h1.1⟩
    exact h2
  have hPd : DifferentiableOn ℂ P (points (hCap R)) := by rw [cap_pts]; exact hd.mono hsub
  have hPi : InjOn P (points (hCap R)) := by rw [cap_pts]; exact hi.mono hsub
  have hPm : MapsTo P (points (hCap R)) (points hWin) := by rw [cap_pts]; exact hH
  have hcα : ContinuousOn (fun z => -chi k * β z) (points (hCap R)) := by rw [cap_pts]; exact continuousOn_const.mul hl.1
  have hid : coordField (win (ball ((0 : ℝ) : ℂ) ε ∩ H)) (fun z => z) (fun _ => 0) (chi k) g₁ = shift (coordField (win (ball ((0 : ℝ) : ℂ) ε ∩ H)) P β (chi k) g₂) e := by
    have h1 := congrArg (restrictField (win (ball ((0 : ℝ) : ℂ) ε ∩ H))) hf
    rw [N21_2.restrictField_trans hUr (N62_8Fin.hCap_sub R), N21_2.restrict_shift hUr] at h1
    rw [show coordField (win (ball ((0 : ℝ) : ℂ) ε ∩ H)) (fun z => z) (fun _ => 0) (chi k) g₁ = _ from N62_8Fin.coord_id (N62_8Fin.win_le 0 ε) g₁, h1]
    congr 1
    exact N21_2.restrictField_pullAdd hUr hPd hPi hPm hcα g₂
  rw [hid] at q₁
  refine ⟨n, ?_⟩
  have h1 := N59_2Fin.boundaryValue_unique (isOpen_Ioo.preimage (by fun_prop)) ?_ q₁ (bv_shift (c := e) q₃)
  · simp only [hcum] at h1; linarith
  · exact ⟨ε / 2, show Side.right.sign * (ε / 2 - 0) ∈ Ioo 0 ε by simp only [Side.sign, one_mul, sub_zero]; constructor <;> linarith⟩

/-- **Common good times**, for any two properties which hold at almost all times. (Proof: ADAPTED COPY of `Rid.Link.common`.) -/
theorem common_of {C : Set Sample} {k : ℝ} {v w : Word} {X Y : Stage} {h₁ h₂ : HField} {Ψ : ℂ → ℂ} {α : ℂ → ℝ} {s₀ s₁ δ : ℝ} {μ : ℝ → ℝ}
    (h : Link C k v w X Y h₁ h₂ Ψ α s₀ s₁ δ μ) (hw : w.ready) {P Q' : ℝ → Prop} (hP : ∀ᵐ s : ℝ, s ∈ Ioo s₀ s₁ → P s)
    (hQ' : ∀ᵐ s : ℝ, s ∈ Ioo (μ s₀) (μ s₁) → Q' s) {ε : ℝ} (hε : 0 < ε) : ∃ s ∈ Ioo s₀ s₁, s₁ - ε < s ∧ P s ∧ Q' (μ s) := by
  obtain ⟨ρ, hρ, d, hd, hf⟩ := h.near_fits
  set a := max s₀ (max (s₁ - d) (s₁ - ε)) with ha
  have has : a < s₁ := max_lt h.lt (max_lt (by linarith) (by linarith))
  have a0 : s₀ ≤ a := le_max_left _ _
  have a1 : s₁ - d ≤ a := (le_max_left _ _).trans (le_max_right _ _)
  have a2 : s₁ - ε ≤ a := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨r, hr, R⟩ := exists_ae h.goodX has a0 le_rfl
  obtain ⟨b, hb, Q, hQ, hL⟩ := h.clock_lip hw hρ ⟨a0.trans hr.1.le, hr.2⟩ R.1 (hf r ⟨a1.trans_lt hr.1, hr.2⟩)
  have hsub : Icc r b ⊆ Icc s₀ s₁ := Icc_subset_Icc (a0.trans hr.1.le) hb.2
  by_contra hn
  push Not at hn
  set N₁ : Set ℝ := {s | ¬ (s ∈ Ioo s₀ s₁ → P s)} with hN₁
  set N₂ : Set ℝ := {s | ¬ (s ∈ Ioo (μ s₀) (μ s₁) → Q' s)} with hN₂
  have z1 : volume N₁ = 0 := ae_iff.1 hP
  have z2 : volume N₂ = 0 := ae_iff.1 hQ'
  have hLip : LipschitzOnWith Q.toNNReal μ (N₁ ∩ Icc r b) := LipschitzOnWith.of_dist_le_mul fun q hq q' hq' => by
    rw [Real.coe_toNNReal Q hQ, Real.dist_eq, Real.dist_eq]
    rcases le_total q q' with h1 | h1
    · rw [abs_sub_comm, abs_sub_comm q, abs_of_nonneg (sub_nonneg.2 (h.mono.monotoneOn (hsub hq.2) (hsub hq'.2) h1)), abs_of_nonneg (sub_nonneg.2 h1)]
      exact hL q hq.2 q' hq'.2 h1
    · rw [abs_of_nonneg (sub_nonneg.2 (h.mono.monotoneOn (hsub hq'.2) (hsub hq.2) h1)), abs_of_nonneg (sub_nonneg.2 h1)]
      exact hL q' hq'.2 q hq.2 h1
  have z3 : volume (μ '' (N₁ ∩ Icc r b)) = 0 := by
    have h1 := hLip.hausdorffMeasure_image_le (d := 1) zero_le_one
    simp only [hausdorffMeasure_real, measure_mono_null inter_subset_left z1, mul_zero] at h1
    exact nonpos_iff_eq_zero.1 h1
  have hm : μ r < μ b := h.mono (hsub ⟨le_rfl, hb.1.le⟩) (hsub ⟨hb.1.le, le_rfl⟩) hb.1
  have hcov : Ioo (μ r) (μ b) ⊆ μ '' (N₁ ∩ Icc r b) ∪ N₂ := by
    intro e he
    obtain ⟨s, hs, rfl⟩ := intermediate_value_Ioo hb.1.le (h.cont.mono hsub) he
    have hs' : s ∈ Ioo s₀ s₁ := ⟨(a0.trans hr.1.le).trans_lt hs.1, hs.2.trans_le hb.2⟩
    by_cases h1 : P s
    · right
      intro h2
      exact hn s hs' (a2.trans_lt (hr.1.trans hs.1)) h1 (h2 ⟨h.mono ⟨le_rfl, h.lt.le⟩ (Ioo_subset_Icc_self hs') hs'.1, h.mono (Ioo_subset_Icc_self hs') ⟨h.lt.le, le_rfl⟩ hs'.2⟩)
    · exact Or.inl ⟨s, ⟨fun h2 => h1 (h2 hs'), Ioo_subset_Icc_self hs⟩, rfl⟩
  have z4 : volume (Ioo (μ r) (μ b)) = 0 := measure_mono_null hcov (measure_union_null z3 z2)
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at z4
  linarith

/-- **The two angles of a ride.** -/
theorem ride_turn {k : ℝ} (hk : flowing k) {C : Set Sample} (hC : Rig k C) {θ θ' : ℝ} {W : Window} {g : Fld W} {A : Curve} (hA : A.Simple) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (r₁ : Rides C k θ g A t) (r₂ : Rides C k θ' g A t) : ∃ n : ℤ, θ' = θ + n * (2 * π) := by
  obtain ⟨v, X, h₁, φ₁, a₁, s₁, ρ₁, ε₁, κ₁, r₁⟩ := r₁
  obtain ⟨w, Y, h₂, φ₂, a₂, s₂, ρ₂, ε₂, κ₂, r₂⟩ := r₂
  set c := (θ - θ') * chi k with hc
  have hY : ∀ s : ℝ, s ∈ Ioo (s₂ - ε₂) (s₂ + ε₂) → ((s.toNNReal : ℝ≥0) : ℝ≥0∞) ≤ Y.life := fun s hs =>
    ((ENNReal.ofReal_le_ofReal hs.2.le).trans_lt r₂.high).le
  let C' : Set Sample := C ∪ {q | (q.1, (q.2.1, shift q.2.2 (-c))) ∈ C}
  have r₁' : Ride C' k θ g A t v X h₁ φ₁ a₁ s₁ ρ₁ ε₁ κ₁ := { r₁ with good := r₁.good.mono fun s hs hs' => ⟨(hs hs').1, Or.inl (hs hs').2⟩ }
  have r₂' : Ride C' k θ g A t w Y (shift h₂ c) φ₂ a₂ s₂ ρ₂ ε₂ κ₂ := { r₂ with
    good := r₂.good.mono fun s hs hs' => ⟨(hs hs').1, Or.inr (by
      show (_, (_, shift (Y.active k (shift h₂ c) s.toNNReal) (-c))) ∈ C
      rw [N42_1Fin.active_shift r₂.reg (hY s hs'), N21_2Fin.shift_shift, add_neg_cancel, N21_2Fin.shift_zero]
      exact (hs hs').2)⟩
    fld := by
      have hb : win (ball (Y.η s₂.toNNReal) ρ₂) ≤ hWin := fun z hz => r₂.up (interior_subset hz)
      rw [N21_2.restrict_shift hb, r₂.fld, N21_2Fin.shift_shift]
      congr 1; rw [hc]; ring }
  obtain ⟨Ψ, α, s₀, δ, μ, h, hμ, -, hs₀, hμ₀, -⟩ := exists_link r₁' r₂' hA ht ht rfl
  obtain ⟨ρ, hρ, d, hd, hfit⟩ := h.near_fits
  obtain ⟨s, hs, hsd, ⟨R, m₁⟩, R', m₂⟩ := common_of h r₂.ready
    (P := fun s => Rst X (later X v s.toNNReal) s.toNNReal ∧ (X.reword v s.toNNReal, (X.liftedFuture s.toNNReal, X.active k h₁ s.toNNReal)) ∈ C)
    (Q' := fun s => Rst Y (later Y w s.toNNReal) s.toNNReal ∧ (Y.reword w s.toNNReal, (Y.liftedFuture s.toNNReal, Y.active k h₂ s.toNNReal)) ∈ C)
    (r₁.good.mono fun s hs hs' => hs ⟨hs₀.trans hs'.1, by linarith [hs'.2, r₁.eps]⟩)
    (r₂.good.mono fun s hs hs' => hs ⟨hμ₀.trans hs'.1, by rw [hμ] at hs'; linarith [hs'.2, r₂.eps]⟩) hd
  have hs' : s ∈ Icc s₀ s₁ := Ioo_subset_Icc_self hs
  have hf := hfit s ⟨hsd, hs.2⟩
  have hU := h.link_over hs' hf
  have hL := h.link_loc hs' hf
  have hB := h.plY hs'
  have h0 := h.lchg_zero ⟨hs.1.le, hs.2⟩ hρ hf R R'
  have hdf := loc_trans_diff hL hB hU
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
  obtain ⟨ϑ, t1, t2, t3⟩ := exists_theta hρ hdf hi hr
  have hY' : (((μ s).toNNReal : ℝ≥0) : ℝ≥0∞) ≤ Y.life := (h.ltY hs').le
  have hfld := h.link_field hs' hf
  rw [N42_1Fin.active_shift r₂.reg hY'] at hfld
  have pV : points (hCap ρ) = halfDisk ρ := cap_pts ρ
  unfold coordField at hfld
  rw [N21_2.pullAdd_shift_window (by rw [pV]; exact hdf.mono fun z hz => hz.2) (by rw [pV]; exact hi.mono fun z hz => hz.2) (by rw [pV]; exact hH)
    (by rw [pV]; exact continuousOn_const.mul hl.1)] at hfld
  obtain ⟨n, hn⟩ := field_turn (hC.reads _ m₁) (hC.reads _ m₂) ((cum_none (n₁ _)).trans (cum_none (n₂ _)).symm) hρ hdf hi h0 (fun z hz => (loc_im_sign hL hB hU hz).2.1) hH hr hl t1 t2 t3 hfld
  refine ⟨-n, ?_⟩
  have h2 : θ - θ' = n * (2 * π) := mul_left_cancel₀ (N28_4Fin.chi_pos' hk).ne' (by rw [← hn, hc]; ring)
  push_cast; linarith

end IGBlueprint.Lib.N72_8Fin.Wry
