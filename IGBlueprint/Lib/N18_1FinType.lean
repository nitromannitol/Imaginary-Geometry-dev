import IGBlueprint.Lib.N18_1FinSimp

/-!
# Node 18.1: a point on the left does not see the right half-line

`half_left`, `half_right`: near a cleared real point the angle of the flow is close to its boundary value,
at all times. `no_right`: if the point is on the left of all approximations, then no missed point of the
right half-line is on the boundary of its pocket.
-/

set_option autoImplicit false

noncomputable section

open Complex Set Metric Filter Topology MeasureTheory
open scoped Real ENNReal
open QuantumZipper (H Hbar fwdHull fwdMap fwdMapInv IsForwardSol logDerivFwd)
open QuantumZipper.RS (shiftDrive)
open InteractingSLE InteractingSLE.YuanCharacterisation
open IGBlueprint.Lib.N5_4Fin (Alive)

namespace IGBlueprint.Lib.N18_1Fin

/-- A point whose angle tends to `π` is never swallowed. -/
theorem out_of_left {V : ℝ → ℝ} {z : ℂ} (hz : z ∈ H)
    (h : Tendsto (fun t => arg (fwdMap V t z)) atTop (𝓝 π)) {t : ℝ} (ht : 0 ≤ t) : z ∈ H \ fwdHull V t := by
  refine ⟨hz, fun hm => ?_⟩
  have h1 : Tendsto (fun t => arg (fwdMap V t z)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (t + 1)] with s hs
    have : ¬ ∃ u, IsForwardSol V z s u := by
      rintro ⟨u, hu⟩
      have hlt : ENNReal.ofReal t < QuantumZipper.swallowTime V z := by
        refine lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (show t < s by linarith)) ?_
        exact le_sSup ⟨s, ⟨by linarith, u, hu⟩, rfl⟩
      exact absurd hm.2 (not_le.2 hlt)
    simp only [fwdMap, this, dite_false, arg_zero]
  exact Real.pi_ne_zero (tendsto_nhds_unique h h1)

namespace Appr

variable {W : ℝ → ℝ} {η : ℝ → ℂ} {Wn : ℕ → ℝ → ℝ} {ηn : ℕ → ℝ → ℂ} (A : Appr W η Wn ηn)
include A

/-- Near a cleared point on the left of the reference point `ξ < 0`. -/
theorem half_left (n : ℕ) {q t x ρ ξ : ℝ} (hq : 0 ≤ q) (ht : 0 ≤ t) (hρ : 0 < ρ)
    (hcl : ∀ u, 0 ≤ u → tail (Wn n) q u ∉ closedBall (x : ℂ) ρ) (hxξ : x + ρ ≤ ξ) (hξ : ξ < 0) {ζ : ℂ}
    (hζ : ζ ∈ ball (x : ℂ) ρ ∩ H) :
    1 - arg (fwdMap (shiftDrive (Wn n) q) t ζ - (fwdMap (shiftDrive (Wn n) q) t ξ).re) / π ≤
      2 * (1 - hmIoo (x - ρ) (x + ρ) ζ) := by
  have hp := Real.pi_pos
  set V := shiftDrive (Wn n) q with hV
  have hVc : Continuous V := A.shift_cont n q
  have hV0 : V 0 = 0 := shiftDrive_zero _ _
  have hout : ∀ ζ ∈ ball (x : ℂ) ρ ∩ H, ζ ∈ H \ fwdHull V t := fun ζ hζ =>
    A.shift_out n hq ht hζ.2 fun u hu he => hcl u hu (he ▸ ball_subset_closedBall hζ.1)
  refine half_disc (u := fun ζ => 1 - arg (fwdMap V t ζ - (fwdMap V t ξ).re) / π) hρ ?_ ?_ ?_ hζ
  · intro ζ hζ
    have := (InnerProductSpace.harmonicAt_const (1 : ℝ)).sub
      ((flow_harm hVc ht (fwdMap V t ξ).re (hout ζ hζ)).const_smul (c := π⁻¹))
    refine (InnerProductSpace.harmonicAt_congr_nhds (Eventually.of_forall fun v => ?_)).1 this
    simp [div_eq_inv_mul]
  · intro ζ hζ
    have h1 := (arg_mem (sub_mem_H (QuantumZipper.FwdHolo.mapsTo_fwdMap hVc ht (hout ζ hζ)) (fwdMap V t ξ).re)).1
    have := div_nonneg h1.le hp.le
    show 1 - arg (fwdMap V t ζ - (fwdMap V t ξ).re) / π ≤ 1
    linarith
  · intro y hy ε hε
    have hyξ : y < ξ := hy.2.trans_le hxξ
    have hlt := InteractingSLE.Theorem14.GW1W.strictMonoOn_re_fwdMap_alive hVc hV0 ht
      (A.shift_alive n hq ht (hyξ.trans hξ).ne) (A.shift_alive n hq ht hξ.ne) hyξ
    have h1 := flow_near hVc ht (A.shift_alive n hq ht (hyξ.trans hξ).ne) (ne_of_gt hlt)
    rw [ite_eq_left (show (fwdMap V t y).re < (fwdMap V t ξ).re from hlt)] at h1
    filter_upwards [h1.eventually (lt_mem_nhds (show π - ε * π < π by nlinarith))] with ζ hζ
    show 1 - arg (fwdMap V t ζ - (fwdMap V t ξ).re) / π ≤ ε
    rw [sub_le_comm, le_div_iff₀ hp]
    linarith

/-- Near a cleared point of the right half-line. -/
theorem half_right (n : ℕ) {q t x ρ : ℝ} (hq : 0 ≤ q) (ht : 0 ≤ t) (hρ : 0 < ρ)
    (hcl : ∀ u, 0 ≤ u → tail (Wn n) q u ∉ closedBall (x : ℂ) ρ) (hx : 0 ≤ x - ρ) {ζ : ℂ}
    (hζ : ζ ∈ ball (x : ℂ) ρ ∩ H) :
    arg (fwdMap (shiftDrive (Wn n) q) t ζ) / π ≤ 2 * (1 - hmIoo (x - ρ) (x + ρ) ζ) := by
  have hp := Real.pi_pos
  set V := shiftDrive (Wn n) q with hV
  have hVc : Continuous V := A.shift_cont n q
  have hV0 : V 0 = 0 := shiftDrive_zero _ _
  have hout : ∀ ζ ∈ ball (x : ℂ) ρ ∩ H, ζ ∈ H \ fwdHull V t := fun ζ hζ =>
    A.shift_out n hq ht hζ.2 fun u hu he => hcl u hu (he ▸ ball_subset_closedBall hζ.1)
  refine half_disc (u := fun ζ => arg (fwdMap V t ζ) / π) hρ ?_ ?_ ?_ hζ
  · intro ζ hζ
    have := (flow_harm hVc ht 0 (hout ζ hζ)).const_smul (c := π⁻¹)
    refine (InnerProductSpace.harmonicAt_congr_nhds (Eventually.of_forall fun v => ?_)).1 this
    simp [div_eq_inv_mul]
  · intro ζ hζ
    exact (div_le_one hp).2 (arg_le_pi _)
  · intro y hy ε hε
    have hy0 : 0 < y := hx.trans_lt hy.1
    obtain ⟨v, hv⟩ := A.shift_alive n hq ht hy0.ne'
    have hpos : 0 < (fwdMap V t y).re := by
      rw [InteractingSLE.fwdMap_eq_of_isForwardSol hVc hv ⟨ht, le_rfl⟩]
      exact QuantumZipper.re_pos_isForwardSol_real hVc ht hv (by rw [hV0]; exact hy0) t ⟨ht, le_rfl⟩
    have h1 := flow_near hVc ht (c := 0) ⟨v, hv⟩ hpos.ne
    rw [ite_eq_right (not_lt.2 hpos.le)] at h1
    filter_upwards [h1.eventually (gt_mem_nhds (show 0 < ε * π by positivity))] with ζ hζ
    rw [ofReal_zero, sub_zero] at hζ
    exact (div_le_iff₀ hp).2 hζ.le

/-- **The right half-line is not seen** by a point on the left of the approximations. -/
theorem no_right {T : ℝ} {z : ℂ} (P : Pkt W η T z)
    (hleft : ∀ n, Tendsto (fun t => arg (fwdMap (Wn n) t z)) atTop (𝓝 π)) {q : ℝ} (hq : 0 ≤ q) (hqT : q < T)
    {x : ℝ} (hx : 0 < x) (hmiss : ∀ u, 0 ≤ u → tail W q u ≠ x) (hxG : (x : ℂ) ∈ closure (chart W η T z q)) :
    False := by
  have hp := Real.pi_pos
  obtain ⟨ρ₁, hρ₁, hcl₁⟩ := A.clear P.tr P.hW P.hW0 hq hmiss
  set ρ := min ρ₁ x with hρ
  have hρ0 : 0 < ρ := lt_min hρ₁ hx
  obtain ⟨r, hr, hrρ, hsm⟩ := half_disc_small (x := x) hρ0 (ε := 1 / 2) (by norm_num)
  obtain ⟨ζ₀, hζ₀, hζx⟩ := Metric.mem_closure_iff.1 hxG r hr
  rw [dist_comm] at hζx
  set G := chart W η T z q with hG
  have hGo := P.chart_open hq hqT
  have hGH := P.chart_sub hq hqT
  set w := fwdMap W q z with hw
  have hwG : w ∈ G := P.chart_self hq hqT
  have hGc : IsConnected G := ⟨⟨w, hwG⟩, P.chart_conn hq hqT⟩
  obtain ⟨γ, hγ⟩ := (hGo.isConnected_iff_isPathConnected.1 hGc).joinedIn w hwG ζ₀ hζ₀
  -- a connected open neighbourhood of a path, inside a compact part of the pocket
  have hKc : IsCompact (range γ) := isCompact_range γ.continuous
  obtain ⟨δ, hδ, hδG⟩ := hKc.exists_cthickening_subset_open hGo (range_subset_iff.2 hγ)
  set K' := cthickening δ (range γ) with hK'
  have hK'c : IsCompact K' := hKc.cthickening
  have hin : range γ ⊆ interior K' :=
    (self_subset_thickening hδ _).trans (interior_maximal (thickening_subset_cthickening _ _) isOpen_thickening)
  set Q := connectedComponentIn (interior K') w with hQ
  have hwr : w ∈ range γ := ⟨0, γ.source⟩
  have hQo : IsOpen Q := isOpen_interior.connectedComponentIn
  have hwQ : w ∈ Q := mem_connectedComponentIn (hin hwr)
  have hζQ : ζ₀ ∈ Q := (isPreconnected_range γ.continuous).subset_connectedComponentIn hwr hin ⟨1, γ.target⟩
  have hQK : Q ⊆ K' := (connectedComponentIn_subset _ _).trans interior_subset
  have hK'miss : ∀ ζ ∈ K', ∀ u, 0 ≤ u → tail W q u ≠ ζ := by
    intro ζ hζ u hu he
    have h1 := ((P.mem_chart hq hqT).1 (hδG hζ)).2
    rw [← he, tail_bext P.tr P.hW P.hW0 hq hu] at h1
    exact P.after (add_nonneg hq hu) h1
  obtain ⟨e, he, heQ⟩ := Metric.isOpen_iff.1 hQo w hwQ
  obtain ⟨r₀, hr₀, hnear⟩ := map_near P.hW hq (P.out_hull hq hqT P.self) he
  obtain ⟨n, hn1, hn2, hn3⟩ := ((A.avoid P.tr P.hW P.hW0 hq hK'c (hδG.trans hGH) hK'miss).and
    (hcl₁.and (A.close hq hr₀))).exists
  obtain ⟨hzn, hdn⟩ := hnear (Wn n) (A.hW n) hn3 z (by rwa [dist_self])
  set wn := fwdMap (Wn n) q z with hwn
  have hwnQ : wn ∈ Q := heQ hdn
  obtain ⟨c, hc, hchain⟩ := N25_6Fin.harnack_chain hQo isPreconnected_connectedComponentIn hζQ hwnQ
  have hall : ∀ t, 0 ≤ t → c * (π / 2) ≤ π - arg (fwdMap (Wn n) (q + t) z) := by
    intro t ht
    set V := shiftDrive (Wn n) q with hV
    have hVc : Continuous V := A.shift_cont n q
    have hout : ∀ ζ ∈ Q, ζ ∈ H \ fwdHull V t := fun ζ hζ =>
      A.shift_out n hq ht (hGH (hδG (hQK hζ))) fun u hu he => hn1 u hu (he ▸ hQK hζ)
    have h1 := hchain (fun ζ => π * I - Complex.log (fwdMap V t ζ)) ?_ ?_
    · have e : ∀ ζ, (π * I - Complex.log (fwdMap V t ζ)).im = π - arg (fwdMap V t ζ) := fun ζ => by
        simp [log_im]
      rw [e, e] at h1
      rw [A.map_add n hq ht (out_of_left P.mem_H (hleft n) (add_nonneg hq ht))]
      refine le_trans ?_ h1
      refine mul_le_mul_of_nonneg_left ?_ hc.le
      have hball : ζ₀ ∈ ball (x : ℂ) ρ ∩ H := ⟨hζx.trans hrρ, hGH hζ₀⟩
      have h2 := A.half_right n hq ht hρ0 (fun u hu hm => hn2 u hu (closedBall_subset_closedBall (min_le_left _ _) hm))
        (by have := min_le_right ρ₁ x; linarith) hball
      have h3 := h2.trans (hsm ζ₀ ⟨hζx.le, hGH hζ₀⟩)
      rw [div_le_iff₀ hp] at h3
      linarith
    · refine (differentiableOn_const _).sub (DifferentiableOn.clog ?_ fun ζ hζ => ?_)
      · exact (QuantumZipper.FwdHolo.differentiableOn_fwdMap hVc ht).mono hout
      · exact Or.inr (ne_of_gt (QuantumZipper.FwdHolo.mapsTo_fwdMap hVc ht (hout ζ hζ)))
    · intro ζ hζ
      simp only [sub_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero, log_im]
      linarith [arg_le_pi (fwdMap V t ζ)]
  have hlim : Tendsto (fun t => π - arg (fwdMap (Wn n) (q + t) z)) atTop (𝓝 (π - π)) :=
    tendsto_const_nhds.sub ((hleft n).comp (tendsto_atTop_add_const_left _ q tendsto_id))
  rw [sub_self] at hlim
  have h4 := ge_of_tendsto hlim ((eventually_ge_atTop 0).mono hall)
  have : 0 < c * (π / 2) := by positivity
  linarith

end Appr

end IGBlueprint.Lib.N18_1Fin
