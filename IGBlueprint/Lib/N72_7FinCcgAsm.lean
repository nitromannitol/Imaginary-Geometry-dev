import IGBlueprint.Lib.N72_7FinCcgBnk
import IGBlueprint.Lib.N72_7FinCcgArc
import IGBlueprint.Lib.N72_7FinCwaTip

/-!
# Node 72.7: `ccpPic : CcpPic`

`last_land`: almost surely the rest of the path lands at the last mark at late times. `loc_of`: at a late time the lifted map has the boundary values `Loc`. `ccpPic`: the picture.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Ccg

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T Good rad all_offset)
open IGBlueprint.Lib.N72_3Fin.Lap (dn cu em cu_dn dn_ne)
open IGBlueprint.Lib.N23_1 (radialCoverTip radialCoverInv radialCoverInv_spec)
open IGBlueprint.Lib.N23_1Fin (coverStep)
open IGBlueprint.Lib.N72_5Fin (Usd ae_usd untouched_lt)
open IGBlueprint.Lib.RadSew (shiftW)
open QuantumZipper (Hbar)

variable {p : ConeProfile} {S : WalkTests} {x : DiskPair} {d : ConeCollision} {r : Radial}

/-- **The landing in the cover**, if the path lands at the first or at the last mark. (From the proof of `tipIn_of`.) -/
theorem land_cover (h : Good p r) {v₀ : ℝ≥0} (hv₀ : v₀ < T p r)
    (h2 : ∀ v₀ < T p r, ∃ v, v₀ < v ∧ v < T p r ∧ r.V 0 v ∈ Ioo (r.W v) (r.W v + 2 * π) ∧
      (radialTip (shiftW r.W v) (T p r - v) = cis (r.V 0 v) ∨ radialTip (shiftW r.W v) (T p r - v) = cis (r.V (lst p) v))) :
    ∃ q, v₀ < q ∧ q < T p r ∧ coverStep r.W q (T p r) (r.W (T p r)) = ((r.V (lst p) q : ℝ) : ℂ) := by
  have hA := h.sound.gen
  obtain ⟨w₀, hw₀, hsh⟩ := Abt.sheet_near h
  obtain ⟨v, a1, a2, a4, a5⟩ := h2 _ (max_lt hv₀ hw₀)
  obtain ⟨θ, c1, c2, c3⟩ := hsh v ((le_max_right _ _).trans_lt a1) a2
  have c2' : r.V (lst p) v ≤ θ := c2 (N72_3Fin.i1 p)
  have hap := good_apart h a2
  have hAs := N28_1Fin.allGen_shift hA v
  have hcis : radialTip (shiftW r.W v) (T p r - v) = cis θ := by
    rw [← N23_1.radialCoverTip_exp hAs.cont (hAs.gen0 _), c1, N23_1Fin.cis_eq_exp]
  have key : ∀ y : ℝ, cis θ = cis y → y ≤ θ → θ < y + 2 * π → θ = y := fun y e g1 g2 => by
    by_contra hne
    exact cis_ne (g1.lt_of_ne (Ne.symm hne)) g2 e
  have hθ : θ = r.V (lst p) v := by
    rcases a5 with e | e
    · have := key _ (hcis.symm.trans e) (by linarith) (by linarith [a4.1])
      linarith
    · exact key _ (hcis.symm.trans e) c2' (by linarith [a4.1])
  refine ⟨v, (le_max_left _ _).trans_lt a1, a2, ?_⟩
  rw [← hθ, ← c1]
  unfold N23_1.radialCoverTip N23_1Fin.coverStep
  rw [show shiftW r.W v (T p r - v) = r.W (T p r) by unfold RadSew.shiftW; rw [add_tsub_cancel_of_le a2.le]]

/-- **At the critical weight the rest of the path lands at the last mark at late times.** -/
theorem last_land (hp : Fit p) (hc : p.c = crit p.K) : ∀ᵐ r ∂rad p, r.fullFusion (markedWord p) (T p r) →
    ∀ v₀ < T p r, ∃ q, v₀ < q ∧ q < T p r ∧ coverStep r.W q (T p r) (r.W (T p r)) = ((r.V (lst p) q : ℝ) : ℂ) := by
  filter_upwards [ae_all_iff.2 fun q : ℚ => off_null hp hc (q : ℝ).toNNReal, ae_usd hp 0] with r h1 h2 hf v₁ hv₁
  have hG := h2.good hf
  obtain ⟨s, hs, hs1, hs2⟩ := N61_2Fin.tendStep _ _ hG.run
  refine land_cover hG hv₁ fun v₀ hv₀ => ?_
  obtain ⟨q, hq1, hq2, hq3⟩ := hs2 _ (max_lt hs (by rw [hG.first]; exact hv₀))
  have hN := hs1 _ ((le_max_left _ _).trans_lt hq1) hq2 hq3
  rw [hG.first] at hq2
  refine ⟨_, (le_max_right _ _).trans_lt hq1, hq2, ?_, ?_⟩
  · have h4 := hq3 (N72_3Fin.i0 p)
    unfold Radial.gap at h4
    rw [all_offset, add_zero] at h4
    have h5 : r.V 0 (q : ℝ).toNNReal - r.W (q : ℝ).toNNReal ∈ Ioo 0 fullTurn := h4
    unfold fullTurn at h5
    exact ⟨by linarith [h5.1], by linarith [h5.2]⟩
  · by_contra hn
    rw [not_or] at hn
    exact h1 q ⟨⟨hf, hN, mem_univ _⟩, hn⟩

/-- **The boundary values at a late time.** -/
theorem loc_of (hg : Good p x.1) (hr : d.record p x) {v : ℝ≥0} (h : Tim p x.1 v) (hu : x.1.untouched (markedWord p) v) {c ε y₁ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ c ∧ ε ≤ 1)
    (h0 : em x.1.W (T p x.1) ((0 : ℝ) : ℂ) = c) (hy₁ : 0 < y₁) (hy : ∀ y : ℝ, y ∈ Icc 0 y₁ → 0 < y → 0 < (em x.1.W (T p x.1) (y : ℂ)).im) :
    ∃ ρ₁ > 0, Loc (radialCoverInv x.1.W v) (x.1.V (lst p) v) c ρ₁ ε ∧
      ∀ s ∈ Icc 0 ρ₁, ∃ y ∈ Icc 0 y₁, radialCoverInv x.1.W v ((x.1.V (lst p) v + s : ℝ) : ℂ) = em x.1.W (T p x.1) (y : ℂ) := by
  have hA := hg.sound.gen
  obtain ⟨f1, f2, -, f4, f5, -⟩ := radialCoverInv_spec hA.cont (hA.gen0 v)
  obtain ⟨s₀, hs₀, h1, h2⟩ := high_of hg hr h hy₁
  set F := radialCoverInv x.1.W v with hF
  set A := x.1.V (lst p) v with hAd
  have hFA : F (A : ℂ) = (c : ℂ) := by
    have h3 := N23_1Fin.coverInv_step hA h.lt.le (z := ((x.1.W (T p x.1) : ℝ) : ℂ)) (by simp)
    rw [h.tip] at h3
    rw [← h0]; refine h3.symm.trans ?_; unfold N72_3Fin.Lap.em; rw [Complex.ofReal_zero, mul_zero, add_zero]
  have hap := good_apart hg h.lt
  obtain ⟨δ, hδ, h4⟩ := Metric.continuousWithinAt_iff.1 (f1 (A : ℂ) (rb A)) ε hε
  refine ⟨min (min s₀ δ) (A - x.1.V 0 v), lt_min (lt_min hs₀ hδ) (sub_pos.2 hap), ?_, fun s hs => ?_⟩
  · have b1 : min (min s₀ δ) (A - x.1.V 0 v) ≤ s₀ := (min_le_left _ _).trans (min_le_left _ _)
    have b2 : min (min s₀ δ) (A - x.1.V 0 v) ≤ δ := (min_le_left _ _).trans (min_le_right _ _)
    have b3 : min (min s₀ δ) (A - x.1.V 0 v) ≤ A - x.1.V 0 v := min_le_right _ _
    refine ⟨f1, f2, f5, f4, hFA, fun s hs => ?_, fun s hs => ?_, fun s hs s' hs' e => ?_, hε1, fun z hz hzA => ?_⟩
    · obtain ⟨b, -, e⟩ := arc_range hg hu (ξ := s) ⟨by linarith [hs.1], hs.2⟩
      rw [hF, e, Complex.ofReal_im]
    · obtain ⟨y, hy1, hy2, e⟩ := h1 (s - A) ⟨by linarith [hs.1], by linarith [hs.2]⟩
      rw [add_sub_cancel] at e
      rw [e]; exact hy y hy1 (hy2 (by linarith [hs.1]))
    · have m1 : s - A ∈ Icc 0 s₀ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have m2 : s' - A ∈ Icc 0 s₀ := ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
      have h5 := h2 m1 m2 (by
        dsimp only; rw [add_sub_cancel, add_sub_cancel]; exact e)
      linarith
    · have h5 := h4 (show z ∈ Hbar from hz) (by rw [dist_eq_norm]; exact hzA.trans_le b2)
      rwa [dist_eq_norm, hFA] at h5
  · obtain ⟨y, hy1, -, e⟩ := h1 s ⟨hs.1, hs.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
    exact ⟨y, hy1, e⟩

/-- **The picture.** -/
theorem ccpPic : CcpPic := by
  intro p hp hc S _
  filter_upwards [N72_3Fin.pairStep p hp _ (((last_land hp hc).and (tipSide p hp hc)).and (ae_usd hp 0))] with x ⟨⟨h1, h2⟩, h3⟩ hf hG hs d hd t ht t₀ hte ht0 hfb
  have hA := hG.sound.gen
  obtain ⟨v₀, hv₀, htim⟩ := tim_of hG (h1 hf)
  obtain ⟨v₁, hv₁, y₁, hy₁, hw⟩ := wall_bank hG hp hs hd hc ht hte hfb
  -- the angle of the start
  have e0 : dn (em x.1.W (T p x.1) ((0 : ℝ) : ℂ)) = realPt t₀ := by rw [← ht0, (lap_start hd.rcd).1, (emb_em hG hd.rcd).2]
  have ht₀ : t₀ ≠ 0 := fun h => dn_ne _ (e0.trans (by rw [h]; exact congrArg pt Complex.ofReal_zero))
  have ec : em x.1.W (T p x.1) ((0 : ℝ) : ℂ) = ((-t₀⁻¹ : ℝ) : ℂ) := by rw [← cu_dn (em _ _ _), e0, cu_real ht₀]
  have hcI : -t₀⁻¹ ∈ Ioo 0 (2 * π) := by
    have h4 : (radialCoverTip x.1.W (T p x.1)).re ∈ Ioo 0 (2 * π) := h2 hf
    rwa [← em_tip hG, ec, Complex.ofReal_re] at h4
  obtain ⟨ε₀, hε₀, h, hεc, hh⟩ := arc_height hp.1 hcI
  set c := -t₀⁻¹ with hcd
  have hε : 0 < min ε₀ 1 := lt_min hε₀ one_pos
  refine ⟨v₀, hv₀, fun v hv => ?_⟩
  have hTv := htim v hv.1 hv.2
  obtain ⟨ρ₁, hρ₁, L, hL⟩ := loc_of hG hd.rcd hTv (untouched_lt h3 hv.2) hε ⟨(min_le_left _ _).trans hεc, min_le_right _ _⟩ ec hy₁ fun y hy => (hw y hy).2
  obtain ⟨δ₁, hδ₁, k1⟩ := arcAt_ev hG hTv
  obtain ⟨δ₂, hδ₂, k2⟩ := kept_ev hG hTv
  refine ⟨min ρ₁ (min δ₁ δ₂), lt_min hρ₁ (lt_min hδ₁ hδ₂), fun ρ hρ => ?_⟩
  obtain ⟨b1, b2⟩ := lt_min_iff.1 hρ.2
  obtain ⟨b3, b4⟩ := lt_min_iff.1 b2
  refine ⟨k1 ρ ⟨hρ.1, b3⟩, k2 ρ ⟨hρ.1, b4⟩, ?_⟩
  obtain ⟨a, ha⟩ := cch_arg L hρ.1 b1
  have hB : (banks p x .left).Simple := (banks_chord hs .left).1
  have h0 : dn (c : ℂ) = realPt t₀ := by rw [← ec, e0]
  refine ⟨a, h, ?_⟩
  show CorPic p (banks p x .left) t t₀ (cch (radialCoverInv x.1.W v) (x.1.V (lst p) v) ρ) a h
  refine ⟨⟨cch_ext L hρ.1 b1, ?_, rfl⟩, cch_inj L hρ.1 b1, cch_fin L hρ.1 b1, cch_sub L hρ.1 b1, cch_cone L hρ.1 b1, ha, fun y hy => ?_, fun y hy => cch_high L hρ.1 b1 hy, ?_⟩
  · rw [← h0, ← L.at_A]
    show dn (radialCoverInv x.1.W v ((x.1.V (lst p) v : ℂ) + ρ * hdc (pt 0))) = _
    rw [show (pt 0 : Sph) = realPt 0 from congrArg pt Complex.ofReal_zero.symm, hdc_zero, mul_zero, add_zero]
  · obtain ⟨θ, hθ, e⟩ := cch_low L hρ.1 b1 hy
    obtain ⟨m1, m2⟩ := hh θ ⟨by linarith [hθ.1, min_le_left ε₀ 1], hθ.2⟩
    have hθ0 : θ ≠ 0 := by
      have : 0 < θ := by linarith [hθ.1, min_le_left ε₀ 1]
      exact this.ne'
    exact ⟨-θ⁻¹, by rw [e, dn_real hθ0], m1, m2⟩
  · refine down_of L hρ.1 b1 hB hv₁ ht.2 (by rw [h0, ← ht0, hte]) fun s hs => ?_
    obtain ⟨y, hy, e⟩ := hL s hs
    rw [e]; exact (hw y hy).1

end IGBlueprint.Lib.N72_7Fin.Ccg
