import IGBlueprint.Lib.N72_8FinRidLnk
import IGBlueprint.Lib.N72_8FinRidUni
import IGBlueprint.Lib.N72_8FinRidCap
import IGBlueprint.Lib.N72_8FinGorTwA
import IGBlueprint.Lib.N61_3FinRed
import IGBlueprint.Lib.N63_6FinAct

/-!
# Node 72.8, `Goi.TwinStep`: the coordinate change between the charts of the two pasts

Two linked strands (`Link`), at a time `s` such that the chart of the past of `X` sends the half disc of radius `ρ` into the disc where the link is defined. The coordinate change
`lchg = (zipMap Y (μ s))⁻¹ ∘ Ψ ∘ zipMap X s` is conformal on `ball 0 ρ` and real on the line (`link_over`, `link_loc`), sends the rest of `X` to the rest of `Y` (`link_run`), and
carries the active field (`link_field`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real ComplexConjugate ComplexOrder

namespace IGBlueprint.Lib.N72_8Fin.Rid

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N43_1Fin (Rst tr)
open IGBlueprint.Lib.N62_8Fin (Sample later)
open IGBlueprint.Lib.N27_4Fin (zipMap zipArg zip_plate zip_eq drv_cont drv_zero Plate)
open IGBlueprint.Lib.N59_1Fin (Over trans)
open QuantumZipper (Hbar)

variable {C : Set Sample} {k : ℝ} {v w : Word} {X Y Z : Stage} {h₁ h₂ : HField} {Ψ : ℂ → ℂ} {α : ℂ → ℝ} {s₀ s₁ δ s ρ : ℝ} {μ : ℝ → ℝ}

/-- The chart of the past of `X`, seen in the plane of `Y`. -/
abbrev fst' (Ψ : ℂ → ℂ) (X : Stage) (s : ℝ) : ℂ → ℂ := Ψ ∘ zipMap X s.toNNReal

/-- The coordinate change. -/
abbrev lchg (Ψ : ℂ → ℂ) (X Y : Stage) (μ : ℝ → ℝ) (s : ℝ) : ℂ → ℂ := trans (fst' Ψ X s) (zipMap Y (μ s).toNNReal)

/-- Its turn. -/
def lturn (Ψ : ℂ → ℂ) (α : ℂ → ℝ) (X Y : Stage) (μ : ℝ → ℝ) (s : ℝ) (z : ℂ) : ℝ :=
  (α (zipMap X s.toNNReal z) + zipArg X s.toNNReal z) - zipArg Y (μ s).toNNReal (lchg Ψ X Y μ s z)

/-- The chart of the past sends the half disc of radius `ρ` into the disc of the link. -/
def Fits (X : Stage) (s₁ δ s ρ : ℝ) : Prop := ∀ z ∈ Hbar, ‖z‖ < ρ → zipMap X s.toNNReal z ∈ ball (tr X s₁) δ

namespace Link

variable (h : Link C k v w X Y h₁ h₂ Ψ α s₀ s₁ δ μ)
include h

theorem posX (hs : s ∈ Icc s₀ s₁) : 0 < s.toNNReal := Real.toNNReal_pos.2 (h.lowX.trans_le hs.1)

theorem posY (hs : s ∈ Icc s₀ s₁) : 0 < μ s := h.lowY.trans_le (h.mono.monotoneOn ⟨le_rfl, h.lt.le⟩ hs hs.1)

theorem ltX (hs : s ∈ Icc s₀ s₁) : ((s.toNNReal : ℝ≥0) : ℝ≥0∞) < X.life := (ENNReal.ofReal_le_ofReal hs.2).trans_lt h.highX

theorem ltY (hs : s ∈ Icc s₀ s₁) : (((μ s).toNNReal : ℝ≥0) : ℝ≥0∞) < Y.life :=
  (ENNReal.ofReal_le_ofReal (h.mono.monotoneOn hs ⟨h.lt.le, le_rfl⟩ hs.2)).trans_lt h.highY

theorem plX (hs : s ∈ Icc s₀ s₁) : Plate (zipMap X s.toNNReal) (zipArg X s.toNNReal) := zip_plate h.rX (h.posX hs) (h.ltX hs).le

theorem plY (hs : s ∈ Icc s₀ s₁) : Plate (zipMap Y (μ s).toNNReal) (zipArg Y (μ s).toNNReal) := zip_plate h.rY (Real.toNNReal_pos.2 (h.posY hs)) (h.ltY hs).le

/-- The image of the chart of the past of `Y`. -/
theorem imgY (hs : s ∈ Icc s₀ s₁) : zipMap Y (μ s).toNNReal '' H = H \ hul Y (μ s).toNNReal := by
  rw [show zipMap Y (μ s).toNNReal '' H = Y.unzip (μ s).toNNReal '' H from (image_congr fun z hz => zip_eq h.rY (h.ltY hs).le hz)]
  exact QuantumZipper.RS.image_fwdMapInv_H (drv_cont h.rY) (drv_zero h.rY) (NNReal.coe_nonneg _)

theorem link_loc (hs : s ∈ Icc s₀ s₁) (hf : Fits X s₁ δ s ρ) : Loc (fst' Ψ X s) (fun z => α (zipMap X s.toNNReal z) + zipArg X s.toNNReal z) (ball 0 ρ) := by
  have hA := h.plX hs
  have hm : MapsTo (zipMap X s.toNNReal) (ball 0 ρ ∩ Hbar) (ball (tr X s₁) δ) := fun z hz => hf z hz.2 (mem_ball_zero_iff.1 hz.1)
  have hsub : ball (0 : ℂ) ρ ∩ H ⊆ ball 0 ρ ∩ Hbar := inter_subset_inter_right _ N59_1Fin.H_sub
  have hd : DifferentiableOn ℂ (zipMap X s.toNNReal) (ball 0 ρ ∩ H) := hA.hol.mono inter_subset_right
  refine ⟨h.diff.continuousOn.comp (hA.cont.mono inter_subset_right) hm, h.diff.comp hd (hm.mono_left hsub),
    fun z hz z' hz' e => hA.inj hz.2 hz'.2 (h.inj (hm (hsub hz)) (hm (hsub hz')) e), (h.lift.1.comp hd.continuousOn (hm.mono_left hsub)).add (hA.lift.1.mono inter_subset_right), fun z hz => ?_⟩
  have h1 : deriv (Ψ ∘ zipMap X s.toNNReal) z = deriv Ψ (zipMap X s.toNNReal z) * deriv (zipMap X s.toNNReal) z :=
    deriv_comp z (h.diff.differentiableAt (isOpen_ball.mem_nhds (hm (hsub hz)))) (hA.hol.differentiableAt (N59_2Fin.isOpen_uh.mem_nhds hz.2))
  show ArgOf _ (deriv (Ψ ∘ zipMap X s.toNNReal) z)
  rw [h1]
  exact N47_2FinLaw.argMul (h.lift.2 _ (hm (hsub hz))) (hA.lift.2 z hz.2)

theorem link_over (hs : s ∈ Icc s₀ s₁) (hf : Fits X s₁ δ s ρ) : Over (fst' Ψ X s) (zipMap Y (μ s).toNNReal) (ball 0 ρ) := by
  have hA := h.plX hs
  refine ⟨isOpen_ball, fun z hz => ?_, fun z hz hz' => ?_, fun x hx hx' => ?_⟩
  · rw [mem_ball_zero_iff] at hz ⊢; rwa [RCLike.norm_conj]
  · have h1 := hf z (N59_1Fin.H_sub hz') (mem_ball_zero_iff.1 hz)
    rw [h.imgY hs]
    refine ⟨h.maps h1, fun h2 => ?_⟩
    have h3 := (h.hulls s hs _ h1).2 h2
    rw [zip_eq h.rX (h.ltX hs).le hz'] at h3
    exact (QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull (drv_cont h.rX) (drv_zero h.rX) (NNReal.coe_nonneg s.toNNReal) hz').2 h3
  · have h1 := hf x (N59_1Fin.real_mem x) (mem_ball_zero_iff.1 hx)
    rw [h.imgY hs] at hx'
    refine hx'.2 ((h.hulls s hs _ h1).1 ?_)
    have h2 : 0 < (zipMap X s.toNNReal x).im := h.up h1
    have h3 : zipMap X s.toNNReal x ∈ X.η '' Icc 0 s.toNNReal := by
      by_cases hx0 : x = 0
      · rw [hx0, Complex.ofReal_zero, zip_tip h.rX (h.posX hs) (h.ltX hs).le]
        exact ⟨_, ⟨bot_le, le_rfl⟩, rfl⟩
      · obtain ⟨e, he⟩ := N42_1Fin.exists_side hx0
        rcases N27_4Fin.zip_bd h.rX (h.posX hs) (h.ltX hs).le e he with h4 | ⟨y, -, h4⟩
        · exact h4
        · rw [h4, Complex.ofReal_im] at h2; exact absurd h2 (lt_irrefl _)
    obtain ⟨q, hq, h4⟩ := h3
    rw [← h4] at h2 ⊢
    exact trace_hul h.rX.gen (h.ltX hs) hq.2 h2

/-- The rest of `X`. -/
theorem fst_run (hs : s ∈ Icc s₀ s₁) (R : Rst X Z s.toNNReal) {q : ℝ} (hq : q ∈ Icc s s₁) : fst' Ψ X s (Z.η (q - s).toNNReal) = tr Y (μ q) := by
  have h0 := h.lowX.trans_le hs.1
  have h1 : s.toNNReal + (q - s).toNNReal = q.toNNReal := by rw [← Real.toNNReal_add h0.le (by linarith [hq.1])]; congr 1; ring
  have h2 : ((q - s).toNNReal : ℝ≥0∞) ≤ Z.life := by
    rw [R.life]
    have := h.ltX (s := q) ⟨hs.1.trans hq.1, hq.2⟩
    rw [← h1, ENNReal.coe_add, add_comm] at this
    exact (lt_tsub_iff_right.2 this).le
  show Ψ (zipMap X s.toNNReal _) = _
  rw [zip_rest h.rX R h2, h1]
  exact ((h.run q ⟨hs.1.trans hq.1, hq.2⟩).2).symm

/-- **The coordinate change carries the active field.** -/
theorem link_field (hs : s ∈ Icc s₀ s₁) (hf : Fits X s₁ δ s ρ) : restrictField (hCap ρ) (X.active k h₁ s.toNNReal) =
    coordField (hCap ρ) (lchg Ψ X Y μ s) (lturn Ψ α X Y μ s) (chi k) (Y.active k h₂ (μ s).toNNReal) := by
  have hU := h.link_over hs hf
  have hL := h.link_loc hs hf
  have hA := h.plX hs
  have hB := h.plY hs
  rw [← N63_6Fin.active_eq h.rX (h.ltX hs).le, ← N63_6Fin.active_eq h.rY (h.ltY hs).le]
  have pV : points (hCap ρ) = halfDisk ρ := N62_8Fin.cap_pts ρ
  have sV : points (hCap ρ) ⊆ H := fun z hz => by rw [pV] at hz; exact hz.1
  have bV : points (hCap ρ) ⊆ ball 0 ρ := fun z hz => by rw [pV] at hz; exact hz.2
  have uV : points (hCap ρ) ⊆ ball 0 ρ ∩ H := fun z hz => ⟨bV hz, sV hz⟩
  set D := win (ball (tr X s₁) δ) with hD
  have pD : points D = ball (tr X s₁) δ := ball_pts _ _
  have wD : D ≤ hWin := ball_up h.up
  have hm : MapsTo (zipMap X s.toNNReal) (points (hCap ρ)) (points D) := fun z hz => by
    rw [pD]; exact hf z (N59_1Fin.H_sub (sV hz)) (mem_ball_zero_iff.1 (bV hz))
  have c1 : ContinuousOn (fun z => -chi k * zipArg X s.toNNReal z) (points (hCap ρ)) := continuousOn_const.mul (hA.lift.1.mono sV)
  have e1 : restrictField (hCap ρ) (coordField hWin (zipMap X s.toNNReal) (zipArg X s.toNNReal) (chi k) h₁) =
      pullAdd (hCap ρ) (zipMap X s.toNNReal) (fun z => -chi k * zipArg X s.toNNReal z) h₁ :=
    N21_2.restrictField_pullAdd (U := hWin) (N62_8Fin.hCap_sub ρ) hA.hol hA.inj hA.up (continuousOn_const.mul hA.lift.1) h₁
  have e2 : pullAdd (hCap ρ) (zipMap X s.toNNReal) (fun z => -chi k * zipArg X s.toNNReal z) h₁ =
      coordField (hCap ρ) (zipMap X s.toNNReal) (zipArg X s.toNNReal) (chi k) (coordField D Ψ α (chi k) h₂) := by
    rw [← h.fld]
    exact (N25_6Fin.pullAdd_restr (hA.hol.mono sV) (hA.inj.mono sV) hm wD c1 h₁).symm
  have e3 : coordField (hCap ρ) (zipMap X s.toNNReal) (zipArg X s.toNNReal) (chi k) (coordField D Ψ α (chi k) h₂) =
      coordField (hCap ρ) (fst' Ψ X s) (fun z => α (zipMap X s.toNNReal z) + zipArg X s.toNNReal z) (chi k) h₂ :=
    N14_1.coordField_comp_on (U := hWin) (V := D) (W := hCap ρ) (chi k) (by rw [pD]; exact h.diff) (by rw [pD]; exact h.inj) (by rw [pD]; exact h.maps) (by rw [pD]; exact h.lift.1)
      (hA.hol.mono sV) (hA.inj.mono sV) hm (hA.lift.1.mono sV) (fun _ _ => rfl) (fun _ _ => rfl) h₂
  rw [e1, e2, e3]
  have hl := loc_trans_lift hL hB hU
  exact (N14_1.coordField_comp_on (U := hWin) (V := hWin) (W := hCap ρ) (chi k) hB.hol hB.inj hB.up hB.lift.1
    ((loc_trans_diff hL hB hU).mono bV) ((loc_trans_inj hL hB hU).mono bV) (fun z hz => N59_1Fin.trans_mem hU (bV hz) (sV hz)) (hl.1.mono uV)
    (fun z hz => loc_trans_eq hL hB hU (bV hz) (N59_1Fin.H_sub (sV hz))) (fun z _ => by dsimp only [lturn]; ring) h₂).symm

end Link

end IGBlueprint.Lib.N72_8Fin.Rid
