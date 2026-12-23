import IGBlueprint.Lib.N79_1RulWtrDet
import IGBlueprint.Lib.N79_1RulAptHgt
import IGBlueprint.Lib.N16_1FinGeo

/-!
# Step 1b of 79.1, `ApartStep`: the last disk with its exit inside the edge

`exists_ends`: the data of one held line with the heights of the two ends of the outer edge. `exists_inner`: a last disk whose exit is an inner
point of its edge segment, from any last disk by an automorphism of the half plane which fixes the entrance.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology

namespace IGBlueprint.Lib.N79_1RulApt

open IGBlueprint N29_1 N29_5Fin N79_1RulPas N79_1RulHld N79_1Rul N79_1RulWtr
open IGBlueprint.Lib.N79_1Cross (ext)
open IGBlueprint.Lib.N16_1Fin (mob mob_mob mob_zero mob_pole)

variable {I : AnnularCut} {A : Curve} {second : Bool} {f g : ℝ → ℂ} {e e' s₀ s₀' H Y Y' ρ σ y₀ : ℝ} {D : Chamber}

/-- **All data of a tame line**, with the heights of the ends of the edge. -/
theorem exists_ends (hs : I.separated) (P : Arm A (if !second then I.force else I.driver) I.modulus y₀) (h : Tame I A second) :
    ∃ f g e e' s₀ s₀' H Y Y' ρ σ, N79_1RulPas.Stage I A second f g e e' s₀ s₀' H Y Y' ρ σ ∧
      Y = y₀ + fullTurn * (cornerTurn second .right : ℤ) ∧ Y' = y₀ + fullTurn * (cornerTurn second .left : ℤ) := by
  obtain ⟨f, g, e, e', s₀, s₀', H, Y, Y', F, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :
      ∃ (f g : ℝ → ℂ) (e e' s₀ s₀' H Y Y' : ℝ),
      N79_1RulHld.Frame I (I.pieces A second).1 (I.pieces A second).2 f g e e' s₀ s₀' H Y Y' ∧
      I.disks A second = chambers I (I.pieces A second).1 (I.pieces A second).2 (Gap f g) ∧ I.gap A second = Gap f g ∧
      I.start second = pt ((H : ℂ) * Complex.I) ∧ (∀ s, (f s).re = 0 → (f s).im ∉ Ioc (f s₀).im H) ∧
      (∀ s, (g s).re = 0 → (g s).im ∉ Ico H (g s₀').im) ∧ (I.pieces A second).1.Simple ∧
      (I.pieces A second).1.start = pt ((H : ℂ) * Complex.I) ∧
      Y = y₀ + fullTurn * (cornerTurn second .right : ℤ) ∧ Y' = y₀ + fullTurn * (cornerTurn second .left : ℤ) := by
    cases second
    · obtain ⟨s₀, s₀', F, h1, h2, h3, h4⟩ := full_second hs P h
      have hG : I.gap A false = Gap (ext (AnnularCut.liftShift A (-1))) (ext A) := by
        unfold Gap; rw [up_congr (P.range_shift (-1))]; rfl
      exact ⟨_, _, _, _, _, _, _, _, _, F, by rw [← hG]; rfl, hG, rfl, h1, h2, h3, h4, rfl, by simp [cornerTurn, Side.select]⟩
    · have P : Arm A I.driver I.modulus y₀ := P
      have F := frame_first hs P h
      have P' := P.shift 1
      have hG : I.gap A true = Gap (ext A) (ext (AnnularCut.liftShift A 1)) := by
        unfold Gap; rw [down_congr (P.range_shift 1)]; rfl
      have h0 : I.driver < I.force := by have := hs.1; linarith
      have h1 : I.force < I.driver + fullTurn := by have := hs.2; linarith
      have h2π : 0 < fullTurn := by unfold fullTurn; positivity
      have hoff := h.2
      simp only [forbidden, ite_true] at hoff
      have z0 : ∀ {B : Curve} {x : ℝ}, B.start = pt ((x : ℂ) * Complex.I) → (ext B 0).im = x := by
        intro B x h
        rw [Arm.ext_mid ⟨le_rfl, zero_le_one⟩, show B.run 0 = _ from h]; show ((x : ℂ) * Complex.I).im = x; simp
      have hB := seg_join (c := A) h0.ne' P.simple P.start (fun y hy he => by
        rw [uIcc_of_le h0.le] at hy
        by_contra hne
        exact hoff y ⟨⟨by linarith [hy.1], hy.2⟩, hne⟩ he)
      refine ⟨_, _, _, _, _, _, _, _, _, F, by rw [← hG]; rfl, hG, rfl, fun s hs hm => ?_, fun s hs hm => ?_, hB.1, hB.2,
        by simp [cornerTurn, Side.select], by simp [cornerTurn, Side.select]⟩
      · rw [z0 P.start] at hm
        exact hoff _ ⟨⟨by linarith [hm.1], hm.2⟩, hm.1.ne'⟩ (P.base_time hs)
      · rw [z0 P'.start] at hm
        push_cast at hm
        have h3 := P'.base_time hs
        rw [shift_trace] at h3
        obtain ⟨x, hx, hx'⟩ := h3
        obtain ⟨w, rfl⟩ := exists_pt (fun h => P.pole (h ▸ hx) : x ≠ pole)
        set y := (ext (AnnularCut.liftShift A 1) s).im
        have h5 : deck 1 w = (y : ℂ) * Complex.I := pt_emb.injective hx'
        have h6 : w = ((y - fullTurn : ℝ) : ℂ) * Complex.I := by
          have : w = deck 1 w - fullTurn * Complex.I := by simp [deck]
          rw [this, h5]; push_cast; ring
        refine hoff (y - fullTurn) ⟨⟨by linarith [hm.1], by linarith [hm.2]⟩, fun h => ?_⟩ (h6 ▸ hx)
        have h : y - fullTurn = I.driver := h
        linarith [hm.2]
  obtain ⟨ρ, σ, T, c1, c2⟩ := two_of_duo F.X
  exact ⟨f, g, e, e', s₀, s₀', H, Y, Y', ρ, σ, ⟨F, h1, h2, h3, h4, h5, h6, h7, T, c1, c2⟩, h8, h9⟩

/-- **Another exit.** -/
theorem move_leave (hD : IsLast I A second D) (hm : D.marked) {x : ℝ} (hx : x ≠ 0) (he : D.chart (realPt x) ∈ I.oneEdge) :
    IsLast I A second ⟨D.U, D.enter, D.chart (realPt x)⟩ := by
  obtain ⟨⟨h1, -, h3, h4, -⟩, -⟩ := hD
  refine ⟨⟨h1, ?_, h3, h4, Or.inl he⟩, he⟩
  have C := chart_strip hm
  have M := mob_mob x⁻¹
  refine ⟨D.chart ∘ mob x⁻¹, ⟨M.pre C.1.1, ?_, ?_⟩, C.2.comp M.bij.1.injOn M.closed⟩
  · show D.chart (mob x⁻¹ (pt 0)) = _
    rw [mob_zero, C.1.2.1]
  · show D.chart (mob x⁻¹ pole) = _
    rw [mob_pole (inv_ne_zero hx), inv_inv]

/-- The wall points of a chart are not in the open disk. -/
theorem wall_out (hm : D.marked) (x : ℝ) : D.chart (realPt x) ∉ D.U := by
  intro h
  rw [← (chart_strip hm).1.1.1.2.2.1.image_eq] at h
  obtain ⟨u, hu, hu'⟩ := h
  have h1 := chart_inj hm (subset_closure hu) (N9_8.realPt_mem_closure_half x) hu'
  exact N7_3Fin.realPt_not_half x (h1 ▸ hu)

/-- **A last disk with its exit inside the edge.** -/
theorem exists_inner (S : N79_1RulPas.Stage I A second f g e e' s₀ s₀' H Y Y' ρ σ) (hD : IsLast I A second D) (hm : D.marked) :
    ∃ D', IsLast I A second D' ∧ D'.marked ∧ ∃ y ∈ Ioo Y Y', D'.leave = pt ((I.modulus : ℂ) + (y : ℂ) * Complex.I) := by
  obtain ⟨V, -, hVo, hV, hU, -⟩ := last_region S hD
  obtain ⟨y, hy⟩ := exists_between S.frame.X.ends
  set z : ℂ := (I.modulus : ℂ) + (y : ℂ) * Complex.I with hz
  have hre : z.re = I.modulus := by simp [hz]
  have hzV : z ∈ V := hV ⟨hre, by simpa [hz] using hy⟩
  have hze : pt z ∈ I.oneEdge := ⟨z, hre, rfl⟩
  have hcl : pt z ∈ closure D.U := by
    rw [hU]
    refine closure_pt.2 (Metric.mem_closure_iff.2 fun ε hε => ?_)
    obtain ⟨δ, hδ, hδ'⟩ := Metric.isOpen_iff.1 hVo z hzV
    have h1 : 0 < min ε δ / 2 := half_pos (lt_min hε hδ)
    have h2 : dist (z - ((min ε δ / 2 : ℝ) : ℂ)) z = min ε δ / 2 := by
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1]
    refine ⟨z - ((min ε δ / 2 : ℝ) : ℂ), ⟨hδ' ?_, ?_⟩, ?_⟩
    · rw [mem_ball, h2]; linarith [min_le_right ε δ, lt_min hε hδ]
    · show (z - ((min ε δ / 2 : ℝ) : ℂ)).re < _
      rw [Complex.sub_re, hre, Complex.ofReal_re]; linarith
    · rw [dist_comm, h2]; linarith [min_le_left ε δ, lt_min hε hδ]
  rw [← chart_onto hm] at hcl
  obtain ⟨u, hu, hu'⟩ := hcl
  by_cases hp : u = pole
  · refine ⟨D, hD, hm, y, hy, ?_⟩
    rw [← hu', hp, (chart_strip hm).1.2.2]
  obtain ⟨ζ, rfl⟩ := exists_pt hp
  obtain ⟨h1, h2⟩ := (edge_set S hD hm).2.2.2.2 ζ (N59_2Fin.closure_half_im hu) (hu' ▸ hze)
  have h3 : pt ζ = realPt ζ.re := congrArg pt (Complex.ext (by simp) (by simpa using h1))
  rw [h3] at hu'
  have hx : ζ.re ≠ 0 := fun h => (edge_set S hD hm).2.1 (h ▸ h2)
  have hL := move_leave hD hm hx (hu' ▸ hze)
  exact ⟨_, hL, hL.1.2.1, y, hy, hu'⟩

end IGBlueprint.Lib.N79_1RulApt
