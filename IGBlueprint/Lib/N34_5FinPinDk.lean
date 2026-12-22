import IGBlueprint.Lib.N34_5FinPinMb
import IGBlueprint.Lib.N34_5FinSamWal
import IGBlueprint.Lib.N34_5FinDskId

/-!
# Node 34.5, step `PinStep`: the data of a mark

`diskPiece`: the identification of a mark gives the chart of the disk of the chain in the half plane of the lens.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N34_5Fin.Pin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N25_1Fin (norm_cis cis_add cis_neg cis_zero norm_cis_sub_le)
open IGBlueprint.Lib.N29_7Fin (LiftOK)
open IGBlueprint.Lib.N29_1 (ProperLine)

/-- The two rays of a mark, as sequences of plane rays. -/
theorem rays_of_geo {k : ℝ} {q : ℕ → ℂ} {L R : ℕ → Ray} {c : Contour} (hG : Geo k q L R c) (i : ℕ) :
    ∃ (E E' : PlaneRay) (a n : ℤ), Nice E ∧ Nice E' ∧ L i = (E.addIndex a).sequence ∧ R i = (E'.addIndex (n + a)).sequence ∧
      (L i).groundIndex = -a ∧ wls (L i) (R i) = (E.sequence, (E'.addIndex n).sequence) := by
  obtain ⟨e, e', W, -, hL, hR⟩ := hG.world
  obtain ⟨a, ha⟩ := hL i
  obtain ⟨b, hb⟩ := hR i
  have h1 := W.nL _ (mem_range_self i)
  refine ⟨e (q i), e' (q i), a, b - a, h1, W.nR _ (mem_range_self i), ha, by rw [sub_add_cancel]; exact hb, ?_, ?_⟩
  · rw [ha]; exact N29_7Fin.groundIndex_sequence h1 a
  · rw [ha, hb]; exact wls_eq h1 a b

/-- The clocks of the two walls of a lens at a mark. -/
theorem walls_of {k : ℝ} {E E' : PlaneRay} {n : ℤ} (h : Nice E) (h' : Nice E') {l : Lens}
    (hl : l.atWalls k (E.sequence, (E'.addIndex n).sequence) .right) :
    LiftOK l ∧ ∃ τ σ, N29_7Fin.Walls l.liftMap (line E' n) (line E 0) τ σ := by
  have h1 := sheet_pos h' (Seed.flow k 0 0) (-π / 2) n 0
  have h2 := sheet_pos h (Seed.flow k 0 0) (π / 2) 0 0
  rw [N26_1Fin.addIndex_zero] at h2
  rw [add_zero] at h1 h2
  have h3 := N29_7Fin.exists_walls (l := l) (a := sheets (Seed.flow k 0 0) (-π / 2) (E'.addIndex n).sequence 0)
    (c := sheets (Seed.flow k 0 0) (π / 2) E.sequence 0) (by rw [h1]; exact properLine h' n) (by rw [h2]; exact properLine h 0)
    hl.1.1 hl.1.2.2
  rwa [h1, h2] at h3

theorem mob_bom {v : ℝ} {a ω : ℂ} : mob v a ω = N34_5FinDsk.bom a (cis (-v) * ω) ∨ 1 - cis (-v) * ω = 0 := by
  by_cases h : 1 - cis (-v) * ω = 0
  · exact Or.inr h
  · left
    unfold mob N34_5FinDsk.bom
    rw [show (starRingEnd ℂ) a = star a from rfl]
    field_simp
    ring

/-- **The data of a mark.** -/
theorem diskPiece : DiskPiece := by
  intro k u q L R c e j i hG hF hj hT
  obtain ⟨h1, -, hid⟩ := hF.ident j hj
  obtain ⟨a, ha, hau, hai⟩ := hT
  obtain ⟨E, E', m, n, hE, hE', -, -, -, hw⟩ := rays_of_geo hG j
  set l := lns k (L j) (R j) (q j) u
  set s := e.A (c.through (q j))
  have hN := hF.contour.2.2.2.2.2.1 s
  obtain ⟨p1, p2, p3, -⟩ := N34_5FinDsk.ident_coord h1.1.1 hN hid ha hau rfl
  have hok := (walls_of hE hE' (hw ▸ h1)).1
  refine ⟨a, hok, h1.1.1.2.2.2.2, ha, fun ω hω => ?_, ?_, hid.1, hai⟩
  · have h0 : ‖ω‖ < 1 := mem_ball_zero_iff.1 hω
    have h2 : ‖cis (-e.v s) * ω‖ < 1 := by rwa [norm_mul, norm_cis, one_mul]
    have h3 : mob (e.v s) a ω = N34_5FinDsk.bom a (cis (-e.v s) * ω) :=
      mob_bom.resolve_right fun h => by rw [← sub_eq_zero.1 h, norm_one] at h2; exact lt_irrefl _ h2
    have h4 := p1 _ (N34_5FinDsk.im_bom ha h2)
    rw [N34_5FinDsk.mob_bom ha h2, p3, ← mul_assoc, ← cis_add, add_neg_cancel, cis_zero, one_mul] at h4
    rw [h3, h4]
    rfl
  · rw [p2, p3]
    have h5 := N34_5FinDsk.den_ne (a := a) (z := 0) ha le_rfl
    have h6 : star a ≠ 0 := fun h => h5 (by rw [show (starRingEnd ℂ) a = star a from rfl, h, sub_zero])
    unfold N34_5FinDsk.mob
    rw [show (starRingEnd ℂ) a = star a from rfl]
    field_simp
    ring

end IGBlueprint.Lib.N34_5Fin.Pin
