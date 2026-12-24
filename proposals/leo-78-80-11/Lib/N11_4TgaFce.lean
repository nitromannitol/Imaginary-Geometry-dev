import IGBlueprint.Lib.N11_4TgaSeat
import IGBlueprint.Lib.N11_4SqnFce
import IGBlueprint.Lib.N11_4SqnRed

/-! # Node 11.4, `TrimGateStmt`: `FaceStep`, the two strands of one side lie on one face

`N11_4Sqn.face_of` in the chart of the chord, read in the coordinates of the end. -/

set_option autoImplicit false
open Set Filter Topology
open scoped Real

noncomputable section

namespace IGBlueprint.Lib.N11_4Tga
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4
open IGBlueprint.Lib.N11_4Sqg (Pair Arc Faces Face RefGate lft rgt)
open IGBlueprint.Lib.N11_4Sqn (See face_of tail_conn ray_conn seg_conn)
open IGBlueprint.Lib.N11_4Tfs (real_cl)

namespace Seat
variable {d : ChordData} {X Y P : Set Sph} {c : ℝ} {N C : Set Sph} {A B : Curve} {s : Side} (S : Seat d X Y P c N C A B s)
include S

theorem back (p : Sph) : dilation c⁻¹ (dilation c p) = p := by
  have h := N16_1Fin.dilation_cancel (inv_ne_zero S.pos.ne') p
  rwa [inv_inv] at h

theorem forth (p : Sph) : dilation c (dilation c⁻¹ p) = p := N16_1Fin.dilation_cancel S.pos.ne' p

theorem mob : N16_1Fin.Mob (dilation c⁻¹) := N16_1Fin.mob_dilation (inv_pos.2 S.pos)

theorem of_im {T : Set Sph} {p : Sph} (h : p ∈ dilation c '' T) : dilation c⁻¹ p ∈ T := by
  obtain ⟨q, hq, rfl⟩ := h; rwa [S.back]

/-- The chord in the coordinates of the end. -/
theorem chart : Extended (dilation c⁻¹ ∘ d.f) half (dilation c⁻¹ '' d.region) := S.mob.post S.good.2.2 S.good.2.1

theorem chart_sub : dilation c⁻¹ '' d.region ⊆ half := by rintro _ ⟨p, hp, rfl⟩; exact S.mob.half.mapsTo (S.good.2.2 hp)

theorem off_reg {p : Sph} (h : p ∈ X ∪ Y ∪ P) : p ∉ d.region := by
  obtain ⟨z, -, hz⟩ := S.region
  intro k
  rw [hz] at k
  exact (connectedComponentIn_subset _ _ k).2 h

/-- The strands lie on the banks. -/
theorem strands {p : Sph} (hp : p ∈ dilation c⁻¹ '' d.region) (k : p ∈ A.trace ∪ B.trace) : p ∈ N ∪ C := by
  exfalso
  obtain ⟨q, hq, rfl⟩ := hp
  refine S.off_reg ?_ hq
  rcases k with k | k
  · exact Or.inr (S.forth q ▸ S.railA ⟨_, k, rfl⟩)
  · exact Or.inl (Or.inl (S.forth q ▸ S.railB ⟨_, k, rfl⟩))

end Seat

theorem sgn_anti {ρ : ℝ → ℝ} (h : StrictAntiOn ρ unitInterval) (s : Side) :
    if (!ori s) then StrictMonoOn (fun r => s.sign * ρ r) (Icc 0 1) else StrictAntiOn (fun r => s.sign * ρ r) (Icc 0 1) := by
  cases s
  · exact fun x hx y hy hxy => by have := h hx hy hxy; show -1 * ρ x < -1 * ρ y; linarith
  · exact fun x hx y hy hxy => by have := h hx hy hxy; show 1 * ρ y < 1 * ρ x; linarith

theorem sgn_mono {ρ : ℝ → ℝ} (h : StrictMonoOn ρ unitInterval) (s : Side) :
    if ori s then StrictMonoOn (fun r => s.sign * ρ r) (Icc 0 1) else StrictAntiOn (fun r => s.sign * ρ r) (Icc 0 1) := by
  cases s
  · exact fun x hx y hy hxy => by have := h hx hy hxy; show -1 * ρ y < -1 * ρ x; linarith
  · exact fun x hx y hy hxy => by have := h hx hy hxy; show 1 * ρ x < 1 * ρ y; linarith

theorem sgn_sq (s : Side) (x : ℝ) : s.sign * (s.sign * x) = x := by cases s <;> simp [Side.sign]

/-- **`FaceStep`.** -/
theorem faceStep : FaceStep := by
  intro d X Y P c N C A B s S N' C' hP hN hC
  obtain ⟨ρ, σ, ρc, ρm, ρ1, ρe, σc, σm, le, σe, mN, mC⟩ := S.order
  obtain ⟨D, Dc, Dh, DC, D0, Dp⟩ := S.far
  set φ : SphereMap := dilation c⁻¹ ∘ d.f with hφ
  have m0 : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have PA : See φ A (!ori s) 0 fun r => s.sign * ρ r :=
    ⟨⟨le_rfl, zero_lt_one⟩, continuousOn_const.mul ρc, sgn_anti ρm s, fun r hr => by show dilation c⁻¹ (d.f _) = _; rw [ρe r hr, S.back]⟩
  have PB : See φ B (ori s) 0 fun r => s.sign * σ r :=
    ⟨⟨le_rfl, zero_lt_one⟩, continuousOn_const.mul σc, sgn_mono σm s, fun r hr => by show dilation c⁻¹ (d.f _) = _; rw [σe r hr, S.back]⟩
  have ha : Arc N' C' A := ⟨S.arcA.simple, S.arcA.sub, hN S.arcA.start, hC S.arcA.finish⟩
  have hb : Arc N' C' B := ⟨S.arcB.simple, S.arcB.sub, hN S.arcB.start, hC S.arcB.finish⟩
  have hoff : ∀ p ∈ dilation c⁻¹ '' d.region, p ∈ A.trace ∪ B.trace → p ∈ N' ∪ C' := fun p hp k => union_subset_union hN hC (S.strands hp k)
  -- between the arcs
  set M : Set Sph := realPt '' {r | s.sign * (s.sign * ρ 0) ≤ s.sign * r ∧ s.sign * r ≤ s.sign * (s.sign * σ 0)} with hM
  have Mc : IsPreconnected M := seg_conn _ _ _
  have Mh : M ⊆ closure half := by rintro p ⟨r, -, rfl⟩; exact real_cl r
  have MN : ∀ p ∈ M, φ p ∈ N' := by
    rintro p ⟨r, ⟨h1, h2⟩, rfl⟩
    rw [sgn_sq] at h1 h2
    have := mN (s.sign * r) ⟨h1, h2⟩
    rw [sgn_sq] at this
    exact hN (S.of_im this)
  have Ma : realPt (s.sign * ρ 0) ∈ M := ⟨_, ⟨le_rfl, by rw [sgn_sq, sgn_sq]; exact le⟩, rfl⟩
  have Mb : realPt (s.sign * σ 0) ∈ M := ⟨_, ⟨by rw [sgn_sq, sgn_sq]; exact le, le_rfl⟩, rfl⟩
  -- beyond them
  set E : Set Sph := D ∪ (realPt '' {r | s.sign * (s.sign * σ 1) ≤ s.sign * r} ∪ {pole}) with hE
  have Ec : IsPreconnected E := Dc.union pole Dp (Or.inr rfl) (tail_conn _ _)
  have Eh : E ⊆ closure half := by
    rintro p (h | ⟨r, -, rfl⟩ | rfl)
    exacts [Dh h, real_cl r, N17_2Chart.pole_mem]
  have EC : ∀ p ∈ E, φ p ∈ C' := by
    rintro p (h | ⟨r, hr, rfl⟩ | rfl)
    · exact hC (S.of_im (DC p h))
    · have hr : s.sign * (s.sign * σ 1) ≤ s.sign * r := hr
      rw [sgn_sq] at hr
      have := mC _ hr
      rw [sgn_sq] at this
      exact hC (S.of_im this)
    · exact hC (S.of_im (DC _ Dp))
  have Ea : realPt (s.sign * ρ 1) ∈ E := by
    rw [ρ1, mul_zero]; exact Or.inl (by rw [show realPt 0 = pt 0 by simp [realPt]]; exact D0)
  have Eb : realPt (s.sign * σ 1) ∈ E := Or.inr (Or.inl ⟨s.sign * σ 1, le_refl (s.sign * (s.sign * σ 1)), rfl⟩)
  have cC := S.meet.trans hC
  cases s
  · exact face_of S.chart S.chart_sub hP hb ha (by rw [inter_comm]; exact cC) (fun p hp k => hoff p hp k.symm) PB PA hb.start ha.start Mc Mh MN Mb Ma Ec Eh EC Eb Ea
  · exact face_of S.chart S.chart_sub hP ha hb cC hoff PA PB ha.start hb.start Mc Mh MN Ma Mb Ec Eh EC Ea Eb

end IGBlueprint.Lib.N11_4Tga
