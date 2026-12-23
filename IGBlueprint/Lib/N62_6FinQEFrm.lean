import IGBlueprint.Lib.N62_6FinExt
import IGBlueprint.Lib.N62_6FinCrn
import IGBlueprint.Lib.N62_6FinRcw
import IGBlueprint.Lib.N62_6FinWrd

/-!
# Node 62.6, east: the frame at the eastern corner

`eaPhi`: the angle of the probes, for the landing index `n`. `ea_heights`: the genuine height and the height of the wall at this angle. `frame_east`: the frame of the
sampled field at the eastern corner. `slit_east`: the field of the slit from the sampled field. `ea_wall`: the lines of the sampled field do not touch the wall.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N62_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N65_1Fin (points_hv hv_le)
open IGBlueprint.Lib.N62_7Fin (Slit)
open IGBlueprint.Lib.N62_2Fin (Hyd)
open IGBlueprint.Lib.N59_2Fin (hf ext)

variable {k θ : ℝ} {d : Steps} {z : ℂ}

/-- The angle of the probes. -/
def eaPhi (k θ b : ℝ) (n : ℤ) : ℝ := θ + (-lam k - arriveHeight k n .right - b) / chi k

theorem probe_ea {h : HField} {b : ℝ} {n : ℤ} (hn : (⟨k,θ,d,z,h⟩ : Arrival).index = n) (v : ℝ) :
    probe ⟨k,θ,d,z,h⟩ .right b v = d.line k v (eaPhi k θ b n) h := by
  subst hn
  show d.line k v (θ + (-(1:ℝ) * lam k - arriveHeight k _ .right - 1 * b) / chi k) h = _
  unfold eaPhi
  rw [neg_one_mul, one_mul]

theorem eaPhi_chi (hc : chi k ≠ 0) (b : ℝ) (n : ℤ) : eaPhi k θ b n * chi k = θ * chi k - lam k - arriveHeight k n .right - b := by
  unfold eaPhi; field_simp; ring

/-- The height of the genuine side and of the wall. -/
theorem ea_heights (hk : 0 < k) (hc : chi k ≠ 0) {h : HField} {b : ℝ} {n : ℤ} (hn : (⟨k,θ,d,z,h⟩ : Arrival).index = n) {c₀ : ℝ} (h0 : d.value (⟨k,θ,d,z,h⟩ : Arrival).x = c₀) :
    c₀ + eaPhi k θ b n * chi k = lam k * (1 + low ⟨k,θ,d,z,h⟩ b) ∧ wallH k θ n .right + eaPhi k θ b n * chi k = -lam k - b := by
  have hla := (N9_5Fin.lam_pos hk).ne'
  rw [eaPhi_chi hc]
  constructor
  · subst hn
    have e1 : (⟨k,θ,d,z,h⟩ : Arrival).c = c₀ + θ * chi k := by rw [← h0]; rfl
    have e2 : low ⟨k,θ,d,z,h⟩ b = 1 * (c₀ + θ * chi k + (-(1:ℝ) * lam k - arriveHeight k (⟨k,θ,d,z,h⟩ : Arrival).index .right)) / lam k - 1 - b / lam k := by rw [← e1]; rfl
    rw [e2]; field_simp; ring
  · unfold wallH; ring

variable {G : Set HField} {ρ : HField → Rec} {p : Side → Rec → ℝ} {x : Rec → ℝ} {t : ℚ → Rec → ℝ} {Z : HField → HField} {Φ : Curve × ℂ → ℂ} {h g : HField} {i : Idx} {R' : ℝ}

/-- The half-disk without the corner. -/
def pun (R : ℝ) : Set ℂ := ball 0 R \ {0}

/-- The map of the frame. -/
def eastF (p : Side → Rec → ℝ) (r : Rec) : ℂ → ℂ := hf r.1 ∘ fun z => z + (p .right r : ℂ)

/-- The argument of the frame. -/
def eastA (p : Side → Rec → ℝ) (r : Rec) : ℂ → ℝ := fun z => r.1.hydroArg (z + (p .right r : ℂ)) + 0

/-- **The frame at the eastern corner.** -/
theorem frame_east (hR : Read k θ d z G ρ p x t Z) (hh : h ∈ G) (hl : Loc d Φ p x .right i (ρ h))
    (hg : restrictField (capW (i.2.2.2/2)) g = cFld k θ p .right (i.2.2.2/2) (ρ h, Z h)) (hR' : R' ≤ i.2.2.2/2) :
    Frame k ((⟨k,θ,d,z,h⟩ : Arrival).place .right) (eastF p (ρ h)) (eastA p (ρ h)) (pun R') .right g h := by
  set a : Arrival := ⟨k,θ,d,z,h⟩ with ha
  have S : Slit a.stem z a.x a.port a.seam := (hR.known h hh).slit
  have hH : Hyd a.z a.ray a.stem a.x a.corners.1 a.corners.2 := hR.hyd h hh
  have hpos : (0:ℝ) < i.2.2.2 := hl.pos
  have hse : a.seam = (ρ h).2.2 := congrArg (fun r : Rec => r.2.2) (hR.record h hh)
  have hst : a.stem = (ρ h).1 := congrArg Prod.fst (hR.record h hh)
  have hc : a.port .right = p .right (ρ h) := hR.port h hh .right
  have hw : (i.2.2.2 : ℝ) < a.port .right - a.seam := by have := hl.wall; rw [hse, hc]; simpa [Side.sign] using this
  have hF : eastF p (ρ h) = hf a.stem ∘ fun z => z + (a.port .right : ℂ) := by unfold eastF; rw [hst, hc]
  have hA : eastA p (ρ h) = fun z => a.stem.hydroArg (z + (a.port .right : ℂ)) + 0 := by unfold eastA; rw [hst, hc]
  rw [hF, hA]
  have hs : slitG a = shift (Z h) (-(θ * chi k)) := by rw [slitG, hR.unz h hh]
  have hop : IsOpen (pun R') := isOpen_ball.sdiff isClosed_singleton
  refine frame_of (a := a) hH S (into_east (c := a.port .right) (p := a.seam) (by linarith)) (fun t ht => .inr ht) (fun t ht => ⟨S.mid.1.trans ht.1, ht.2⟩) ⟨.left, .left, fun t ht h0 => ?_⟩
    (fun z _ _ => rfl) ?_
  · have ht' : a.seam < t := by
      rcases ht with h1 | h1
      · exact S.mid.2.trans (show a.port .right < t from h1)
      · exact h1.1
    rcases h0 with ⟨h1, -⟩ | h1
    · rw [uIcc_of_ge S.mid.1.le] at h1; exact absurd h1.2 (not_le.2 ht')
    · rw [show t = a.port .left from h1] at ht'; exact absurd ht' (not_lt.2 S.mid.1.le)
  · have hle : win (H ∩ pun R') ≤ capW (i.2.2.2/2) := by
      show points (win (H ∩ pun R')) ⊆ points (capW (i.2.2.2/2))
      rw [points_hv hop, capW_pts]
      exact fun w hw => ⟨hw.1, ball_subset_ball hR' hw.2.1⟩
    have h1 : restrictField (win (H ∩ pun R')) g = restrictField (win (H ∩ pun R')) (crnF k θ (p .right (ρ h)) (Z h)) := by
      rw [← N28_2Fin.restrict_restrict hle (capW_le _), hg]
      exact N28_2Fin.restrict_restrict hle (capW_le _) _
    have h2 : crnF k θ (p .right (ρ h)) (Z h) = pullAdd hWin (fun z => z + (a.port .right : ℂ)) (fun _ => 0) (slitG a) := by
      rw [hs, hc]
      unfold crnF moveField
      rw [N21_2Fin.pullAdd_shift (U := hWin) (V := hWin) (g := fun _ => 0) (g' := fun _ => 0) (by fun_prop) (fun _ _ _ _ e => add_right_cancel e)
        (fun w hw => (N27_3K4.add_mem _).2 hw) continuousOn_const (-(θ * chi k)) 0 (fun _ _ => by simp), sub_zero]
    rw [h1, h2]
    refine (N27_5FinHR.restrict_pull (U := hWin) (B := hWin) (hv_le hop) (by fun_prop) (fun _ _ _ _ e => add_right_cancel e)
      (fun w hw => (N27_3K4.add_mem _).2 hw) continuousOn_const _).trans ?_
    exact N4_6FieldRead.pullAdd_congr_on _ (fun _ _ => rfl) fun z _ => by simp

/-- **The field of the slit.** -/
theorem slit_east (hc : chi k ≠ 0) (hR : Read k θ d z G ρ p x t Z) (hh : h ∈ G) {n : ℤ} (hn : (⟨k,θ,d,z,h⟩ : Arrival).index = n) (b : ℝ) :
    slitF ⟨k,θ,d,z,h⟩ b = shift (crnF k θ (p .right (ρ h)) (Z h)) (eaPhi k θ b n * chi k) := by
  subst hn
  have e1 : N62_7Fin.viewed N43_3Fin.flip (⟨k,θ,d,z,h⟩ : Arrival) .right = moveField hWin (p .right (ρ h) : ℂ) 0 (Z h) := by
    rw [← hR.port h hh .right, ← hR.unz h hh]; rfl
  unfold slitF crnF
  rw [e1, N25_2Pin.shift_shift, eaPhi_chi hc]
  congr 1
  show -(1:ℝ) * lam k - arriveHeight k _ .right - b = _
  ring

end IGBlueprint.Lib.N62_6Fin
