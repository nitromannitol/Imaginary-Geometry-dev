import IGBlueprint.Lib.N62_6FinQRb

/-!
# Node 62.6, the mirror: the seam at the pole is read from the curve, and the mirror does not change it

`poleSeam c`: the value of `seam` for almost every stem `c` which ends at the pole (`ae_poleM`). `poleSeam_mir`: the mirrored curve has the same value.
All three values are junk, but the record of 62.6 contains them, and its measurability needs them.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N62_6Fin

open IGBlueprint IGBlueprint.Lib

/-- A curve has a filling. -/
def Fil (c : Curve) : Prop := ∃ K, InteractingSLE.IsFilling K (c.halfCut.track 1)

theorem Off.fil_iff {c : Curve} (h : Off c) : Fil (c.map mirror) ↔ Fil c := by
  constructor
  · rintro ⟨K, h1⟩
    have h2 := fill_mir h1
    rw [h.track_mir, image_image, show (fun x => N43_3Fin.sigma (N43_3Fin.sigma x)) = id from funext N43_3Fin.sigma_sigma, image_id] at h2
    exact ⟨_, h2⟩
  · rintro ⟨K, h1⟩
    unfold Fil; rw [h.track_mir]; exact ⟨_, fill_mir h1⟩

/-- The condition on a chart for a curve without a filling. It does not depend on the curve. -/
def noFil (q : ℝ≥0) (F : SphereMap) : Prop :=
  Extended F half (pt '' (IGBlueprint.H \ Classical.epsilon fun _ : Set ℂ => False)) ∧ F pole = pole ∧
    Tendsto (fun z => z * (z - localCoord F z)) (cocompact ℂ ⊓ 𝓟 IGBlueprint.H) (𝓝 (2 * (q : ℂ)))

section Frozen

variable (P : ℝ≥0 → SphereMap → Prop)

/-- The chart chosen for a condition `P`. -/
def frzF : SphereMap := (Classical.epsilon fun p : ℝ≥0 × SphereMap => P p.1 p.2).2

/-- The corners chosen for a condition `P`. -/
def frzC : ℝ × ℝ := Classical.epsilon fun p : ℝ × ℝ =>
  p.1 < p.2 ∧ P (Classical.epsilon fun p : ℝ≥0 × SphereMap => P p.1 p.2).1 (frzF P) ∧
    {v : ℝ | frzF P (realPt v) = realPt 0} = {p.1,p.2} ∧
    BijOn (fun v => (value (frzF P (realPt v))).re) (Iio p.1) (Iio 0) ∧
    BijOn (fun v => (value (frzF P (realPt v))).re) (Ioi p.2) (Ioi 0)

/-- The seam chosen for a condition `P`. -/
def frzS : ℝ := Classical.epsilon fun p : ℝ => p ∈ Ioo (frzC P).1 (frzC P).2 ∧
  ∀ s : Side, (linePiece p (s.select (frzC P).1 (frzC P).2)).map (frzF P) = Curve.const pole ∧
    InjOn (frzF P) (realPt '' uIoo p (s.select (frzC P).1 (frzC P).2))

variable {P}

theorem frz_chart {a : Arrival} (hP : ∀ q F, a.stem.halfCut.hydro 1 q F ↔ P q F) : a.stem.hydroChart = frzF P ∧
    a.stem.halfCut.cap 1 = (Classical.epsilon fun p : ℝ≥0 × SphereMap => P p.1 p.2).1 := by
  have e : a.stem.halfCut.data 1 = Classical.epsilon fun p : ℝ≥0 × SphereMap => P p.1 p.2 := by
    unfold HalfPath.data; congr 1; funext p; exact propext (hP _ _)
  exact ⟨congrArg Prod.snd e, congrArg Prod.fst e⟩

theorem x_pole {a : Arrival} (h : a.stem.finish = pole) : a.x = 0 := by
  unfold Arrival.x; rw [h]; rfl

theorem frz_corners {a : Arrival} (h : a.stem.finish = pole) (hP : ∀ q F, a.stem.halfCut.hydro 1 q F ↔ P q F) : a.corners = frzC P := by
  obtain ⟨e1, e2⟩ := frz_chart hP
  unfold Arrival.corners frzC
  congr 1; funext p
  unfold Arrival.atCorners
  simp only [e1, e2, x_pole h, hP]

theorem frz_seam {a : Arrival} (h : a.stem.finish = pole) (hP : ∀ q F, a.stem.halfCut.hydro 1 q F ↔ P q F)
    (hp : ∀ s : Side, ∀ p, p ≠ s.select (frzC P).1 (frzC P).2 → InjOn (frzF P) (realPt '' uIoo p (s.select (frzC P).1 (frzC P).2)) →
      ((linePiece p (s.select (frzC P).1 (frzC P).2)).map (frzF P)).suffixOf a.stem →
        (linePiece p (s.select (frzC P).1 (frzC P).2)).map (frzF P) = Curve.const pole) : a.seam = frzS P := by
  obtain ⟨e1, -⟩ := frz_chart hP
  have e2 := frz_corners h hP
  have e3 : ∀ s, a.port s = s.select (frzC P).1 (frzC P).2 := fun s => by unfold Arrival.port; rw [e2]
  unfold Arrival.seam frzS
  congr 1; funext p
  unfold Arrival.atSeam Arrival.bankArc
  rw [e1, e2]
  simp only [e3]
  refine propext (and_congr_right fun hpI => forall_congr' fun s => and_congr_left fun hi => ⟨fun h1 => ?_, fun h1 => ?_⟩)
  · refine hp s p ?_ hi h1
    cases s
    · exact hpI.1.ne'
    · exact hpI.2.ne
  · rw [h1]; exact suffix_poleM h

end Frozen

/-- The seam of a curve which ends at the pole. -/
def poleSeam (c : Curve) : ℝ :=
  if Fil c then (if Solv c then Classical.epsilon fun _ : ℝ => False else frzS fun _ _ => False) else frzS noFil

/-- **The mirror does not change the seam at the pole.** -/
theorem Off.poleSeam_mir {c : Curve} (h : Off c) : poleSeam (c.map mirror) = poleSeam c := by
  unfold poleSeam
  simp only [h.fil_iff, h.solv_iff]

theorem off_of_wlk {z : ℂ} {γ : Ray} {c : Curve} {q : Sph} (hz : z ∈ IGBlueprint.H) (h : N62_2Fin.Wlk z γ c q) (hf : c.finish = pole) : Off c where
  sub t ht := by
    rcases ht.1.eq_or_lt with h1 | h1
    · rw [← h1, show c.run 0 = pt z from h.start]; exact ⟨z, hz, rfl⟩
    · exact h.open_sub ⟨t, ⟨h1, ht.2⟩, rfl⟩
  fin := hf

/-- **The seam of a stem which ends at the pole.** -/
theorem ae_poleM {k θ : ℝ} {b : Steps} {z : ℂ} (hk : flowing k) (hb : b.valid) (hz : z ∈ IGBlueprint.H) :
    ∀ᵐ h ∂b.law, let a : Arrival := ⟨k,θ,b,z,h⟩; a.stem.finish = pole → Off a.stem ∧ a.seam = poleSeam a.stem := by
  have hpc : ∀ P : ℝ≥0 → SphereMap → Prop, ∀ᵐ h ∂b.law, (halfPath k θ b z h).finish = pole → ∀ s : Side,
      ∀ p, p ≠ s.select (frzC P).1 (frzC P).2 → InjOn (frzF P) (realPt '' uIoo p (s.select (frzC P).1 (frzC P).2)) →
      ((linePiece p (s.select (frzC P).1 (frzC P).2)).map (frzF P)).suffixOf (halfPath k θ b z h) →
        (linePiece p (s.select (frzC P).1 (frzC P).2)).map (frzF P) = Curve.const pole := fun P => by
    filter_upwards [pole_pieces (θ := θ) hk hb hz (frzF P) (frzC P).1, pole_pieces (θ := θ) hk hb hz (frzF P) (frzC P).2] with h h1 h2 hf s
    cases s
    · exact h1 hf
    · exact h2 hf
  filter_upwards [N62_2Fin.ae_wlk (θ := θ) hk hb hz, hpc (fun _ _ => False), hpc noFil] with h ⟨q, h1⟩ h2 h3 a hf
  have ho : Off a.stem := off_of_wlk hz h1 hf
  refine ⟨ho, ?_⟩
  unfold poleSeam
  by_cases hfil : Fil a.stem
  · rw [ite_eq_left hfil]
    by_cases hs : Solv a.stem
    · rw [ite_eq_left hs]
      unfold Arrival.seam
      congr 1; funext p
      exact propext ⟨ho.no_seam hs hfil p, False.elim⟩
    · rw [ite_eq_right hs]
      exact frz_seam hf (fun q F => ⟨fun h4 => hs ⟨(q, F), h4⟩, False.elim⟩) (h2 hf)
  · rw [ite_eq_right hfil]
    refine frz_seam hf (fun q F => ?_) (h3 hf)
    have e : a.stem.halfCut.exterior 1 = IGBlueprint.H \ Classical.epsilon fun _ : Set ℂ => False := by
      unfold HalfPath.exterior
      have e1 : (fun K => InteractingSLE.IsFilling K (a.stem.halfCut.track 1)) = fun _ => False :=
        funext fun K => propext ⟨fun h4 => hfil ⟨K, h4⟩, False.elim⟩
      rw [e1]
    unfold HalfPath.hydro noFil
    rw [e]

end IGBlueprint.Lib.N62_6Fin
