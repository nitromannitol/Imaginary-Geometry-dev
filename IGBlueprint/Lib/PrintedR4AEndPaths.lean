import IGBlueprint.Lib.PrintedR4AEndApply

/-!
# The restarted paths with the added point are a solution
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open InteractingSLE InteractingSLE.Sec2 InteractingSLE.Sec2.Assembly InteractingSLE.Sec2.Assembly2
open scoped Classical NNReal ENNReal

namespace IGBlueprint.PrintedIV.EndFamily

open IGBlueprint.PrintedIV IGBlueprint.PrintedIV.DriveLaw IGBlueprint.PrintedIV.EndMart
  IGBlueprint.PrintedIV.EndSigma IGBlueprint.PrintedIV.EndShift IGBlueprint.PrintedIV.EndInsert

variable {nL nR : ℕ} {a α β : ℝ} {z : ℂ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ}
  {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] {𝓕 𝓖 : Filtration ℝ≥0 mΩ} [𝓖.IsRightContinuous] {B W : ℝ≥0 → Ω → ℝ}
  {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {G H : Set Ω}
  {T : ℕ → Ω → ℝ≥0∞}
variable (c : Ctx a α β z xL xR ρL ρR P 𝓕 𝓖 B W VL VR ζ G H T)

/-- The paths with one more path at place `j`. -/
def insR {m : ℕ} (j : Fin (m + 1)) (V : ℝ≥0 → ℝ) (v : Fin m → ℝ≥0 → ℝ) :
    Fin (m + 1) → ℝ≥0 → ℝ :=
  fun i t => Fin.insertNth (α := fun _ => ℝ) j (V t) (fun l => v l t) i

theorem insR_same {m : ℕ} (j : Fin (m + 1)) (V : ℝ≥0 → ℝ) (v : Fin m → ℝ≥0 → ℝ) :
    insR j V v j = V := funext fun t => by simp only [insR, Fin.insertNth_apply_same]

theorem insR_succ {m : ℕ} (j : Fin (m + 1)) (V : ℝ≥0 → ℝ) (v : Fin m → ℝ≥0 → ℝ) (l : Fin m) :
    insR j V v (j.succAbove l) = v l :=
  funext fun t => by simp only [insR, Fin.insertNth_apply_succAbove]

theorem path_right (n : ℕ) (q : ℝ≥0) {k : ℕ} {ω : Ω} (hω : ω ∈ H) {S : ℝ≥0∞}
    (hS : ∀ t : ℝ≥0, (t : ℝ≥0∞) < S → (clock c).tau n q ω + t ≤ sg c n q k ω)
    (he : sd c n q ω = 1) (hg : GoodWord ρL ρR (wd c n q ω)) (j : Fin (nR + 1))
    (hj : (j : ℕ) = cntR (wd c n q ω).2 (vA c n q ω 0)) :
    IsSLEPathUpTo a (wd c n q ω).1
      (Fin.insertNth (α := fun _ => ℝ) j (vA c n q ω 0) (wd c n q ω).2) ρL
      (Fin.insertNth (α := fun _ => ℝ) j (2 * α * Real.sqrt a) ρR) (wr c n q ω W)
      (fun i => wr c n q ω (VL i)) (insR j (vA c n q ω) fun l => wr c n q ω (VR l))
      (X c n q ω) S := by
  have Sh := shifted_at c n q hω hS
  have hmono : Monotone (wd c n q ω).2 := hg.2.1.2.2.1
  have hz : (fun l => wr c n q ω (VR l) 0) = (wd c n q ω).2 := funext Sh.vR_zero
  have hord : ∀ (l : Fin nR) (t : ℝ≥0), (t : ℝ≥0∞) < S →
      ((wd c n q ω).2 l ≤ vA c n q ω 0 → wr c n q ω (VR l) t ≤ vA c n q ω t) ∧
        (vA c n q ω 0 ≤ (wd c n q ω).2 l → vA c n q ω t ≤ wr c n q ω (VR l) t) :=
    fun l t ht => order_added c n q hω hS (v := wr c n q ω (VR l)) (x := (wd c n q ω).2 l)
      (fun t ht => Sh.eqR t ht l)
      (fun t ht => by rw [he, one_mul]; exact sub_nonneg.2 ((Sh.ord t ht).2.2.1 l))
      (Sh.colR l) ht
  have hgap : ∀ t : ℝ≥0, (t : ℝ≥0∞) < S → wr c n q ω W t < vA c n q ω t := fun t ht => by
    have h1 : vA c n q ω t - wr c n q ω W t
        = sd c n q ω * (fam c n q k).U (sd c n q ω) ((clock c).tau n q ω + t) ω :=
      gap_eq c n q (hS t ht)
    have h2 := (U_pos c n q le_self_add (hS t ht)).1
    rw [he, one_mul] at h1
    rw [he] at h2
    linarith
  have hne : ∀ t : ℝ≥0, (t : ℝ≥0∞) < S → vA c n q ω t ≠ wr c n q ω W t := fun t ht =>
    (hgap t ht).ne'
  refine
    { w_zero := Sh.w_zero
      vL_zero := Sh.vL_zero
      vR_zero := fun i => ?_
      continuousOn_w := Sh.cw
      continuousOn_vL := Sh.cL
      continuousOn_vR := fun i => ?_
      antitone_vL := fun {t} ht => (Sh.ord t ht).1
      vL_le_w := fun {t} ht => (Sh.ord t ht).2.1
      w_le_vR := fun {t} ht i => ?_
      monotone_vR := fun {t} ht => ?_
      integrable_gapL := fun {t} ht i => (Sh.eqL t ht i).1
      integrable_gapR := fun {t} ht i => ?_
      w_eq := fun {t} ht => ?_
      vL_eq := fun {t} ht i => (Sh.eqL t ht i).2
      vR_eq := fun {t} ht i => ?_
      volume_collisionL := Sh.colL
      volume_collisionR := fun i => ?_
      not_threshold := fun {t} ht => ?_ }
  · simp only [insR, hz]
  · refine Fin.succAboveCases j ?_ (fun l => ?_) i
    · rw [insR_same]; exact cont_vA c n q hω hS
    · rw [insR_succ]; exact Sh.cR l
  · refine Fin.succAboveCases j ?_ (fun l => ?_) i
    · rw [insR_same]; exact (hgap t ht).le
    · rw [insR_succ]; exact (Sh.ord t ht).2.2.1 l
  · refine mono_insertNth j (vA c n q ω t) (fun l => wr c n q ω (VR l) t) (Sh.ord t ht).2.2.2
      (fun l hl => (hord l t ht).1 ((lt_cntR_iff hmono _ l).1 (hj ▸ hl))) fun l hl => ?_
    refine (hord l t ht).2 (le_of_lt (lt_of_not_ge fun h => ?_))
    exact absurd ((lt_cntR_iff hmono _ l).2 h) (not_lt.2 (hj ▸ hl))
  · refine Fin.succAboveCases j ?_ (fun l => ?_) i
    · rw [insR_same]; exact intg_gap c n q (hS t ht)
    · rw [insR_succ]; exact (Sh.eqR t ht l).1
  · rw [Fin.sum_univ_succAbove _ j]
    simp only [insR_same, insR_succ, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    rw [driver c n q hω (hS t ht)]
    ring
  · refine Fin.succAboveCases j ?_ (fun l => ?_) i
    · rw [insR_same, Fin.insertNth_apply_same]; exact vA_eq c n q hω (hS t ht)
    · rw [insR_succ, Fin.insertNth_apply_succAbove]; exact (Sh.eqR t ht l).2
  · refine Fin.succAboveCases j ?_ (fun l => ?_) i
    · rw [insR_same]
      refine measure_mono_null (t := (∅ : Set ℝ)) (fun s hs => ?_) measure_empty
      exact hne _ hs.2.1 hs.2.2.symm
    · rw [insR_succ]; exact Sh.colR l
  · have h := Sh.nthr t ht
    unfold ForceWord.ThresholdCondition at h ⊢
    unfold insR
    rwa [sum_filter_insertNth j (vA c n q ω t) (wr c n q ω W t) _ (fun l => wr c n q ω (VR l) t)
      ρR (hne t ht)]

theorem path_left (n : ℕ) (q : ℝ≥0) {k : ℕ} {ω : Ω} (hω : ω ∈ H) {S : ℝ≥0∞}
    (hS : ∀ t : ℝ≥0, (t : ℝ≥0∞) < S → (clock c).tau n q ω + t ≤ sg c n q k ω)
    (he : sd c n q ω = -1) (hg : GoodWord ρL ρR (wd c n q ω)) (j : Fin (nL + 1))
    (hj : (j : ℕ) = cntL (wd c n q ω).1 (vA c n q ω 0)) :
    IsSLEPathUpTo a (Fin.insertNth (α := fun _ => ℝ) j (vA c n q ω 0) (wd c n q ω).1)
      (wd c n q ω).2 (Fin.insertNth (α := fun _ => ℝ) j (2 * α * Real.sqrt a) ρL) ρR
      (wr c n q ω W) (insR j (vA c n q ω) fun l => wr c n q ω (VL l))
      (fun i => wr c n q ω (VR i)) (X c n q ω) S := by
  have Sh := shifted_at c n q hω hS
  have hanti : Antitone (wd c n q ω).1 := hg.2.1.1
  have hz : (fun l => wr c n q ω (VL l) 0) = (wd c n q ω).1 := funext Sh.vL_zero
  have hord : ∀ (l : Fin nL) (t : ℝ≥0), (t : ℝ≥0∞) < S →
      ((wd c n q ω).1 l ≤ vA c n q ω 0 → wr c n q ω (VL l) t ≤ vA c n q ω t) ∧
        (vA c n q ω 0 ≤ (wd c n q ω).1 l → vA c n q ω t ≤ wr c n q ω (VL l) t) :=
    fun l t ht => order_added c n q hω hS (v := wr c n q ω (VL l)) (x := (wd c n q ω).1 l)
      (fun t ht => Sh.eqL t ht l)
      (fun t ht => by
        rw [he]
        have := (Sh.ord t ht).2.1 l
        linarith)
      (Sh.colL l) ht
  have hgap : ∀ t : ℝ≥0, (t : ℝ≥0∞) < S → vA c n q ω t < wr c n q ω W t := fun t ht => by
    have h1 : vA c n q ω t - wr c n q ω W t
        = sd c n q ω * (fam c n q k).U (sd c n q ω) ((clock c).tau n q ω + t) ω :=
      gap_eq c n q (hS t ht)
    have h2 := (U_pos c n q le_self_add (hS t ht)).1
    rw [he, neg_one_mul] at h1
    rw [he] at h2
    linarith
  have hne : ∀ t : ℝ≥0, (t : ℝ≥0∞) < S → vA c n q ω t ≠ wr c n q ω W t := fun t ht =>
    (hgap t ht).ne
  refine
    { w_zero := Sh.w_zero
      vL_zero := fun i => ?_
      vR_zero := Sh.vR_zero
      continuousOn_w := Sh.cw
      continuousOn_vL := fun i => ?_
      continuousOn_vR := Sh.cR
      antitone_vL := fun {t} ht => ?_
      vL_le_w := fun {t} ht i => ?_
      w_le_vR := fun {t} ht => (Sh.ord t ht).2.2.1
      monotone_vR := fun {t} ht => (Sh.ord t ht).2.2.2
      integrable_gapL := fun {t} ht i => ?_
      integrable_gapR := fun {t} ht i => (Sh.eqR t ht i).1
      w_eq := fun {t} ht => ?_
      vL_eq := fun {t} ht i => ?_
      vR_eq := fun {t} ht i => (Sh.eqR t ht i).2
      volume_collisionL := fun i => ?_
      volume_collisionR := Sh.colR
      not_threshold := fun {t} ht => ?_ }
  · simp only [insR, hz]
  · refine Fin.succAboveCases j ?_ (fun l => ?_) i
    · rw [insR_same]; exact cont_vA c n q hω hS
    · rw [insR_succ]; exact Sh.cL l
  · refine mono_insertNth (α := ℝᵒᵈ) j (vA c n q ω t) (fun l => wr c n q ω (VL l) t)
      (Sh.ord t ht).1
      (fun l hl => (hord l t ht).2 ((lt_cntL_iff hanti _ l).1 (hj ▸ hl))) fun l hl => ?_
    change wr c n q ω (VL l) t ≤ vA c n q ω t
    refine (hord l t ht).1 (le_of_lt (lt_of_not_ge fun h => ?_))
    exact absurd ((lt_cntL_iff hanti _ l).2 h) (not_lt.2 (hj ▸ hl))
  · refine Fin.succAboveCases j ?_ (fun l => ?_) i
    · rw [insR_same]; exact (hgap t ht).le
    · rw [insR_succ]; exact (Sh.ord t ht).2.1 l
  · refine Fin.succAboveCases j ?_ (fun l => ?_) i
    · rw [insR_same]; exact intg_gap c n q (hS t ht)
    · rw [insR_succ]; exact (Sh.eqL t ht l).1
  · rw [Fin.sum_univ_succAbove _ j]
    simp only [insR_same, insR_succ, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    rw [driver c n q hω (hS t ht)]
    ring
  · refine Fin.succAboveCases j ?_ (fun l => ?_) i
    · rw [insR_same, Fin.insertNth_apply_same]; exact vA_eq c n q hω (hS t ht)
    · rw [insR_succ, Fin.insertNth_apply_succAbove]; exact (Sh.eqL t ht l).2
  · refine Fin.succAboveCases j ?_ (fun l => ?_) i
    · rw [insR_same]
      refine measure_mono_null (t := (∅ : Set ℝ)) (fun s hs => ?_) measure_empty
      exact hne _ hs.2.1 hs.2.2.symm
    · rw [insR_succ]; exact Sh.colL l
  · have h := Sh.nthr t ht
    unfold ForceWord.ThresholdCondition at h ⊢
    unfold insR
    rwa [sum_filter_insertNth j (vA c n q ω t) (wr c n q ω W t) _ (fun l => wr c n q ω (VL l) t)
      ρL (hne t ht)]

end IGBlueprint.PrintedIV.EndFamily
