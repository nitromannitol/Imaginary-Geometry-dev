import IGBlueprint.Lib.N37_4FinLawMeaA
import IGBlueprint.Lib.N37_4FinTrs
import IGBlueprint.Lib.N27_6FinPla
import IGBlueprint.Lib.N27_6FinClk

/-!
# Node 37.4, bank heights: the values for each mate of the first ray

`same_X`: two fine plane rays with the same path up to a fresh time have the same tip and force there. `mateVals`: the values at the banks
of the first ray, in the chart of each mate at a fresh rational time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_1Fin IGBlueprint.Lib.N29_6Fin IGBlueprint.Lib.N29_1
open IGBlueprint.Lib.N25_6Fin (Alive)
open IGBlueprint.Lib.N29_7Fin (Fine Psi Psi_tip Psi_period inv_tip)
open QuantumZipper (H)

variable {e e' : PlaneRay} {T : ℝ}

theorem face_eq (e : PlaneRay) (T : ℝ) (s : Side) (x : ℝ) : face e T s x = e.inv T (cpt (off e T s x - e.U T)) := rfl

theorem same_tip (h : Fine e) (h' : Fine e') (hF : ∀ t ≤ T, e.tipLog t = e'.tipLog t) :
    e.trace T = e'.trace T ∧ e.inv T = e'.inv T ∧ e.U T = e'.U T := by
  have hη : ∀ t ≤ T, e.η t = e'.η t := fun t ht => by rw [← h.exp, ← h'.exp, hF t ht]
  have h1 : e.trace T = e'.trace T := by
    show insert 0 _ = insert 0 _
    congr 1
    exact image_congr fun t ht => hη t ht
  have hi : e.inv T = e'.inv T := by
    show exteriorInverse _ _ = exteriorInverse _ _
    rw [h1]
  refine ⟨h1, hi, ?_⟩
  have hP : Psi e T = Psi e' T := by funext y; unfold Psi; rw [hi]
  have h1 := inv_tip h'.gen T
  rw [← hi, ← hη T le_rfl] at h1
  have h2 := access_unique h.good T (IGBlueprint.Lib.N28_1Fin.cis_mem_circle _) h1
  rw [cis_w] at h2
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
  have h3 : ((-e'.U T : ℝ) : ℂ) = ((-e.U T : ℝ) : ℂ) + 2 * π * (k : ℂ) := by
    refine mul_right_cancel₀ Complex.I_ne_zero ?_
    rw [hk]; ring
  have h4 := Psi_tip e' T
  rw [h3, ← hP, Psi_period, Psi_tip, ← hF T le_rfl, sub_eq_self] at h4
  have h5 : (k : ℂ) = 0 := by
    have : (2 * (π : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
    rcases mul_eq_zero.1 h4 with h5 | h5
    · exact (mul_eq_zero.1 h5).resolve_left this
    · exact absurd h5 Complex.I_ne_zero
  rw [h5, mul_zero, add_zero] at h3
  exact (neg_injective (Complex.ofReal_injective h3)).symm

/-- The force is read from the times along the banks. -/
theorem X_le (h : Fine e) (h' : Fine e') (hη : ∀ t ≤ T, e.η t = e'.η t) (hi : e.inv T = e'.inv T) (hU : e.U T = e'.U T)
    (hX : e.X T ∈ Ioo 0 (2 * π)) (hX' : e'.X T ∈ Ioo 0 (2 * π)) : e.X T ≤ e'.X T := by
  by_contra! hlt
  obtain ⟨g, B⟩ := exists_bank h.good (long_of_mem hX .left)
  obtain ⟨g', B'⟩ := exists_bank h'.good (long_of_mem hX' .right)
  have hX1 := hX.1
  have hX2 : 0 < 2 * π - e'.X T := by linarith [hX'.2]
  set x : ℝ → ℝ := fun y => (y - (-e.U T + (2 * π - e.X T))) / e.X T with hx
  set x' : ℝ → ℝ := fun y => (-e.U T + (2 * π - e'.X T) - y) / (2 * π - e'.X T) with hx'
  set J := Ioo (-e.U T + (2 * π - e.X T)) (-e.U T + (2 * π - e'.X T)) with hJ
  have m : ∀ y ∈ J, x y ∈ Ioo (0 : ℝ) 1 := fun y hy =>
    ⟨div_pos (by linarith [hy.1]) hX1, (div_lt_one hX1).2 (by linarith [hy.2, hX'.1])⟩
  have m' : ∀ y ∈ J, x' y ∈ Ioo (0 : ℝ) 1 := fun y hy =>
    ⟨div_pos (by linarith [hy.2]) hX2, (div_lt_one hX2).2 (by linarith [hy.1, hX.2])⟩
  have key : ∀ y ∈ J, g (x y) = g' (x' y) := fun y hy => by
    have a1 := B.val _ (m y hy)
    have a2 := B'.val _ (m' y hy)
    have e1 : off e T .left (x y) - e.U T = y := by
      unfold off; rw [show Side.left.select 0 (2 * π) = 0 by simp [Side.select]]; simp only [hx]; field_simp; ring
    have e2 : off e' T .right (x' y) - e'.U T = y := by
      unfold off; rw [show Side.right.select 0 (2 * π) = 2 * π by simp [Side.select], ← hU]; simp only [hx']; field_simp; ring
    rw [face_eq, e1] at a1
    rw [face_eq, e2, ← hi, a1] at a2
    have a3 := OnePoint.coe_injective a2
    have b1 := B.le _ (m y hy)
    have b2 := B'.le _ (m' y hy)
    rcases lt_trichotomy (g (x y)) (g' (x' y)) with h1 | h1 | h1
    · exact absurd (by rw [hη _ b2, a3]) (B.last _ (m y hy) _ h1 b2)
    · exact h1
    · exact absurd (by rw [← hη _ b1, a3]) (B'.last _ (m' y hy) _ h1 b1)
  have hvv : -e.U T + (2 * π - e.X T) < -e.U T + (2 * π - e'.X T) := by linarith
  obtain ⟨y₁, h1, h2⟩ := exists_between hvv
  obtain ⟨y₂, h3, h4⟩ := exists_between h2
  have j1 : y₁ ∈ J := ⟨h1, h2⟩
  have j2 : y₂ ∈ J := ⟨h1.trans h3, h4⟩
  have k1 := B.mono (m _ j1) (m _ j2) (div_lt_div_of_pos_right (by linarith) hX1)
  have k2 := B'.mono (m' _ j2) (m' _ j1) (div_lt_div_of_pos_right (by linarith) hX2)
  rw [key _ j1, key _ j2] at k1
  exact lt_asymm k1 k2

/-- **The force is determined by the path.** -/
theorem same_X (h : Fine e) (h' : Fine e') (hF : ∀ t ≤ T, e.tipLog t = e'.tipLog t) (hf : ∀ u < T, e.η u ≠ e.η T) : e.X T = e'.X T := by
  obtain ⟨-, hi, hU⟩ := same_tip h h' hF
  have hη : ∀ t ≤ T, e.η t = e'.η t := fun t ht => by rw [← h.exp, ← h'.exp, hF t ht]
  have hf' : ∀ u < T, e'.η u ≠ e'.η T := fun u hu => by rw [← hη u hu.le, ← hη T le_rfl]; exact hf u hu
  have hX := fresh_X h.good hf
  have hX' := fresh_X h'.good hf'
  exact le_antisymm (X_le h h' hη hi hU hX hX') (X_le h' h (fun t ht => (hη t ht).symm) hi.symm hU.symm hX' hX)

/-- The exterior mean depends only on the past, the tip and the force. -/
theorem extMean_same (h1 : e.trace T = e'.trace T) (h2 : e.U T = e'.U T) (h3 : e.X T = e'.X T) (p : Seed) :
    e.extMean p T = e'.extMean p T := by
  have hx : e.exterior T = e'.exterior T := by unfold PlaneRay.exterior PlaneRay.domain; rw [h1]
  have hj : e.jCoord T = e'.jCoord T := by unfold PlaneRay.jCoord PlaneRay.j PlaneRay.inv; rw [h1]
  have hl : e.lifted p.ρ T = e'.lifted p.ρ T := by unfold PlaneRay.lifted PlaneRay.V; rw [h2, h3]
  have hL : ∀ f, e.extLog T f = e'.extLog T f := fun f => by unfold PlaneRay.extLog; rw [hx]
  funext z
  unfold PlaneRay.extMean PlaneRay.chartTerm
  rw [hl, hj, hL, hL]

/-- **The values of `u` at the banks of the ray, in the charts of the mates.** -/
def MateVals (p : Seed) (U : Window) (a : Ray) (C : Set ℂ) (u : ℂ → ℝ) : Prop :=
  ∀ (q : ℚ) (e : PlaneRay), Mate U a q e → (∀ t < (q : ℝ), e.η t ≠ e.η q) → ∀ θ ρ : ℝ, 0 < ρ →
    MapsTo (fun y => Complex.exp (Psi e q y)) (H ∩ ball (θ : ℂ) ρ) C →
      Tendsto (fun y => u (Complex.exp (Psi e q y)) - e.extMean p q (Complex.exp (Psi e q y))) (𝓝[H] (θ : ℂ)) (𝓝 0)

theorem BankVals.mate {p : Seed} {U : Window} {a : Ray} {C : Set ℂ} {u : ℂ → ℝ} (h : BankVals p U a C u) (hw : N28_2Fin.Fine U a)
    (hpl : N27_6Fin.Plane U a) : MateVals p U a C u := by
  intro q e m hf θ ρ hρ hm
  obtain ⟨e', he', hc⟩ := hpl q m.live
  have hF : ∀ t ≤ (q : ℝ), e.tipLog t = e'.tipLog t := fun t ht => by
    rw [← m.pos t ht, N27_6Fin.log_clock hw.walks m.live hc ht]
  obtain ⟨h1, hi, hU⟩ := same_tip m.ln.fine he' hF
  have hP : Psi e q = Psi e' q := by funext y; unfold Psi; rw [hi]
  rw [extMean_same h1 hU (same_X m.ln.fine he' hF hf) p, hP]
  rw [hP] at hm
  exact h q e' he' m.live hc θ ρ hρ hm

/-- **The mean in a face at the banks of the first ray, in the charts of the mates.** -/
theorem mateVals : AeLaw fun p U θ a J => ∀ C, Face U a C → ∀ M : Fld C, MeanIn C J M →
    MateVals p U a (points C) fun z => hvalue M z + θ 0 * p.σ := by
  intro p U Ω _ d m P hd K hK
  obtain ⟨hp, hk, hu, -, -, -, -, -, -, hs, -⟩ := id hd
  have hUt := N37_2Fin.ne_top hd
  obtain ⟨hz, -, hs⟩ := hs 0
  have hs' : HasLawOn P (fun x => (d.γ x 0, moveField (around U 0) 0 (d.θ 0 * p.σ) (d.h x)))
      (maximal p (around U 0) fun w => m (w + 0) + d.θ 0 * p.σ) := Eq.mp (ite_eq_right (c := U = ⊤) hUt) hs
  have hu' := N30_2Around.properData_around (d.θ 0 * p.σ) hu.1 hUt hu.2.1 hu.2.2.2.2 hz
  rw [N25_6Fin.around_zero] at hs' hu'
  have h1 := N27_6Fin.planes p U _ hp hk.2 hu'
  have e2 : (maximal p U fun w => m (w + 0) + d.θ 0 * p.σ).map Prod.fst = P.map d.first := by
    rw [← hs'.2]; exact AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hs'.1
  have h3 := (N27_6Fin.max_std hp hk.2 hu').2.2
  rw [e2] at h1 h3
  filter_upwards [bankVals d m P hd K hK, h1, h3] with a h4 h5 h6 C hC M hM
  exact (h4 C hC M hM).mate h6.fine h5

end IGBlueprint.Lib.N37_4Fin
