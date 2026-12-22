import IGBlueprint.Lib.N27_1FinPos
import IGBlueprint.Lib.N26_1FinShift
import IGBlueprint.Lib.N26_1FinRecover
import IGBlueprint.Lib.N22_1Fin
import IGBlueprint.Lib.N29_6FinStop

/-!
# Node 27.1: every record sees the wall, with a winding number which turns with the index

`exists_wall`, `Wall.shift`, and `wall_pos`: the wanted winding number has positive probability.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_1Fin

open IGBlueprint IGBlueprint.Lib.N24_3Fin

theorem exists_wall {e : PlaneRay} {T s ρ : ℝ} (hg : e.geometricTo T) (hs : s ≤ T) (hρ : -2 < ρ)
    (hK : e.trace s ⊆ closedBall 0 (1 / 2)) (hX : e.X s ∈ Ioo 0 (2 * π)) (d : Side) : ∃ n, Wall d n e ρ s := by
  obtain ⟨o, hoa, hv, hu, c, hc, hcl⟩ := exists_opening (w := -e.U s) hX hρ
  have hoa' : o.a = e.lifted ρ s := by
    rw [hoa]
    show CircleWord.reciprocal _ _ ρ = CircleWord.reciprocal _ _ ρ
    congr 1
    show _ = -(e.U s + e.X s)
    ring
  have hz : 0 < o.z.im := by have := hv.2.2.1; have := hv.2.1; linarith
  obtain ⟨G, k₀, Q, δ, C⟩ := exists_corr' (hull_trace hg hs) hK o hz (sign_cases d)
  obtain ⟨ℓ₁, ℓ₂, ℓ₃, L⟩ := C.logs
  obtain ⟨n, hn⟩ := C.wall_lim L
  exact ⟨n, o, G, k₀, Q, δ, ℓ₁, ℓ₂, ℓ₃, c, hoa', hv, hu, hc, hcl, C, L, hn⟩

theorem trace_addIndex (e : PlaneRay) (j : ℤ) (s : ℝ) : (e.addIndex j).trace s = e.trace s := rfl

theorem Wall.shift {d : Side} {n : ℤ} {e : PlaneRay} {ρ s : ℝ} (h : Wall d n e ρ s) (j : ℤ) :
    Wall d (n + j) (e.addIndex j) ρ s := by
  obtain ⟨o, G, k₀, Q, δ, ℓ₁, ℓ₂, ℓ₃, c, hoa, hv, hu, hc, hcl, C, L, hn⟩ := h
  have hU : (e.addIndex j).U s = e.U s + j * (2 * π) := rfl
  have hX : (e.addIndex j).X s = e.X s := rfl
  let o' : Opening := ⟨(e.addIndex j).lifted ρ s, o.z, o.R, o.x⟩
  have hS := N25_6Fin.sameOp_int (-e.U s) (-(e.U s + e.X s)) ρ o.z o.R o.x j
  have e1 : o' = ⟨CircleWord.reciprocal (-e.U s - j * (2 * π)) (-(e.U s + e.X s) - j * (2 * π)) ρ, o.z, o.R, o.x⟩ := by
    show (⟨CircleWord.reciprocal (-(e.addIndex j).U s) (-((e.addIndex j).U s + (e.addIndex j).X s)) ρ, _, _, _⟩ : Opening) = _
    rw [hU, hX]
    congr 2 <;> ring
  have e2 : o = ⟨CircleWord.reciprocal (-e.U s) (-(e.U s + e.X s)) ρ, o.z, o.R, o.x⟩ := by
    have : o.a = CircleWord.reciprocal (-e.U s) (-(e.U s + e.X s)) ρ := hoa
    rw [← this]
  rw [← e1, ← e2] at hS
  have hw : o'.a.w = o.a.w + ((-j : ℤ) : ℝ) * fullTurn := by
    show -(e.addIndex j).U s = _
    rw [hU, hoa]
    show _ = -e.U s + _
    unfold fullTurn; push_cast; ring
  have hf : o'.f = o.f := opening_f_congr rfl hw
  have L' : Logs o' G k₀ δ (fun u => ℓ₁ u + (((-j : ℤ) : ℝ) * fullTurn : ℝ) * Complex.I)
    (fun u => ℓ₂ u + (((-j : ℤ) : ℝ) * fullTurn : ℝ) * Complex.I) ℓ₃ := L.shift (o' := o') rfl hw
  refine ⟨o', G, k₀, Q, δ, _, _, ℓ₃, c, rfl, hS.valid.2 hv, hS.unf.2 hu, hc, by rw [hS.word]; exact hcl,
    C.congr rfl hf, L', fun x hx => ?_⟩
  have h1 := (hn x hx).sub_const (((-j : ℤ) : ℝ) * fullTurn)
  have h2 : (n : ℝ) * fullTurn - ((-j : ℤ) : ℝ) * fullTurn = ((n + j : ℤ) : ℝ) * fullTurn := by push_cast; ring
  rw [h2] at h1
  refine h1.congr fun u => ?_
  exact (aC_shift ℓ₁ ℓ₂ ℓ₃ (-j) u).symm

variable {U V : Window} {p : Seed} {m : ℂ → ℝ}

/-- **Every winding number has positive probability**, by turning the index. -/
theorem wall_pos (hU : properData U m) (hV : exitWindow V U) (hp : p.good) {d : Side} {s : ℝ}
    (hg : ∀ᵐ x ∂exitJoint p m V U, ∃ n, Wall d n x.1 p.ρ s) (n₀ : ℤ) :
    ¬ ∀ᵐ x ∂exitJoint p m V U, ¬ Wall d n₀ x.1 p.ρ s := by
  intro hno
  have hJ : ExitPrescription p m V (exitJoint p m V U) :=
    (N29_6Fin.exit_ac hp hU hV (N22_1Fin.uniqueExit p hp U m hU V hV)).1
  have hJ1 : IsProbabilityMeasure (exitJoint p m V U) := hJ.1.1
  obtain ⟨g, hgp⟩ : ∃ g : ℂ → ℝ, plateau (closure (points V)) U g 1 := N26_1Fin.exists_plateau hV.2.2.1 hV.2.2.2
  -- each other winding number is also impossible
  have hall : ∀ n : ℤ, ∀ᵐ x ∂exitJoint p m V U, ¬ Wall d n x.1 p.ρ s := by
    intro n
    have hid := N26_1Fin.turn_identity hU hV hp.1 hJ (N22_1Fin.uniqueExit p hp U m hU V hV) hgp (n₀ - n)
    have h1 := N26_1Fin.ac_tilted (p := p) (J := exitJoint p m V U) (m := m)
      (⟨g, N26_1Fin.zs_plateau hgp⟩ : LQGMetric.MarkovZB.zsSub (U : Set ℂ)) (n₀ - n)
    refine h1.ae_le ?_
    have h2 := hno
    rw [← hid] at h2
    have h3 := ae_of_ae_map (N26_1Fin.measurable_turnPair g (n₀ - n)).aemeasurable h2
    filter_upwards [h3] with x hx hw
    refine hx ?_
    have h4 := hw.shift (n₀ - n)
    rwa [add_sub_cancel] at h4
  have h5 : ∀ᵐ x ∂exitJoint p m V U, False := by
    filter_upwards [hg, ae_all_iff.2 hall] with x ⟨n, hn⟩ h
    exact h n hn
  have h6 : exitJoint p m V U = 0 := by
    rw [← Measure.measure_univ_eq_zero]
    have := h5
    rw [ae_iff] at this
    simpa using this
  exact IsProbabilityMeasure.ne_zero _ h6

end IGBlueprint.Lib.N27_1Fin
