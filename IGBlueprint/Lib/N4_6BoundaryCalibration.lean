import IGBlueprint.Lib.N4_6LiftLimit
import IGBlueprint.Lib.N4_1Mean
import IGBlueprint.Lib.N4_6BoundaryTurn
import IGBlueprint.Lib.N4_6LaunchGeometry

/-! The constant boundary turns of two actual receiving launches agree
at a common live forward-bank point when the original bank lifts match.
Near the opening a small regular real interval avoids all nonzero marks. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Classical NNReal ENNReal

namespace IGBlueprint.Lib.N4_6BoundaryCalibration

open IGBlueprint IGBlueprint.Lib.N4_6LiftLimit IGBlueprint.Lib.N4_6PostForward
open IGBlueprint.Lib.N4_6LaunchGeometry IGBlueprint.Lib.N4_6ForwardCoord
open QuantumZipper (fwdHull)

/-- Exact equality of the continued boundary turns, computed from the
actual original field lifts and the same normalized physical inverse. -/
theorem boundary_turn_eq {C : Cap} (hC : C.valid) {A B : BankView} {v : ℝ} {s : Side}
    (hA : A.good C v s) (hB : B.good C v s)
    {a b : Stage} (hWa : Continuous a.W) (hWb : Continuous b.W) (ha0 : a.W 0 = 0) (hb0 : b.W 0 = 0)
    {t q : ℝ≥0} {y : ℝ} (hy : y ∈ Ioo C.l C.r)
    (hAliveA : ∃ u, QuantumZipper.IsForwardSol a.toDrive.realDriver (localCoord A.f (y : ℂ)) t u)
    (hAliveB : ∃ u, QuantumZipper.IsForwardSol b.toDrive.realDriver (localCoord B.f (y : ℂ)) q u)
    {l : ℝ} (hAa : Tendsto A.a (𝓝[points C.inside] (y : ℂ)) (𝓝 l))
    (hBa : Tendsto B.a (𝓝[points C.inside] (y : ℂ)) (𝓝 l))
    {P : ℂ → ℂ} {θ α β : ℂ → ℝ} {x : ℝ}
    (hP : Tendsto P (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 (y : ℂ)))
    (hPm : MapsTo P QuantumZipper.H (points C.inside))
    (hLiveA : MapsTo (localCoord A.f ∘ P) QuantumZipper.H (QuantumZipper.H \ fwdHull a.toDrive.realDriver t))
    (hLiveB : MapsTo (localCoord B.f ∘ P) QuantumZipper.H (QuantumZipper.H \ fwdHull b.toDrive.realDriver q))
    (hα : EqOn α (fun z => θ z + A.a (P z) + N37_3.logTerm a.toDrive.realDriver t (postForward A a t (P z))) QuantumZipper.H)
    (hβ : EqOn β (fun z => θ z + B.a (P z) + N37_3.logTerm b.toDrive.realDriver q (postForward B b q (P z))) QuantumZipper.H)
    {n m : ℤ}
    (hαlim : Tendsto α (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 ((n : ℝ)*(2*Real.pi))))
    (hβlim : Tendsto β (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 ((m : ℝ)*(2*Real.pi)))) : n = m := by
  let L := 𝓝[QuantumZipper.H] (x : ℂ)
  have hH : ∀ᶠ z in L, z ∈ QuantumZipper.H := self_mem_nhdsWithin
  have hA' := continued_lift_limit hC hA hWa ha0 hy hAliveA hP (hH.mono hPm)
    (hH.mono hLiveA) hAa (θ := fun _ => 0) (θ₀ := 0) tendsto_const_nhds
  have hB' := continued_lift_limit hC hB hWb hb0 hy hAliveB hP (hH.mono hPm)
    (hH.mono hLiveB) hBa (θ := fun _ => 0) (θ₀ := 0) tendsto_const_nhds
  have hd : Tendsto (fun z => α z-β z) L (𝓝 0) := by
    have hh := hA'.sub hB'
    rw [sub_self] at hh
    refine hh.congr' ?_
    filter_upwards [hH] with z hz
    rw [hα hz,hβ hz]
    ring
  haveI : L.NeBot := IGBlueprint.Lib.N4_5X.nhdsWithin_QH_neBot x
  have he := tendsto_nhds_unique (hαlim.sub hβlim) hd
  have hreal : (n : ℝ) = (m : ℝ) := by
    have hπ := Real.pi_pos
    apply mul_right_cancel₀ (show 2*Real.pi ≠ 0 by positivity)
    exact sub_eq_zero.1 he
  exact_mod_cast hreal

/-- The finitely many nonzero force marks leave a regular opening interval
which stays free of every such mark under the actual real boundary chart. -/
theorem opening_mark_clearance {F G : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hGc : ContinuousOn G (ball (0 : ℂ) r)) (hG0 : G 0 = 0)
    (hGe : EqOn G F (ball (0 : ℂ) r ∩ QuantumZipper.H)) (w : Word) :
    ∃ δ > 0, δ < r ∧ ∀ x ∈ Ioo (-δ) δ, realValue F x ∈ w.marks → realValue F x = 0 := by
  let K := w.marks \ {0}
  have hK : IsClosed K := (IGBlueprint.Lib.N4_1.marks_finite w).diff.isClosed
  have h0 : (0 : ℝ) ∈ Kᶜ := by simp [K]
  have hG : ContinuousAt (fun z : ℂ => (G z).re) 0 :=
    continuous_re.continuousAt.comp (hGc.continuousAt (ball_mem_nhds _ hr))
  have hlim := hG.tendsto
  simp only [hG0,zero_re] at hlim
  obtain ⟨ε,hε,hεK⟩ := Metric.eventually_nhds_iff.1 (hlim.eventually (hK.isOpen_compl.mem_nhds h0))
  let δ := min r ε / 2
  have hδ : 0 < δ := div_pos (lt_min hr hε) (by norm_num)
  have hδr : δ < r := by dsimp [δ]; linarith [min_le_left r ε]
  have hδε : δ ≤ ε := by dsimp [δ]; linarith [min_le_right r ε]
  refine ⟨δ,hδ,hδr,fun x hx hm => ?_⟩
  have hxδ : (x : ℂ) ∈ ball (0 : ℂ) δ := by
    rw [mem_ball_zero_iff,norm_real,Real.norm_eq_abs,abs_lt]
    exact hx
  have hxR := ball_subset_ball hδr.le hxδ
  have he := (realValue_eq hGc hGe hxR).2
  have hnot : (G (x : ℂ)).re ∉ K := hεK (ball_subset_ball hδε hxδ)
  by_contra hn
  rw [he] at hm hn
  exact hnot ⟨hm,hn⟩

end IGBlueprint.Lib.N4_6BoundaryCalibration
