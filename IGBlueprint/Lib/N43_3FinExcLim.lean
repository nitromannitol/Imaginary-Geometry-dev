import IGBlueprint.Lib.N43_2FinPol
import IGBlueprint.Lib.N43_3FinDefs
import IGBlueprint.Lib.N31_2FinG

/-!
# Node 43.3: the limit paths of two rays whose codes correspond

`crv_limit`: the curves of a ray which lands, up to late times, converge to its limit path. `limit_map`: if the codes of a second ray are
the images of the codes of the first ray under an isometry of the sphere, then the second limit path is the image of the first.
`land`: every ray lands (43.2 with 31.2, no open input).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_2Fin
open IGBlueprint.Lib.N43_1Fin (Trk Reads)
open IGBlueprint.Lib.N25_6Fin (Alive posAt)

/-- **Every ray lands.** -/
theorem land : LandStep := landStep N31_2Fin.n31_2

section

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {z z' : ℂ} {γ γ' : Ray} {q q' : Sph}

/-- **The curves up to late times converge to the limit path.** -/
theorem crv_limit (hz : z ∈ H) (hf : N28_2Fin.Fine (around hWin z) γ) (hq : q ∈ frontier half) (hl : Ray.lands hWin z γ q)
    {T : ℕ → ℝ} (hT : ∀ n, T n ∈ Alive (around hWin z) γ) (hL : Tendsto T atTop (late (Alive (around hWin z) γ)))
    (h : ∀ n, Trk (N43_1Fin.pos hWin z γ) z (T n)) : Tendsto (fun n => (h n).crv) atTop (𝓝 (Ray.limitPath hWin z γ)) := by
  have hP := path_of_fine hf
  have hw := hf.walks
  have hq' : Tendsto (fun t => pt (N43_1Fin.pos hWin z γ t)) (late (Alive (around hWin z) γ)) (𝓝 q) :=
    N25_6Fin.tendsto_of_lands hl
  choose g hg using trk_fine hf
  have hG : Tendsto (Ray.geometry hWin z γ) atTop (𝓝 (Ray.limitPath hWin z γ)) :=
    (CurveMeas.directedLimit_iff _ _).1 (closeStep z γ q hz hf hq hl).1.1
  have hTm : StrictMono (Ray.endTime (around hWin z) γ) := strictMono_nat_of_lt_succ hw.strict
  refine Metric.tendsto_atTop'.2 fun ε hε => ?_
  obtain ⟨a, ha, h1⟩ := (mem_late hP.ne).1 (hq' (Metric.ball_mem_nhds q (show 0 < ε / (4 * π) by positivity)))
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop'.1 hG (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := mem_atTop_sets.1 (hL ((mem_late hP.ne).2 ⟨a, ha, fun t ht => ht.2⟩ : Ioi a ∈ late (Alive (around hWin z) γ)))
  refine ⟨N, fun n hn => ?_⟩
  have ha' : a < T n := hN n hn.le
  obtain ⟨i, hi⟩ := hT n
  set m := max i (M + 1)
  have hle : T n ≤ Ray.endTime (around hWin z) γ m := hi.trans (hTm.monotone (le_max_left _ _))
  have h2 := dist_crv (g m) hle (ε := ε / (2 * π)) (by positivity) fun t ht => by
    have a1 := h1 ⟨⟨m, ht.2⟩, ha'.trans_le ht.1⟩
    have a2 := h1 ⟨hT n, ha'⟩
    have a1' : dist (pt (N43_1Fin.pos hWin z γ t)) q < ε / (4 * π) := a1
    have a2' : dist (pt (N43_1Fin.pos hWin z γ (T n))) q < ε / (4 * π) := a2
    refine (dist_triangle_right _ _ q).trans ((add_le_add a1'.le a2'.le).trans (le_of_eq ?_))
    field_simp; ring
  have h3 : dist (Ray.geometry hWin z γ m) (Ray.limitPath hWin z γ) < ε / 2 :=
    hM m (lt_of_lt_of_le (Nat.lt_succ_self M) (le_max_right _ _))
  rw [hg m] at h3
  have h4 : π / 2 * (ε / (2 * π)) = ε / 4 := by field_simp; ring
  rw [h4] at h2
  refine (dist_triangle _ (g m).crv _).trans_lt ?_
  have h5 : dist (h n).crv (g m).crv ≤ ε / 4 := h2
  linarith

/-- The codes of a ray along windows which fill the half-plane converge to the limit path. -/
theorem code_limit (hz : z ∈ H) (hf : N28_2Fin.Fine (around hWin z) γ) (hq : q ∈ frontier half) (hl : Ray.lands hWin z γ q)
    {D : ℕ → Window} (hD : Levels D z) (hc : ∀ u ∈ H, u ∈ ⋃ n, points (D n)) {c : ℕ → Curve}
    (h : ∀ n, Reads hWin z γ (D n) (c n)) : Tendsto c atTop (𝓝 (Ray.limitPath hWin z γ)) := by
  choose T h1 h2 h3 h4 h5 using h
  have hP := path_of_fine hf
  have hE : Exits D (N43_1Fin.pos hWin z γ) (Alive (around hWin z) γ) (fun n => N43_1Fin.pos hWin z γ (T n)) T :=
    ⟨h1, h2, h3, fun _ => rfl⟩
  have h6 := crv_limit hz hf hq hl h1 (exits_late hD hP hE fun t ht _ => hc _ (hP.maps ht)) h4
  rwa [show c = fun n => (h4 n).crv from funext h5]

/-- **Corresponding codes give corresponding limit paths.** -/
theorem limit_map {Φ : SphereMap} (hΦ : N1_1.Iso Φ) (hz : z ∈ H) (hz' : z' ∈ H) (hf : N28_2Fin.Fine (around hWin z) γ)
    (hf' : N28_2Fin.Fine (around hWin z') γ') (hq : q ∈ frontier half) (hq' : q' ∈ frontier half) (hl : Ray.lands hWin z γ q)
    (hl' : Ray.lands hWin z' γ' q') {D D' : ℕ → Window} (hD : Levels D z) (hD' : Levels D' z')
    (hc : ∀ u ∈ H, u ∈ ⋃ n, points (D n)) (hc' : ∀ u ∈ H, u ∈ ⋃ n, points (D' n)) {c c' : ℕ → Curve}
    (h : ∀ n, Reads hWin z γ (D n) (c n)) (h' : ∀ n, Reads hWin z' γ' (D' n) (c' n)) (e : ∀ n, (c n).map Φ = c' n) :
    Ray.limitPath hWin z' γ' = (Ray.limitPath hWin z γ).map Φ := by
  have h1 := code_limit hz hf hq hl hD hc h
  have h2 := code_limit hz' hf' hq' hl' hD' hc' h'
  have h3 := ((N1_1.continuous_cmap hΦ).tendsto _).comp h1
  refine (tendsto_nhds_unique h2 (h3.congr fun n => ?_)).trans (N1_1.map_eq_cmap hΦ _).symm
  rw [← e n]
  exact (N1_1.map_eq_cmap hΦ _).symm

end

end IGBlueprint.Lib.N43_3Fin
