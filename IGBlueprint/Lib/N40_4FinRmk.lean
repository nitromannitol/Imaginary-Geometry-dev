import IGBlueprint.Lib.N40_4FinFlk
import IGBlueprint.Lib.N40_3FinPerPla
import IGBlueprint.Lib.N40_2RepLin
import IGBlueprint.Lib.N40_4FinShf

/-!
# Node 40.4: the marks of the run

`run_mk`: almost surely all gaps of the words of the run follow the equation of the forces after the last change.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N40_2Cor IGBlueprint.Lib.N40_2Rep
open IGBlueprint.Lib.N28_1Fin IGBlueprint.Lib.N29_7Fin
open IGBlueprint.Lib.N40_3Fin (gpd run_ends read_null nul_eqn nul_col eqnZ colZ gpS_wd gap_gpS turnSum forceEq_const)

variable {p : Seed} {K : ℝ} {u : StrictPlan} {F : CircleWord → DiskField → Radial}

theorem run_fine (hp : p.sector K) (hF : Choice p F) (hu : u.valid) :
    ∀ᵐ x ∂wpField p.r, Fine (runF F u p x.rep).e := by
  filter_upwards [run_good hp hF hu, run_ne hp hF hu] with x ⟨_, S, j, θ, y, _, hy⟩ hne
  exact ⟨N40_3Fin.goodPlane_of_nice hy.held.gen hne hy.held.nice, N40_2Rep.logProps hy.held.gen hy.held.nice hy.trans hne⟩

/-- A run without changes has the word of its ray. -/
theorem marks_none {g : PlaneField} (h : (run u p g).stages = []) : (run u p g).marks = (run u p g).e.lifted p.ρ := by
  have key : ∀ (L : List (PlaneStop × ℝ)) (c : HeldRay), (c.stages = [] → c.marks = c.e.lifted p.ρ) →
      (L.foldl (step p g) c).stages = [] →
      (L.foldl (step p g) c).marks = (L.foldl (step p g) c).e.lifted p.ρ := by
    intro L
    induction L with
    | nil => exact fun c h1 h2 => h1 h2
    | cons j L ih =>
      intro c h1 h2
      refine ih _ ?_ h2
      unfold step
      split_ifs with h3
      · exact h1
      · rcases j.1 c.stages c.e with _ | s
        · exact h1
        · intro h4
          exact absurd h4 (by simp [change])
  have h' := h
  unfold run at h' ⊢
  exact key u.changes (HeldRay.start p g u.first) (fun _ => rfl) h'

theorem turnTot_wd (S : List (ℝ × ℤ)) (w : ℝ) (v : ℕ → ℝ) : turnTot (wd S w v) = turnSum S := by
  have h1 : ∀ a : CircleWord, turnTot a = turnSum (shape a) := fun a => by
    unfold turnTot turnSum shape
    rw [List.map_map, ← List.sum_ofFn]
    congr 1
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp [CircleWord.ρ, CircleWord.turns]
  rw [h1, shape_wd]

/-- The marks of a turned run. -/
theorem MkAt.turned {e : PlaneRay} {ρ a : ℝ} {m : ℝ → CircleWord} (h : MkAt e ρ a m) (n : ℤ) :
    MkAt (e.addIndex n) ρ a fun t => tw (-(2 * π * n)) (m t) := by
  obtain ⟨ι, Z, h1, h2⟩ := h
  refine ⟨ι, Z, fun i => forceEq_const (h1 i) (c := 0) fun t => ?_, fun t => ?_⟩
  · show (e.addIndex n).w a - (e.U (a + t) + n * fullTurn - (e.U a + n * fullTurn)) = e.w a - (e.U (a + t) - e.U a) + 0
    rw [N26_1Fin.w_addIndex]; ring
  · obtain ⟨a1, a2, a3, a4⟩ := h2 t
    refine ⟨?_, by rw [total_tw]; exact a2, ?_, fun k => ?_⟩
    · show (m (a + t)).w + -(2 * π * n) = -(e.U (a + t) + n * fullTurn)
      rw [a1]; unfold fullTurn; ring
    · rw [← a3]
      exact sum_tw _ (fun i => (m (a + t)).ρ i * ((m (a + t)).turns i : ℝ)) fun i => by rw [ρ_tw, turns_tw]
    · rw [gap_tw]; exact a4 _

/-- **The gaps of the run follow the equation of the forces.** -/
theorem run_mk (hp : p.sector K) (hu : u.valid) : ∀ᵐ x ∂wpField p.r, let c := run u p (sectorField p x)
    Fine c.e ∧ ∀ a, (∀ i ∈ c.stages, i.2 ≤ a) → MkAt c.e p.ρ a c.marks := by
  have hF : Choice p fun a h => jointDisk p.q p.b ((p.C,a),h) := choice_jointDisk hp.2.2.1.1
  obtain ⟨κ, hκ, W, hW, hE⟩ := run_ends hp hF hu
  set F : CircleWord → DiskField → Radial := fun a h => jointDisk p.q p.b ((p.C,a),h) with hFd
  have k1 : ∀ᵐ x ∂wpField p.r, ∀ (k : κ),
      (((W k).X x).1, ((rd F ((W k).X x), ((W k).X x).2) : DiskPair)) ∉ eqnZ (W k).S ∧
      (((W k).X x).1, ((rd F ((W k).X x), ((W k).X x).2) : DiskPair)) ∉ colZ (W k).S := by
    refine ae_all_iff.2 fun k => (?_ : ∀ᵐ x ∂wpField p.r, _ ∧ _)
    exact (hW k _ (read_null hF hp (W k).stage (nul_eqn hp (W k).stage))).and
        (hW k _ (read_null hF hp (W k).stage (nul_col hp (W k).stage)))
  filter_upwards [k1, hE, run_fine hp hF hu, shiftStep K p u hp hu] with x a1 a3 a5 a6
  set m := (lowerWall p x.rep).sequence.groundIndex
  have hc : run u p (sectorField p x) = turned m (run u p x.rep) := a6 m
  have hf : Fine (run u p x.rep).e := a5
  show Fine (run u p (sectorField p x)).e ∧ _
  rw [hc]
  refine ⟨hf.addIndex m, fun a ha => ?_⟩
  refine MkAt.turned ?_ m
  by_cases hne : (run u p x.rep).stages = []
  · rw [marks_none hne]
    exact mkAt_lifted hf.good _ _
  obtain ⟨⟨k, hkE⟩, a3⟩ := a3
  obtain ⟨hI, hL⟩ := a3 k hkE
  obtain ⟨b2, b3⟩ := a1 k
  have hst := (W k).stage
  obtain ⟨i₀, hi₀, hi₀'⟩ := hL (hI.stages ▸ hne)
  have hya : ((W k).X x).1.2.2.1 ≤ a := by rw [← hi₀']; exact ha i₀ (hI.stages ▸ hi₀)
  refine MkAt.later ?_ hya
  set y := ((W k).X x).1 with hy
  set d := rd F ((W k).X x) with hd
  refine ⟨Fin (W k).S.length, gpd (W k).S d, fun i => N40_3Fin.Inv.force hI hst b2 b3 i, fun t => ?_⟩
  have hmk : (run u p x.rep).marks (y.2.2.1 + t) = wd (W k).S (d.W t) fun i => d.V i t := by
    have := hI.marks t
    rw [atCut_eq_wd hI.held.shp] at this
    exact this
  rw [hmk]
  refine ⟨?_, hst.shp.total (shape_wd _ _), (turnTot_wd _ _ _).trans (W k).sum, fun k' => ?_⟩
  · have := hI.driver t
    show d.W t = -(run u p x.rep).e.U (y.2.2.1 + t)
    have h2 : (run u p x.rep).e.U (y.2.2.1 + t) = -d.W t := this
    rw [h2, neg_neg]
  · obtain ⟨i, -, h2, -⟩ := gap_gpS (S := (W k).S) (shape_wd _ _) k'
    exact ⟨i, h2.trans (gpS_wd _ _ i)⟩

end IGBlueprint.Lib.N40_4Fin
