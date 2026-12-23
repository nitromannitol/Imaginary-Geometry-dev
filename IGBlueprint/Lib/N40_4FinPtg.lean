import IGBlueprint.Lib.N40_4FinPtw

/-!
# Node 40.4: the cell and the tail of a good field

`Er`: the past of the held ray at the last change. `Pk.cell`: the chart of the own state is a cell of the plane without the walls and
this past. `Pk.reg`: the points of the chart over the complement of the ray are the points off the tail of the crossing.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.StrictPlan (run)
open IGBlueprint.Lib.N29_8Fin (Run runPath Cross run_ck run_valid run_inj ck kp kp_ck ck_mono ck_pos)
open IGBlueprint.Lib.N29_8Geo (timesIn posIn)
open IGBlueprint.Lib.N42_1Fin (Conf Geo)

variable {p : Seed} {v : StrictPlan} {l : Lens} {d : Walls} {i m : ℕ} {h : PlaneField} {σ : ℕ → ℝ} {e : PlaneRay} {c : SwitchState}
  {G : ℂ → ℂ} {B : ℂ → ℝ} {W : ℝ≥0 → ℝ} {Z' : ℝ → ℂ} {q : ℝ}

/-- The past of the ray at the last change in the gap. -/
def Er (i : ℕ) (σ : ℕ → ℝ) (e : PlaneRay) : Set ℂ := if i = 0 then ∅ else e.trace (σ (i - 1))

theorem er_closed (hg : e.generated) : IsClosed (Er i σ e) := by
  unfold Er
  split_ifs
  · exact isClosed_empty
  · exact ((N24_3Fin.hull_trace (hg _) le_rfl).comp).isClosed

theorem conf_id : Conf (id : ℂ → ℂ) := ⟨differentiableOn_id, injOn_id _, fun _ h => h⟩

theorem lift_id : IGBlueprint.Lift H id fun z => -(0 : ℝ) := by
  have := (Ow.start 1 ⟨fun _ => 0, ∅⟩ 0).lif
  exact this

/-- The chart of the gap is a cell off the walls. -/
theorem cell_gap (Bt : Btw v p d h) (hl : l.occupied p d) (hW : IsClosed (offW d p)ᶜ) : Cell (offW d p \ ∅) l.liftMap l.argument := by
  have := gap_cell (P := {pt 0}) Bt hl hW conf_id (A := fun _ => 0) lift_id (fro_id _) isClosed_empty (fun w hw h => by
    have h1 : w = 0 := OnePoint.coe_injective h
    rw [h1] at hw; exact absurd hw (lt_irrefl _ : ¬ (0 : ℝ) < (0 : ℂ).im)) fun _ _ => notMem_empty _
  simpa only [id, sub_zero] using this

theorem gap_off (Bt : Btw v p d h) (hl : l.occupied p d) (hW : IsClosed (offW d p)ᶜ) {z : ℂ} (hz : z ∈ H) : Complex.exp (l.liftMap z) ∈ offW d p :=
  ((cell_gap Bt hl hW).chart.2.2.1 (mem_image_of_mem _ hz)).1

variable (P : Pk e p l i σ c G B W Z')
include P

theorem Pk.up {z : ℂ} (hz : z ∈ H) : G z ∈ H ∧ pt (G z) ∉ c.past.trace := by
  have h1 := P.geo.up (show pt z ∈ half from ⟨z, hz, rfl⟩)
  rw [P.chart z hz] at h1
  exact ⟨P.conf.maps hz, h1.2⟩

theorem Pk.cell (Bt : Btw v p d h) (hl : l.occupied p d) (hW : IsClosed (offW d p)ᶜ) (hg : e.generated) :
    Cell (offW d p \ Er i σ e) (fun z => l.liftMap (G z)) fun z => l.argument (G z) - B z := by
  obtain ⟨φ, R⟩ := P.runs
  refine gap_cell Bt hl hW P.conf P.lif P.fro (er_closed hg) (fun w hw h => ?_) fun z hz h => ?_
  · cases i with
    | zero =>
      rw [P.past0 rfl] at h
      have h1 : w = 0 := OnePoint.coe_injective h
      rw [h1] at hw; exact absurd hw (lt_irrefl _ : ¬ (0 : ℝ) < (0 : ℂ).im)
    | succ m =>
      rw [P.past m rfl] at h
      show _ ∈ e.trace (σ m)
      rcases h with h | ⟨r, ⟨h1, h2⟩, h3⟩
      · have h1 : w = 0 := OnePoint.coe_injective h
        rw [h1] at hw; exact absurd hw (lt_irrefl _ : ¬ (0 : ℝ) < (0 : ℂ).im)
      · rw [← OnePoint.coe_injective h3]
        refine Or.inr ⟨r, h2, ?_⟩
        show e.η r = Complex.exp (l.liftMap (posIn l e r))
        rw [R.lift r h1, R.cross.fine.exp]
  · cases i with
    | zero => exact h
    | succ m =>
      have h : _ ∈ e.trace (σ m) := h
      rcases h with h | ⟨r, h1, h2⟩
      · exact Complex.exp_ne_zero _ h
      · obtain ⟨h3, h4⟩ := vis R (P.up hz).1 h2.symm
        exact (P.up hz).2 (by rw [P.past m rfl]; exact Or.inr ⟨r, ⟨h3, h1⟩, congrArg pt h4⟩)

/-- A point of the chart over the ray is a point of the tail. -/
theorem Pk.tail {z : ℂ} (hz : z ∈ H) {r : ℝ} (hr : Complex.exp (l.liftMap (G z)) = e.η r) : r ∈ aft (timesIn l e) σ i ∧ Z' r = z := by
  obtain ⟨φ, R⟩ := P.runs
  obtain ⟨h3, h4⟩ := vis R (P.up hz).1 hr
  have h5 : r ∈ aft (timesIn l e) σ i := by
    refine ⟨h3, fun j hj => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    have h6 : σ m < r := by
      by_contra h7
      exact (P.up hz).2 (by rw [P.past m rfl]; exact Or.inr ⟨r, ⟨h3, not_lt.1 h7⟩, congrArg pt h4⟩)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h8 | rfl
    · exact (P.mono m (Nat.lt_succ_self m) j h8).trans h6
    · exact h6
  refine ⟨h5, chart_back P.geo hz (N29_7Fin.mem_clH.1 (P.run.mem r h5).1) ?_⟩
  rw [P.zip r h5, h4, P.chart z hz]

theorem Pk.ne {z : ℂ} (hz : z ∈ H) : z ≠ 0 := fun h0 => by rw [h0] at hz; exact lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from hz)

/-- **The region of the tail.** -/
theorem Pk.reg (Bt : Btw v p d h) (hl : l.occupied p d) (hW : IsClosed (offW d p)ᶜ) (hq : q ∈ aft (timesIn l e) σ i) :
    rg (fun z => l.liftMap (G z)) (offW d p \ e.trace q)ᶜ =
      H \ (runPath (aft (timesIn l e) σ i) Z').track (ck (aft (timesIn l e) σ i) Z' q).toNNReal := by
  obtain ⟨φ, R⟩ := P.runs
  have ht : (runPath (aft (timesIn l e) σ i) Z').track (ck (aft (timesIn l e) σ i) Z' q).toNNReal =
    insert 0 (Z' '' (aft (timesIn l e) σ i ∩ Iic q)) := run_track P.run hq
  rw [ht]
  ext z
  show z ∈ H ∧ ¬ (Complex.exp (l.liftMap (G z)) ∉ offW d p \ e.trace q) ↔ z ∈ H ∧ _
  refine and_congr_right fun hz => ?_
  rw [not_not]
  constructor
  · rintro ⟨-, h2⟩ (h3 | ⟨r, ⟨h3, h4⟩, h5⟩)
    · exact P.ne hz h3
    · refine h2 (Or.inr ⟨r, h4, ?_⟩)
      have h6 := P.zip r h3
      rw [h5, P.chart z hz] at h6
      rw [show G z = posIn l e r from OnePoint.coe_injective h6, R.lift r h3.1, R.cross.fine.exp]
  · intro h2
    refine ⟨gap_off Bt hl hW (P.up hz).1, ?_⟩
    rintro (h3 | ⟨r, h3, h4⟩)
    · exact Complex.exp_ne_zero _ h3
    · obtain ⟨h5, h6⟩ := P.tail hz h4.symm
      exact h2 (Or.inr ⟨r, ⟨h5, h3⟩, h6⟩)

/-- The past at the last change is before the times of the tail. -/
theorem Pk.er_sub (hq : ∀ j < i, σ j < q) : offW d p \ e.trace q ⊆ offW d p \ Er i σ e := by
  refine sdiff_subset_sdiff_right ?_
  unfold Er
  split_ifs with h0
  · exact empty_subset _
  · exact insert_subset_insert (image_mono (Iic_subset_Iic.2 (hq (i - 1) (by omega)).le))

end IGBlueprint.Lib.N40_4Fin
