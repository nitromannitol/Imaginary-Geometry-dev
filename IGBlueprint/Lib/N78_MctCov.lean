import IGBlueprint.Lib.N78_MctPts
import IGBlueprint.Lib.N77_3FinSpa
import IGBlueprint.Lib.N37_3MC

/-!
# Node 78.1, the Markov step: finite closed covers of a random closed set

`cov c n`: the closed neighbourhood of a set with the code `c` at the level `n`. The codes are countable, the cover holds the set in its interior,
decreases, and its intersection is the set. `time_lim`: the first visits of the covers tend to the first visit of the set.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace IGBlueprint.Lib.N78_Mct

open IGBlueprint

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

local notation "𝕀" => unitInterval

/-- The radius of the level `n`. -/
def rad (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem rad_pos (n : ℕ) : 0 < rad n := by unfold rad; positivity

/-- The centres. -/
def cen (i : ℕ) : Sph := TopologicalSpace.denseSeq Sph i

/-- Finitely many balls of each radius cover the sphere. -/
theorem exists_card (n : ℕ) : ∃ M : ℕ, ∀ x : Sph, ∃ i < M, x ∈ ball (cen i) (rad n) := by
  have h1 : (univ : Set Sph) ⊆ ⋃ i, ball (cen i) (rad n) := fun x _ => by
    obtain ⟨i, hi⟩ := Metric.denseRange_iff.1 (TopologicalSpace.denseRange_denseSeq Sph) x (rad n) (rad_pos n)
    exact mem_iUnion.2 ⟨i, hi⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover _ (fun i => isOpen_ball) h1
  refine ⟨t.sup id + 1, fun x => ?_⟩
  obtain ⟨i, hi, hx⟩ := mem_iUnion₂.1 (ht (mem_univ x))
  exact ⟨i, Nat.lt_succ_of_le (Finset.le_sup (f := id) hi), hx⟩

def card (n : ℕ) : ℕ := (exists_card n).choose

theorem card_spec (n : ℕ) (x : Sph) : ∃ i < card n, x ∈ ball (cen i) (rad n) := (exists_card n).choose_spec x

/-- The closed ball `i` of the level `n`. -/
def cb (n i : ℕ) : Set Sph := closedBall (cen i) (rad n)

open Classical in
/-- The balls of the level `n` which meet `D`. -/
def sel (D : Set Sph) (n : ℕ) : Finset ℕ := (Finset.range (card n)).filter fun i => (D ∩ cb n i).Nonempty

/-- The codes of the first levels. -/
def codeOf (D : Set Sph) (n : ℕ) : Fin (n + 1) → Finset ℕ := fun i => sel D i

/-- The closed set of a code. -/
def cov (n : ℕ) (c : Fin (n + 1) → Finset ℕ) : Set Sph := ⋂ i : Fin (n + 1), ⋃ j ∈ c i, cb i j

theorem isClosed_cov (n : ℕ) (c : Fin (n + 1) → Finset ℕ) : IsClosed (cov n c) :=
  isClosed_iInter fun i => (c i).finite_toSet.isClosed_biUnion fun _ _ => isClosed_closedBall

/-- The cover of `D` at the level `n`. -/
def nb (D : Set Sph) (n : ℕ) : Set Sph := cov n (codeOf D n)

theorem isClosed_nb (D : Set Sph) (n : ℕ) : IsClosed (nb D n) := isClosed_cov _ _

theorem subset_interior (D : Set Sph) (n : ℕ) : D ⊆ interior (nb D n) := by
  intro x hx
  unfold nb cov
  rw [interior_iInter_of_finite]
  refine mem_iInter.2 fun i => ?_
  obtain ⟨j, hj, hxj⟩ := card_spec i x
  have h1 : j ∈ sel D i := by
    classical
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, x, hx, ball_subset_closedBall hxj⟩
  refine interior_mono (subset_biUnion_of_mem (u := fun j => cb i j) (show j ∈ (codeOf D n i : Set ℕ) from h1)) ?_
  exact (isOpen_ball.subset_interior_iff.2 ball_subset_closedBall) hxj

theorem subset_nb (D : Set Sph) (n : ℕ) : D ⊆ nb D n := (subset_interior D n).trans interior_subset

theorem nb_anti (D : Set Sph) {n k : ℕ} (h : n ≤ k) : nb D k ⊆ nb D n := by
  intro x hx
  refine mem_iInter.2 fun i => ?_
  exact mem_iInter.1 hx ⟨i, i.2.trans_le (Nat.succ_le_succ h)⟩

theorem mem_of_forall {D : Set Sph} (hD : IsClosed D) {x : Sph} (h : ∀ n, x ∈ nb D n) : x ∈ D := by
  rw [← hD.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < ε / 2 by positivity)
  obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 (mem_iInter.1 (h n) ⟨n, n.lt_succ_self⟩)
  classical
  obtain ⟨y, hyD, hy⟩ := (Finset.mem_filter.1 (show j ∈ sel D n from hj)).2
  refine ⟨y, hyD, ?_⟩
  have h1 : dist x (cen j) ≤ rad n := mem_closedBall.1 hxj
  have h2 : dist y (cen j) ≤ rad n := mem_closedBall.1 hy
  have h3 := dist_triangle_right x y (cen j)
  have h4 : rad n < ε / 2 := hn
  linarith

/-- All sets of codes are measurable. -/
@[reducible] def finsetTop : MeasurableSpace (Finset ℕ) := ⊤

attribute [local instance] finsetTop

/-- The code of a random closed set is measurable. -/
theorem measurable_code {K : Type} [MeasurableSpace K] {S : K → Set Sph} (hS : SetRec S) (n : ℕ) :
    Measurable fun k => codeOf (S k) n := by
  classical
  refine measurable_pi_iff.2 fun i => measurable_to_countable' fun F => ?_
  have e : (fun k => codeOf (S k) n i) ⁻¹' {F} = ⋂ j : ℕ, {k | (j < card i ∧ (S k ∩ cb i j).Nonempty) ↔ j ∈ F} := by
    ext k
    simp only [mem_preimage, mem_singleton_iff, mem_iInter, mem_ofPred_eq, codeOf, sel, Finset.ext_iff, Finset.mem_filter,
      Finset.mem_range]
  rw [e]
  refine MeasurableSet.iInter fun j => ?_
  have h3 : MeasurableSet {k | j < card i ∧ (S k ∩ cb i j).Nonempty} :=
    (MeasurableSet.const _).inter (hS.2 (cb i j) isClosed_closedBall)
  by_cases hj : j ∈ F
  · simpa only [hj, iff_true] using h3
  · simp only [hj, iff_false]
    exact h3.compl

/-! ### The first visits -/

/-- **The first visits of the covers tend to the first visit of the set.** -/
theorem time_lim (c : Curve) {D : Set Sph} (hD : IsClosed D) :
    Tendsto (fun n => c.firstTime (nb D n)) atTop (𝓝 (c.firstTime D)) := by
  set s := fun n => c.firstTime (nb D n) with hs
  have hmem : ∀ A, c.firstTime A ∈ 𝕀 := N15_3G1Cut.firstTime_mem c
  have hle : ∀ {A B : Set Sph}, A ⊆ B → c.firstTime B ≤ c.firstTime A := fun {A B} hAB => by
    refine le_csInf ⟨1, mem_insert _ _⟩ fun t ht => ?_
    rcases ht with rfl | ht
    · exact (hmem B).2
    · exact N15_3G1Cut.firstTime_le ht.1 (hAB ht.2)
  have hmono : Monotone s := fun n k h => hle (nb_anti D h)
  have hbd : ∀ n, s n ≤ c.firstTime D := fun n => hle (subset_nb D n)
  have hlim := tendsto_atTop_ciSup hmono ⟨_, forall_mem_range.2 hbd⟩
  set t := ⨆ n, s n with ht
  have htu : t ≤ c.firstTime D := ciSup_le hbd
  have hst : ∀ n, s n ≤ t := fun n => le_ciSup ⟨_, forall_mem_range.2 hbd⟩ n
  suffices h : c.firstTime D ≤ t by rwa [le_antisymm htu h] at hlim
  by_contra hlt
  push Not at hlt
  have ht1 : t < 1 := hlt.trans_le (hmem D).2
  have hcl : ∀ m, c.run t ∈ nb D m := fun m => by
    refine (isClosed_nb D m).mem_of_tendsto (((N17_2Window.continuous_run c).tendsto t).comp hlim) ?_
    filter_upwards [eventually_ge_atTop m] with n hn
    exact nb_anti D hn (N6_3MeetEvent.run_firstTime_mem (isClosed_nb D n) ((hst n).trans_lt ht1)).2
  have h1 := N15_3G1Cut.firstTime_le ⟨(hmem _).1.trans (hst 0), ht1.le⟩ (mem_of_forall hD hcl)
  exact absurd h1 (not_le.2 hlt)

end IGBlueprint.Lib.N78_Mct
