import IGBlueprint.Lib.N42_4FinRch
import IGBlueprint.Lib.N42_4FinKer
import IGBlueprint.Lib.N40_2RepRel

/-!
# Node 42.4: the fibres of the data of one plan

`ae_pk`: the plane facts for all offered plans. `fibres`: given the walls and the data at the entry of the line without changes, all
offered plans with first angle `3` are programs with own tests in the gap, or have an early change.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N42_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.StrictPlan (run)
open IGBlueprint.PlaneDictionary (dense)
open IGBlueprint.StrictPlan (line beforeGap follows)
open IGBlueprint.Lib.N40_4Fin (walls Btw Stm40_4)

variable {D : PlaneDictionary} {p : Seed} {K : ℝ}

theorem c3_countable (D : PlaneDictionary) : (C3 D).Countable := (countable_offers D countable_rational).mono fun _ h => h.1

/-- **The plane facts.** -/
theorem ae_pk (h404 : Stm40_4) (hp : p.sector K) (hD : dense D p rationalAngles) :
    ∀ᵐ x ∂wpField p.r, ∀ l : Lens, l.occupied p (walls p x) → Pk D p (walls p x) l (sectorField p x) := by
  have h403 := N40_3Fin.n40_3_rep
  have hv : ∀ u ∈ C3 D, u.valid := fun u hu => offers_valid hD hu.1
  have h1 : ∀ᵐ x ∂wpField p.r, ∀ u ∈ C3 D, Btw u p (walls p x) (sectorField p x) :=
    (ae_ball_iff (c3_countable D)).2 fun u hu => N40_4Fin.btw_ae h403 hp (hv u hu)
  have h2 : ∀ᵐ x ∂wpField p.r, ∀ u ∈ C3 D, ∀ m : ℤ, run u p (shift x.rep (m * p.r)) = N40_4Fin.turned m (run u p x.rep) :=
    (ae_ball_iff (c3_countable D)).2 fun u hu => N40_4Fin.shiftStep K p u hp (hv u hu)
  obtain ⟨-, h3, -⟩ := h404 K p (C3 D) hp (c3_countable D) hv
  filter_upwards [h1, h2, h3, hD.2] with x a1 a2 a3 a4 l hl
  refine ⟨a1, fun u hu => (a3.2 u hu).1 l hl, fun u hu hdn a b hab hst => ?_⟩
  obtain ⟨m, hm⟩ := N40_4Fin.sector_shift p x
  have hr : run u p (sectorField p x) = N40_4Fin.turned m (run u p x.rep) := by rw [hm, a2 u hu m]
  rw [hr] at hdn hst ⊢
  obtain ⟨n, t, ht, h5⟩ := a4 u hu.1 hdn a b hab hst
  refine ⟨n, t, ht, ?_⟩
  have hang := ((stg (p := p) (h := x.rep) u (hv u hu)).live hdn).2
  have hval : (D (run u p x.rep).angle n).valid := by rw [hang]; exact hD.1 _ (angle_rat hu _) n
  refine (N40_2Rep.stop_sync (a := (run u p x.rep).e.addIndex m) (b := (run u p x.rep).e) (m := m) (T := t) hval
    ⟨fun s _ => ?_, fun _ _ => rfl, fun _ _ => rfl⟩ le_rfl).2 h5
  show (run u p x.rep).e.U s = (run u p x.rep).e.U s + (m : ℝ) * fullTurn + ((-m : ℤ) : ℝ) * fullTurn
  push_cast; ring

/-- The line without changes. -/
def base3 : StrictPlan := ⟨3, []⟩

/-- **The fibres.** -/
theorem fibres (h404 : Stm40_4) (hp : p.sector K) (hD : dense D p rationalAngles) :
    ∃ J, Given (wpField p.r) (walls p) (sectorField p) J ∧ ∀ᵐ d ∂(wpField p.r).map (walls p), IsProbabilityMeasure (J d) ∧
      ∀ l : Lens, l.occupied p d → HasLawOn (J d) (l.field p 0) (gapHeights p.q).law ∧ ∃ κ, Given (J d) (beforeGap base3 p l) id κ ∧
        ∀ᵐ y ∂J d, ∃ T, Fbr D p d l T (κ (beforeGap base3 p l y)) := by
  classical
  have hv : ∀ u ∈ C3 D, u.valid := fun u hu => offers_valid hD hu.1
  have hk : flowing p.q := N40_4Fin.flowing_of K p hp
  have h3 : base3 ∈ C3 D := ⟨offers_three D, rfl⟩
  obtain ⟨-, -, J, hJ, hgap⟩ := h404 K p (C3 D) hp (c3_countable D) hv
  refine ⟨J, hJ, ?_⟩
  have hpk := ae_fib hp hJ (q := fun d y => ∀ l : Lens, l.occupied p d → Pk D p d l y) (ae_pk h404 hp hD)
  have hpr : ∀ᵐ d ∂(wpField p.r).map (walls p), IsProbabilityMeasure (J d) := hJ.2.2.2.1
  filter_upwards [hgap, hpk, hpr] with d a1 a2 a3
  refine ⟨a3, fun l hl => ?_⟩
  obtain ⟨hlaw, hthr⟩ := a1.2 l hl
  refine ⟨hlaw, ?_⟩
  choose! κ hκ hR using hthr
  refine ⟨κ base3, hκ _ h3, ?_⟩
  have hPk : ∀ᵐ y ∂J d, Pk D p d l y := a2.mono fun y hy => hy l hl
  -- the comparison with each plan
  have key : ∀ᵐ y ∂J d, ∀ u ∈ C3 D, (beforeGap base3 p l y ∈ late u → ∃ T : ℕ → OwnTest, (∀ n, (T n).valid) ∧
        ∀ᵐ z ∂κ base3 (beforeGap base3 p l y), NoEarly u p l z ∧ follows u p l z T) ∧
      (beforeGap base3 p l y ∉ late u → ∀ᵐ z ∂κ base3 (beforeGap base3 p l y), ¬ NoEarly u p l z) := by
    refine (ae_ball_iff (c3_countable D)).2 fun u hu => ?_
    have hbu : bas u = base3 := (bas_mem hu).1
    have hS := meas_late (hv u hu)
    have hiff : ∀ {z}, Pk D p d l z → (beforeGap base3 p l z ∈ late u ↔ NoEarly u p l z) := fun {z} hz => by
      have := base_iff (l := l) (hv u hu) (hbu ▸ hz.btw _ h3) hl
      rwa [hbu] at this
    have hsame : ∀ {z}, Pk D p d l z → NoEarly u p l z → beforeGap base3 p l z = beforeGap u p l z := fun {z} hz hE => by
      have := before_same (l := l) (hv u hu) (hbu ▸ hz.btw _ h3) (hz.btw u hu) hl hE
      rw [hbu] at this; exact this.symm
    have e1 : ∀ᵐ y ∂J d, beforeGap base3 p l y ∈ late u ∨ beforeGap u p l y ∈ late u → beforeGap base3 p l y = beforeGap u p l y := by
      filter_upwards [hPk] with y hy h
      rcases h with h | h
      · exact hsame hy ((hiff hy).1 h)
      · exact hsame hy (late_base (hv u hu) (hbu ▸ hy.btw _ h3) (hy.btw u hu) hl h)
    have e2 := fib_eq (fun μ => N24_2Fin.stdAe_std μ) (hκ _ h3) (hκ u hu) hS e1
    have e3 := given_stay (hκ _ h3) hS
    have e4 := given_stay (hκ _ h3) hS.compl
    have e5 := given_fib (hκ _ h3) hPk
    filter_upwards [e1, e2, e3, e4, e5, ae_of_ae_map (hκ u hu).1 (hR u hu)] with y b1 b2 b3 b4 b5 b6
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨-, T, hT, hf⟩ := b6
      refine ⟨T, hT, ?_⟩
      have h7 := b1 (Or.inl h)
      rw [← h7, ← b2 h] at hf
      filter_upwards [b3 h, b5, hf] with z c1 c2 c3 using ⟨(hiff c2).1 c1, c3⟩
    · filter_upwards [b4 h, b5] with z c1 c2 using fun hE => c1 ((hiff c2).2 hE)
  have e5 := given_fib (hκ _ h3) hPk
  have hκp : ∀ᵐ y ∂J d, IsProbabilityMeasure (κ base3 (beforeGap base3 p l y)) := ae_of_ae_map (hκ _ h3).1 (hκ _ h3).2.2.2.1
  filter_upwards [key, e5, hκp, ae_of_ae_map (hκ _ h3).1 (hR _ h3)] with y b1 b2 b3 b4
  choose! T hT hT' using fun u hu => (b1 u hu).1
  let T' : StrictPlan → ℕ → OwnTest := fun u => if u ∈ C3 D ∧ beforeGap base3 p l y ∈ late u then T u else fun _ _ _ => ⊤
  have hval : ∀ u n, (T' u n).valid := fun u n => by
    by_cases h : u ∈ C3 D ∧ beforeGap base3 p l y ∈ late u
    · show (ite _ _ _ : ℕ → OwnTest) n |>.valid
      rw [ite_eq_left h]; exact hT u h.1 h.2 n
    · show (ite _ _ _ : ℕ → OwnTest) n |>.valid
      rw [ite_eq_right h]; exact N40_1Fin.valid_const _
  refine ⟨T', b3, hk, b4.1, hval, ?_⟩
  have halt : ∀ᵐ z ∂κ base3 (beforeGap base3 p l y), ∀ u ∈ C3 D, (NoEarly u p l z ∧ follows u p l z (T' u)) ∨
      (¬ NoEarly u p l z ∧ ∀ n, T' u n = fun _ _ => ⊤) := by
    refine (ae_ball_iff (c3_countable D)).2 fun u hu => ?_
    by_cases h : beforeGap base3 p l y ∈ late u
    · have e : T' u = T u := ite_eq_left ⟨hu, h⟩
      rw [e]
      exact (hT' u hu h).mono fun z hz => Or.inl hz
    · have e : T' u = fun _ _ _ => ⊤ := ite_eq_right fun h' => h h'.2
      rw [e]
      exact ((b1 u hu).2 h).mono fun z hz => Or.inr ⟨hz, fun _ => rfl⟩
  have hfair : ∀ᵐ z ∂κ base3 (beforeGap base3 p l y), ∀ u ∈ C3 D, Fair p.q (prg T' u) (l.field p 0 z) := by
    refine (ae_ball_iff (c3_countable D)).2 fun u hu => ae_of_ae_map (f := l.field p 0) b4.1.1 ?_
    rw [b4.1.2]
    exact state_ok hk fun i => ⟨hval u i, angle_strict (hv u hu) _⟩
  filter_upwards [b2, halt, hfair] with z c1 c2 c3
  exact ⟨hl.1.1, hv, c1, c2, c3⟩

end IGBlueprint.Lib.N42_4Fin
