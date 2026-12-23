import IGBlueprint.S28Graph
import IGBlueprint.Lib.N34_4CofinalPair
import IGBlueprint.Lib.N29_7LensData
import IGBlueprint.Lib.N34_3_LensShift
import IGBlueprint.Lib.N29_5Link
import IGBlueprint.Lib.N29_5PinOrder
import IGBlueprint.Lib.N34_4_MarkedLens

/-!
# Node 34.4: the walls of the marked cell are two ordered lines

Almost surely both walls of the marked configuration are proper simple lines, each
incident pair is ordered, and the two lines pass their common points in one order.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N34_4

open MeasureTheory Set
open scoped Real
open IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5

variable {Ω : Type} [MeasurableSpace Ω]

/-- Two passages whose positions differ by one vertical translation. -/
theorem lines_of_shift {a b c d : Passage} (ha : a.line) (hc : c.line)
    (hac : N29_1.Above a.pos c.pos) (j : ℤ) (hb : b.I = univ) (hd : d.I = univ)
    (eb : b.pos = deck j ∘ a.pos) (ed : d.pos = deck j ∘ c.pos) :
    b.line ∧ d.line ∧ N29_1.Above b.pos d.pos := by
  have key : ∀ e f : Passage, e.line → f.I = univ → f.pos = deck j ∘ e.pos → f.line := by
    intro e f he hf ef
    obtain ⟨-, hc, hi, hbot, htop⟩ := he
    have hre : Complex.re ∘ f.pos = Complex.re ∘ e.pos := by
      funext t
      simp [ef, deck, fullTurn]
    refine ⟨hf, ?_, ?_, hre ▸ hbot, hre ▸ htop⟩
    · rw [ef]
      unfold deck
      exact (continuous_id.add continuous_const).comp hc
    · rw [ef]
      refine Function.Injective.comp (fun x y h => ?_) hi
      exact add_right_cancel h
  refine ⟨key a b ha hb eb, key c d hc hd ed, ?_⟩
  have shift : ∀ f : ℝ → ℂ, deck j ∘ f = fun t => f t + ((2 * Real.pi * j : ℝ) : ℂ) * Complex.I := by
    intro f
    funext t
    simp only [Function.comp, deck, fullTurn]
    push_cast
    ring
  rw [eb, ed, shift, shift]
  exact N29_1.above_translate _ hac

/-- Two ordered proper lines give the wall clause of one side. -/
theorem wallLines_of {k : ℝ} {d : Walls} {e : Side}
    (ha : (incidentPair k d e).1.line) (hc : (incidentPair k d e).2.line)
    (hac : N29_1.Above (incidentPair k d e).1.pos (incidentPair k d e).2.pos) :
    WallLines k d e :=
  ⟨ha, hc, N34_3.packedLine_simple ⟨ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2⟩,
    N34_3.packedLine_simple ⟨hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2⟩,
    order_of_above ha hc hac⟩

/-- Both incident pairs of the two walls are ordered proper simple lines. -/
theorem markedLines (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (hk : 2 < k) (hu : k < 4) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R) :
    ∀ᵐ x ∂P, ∀ e, WallLines k (wallData L R x) e := by
  have hk0 : 0 < k := by linarith
  have hflow : flowing k := ⟨hk0, hu⟩
  obtain ⟨H, γ, hg, hγ⟩ := pair_of_samples k P z h L R
    (fun k α β hk ha => n28_3 k α β hk ha) hk0 hu hp hl hr
  have hgood : (Seed.flow k 0 0).good := PlaneTurn.flow_good hflow
  have hq : (Seed.flow k 0 0).q < 4 := hu
  have hσ : 0 < (Seed.flow k 0 0).σ := chi_pos_of_lt hk0 hu
  have hrσ : (Seed.flow k 0 0).r / (Seed.flow k 0 0).σ = 2 * π := by
    have e : (Seed.flow k 0 0).r = 2 * π * (Seed.flow k 0 0).σ := flow_r_period hk0
    rw [e, mul_div_assoc, div_self hσ.ne', mul_one]
  have hd : ![π/2,3*π/2] 1 - ![π/2,3*π/2] 0 ∈
      Ioo 0 ((Seed.flow k 0 0).r / (Seed.flow k 0 0).σ) := by
    rw [hrσ]
    change 3 * π / 2 - π / 2 ∈ Ioo 0 (2 * π)
    constructor <;> linarith [Real.pi_pos]
  filter_upwards [hγ, N29_5.sampled hgood hq hg hd]
    with x hx hS e
  obtain ⟨hgr, hco, -⟩ := hx
  set g : ℤ := (γ x 0).groundIndex with hgdef
  have h1 : (γ x 0).addIndex g = (wallData L R x).1 := hgr
  have h2 : (γ x 1).addIndex g = ((wallData L R x).2).addIndex 1 := hco
  -- the sheets of the two walls are deck translates of the sheets of the pair
  have first : ∀ (θ θ' : ℝ) (j : ℤ),
      (sheets (Seed.flow k 0 0) θ (wallData L R x).1 j).I =
        (sheets (Seed.flow k 0 0) θ' (γ x 0) j).I ∧
      (sheets (Seed.flow k 0 0) θ (wallData L R x).1 j).pos =
        deck g ∘ (sheets (Seed.flow k 0 0) θ' (γ x 0) j).pos := by
    intro θ θ' j
    rw [← h1, N29_7.sheets_addIndex]
    exact ⟨rfl, rfl⟩
  have second : ∀ (θ θ' : ℝ),
      (sheets (Seed.flow k 0 0) θ (wallData L R x).2 1).I =
        (sheets (Seed.flow k 0 0) θ' (γ x 1) 0).I ∧
      (sheets (Seed.flow k 0 0) θ (wallData L R x).2 1).pos =
        deck g ∘ (sheets (Seed.flow k 0 0) θ' (γ x 1) 0).pos := by
    intro θ θ'
    have e1 : (sheets (Seed.flow k 0 0) θ ((wallData L R x).2.addIndex 1) 0).pos =
        (sheets (Seed.flow k 0 0) θ (wallData L R x).2 1).pos := by
      rw [N29_7.sheets_addIndex]
      funext t
      change deck 1 (deck 0 (Ray.logPath ⊤ (wallData L R x).2 t)) =
        deck 1 (Ray.logPath ⊤ (wallData L R x).2 t)
      simp [deck]
    have e2 : (sheets (Seed.flow k 0 0) θ ((wallData L R x).2.addIndex 1) 0).I =
        (sheets (Seed.flow k 0 0) θ (wallData L R x).2 1).I := by
      rw [N29_7.sheets_addIndex]
      rfl
    rw [← e1, ← e2, ← h2, N29_7.sheets_addIndex]
    exact ⟨rfl, rfl⟩
  have hab := N29_5.above_ab hS
  have hbc := N29_5.above_bc hS
  obtain ⟨la, lb, lc, -⟩ := hS
  cases e
  · -- the left side: the first ground sheet below the second sheet one turn up
    obtain ⟨lA, lB, hAB⟩ := lines_of_shift (b := sheets (Seed.flow k 0 0) (π/2) (wallData L R x).1 0)
      (d := sheets (Seed.flow k 0 0) (-π/2) (wallData L R x).2 1) la lb hab g
      (by rw [(first _ (![π/2,3*π/2] 0) 0).1]; exact la.1)
      (by rw [(second _ (![π/2,3*π/2] 1)).1]; exact lb.1)
      (first _ _ 0).2 (second _ _).2
    exact wallLines_of lA lB hAB
  · -- the right side: the second ground sheet below the first
    have j1 : ∀ w : ℂ, deck (g - 1) (deck 1 w) = deck g w := fun w => by
      simp only [deck]
      push_cast
      ring
    have eB : (sheets (Seed.flow k 0 0) (-π/2) (wallData L R x).2 0).pos =
        deck (g - 1) ∘ (sheets (Seed.flow k 0 0) (![π/2,3*π/2] 1) (γ x 1) 0).pos := by
      have h3 := (second (-π/2) (![π/2,3*π/2] 1)).2
      funext t
      have h4 := congrFun h3 t
      change deck 1 (Ray.logPath ⊤ (wallData L R x).2 t) =
        deck g (deck 0 (Ray.logPath ⊤ (γ x 1) t)) at h4
      change deck 0 (Ray.logPath ⊤ (wallData L R x).2 t) =
        deck (g - 1) (deck 0 (Ray.logPath ⊤ (γ x 1) t))
      simp only [deck] at h4 ⊢
      push_cast at h4 ⊢
      linear_combination h4
    have eA : (sheets (Seed.flow k 0 0) (π/2) (wallData L R x).1 0).pos =
        deck (g - 1) ∘ (sheets (Seed.flow k 0 0) (![π/2,3*π/2] 0) (γ x 0) 1).pos := by
      have h3 := (first (π/2) (![π/2,3*π/2] 0) 0).2
      rw [h3]
      funext t
      change deck g (deck 0 (Ray.logPath ⊤ (γ x 0) t)) =
        deck (g - 1) (deck 1 (Ray.logPath ⊤ (γ x 0) t))
      rw [j1]
      simp [deck]
    have IB : (sheets (Seed.flow k 0 0) (-π/2) (wallData L R x).2 0).I = univ := by
      change (sheets (Seed.flow k 0 0) (-π/2) (wallData L R x).2 1).I = univ
      rw [(second _ (![π/2,3*π/2] 1)).1]; exact lb.1
    have IA : (sheets (Seed.flow k 0 0) (π/2) (wallData L R x).1 0).I = univ := by
      rw [(first _ (![π/2,3*π/2] 0) 0).1]; exact la.1
    obtain ⟨lB, lA, hBA⟩ := lines_of_shift
      (b := sheets (Seed.flow k 0 0) (-π/2) (wallData L R x).2 0)
      (d := sheets (Seed.flow k 0 0) (π/2) (wallData L R x).1 0) lb lc hbc (g - 1) IB IA eB eA
    exact wallLines_of lB lA hBA

end IGBlueprint.Lib.N34_4
