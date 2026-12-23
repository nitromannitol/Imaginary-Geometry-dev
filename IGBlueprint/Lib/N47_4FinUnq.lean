import IGBlueprint.Lib.N47_4FinStg
import IGBlueprint.Lib.N57_2FinUnc
import IGBlueprint.Lib.N49_5FinPrI

/-!
# Node 47.4: the data of a cell are unique

`valid_uniq`: a valid cell and a valid cell with pins at both sides (`Strong`) have one chart, one lift and one field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib

variable {K : ℝ} {w w' : Word} {u : ℂ} {Z : BankPair} {C : Chamber} {R R' : RoundCell}

/-- The chart and the lift of two cells agree. -/
structure SameCell (R R' : RoundCell) : Prop where
  map : EqOn R.f R'.f (closure half)
  turn : ∀ z ∈ closure H, ∀ w ∈ closure H, z ≠ w → R.turn z w = R'.turn z w

theorem SameCell.symm (h : SameCell R R') : SameCell R' R := ⟨h.map.symm, fun z hz w hw hzw => (h.turn z hz w hw hzw).symm⟩

theorem SameCell.chart (h : SameCell R R') : EqOn (R.chart u) (R'.chart u) (closure half) := fun x hx => congrArg (toOut u) (h.map hx)

theorem SameCell.loc (h : SameCell R R') : EqOn (localCoord (R.chart u)) (localCoord (R'.chart u)) (closure H) :=
  fun z hz => congrArg value (h.chart (N47_2FinLaw.pt_cl hz))

theorem SameCell.arg (h : SameCell R R') : EqOn R.arg R'.arg H := fun z hz => by
  show limUnder _ _ = limUnder _ _
  have h1 : (R.turn z) =ᶠ[𝓝[≠] z] R'.turn z := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (QuantumZipper.isOpen_H.mem_nhds hz)] with w hw hwH
    exact h.turn z (subset_closure hz) w (subset_closure hwH) (Ne.symm hw)
  unfold limUnder
  rw [Filter.map_congr h1]

theorem SameCell.strong (h : SameCell R R') (hS : Strong R' u Z) : Strong R u Z := by
  intro s t ht v hv x hx y hy hh e1 e2 a ha
  have hxy : (x : ℂ) ≠ y := fun e => by
    refine (ha.1.2 (t, v) ⟨ht, ⟨ht.1.trans hv.1.le, hv.2⟩, hv.1⟩).1 ?_
    show value _ - value _ = 0
    rw [e1, e2, Complex.ofReal_injective e, sub_self]
  rw [h.turn _ (N47_2FinLaw.real_cl _) _ (N47_2FinLaw.real_cl _) hxy]
  exact hS s t ht v hv x hx y hy hh (e1.trans (h.chart (N47_2Fin.real_cl _))) (e2.trans (h.chart (N47_2Fin.real_cl _))) a ha

/-- **The data of a cell are unique.** -/
theorem valid_uniq (hp : pole ∉ C.U) (h : R.valid K w u Z C) (h' : R'.valid K w' u Z C) (hS : Strong R' u Z) : SameCell R R' := by
  obtain ⟨⟨f1, b1⟩, ⟨z, hz, hz1, ez⟩, ⟨T1, -, s, t, ht, v, hv, x, hx, y, hy, p1, p2, p3, a, p4, p5⟩, -⟩ := h
  obtain ⟨⟨f2, b2⟩, ⟨w, hw, hw1, ew⟩, ⟨T2, -, -⟩, -⟩ := h'
  obtain ⟨α, hα, hE⟩ := N17_2Chart.stripChart_unique hp f1 f2
  have ea : (α:ℂ) * z = w := by
    have h1 := hE (subset_closure ⟨z, hz, rfl⟩ : pt z ∈ closure half)
    rw [ez, ← ew] at h1
    exact (OnePoint.coe_injective (f2.2 (subset_closure ⟨w, hw, rfl⟩) (subset_closure ⟨_, N47_2FinLaw.dil_memH hα hz, rfl⟩) h1)).symm
  have ha1 : α = 1 := by
    have := congrArg norm ea
    rwa [norm_mul, hz1, hw1, mul_one, Complex.norm_real, Real.norm_of_nonneg hα.le] at this
  have hf : EqOn R.f R'.f (closure half) := fun x hx => by
    rw [hE hx, ha1]
    show R'.f (dilation 1 x) = _
    congr 1
    induction x using OnePoint.rec with
    | infty => rfl
    | coe z => show pt _ = pt z; simp
  have hc : EqOn (R.chart u) (R'.chart u) (closure half) := fun x hx => congrArg (toOut u) (hf hx)
  have hF : EqOn (localCoord (R.chart u)) (localCoord (R'.chart u)) (closure H) := fun z hz => congrArg value (hc (N47_2FinLaw.pt_cl hz))
  have T1' : PairLift (closure H) (localCoord (R'.chart u)) R.turn := N57_2Fin.pair_congr T1 hF
  have hxy : (x : ℂ) ≠ y := fun e => by
    have := (p4.1.2 (t, v) ⟨ht, ⟨ht.1.trans hv.1.le, hv.2⟩, hv.1⟩).1
    refine this ?_
    show value _ - value _ = 0
    rw [p2, p3, Complex.ofReal_injective e, sub_self]
  have h1 := hS s t ht v hv x hx y hy p1 (p2.trans (hc (N47_2Fin.real_cl _))) (p3.trans (hc (N47_2Fin.real_cl _))) a p4
  refine ⟨hf, fun z hz w hw hzw => ?_⟩
  have h2 := N47_2FinLaw.pair_const T1' T2 hz hw hzw (N47_2FinLaw.real_cl x) (N47_2FinLaw.real_cl y) hxy
  linarith

/-- **The fields of two valid cells agree.** -/
theorem SameCell.field (h : SameCell R R') (g : HField) : R.field K u g = R'.field K u g := by
  show signedIn (dual K) (pullAdd hWin _ _ _) = signedIn (dual K) (pullAdd hWin _ _ _)
  congr 1
  refine N14_1.pullAdd_congrOn (fun z hz => h.loc (subset_closure hz)) (fun z hz => ?_) _
  show -chi (dual K) * R.arg z = -chi (dual K) * R'.arg z
  rw [h.arg hz]

end IGBlueprint.Lib.N47_4Fin
