import IGBlueprint.Lib.N72_8FinRidUni

/-!
# Node 72.8, `RestStep`: the clock of the restart

`exists_clock`: a clock `κ` of the path of `X` which stays beyond the capacity time `s` gives a clock of the path of the restarted stage `Z`. The restarted path up to this clock
is simple, and it is the strand of `X` from the time `s`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Trs

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N43_1Fin (Rst)

/-- **The clock of the restart.** -/
theorem exists_clock {w : Word} {X Z : Stage} {s : ℝ≥0} (hX : Reg w X) (R : Rst X Z s) {τ : ℝ → ℝ≥0}
    (A : N27_4Fin.Rides (boundaryPassage 0 0 X.path) X.η X.life τ) {κ : ℝ → ℝ} {l r : ℝ} (hlr : l ≤ r) (hc : ContinuousOn κ (Icc l r)) (hm : StrictMonoOn κ (Icc l r))
    (hI : MapsTo κ (Icc l r) (Ioo 0 1)) (hs : s < τ (κ l)) :
    ∃ κ' : ℝ → ℝ, ContinuousOn κ' (Icc l r) ∧ StrictMonoOn κ' (Icc l r) ∧ MapsTo κ' (Icc l r) (Ioo 0 1) ∧
      (∀ o ∈ Icc l r, ∃ u : ℝ≥0, Z.path.run (κ' o) = pt (Z.η u) ∧ (u : ℝ≥0∞) ≤ Z.life ∧ s + u = τ (κ o)) ∧
      (∀ q ∈ Icc 0 (κ' r), ∃ u : ℝ≥0, Z.path.run q = pt (Z.η u) ∧ (u : ℝ≥0∞) ≤ Z.life ∧ s + u ≤ τ (κ r)) ∧
      Z.path.run 0 = pt 0 ∧ InjOn Z.path.run (Icc 0 (κ' r)) := by
  obtain ⟨τ', D, hτ'⟩ := Rid.rst_clock hX R
  have mI : ∀ {o}, o ∈ Icc l r → κ o ∈ Ico (0 : ℝ) 1 := fun ho => ⟨(hI ho).1.le, (hI ho).2⟩
  have ml : l ∈ Icc l r := ⟨le_rfl, hlr⟩
  have mr : r ∈ Icc l r := ⟨hlr, le_rfl⟩
  have m0 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
  have hlt : ∀ o ∈ Icc l r, s < τ (κ o) := fun o ho => hs.trans_le (A.mono.monotoneOn (mI ml) (mI ho) (hm.monotoneOn ml ho ho.1))
  have hex : ∀ o : ℝ, ∃ q, o ∈ Icc l r → q ∈ Ico (0 : ℝ) 1 ∧ s + τ' q = τ (κ o) := fun o => by
    by_cases ho : o ∈ Icc l r
    · have h1 : ((τ (κ o) - s : ℝ≥0) : ℝ≥0∞) < Z.life := by
        rw [R.life, ENNReal.coe_sub]
        exact ENNReal.sub_lt_of_lt_add (ENNReal.coe_le_coe.2 (hlt o ho).le) (by rw [tsub_add_cancel_of_le R.lt.le]; exact A.lt _ (mI ho))
      obtain ⟨q, hq, e⟩ := D.surj _ h1
      exact ⟨q, fun _ => ⟨hq, by rw [e, add_tsub_cancel_of_le (hlt o ho).le]⟩⟩
    · exact ⟨0, fun h => absurd h ho⟩
  choose κ' hκ using hex
  have hmono : StrictMonoOn κ' (Icc l r) := fun o ho o' ho' h => by
    have h1 := A.mono (mI ho) (mI ho') (hm ho ho' h)
    rw [← (hκ o ho).2, ← (hκ o' ho').2] at h1
    exact (D.mono.lt_iff_lt (hκ o ho).1 (hκ o' ho').1).1 (lt_of_add_lt_add_left h1)
  have hpos : ∀ o ∈ Icc l r, 0 < κ' o := fun o ho => lt_of_le_of_ne (hκ o ho).1.1 fun h => by
    have h1 := (hκ o ho).2
    rw [← h, D.zero, add_zero] at h1
    exact (hlt o ho).ne h1
  have hcts : ContinuousOn κ' (Icc l r) := by
    have hr : ∀ o ∈ Icc l r, κ' o ∈ Icc (κ' l) (κ' r) := fun o ho => ⟨hmono.monotoneOn ml ho ho.1, hmono.monotoneOn ho mr ho.2⟩
    have h1 : Continuous (fun x : Icc l r => (⟨κ' x, hr x x.2⟩ : Icc (κ' l) (κ' r))) := by
      refine Monotone.continuous_of_surjective (fun x y hxy => hmono.monotoneOn x.2 y.2 hxy) fun y => ?_
      have hy : (y : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨(hκ l ml).1.1.trans y.2.1, y.2.2.trans_lt (hκ r mr).1.2⟩
      have h2 : s + τ' y ∈ Icc (τ (κ l)) (τ (κ r)) := by
        rw [← (hκ l ml).2, ← (hκ r mr).2]
        exact ⟨add_le_add_right (D.mono.monotoneOn (hκ l ml).1 hy y.2.1) _, add_le_add_right (D.mono.monotoneOn hy (hκ r mr).1 y.2.2) _⟩
      obtain ⟨o, ho, e⟩ := intermediate_value_Icc hlr (A.cont.comp hc fun o ho => mI ho) h2
      refine ⟨⟨o, ho⟩, Subtype.ext (D.mono.injOn (hκ o ho).1 hy ?_)⟩
      exact add_left_cancel ((hκ o ho).2.trans e)
    exact continuousOn_iff_continuous_domRestrict.2 (continuous_subtype_val.comp h1)
  have hq : ∀ q ∈ Icc 0 (κ' r), q ∈ Ico (0 : ℝ) 1 := fun q hq => ⟨hq.1, hq.2.trans_lt (hκ r mr).1.2⟩
  refine ⟨κ', hcts, hmono, fun o ho => ⟨hpos o ho, (hκ o ho).1.2⟩, fun o ho => ⟨τ' (κ' o), hτ' _ (hκ o ho).1, (D.lt _ (hκ o ho).1).le, (hκ o ho).2⟩,
    fun q h => ⟨τ' q, hτ' _ (hq q h), (D.lt _ (hq q h)).le, ?_⟩, ?_, fun q h q' h' e => ?_⟩
  · rw [← (hκ r mr).2]
    exact add_le_add_right (D.mono.monotoneOn (hq q h) (hκ r mr).1 h.2) _
  · rw [hτ' 0 m0, D.zero, R.gb.1.1]
  · rw [hτ' _ (hq q h), hτ' _ (hq q' h')] at e
    exact D.mono.injOn (hq q h) (hq q' h') (D.inj (D.lt _ (hq q h)) (D.lt _ (hq q' h')) (OnePoint.coe_injective e))

end IGBlueprint.Lib.N72_8Fin.Trs
