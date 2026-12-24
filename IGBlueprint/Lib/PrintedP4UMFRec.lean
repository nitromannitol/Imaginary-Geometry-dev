import IGBlueprint.Lib.PrintedP4UnionFullDef
import IGBlueprint.Lib.PrintedP4Traces
import IGBlueprint.Lib.PrintedP4UnionStops

/-! The sets read from a record which holds whole interior lines are the closed traces. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Relation
open scoped Classical NNReal ENNReal

namespace IGBlueprint.PrintedIV

variable {Ω : Type}

/-- Up to time `n`, the record of a stopped line reads the record of the whole line. -/
theorem rayPast_eq_rayWhole (z : ℂ) (γ : Ω → Ray) (k θ : ℝ) (n : ℕ) (q : ℚ) (ω : Ω) :
    rayPast z γ k θ n ω q = rayWhole z γ k θ ω (min q (n : ℚ)) := by
  unfold rayPast rayWhole
  rw [Rat.cast_min, Rat.cast_natCast]

/-- The points read from the line stopped at `n` are points of the whole line. -/
theorem rayPts_past_whole (z : ℂ) (γ : Ω → Ray) (k θ : ℝ) (n : ℕ) (ω : Ω) :
    rayPts (rayPast z γ k θ n ω) z =
      rayPts (rayWhole z γ k θ ω) z ∘ Sum.map (fun q => min q (n : ℚ)) id := by
  funext a
  rcases a with a | a
  · simp only [rayPts, Function.comp_apply, Sum.map_inl, Sum.elim_inl, rayPast_eq_rayWhole]
  · rfl

theorem exists_nat_ge_index (a b : ℚ ⊕ ℚ) :
    ∃ n : ℕ, Sum.map (fun q => min q (n : ℚ)) id a = a ∧ Sum.map (fun q => min q (n : ℚ)) id b = b := by
  obtain ⟨n, hn⟩ := exists_nat_ge (max (Sum.elim id id a) (Sum.elim id id b))
  have key : ∀ c : ℚ ⊕ ℚ, Sum.elim id id c ≤ (n : ℚ) → Sum.map (fun q => min q (n : ℚ)) id c = c := by
    rintro (c | c) hc
    · exact congrArg Sum.inl (min_eq_left hc)
    · rfl
  exact ⟨n, key a ((le_max_left _ _).trans hn), key b ((le_max_right _ _).trans hn)⟩

variable [MeasurableSpace Ω]

/-- **The record of a whole interior line**: the set read from it is the closed trace, and it is chained. -/
theorem whole_record (P : Measure Ω) {k : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid)
    {h : Ω → HField} {z : ℂ} {θ : ℝ} {γ : Ω → Ray}
    (hγ : RaySample (.proper hWin b.mean) (.flow k 0 0) P z θ h γ) :
    ∀ᵐ ω ∂P, closure (range (rayPts (rayWhole z γ k θ ω) z)) = rayAll z γ k θ ω ∧
      Chained (rayPts (rayWhole z γ k θ ω) z) := by
  have hray : ∀ᵐ ω ∂P, IGBlueprint.Lib.N28_2Fin.Fine (around hWin z) (γ ω) :=
    IGBlueprint.Lib.N28_2Fin.ae_fine IGBlueprint.Lib.N22_1Fin.n22_1_of IGBlueprint.Lib.N23_1Fin.n23_1
      (IGBlueprint.Lib.N28_4Fin.good hk) hk.2 (IGBlueprint.Lib.N43_1Fin.half_fits (k := k) hb) hγ
  filter_upwards [hray] with ω hray
  have hdeck : IGBlueprint.deck 0 ∘ Ray.logPath (around hWin z) (γ ω) = Ray.logPath (around hWin z) (γ ω) := by
    funext t
    simp [IGBlueprint.deck]
  have hI := hray.logArc 0
  rw [hdeck] at hI
  have epos : (Passage.ray hWin z (γ ω) k θ).pos =
      fun t => Complex.exp (Ray.logPath (around hWin z) (γ ω) t) + z := by
    funext t
    show Complex.exp (IGBlueprint.deck 0 (Ray.logPath (around hWin z) (γ ω) t)) + z = _
    simp [IGBlueprint.deck]
  have hn := fun n : ℕ => ray_record hI ⟨_, IGBlueprint.Lib.N25_6Fin.endTime_alive 0⟩ z (n : ℝ)
    (g := rayPast z γ k θ n ω) (fun a => rfl)
  have hsub : ∀ n : ℕ, range (rayPts (rayPast z γ k θ n ω) z) ⊆ range (rayPts (rayWhole z γ k θ ω) z) :=
    fun n => by
      rw [rayPts_past_whole]
      exact range_comp_subset_range _ _
  refine ⟨?_, fun x y => ?_⟩
  · refine Subset.antisymm (closure_minimal ?_ isClosed_closure) (closure_minimal ?_ isClosed_closure)
    · rintro _ ⟨x, rfl⟩
      obtain ⟨n, hx, -⟩ := exists_nat_ge_index x x
      have h1 : rayPts (rayWhole z γ k θ ω) z x ∈ closure (range (rayPts (rayPast z γ k θ n ω) z)) := by
        refine subset_closure ⟨x, ?_⟩
        rw [rayPts_past_whole, Function.comp_apply, hx]
      rw [(hn n).1, ← epos] at h1
      exact closure_mono (image_mono inter_subset_left) h1
    · rintro _ ⟨t, ht, rfl⟩
      obtain ⟨n, hn'⟩ := exists_nat_ge t
      have h1 : (Passage.ray hWin z (γ ω) k θ).pos t ∈
          closure (range (rayPts (rayPast z γ k θ n ω) z)) := by
        rw [(hn n).1, ← epos]
        exact subset_closure ⟨t, ⟨ht, hn'⟩, rfl⟩
      exact closure_mono (hsub n) h1
  · obtain ⟨n, hx, hy⟩ := exists_nat_ge_index x y
    obtain ⟨M, hM⟩ := (hn n).2 x y
    refine ⟨M, fun m => ?_⟩
    have hstep : ∀ c d, Step (rayPts (rayPast z γ k θ n ω) z) (1 / ((m : ℝ) + 1)) M c d →
        Step (rayPts (rayWhole z γ k θ ω) z) (1 / ((m : ℝ) + 1)) M
          (Sum.map (fun q => min q (n : ℚ)) id c) (Sum.map (fun q => min q (n : ℚ)) id d) := by
      intro c d hcd
      rwa [rayPts_past_whole] at hcd
    have h1 := ReflTransGen.lift (Sum.map (fun q => min q (n : ℚ)) id) hstep x y (hM m)
    simp only [Function.onFun, hx, hy] at h1
    exact h1

variable {p q N : ℕ}

/-- **The record of a sample with whole lines.** For almost every sample, the sets read from the record are the
closed traces (a boundary line with the real line added), and they are chained. -/
theorem ae_fullRecSet (P : Measure Ω) [IsProbabilityMeasure P] {k : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid)
    {h : Ω → HField} {x φ : Fin p → ℝ} {z : Fin q → ℂ} {θ : Fin q → ℝ}
    {η : Fin p → Ω → ℝ≥0 → ℂ} {ζ : Fin p → Ω → ℝ≥0∞} {γ : Fin q → Ω → Ray}
    (hη : ∀ i, InteractingSLE.IsFlowLine k b.value b.changes (x i) (φ i) P h (η i) (ζ i))
    (hγ : ∀ i, RaySample (.proper hWin b.mean) (.flow k 0 0) P (z i) (θ i) h (γ i))
    {ξ : Fin N → Fin p ⊕ Fin q} {σ : Fin N → Ω → ℝ≥0∞} {ρ : Fin N → Ω → ℝ} {w : Fin N → Bool}
    (hσζ : ∀ j i, ξ j = .inl i → ∀ᵐ ω ∂P, σ j ω ≤ ζ i ω) :
    ∀ᵐ ω ∂P,
      let r : StopVals N := fun j => fullRec η ζ z γ k θ ξ σ ρ w j ω
      r ∈ recGood z ξ ∧
      (∀ j i, ξ j = .inl i →
        recSet z ξ j r = fullSeen η z γ k θ ξ σ ρ w j ω ∪ range ((↑) : ℝ → ℂ)) ∧
      (∀ j i, ξ j = .inr i → recSet z ξ j r = fullSeen η z γ k θ ξ σ ρ w j ω) ∧
      recRest z ξ r = fullRest η z γ k θ ξ σ ρ w ω := by
  have hwhole := ae_all_iff.2 fun i => whole_record P hk hb (hγ i)
  filter_upwards [ae_recSet P hk hb hη hγ hσζ (z := z) (θ := θ) (ρ := ρ), hwhole] with ω hs hw r
  obtain ⟨hgood, hL, hR, -⟩ := hs
  set s : StopVals N := fun j => stopRec η ζ z γ k θ ξ σ ρ j ω with hsdef
  -- a stop which is not a whole interior line has the record of the stopped case
  have hsame : ∀ j, (∀ i, ξ j = .inr i → w j = false) → r j = s j ∧
      fullSeen η z γ k θ ξ σ ρ w j ω = stopTrace η z γ k θ ξ σ ρ j ω := by
    intro j hj
    rcases hξ : ξ j with i | i
    · constructor
      · simp only [r, hsdef, fullRec, stopRec, hξ, Sum.elim_inl]
      · simp only [fullSeen, stopTrace, hξ, Sum.elim_inl, lineSeen]
    · constructor
      · simp only [r, hsdef, fullRec, stopRec, hξ, Sum.elim_inr, hj i hξ, Bool.false_eq_true, ↓reduceIte]
      · simp only [fullSeen, stopTrace, hξ, Sum.elim_inr, hj i hξ, Bool.false_eq_true, ↓reduceIte, raySeen]
  have hpts : ∀ (r r' : StopVals N) j, r j = r' j → recPts z ξ r j = recPts z ξ r' j := by
    intro r r' j e
    unfold recPts
    rw [e]
  have hall : ∀ j, Chained (recPts z ξ r j) ∧
      (∀ i, ξ j = .inl i → recSet z ξ j r = fullSeen η z γ k θ ξ σ ρ w j ω ∪ range ((↑) : ℝ → ℂ)) ∧
      (∀ i, ξ j = .inr i → recSet z ξ j r = fullSeen η z γ k θ ξ σ ρ w j ω) := by
    intro j
    by_cases hj : ∀ i, ξ j = .inr i → w j = false
    · obtain ⟨e1, e2⟩ := hsame j hj
      have e := hpts r s j e1
      have e' : recSet z ξ j r = recSet z ξ j s := by rw [recSet, recSet, e]
      rw [e, e', e2]
      exact ⟨hgood j, hL j, hR j⟩
    · push Not at hj
      obtain ⟨i, hi, hwj⟩ := hj
      have hwj' : w j = true := by simpa using hwj
      have e : recPts z ξ r j = rayPts (rayWhole (z i) (γ i) k (θ i) ω) (z i) := by
        simp only [r, recPts, fullRec, hi, Sum.elim_inr, hwj', ↓reduceIte]
      have e' : fullSeen η z γ k θ ξ σ ρ w j ω = rayAll (z i) (γ i) k (θ i) ω := by
        simp only [fullSeen, hi, Sum.elim_inr, hwj', ↓reduceIte]
      refine ⟨e ▸ (hw i).2, fun i' hi' => ?_, fun i' _ => ?_⟩
      · rw [hi] at hi'
        exact absurd hi' Sum.inr_ne_inl
      · rw [recSet, e, e', (hw i).1]
  refine ⟨fun j => (hall j).1, fun j => (hall j).2.1, fun j => (hall j).2.2, ?_⟩
  have key : ∀ y ∈ H, ∀ j, y ∈ recSet z ξ j r ↔ y ∈ fullSeen η z γ k θ ξ σ ρ w j ω := by
    intro y hy j
    rcases hj : ξ j with i | i
    · rw [(hall j).2.1 i hj, mem_union, or_iff_left]
      rintro ⟨t, rfl⟩
      exact lt_irrefl (0 : ℝ) (show (0 : ℝ) < (t : ℂ).im from hy)
    · rw [(hall j).2.2 i hj]
  ext y
  simp only [recRest, fullRest, Set.mem_sdiff, Set.mem_iUnion]
  exact and_congr_right fun hy => not_congr (exists_congr fun j => key y hy j)

end IGBlueprint.PrintedIV
