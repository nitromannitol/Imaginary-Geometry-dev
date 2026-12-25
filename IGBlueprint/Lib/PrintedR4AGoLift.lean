import IGBlueprint.Lib.PrintedR4AGoCover
import IGBlueprint.Lib.PrintedR4AGoGermStep
import Mathlib.Analysis.Complex.CoveringMap

/-!
# The logarithm of a path, and the covering from germs

A path without zeros, defined before a time `T`, has a continuous logarithm with a given value at
time zero. If at each positive time off the real line it is locally one of the lines, then every
stretch off the real line is, piece by piece, a piece of one of them.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal Real

namespace IGBlueprint.PrintedIV.R4A

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin
  IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N29_12Fin

/-- The real times before `T`. -/
def before (T : ℝ≥0∞) : Set ℝ := {m : ℝ | (m.toNNReal : ℝ≥0∞) < T}

theorem isOpen_before (T : ℝ≥0∞) : IsOpen (before T) :=
  isOpen_Iio.preimage (ENNReal.continuous_coe.comp continuous_real_toNNReal)

theorem isLowerSet_before (T : ℝ≥0∞) : IsLowerSet (before T) := fun _ _ hba ha =>
  lt_of_le_of_lt (ENNReal.coe_le_coe.2 (Real.toNNReal_le_toNNReal hba)) ha

/-- **A continuous logarithm before `T`.** -/
theorem exists_lift_log {T : ℝ≥0∞} (hT : 0 < T) {f : ℝ → ℂ} (hf : ContinuousOn f (before T))
    (h0 : ∀ m ∈ before T, f m ≠ 0) {c : ℂ} (hc : exp c = f 0) :
    ∃ Λ : ℝ → ℂ, ContinuousOn Λ (before T) ∧ (∀ m ∈ before T, exp (Λ m) = f m) ∧ Λ 0 = c := by
  have h0D : (0 : ℝ) ∈ before T := by simpa [before] using hT
  have := (isLowerSet_before T).ordConnected.convex.contractibleSpace ⟨0, h0D⟩
  have := (isOpen_before T).locallyPathConnectedSpace
  let F : C(before T, {z : ℂ // z ≠ 0}) :=
    ⟨fun m => ⟨f m, h0 m m.2⟩, hf.restrict.subtype_mk _⟩
  obtain ⟨L, ⟨hL0, hLp⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts F
    ⟨0, h0D⟩ c (Subtype.ext hc)
  classical
  refine ⟨fun m => if h : m ∈ before T then L ⟨m, h⟩ else 0, ?_, fun m hm => ?_, ?_⟩
  · rw [continuousOn_iff_continuous_restrict]
    refine L.continuous.congr fun m => ?_
    show L m = dite _ _ _
    rw [dif_pos m.2]
  · simp only [dif_pos hm]
    exact congrArg Subtype.val (congrFun hLp ⟨m, hm⟩)
  · simp only [dif_pos h0D]
    exact hL0

variable {p : Seed} {F : WPField (sd p.q).r → PlaneRay} {φ v : ℝ} {w : ℂ} {U : Window}
  {hk : flowing p.q} {hG : PlaneGraph (sd p.q)} {h : Fld U}

/-- **The covering of a path from its germs.** -/
theorem cover_path (hv : φ * (sd p.q).σ = v) (hh : Gh hk hG F φ w h) {a : ℕ → OffRay}
    {u : ℕ → ℂ} (ha : ∀ i, (a i).continuation p (u i) v h) {z : ℂ} {T : ℝ≥0∞} {g : ℝ≥0 → ℂ}
    {Γ : ℝ → ℂ} (hΓ : ContinuousOn Γ (before T))
    (hexp : ∀ m ∈ before T, exp (Γ m) = g m.toNNReal)
    (germs : ∀ r : ℝ, 0 < r → r ∈ before T → 0 < (g r.toNNReal + z).im →
      ∃ i, ∃ q : ℝ, 0 < q ∧ Germ (fun m => exp (Γ m)) (a i).pos r q ∧ (a i).u q = Γ r)
    {s t : ℝ} (hs : 0 < s) (hst : s < t) (htT : ENNReal.ofReal t < T)
    (him : ∀ q ∈ Icc s t, 0 < (g q.toNNReal + z).im) :
    ∃ i s' t', 0 < s' ∧ s' < t' ∧ (a i).piece s' t' = arc (fun m => g m.toNNReal) s t := by
  obtain ⟨c, htc, hcT⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 htT
  have htcR : t < c := by
    have h1 : t.toNNReal < c := ENNReal.coe_lt_coe.1 htc
    exact (Real.le_coe_toNNReal t).trans_lt (NNReal.coe_lt_coe.2 h1)
  have hcD : Iio (c : ℝ) ⊆ before T := fun m hm =>
    lt_of_le_of_lt (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 (le_of_lt hm))) hcT
  have hfc : ContinuousOn (fun m => exp (Γ m) + z) (Iio (c : ℝ)) :=
    (Complex.continuous_exp.comp_continuousOn (hΓ.mono hcD)).add continuousOn_const
  obtain ⟨ε, hε, hεS⟩ := exists_room hfc hs hst htcR (fun m hm => by
    rw [hexp m (hcD (hm.2.trans_lt htcR))]; exact him m hm)
  have hsε : 0 < s - ε := (hεS _ ⟨le_rfl, by linarith⟩).1.1
  have htε : t + ε < c := (hεS _ ⟨by linarith, le_rfl⟩).1.2
  have hsub : Ioo (s - ε) (t + ε / 2) ⊆ before T := fun m hm =>
    hcD (show m < c by have := hm.2; linarith)
  obtain ⟨i, s', t', h1, h2, h3⟩ := covered_of_germs (p := p) (hk := hk) (hG := hG) (F := F)
    (w := w) hv hh a u ha (Λ := Γ) (a₀ := s - ε) (s₁ := s - ε / 2) (b := t + ε / 2)
    (by linarith) (by linarith) (hΓ.mono hsub) (fun r hr => by
      have hrc : r < c := by have := hr.2; linarith
      have hr1 := hr.1
      have hr0 : 0 < r := by linarith
      have hrS : r ∈ Icc (s - ε) (t + ε) := ⟨by linarith, by have := hr.2; linarith⟩
      refine germs r hr0 (hcD hrc) ?_
      rw [← hexp r (hcD hrc)]
      exact (hεS _ hrS).2)
    (s := s) (t := t) (by linarith) hst (by linarith)
  refine ⟨i, s', t', h1, h2, h3.trans (arc_congr hst.le fun m hm => hexp m
    (hcD (hm.2.trans_lt htcR)))⟩

end IGBlueprint.PrintedIV.R4A
