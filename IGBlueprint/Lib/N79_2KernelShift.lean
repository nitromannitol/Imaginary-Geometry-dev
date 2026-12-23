import IGBlueprint.S77OrderedData
import IGBlueprint.Lib.N21_1PartsDefs
import IGBlueprint.Lib.N34_2_Retune

/-! Node 79.1, `Remainder` route: the disk coupling can be chosen covariant under whole turns.

The chosen kernel `diskK` already is: card 30 of node 34.2 (`Retune`) compares it at a turned word and the constant
`C` with the unturned word and the constant `C + P`; taking it once for `n` turns and once for no turn removes `P`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_2KernelShift

open IGBlueprint

/-- **KernelShift.** The radial state moved by `n` turns (both driving angles, lifetime unchanged) and the field moved
by the constant `-(2πn (1 + ρ/2) / √q)` have the law of the kernel at the word moved by `n` turns. -/
theorem kernel_shift (p : PairParameters) (hp : p.good) :
    ∃ L : CircleWord → Measure DiskPair,
      IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (π * chi p.q / 2 - p.ρ * lam p.q / 2) L ∧
      ∀ w v : ℝ, (CircleWord.reciprocal w v p.ρ).ordered → ∀ n : ℤ,
        L (CircleWord.reciprocal (w + (n : ℝ) * (2 * π)) (v + (n : ℝ) * (2 * π)) p.ρ) =
          (L (CircleWord.reciprocal w v p.ρ)).map fun y : DiskPair =>
            ((⟨fun t => y.1.W t + (n : ℝ) * (2 * π),
                fun i t => if i = 0 then y.1.V i t + (n : ℝ) * (2 * π) else y.1.V i t, y.1.life⟩ : Radial),
              shift y.2 (-((n : ℝ) * (2 * π) * (1 + p.ρ / 2) / Real.sqrt p.q))) := by
  have hq : 0 < p.q := hp.1.1
  have hlam : lam p.q = π / Real.sqrt p.q := by
    unfold lam InteractingSLE.sleLambda
    rfl
  have hρ : -2 < p.ρ := by
    have h0 : 0 < lam p.q := by
      rw [hlam]
      exact div_pos Real.pi_pos (Real.sqrt_pos.2 hq)
    have h1 : 0 < (p.r - p.d) / lam p.q := div_pos (sub_pos.2 hp.2.2) h0
    have h2 : 0 < p.d / lam p.q := div_pos hp.2.1 h0
    show -2 < ((p.r - p.d) / lam p.q - 2) + (p.d / lam p.q - 2) + 2
    linarith
  set s : Seed := ⟨p.q, p.ρ, 0⟩ with hs
  have hsg : s.good := ⟨hq, hρ⟩
  have hC : s.C = π * chi p.q / 2 - p.ρ * lam p.q / 2 := by
    rw [hlam]
    show π * chi p.q / 2 - p.ρ * π / (2 * Real.sqrt p.q) = _
    ring
  set C : ℝ := π * chi p.q / 2 - p.ρ * lam p.q / 2 with hCdef
  refine ⟨diskK p.q 0 C, Classical.epsilon_spec (IGBlueprint.Lib.N21_1Pair.exists_diskKernels_all p.q 0 C hq), ?_⟩
  intro w v hord n
  have hwv : w - v ∈ Icc 0 fullTurn := by
    have h := hord.2 (0 : Fin 1)
    have e : (CircleWord.reciprocal w v p.ρ).gap (0 : Fin 1) = v + 2 * π * ((1 : ℤ) : ℝ) - w := rfl
    rw [e] at h
    push_cast at h
    obtain ⟨h1, h2⟩ := h
    exact ⟨by linarith, show w - v ≤ 2 * π by linarith⟩
  have h0 := IGBlueprint.Lib.N34_2.Retune hsg w v hwv 0
  have hn := IGBlueprint.Lib.N34_2.Retune hsg w v hwv n
  simp only [Int.cast_zero, zero_mul, add_zero, sub_zero] at h0
  simp only at hn
  change (diskK p.q 0 (s.C + s.P) (CircleWord.reciprocal w v p.ρ)).map _ =
    diskK p.q 0 s.C (CircleWord.reciprocal w v p.ρ) at h0
  change (diskK p.q 0 (s.C + s.P) (CircleWord.reciprocal w v p.ρ)).map _ =
    diskK p.q 0 s.C (CircleWord.reciprocal (w + (n : ℝ) * (2 * π)) (v + (n : ℝ) * (2 * π)) p.ρ) at hn
  rw [hC] at h0 hn
  have hL := Classical.epsilon_spec (IGBlueprint.Lib.N21_1Pair.exists_diskKernels_all p.q 0 C hq)
  haveI : IsProbabilityMeasure (diskK p.q 0 C (CircleWord.reciprocal w v p.ρ)) := hL.1.2 _ hord
  set k : ℝ := -((n : ℝ) * (2 * π) * (1 + p.ρ / 2) / Real.sqrt p.q) with hk
  set S : DiskPair → DiskPair := fun y =>
    ((⟨fun t => y.1.W t + (n : ℝ) * (2 * π),
        fun i t => if i = 0 then y.1.V i t + (n : ℝ) * (2 * π) else y.1.V i t, y.1.life⟩ : Radial), shift y.2 k)
    with hS
  have mS : Measurable S := by
    have e : S = fun y => (IGBlueprint.Lib.N34_2.turnEquiv ((n : ℝ) * (2 * π)) y.1,
        IGBlueprint.Lib.N34_2.shiftEquiv k y.2) := by
      funext y
      refine Prod.ext ?_ rfl
      show (⟨_, _, _⟩ : Radial) = ⟨_, _, _⟩
      simp only [Radial.mk.injEq, and_true]
      refine ⟨by trivial, funext fun l => ?_⟩
      show _ = (IGBlueprint.Lib.N20_1R.Sh ((n : ℝ) * (2 * π)) y.1).V l
      by_cases hl : l = 0
      · subst hl
        rfl
      · simp only [IGBlueprint.Lib.N20_1R.Sh, ite_eq_right hl]
    rw [e]
    exact ((IGBlueprint.Lib.N34_2.turnEquiv _).measurable.comp measurable_fst).prodMk
      ((IGBlueprint.Lib.N34_2.shiftEquiv _).measurable.comp measurable_snd)
  have add : ∀ (h : DiskField) (a b : ℝ), shift (shift h a) b = shift h (a + b) := by
    intro h a b
    unfold shift
    rw [add_assoc]
    congr 1
    refine IGBlueprint.Lib.N25_2.fld_ext fun φ => ?_
    rw [ContinuousLinearMap.add_apply, IGBlueprint.Lib.N25_2.regular_apply (locallyIntegrableOn_const a),
      IGBlueprint.Lib.N25_2.regular_apply (locallyIntegrableOn_const b),
      IGBlueprint.Lib.N25_2.regular_apply (locallyIntegrableOn_const (a + b))]
    have hi : ∀ c : ℝ, Integrable (fun z => c * φ z) := fun c =>
      (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).const_mul c
    rw [← integral_add (hi a) (hi b)]
    congr 1
    funext z
    ring
  -- the map of `Retune` for no turn drops the unused force angles, so it is only known to be measurable a.e.
  generalize hT0 : (fun x : DiskPair => ((⟨fun t => x.1.W t,
      fun l t => if l = 0 then x.1.V 0 t else 0, x.1.life⟩ : Radial), shift x.2 (-s.P))) = T0 at h0
  have mT0 : AEMeasurable T0 (diskK p.q 0 (C + s.P) (CircleWord.reciprocal w v p.ρ)) := by
    set a := CircleWord.reciprocal w v p.ρ with ha
    set κ := diskK p.q 0 (C + s.P) a with hκ
    have hKD := Classical.epsilon_spec (IGBlueprint.Lib.N21_1Pair.exists_diskKernels_all p.q 0 (C + s.P) hq)
    have hrad : κ.map Prod.fst = radial p.q (0 / Real.sqrt p.q) a := (hKD.2 a hord).1.1
    have hspec : RadialLaw p.q (0 / Real.sqrt p.q) a (radial p.q (0 / Real.sqrt p.q) a) :=
      Classical.epsilon_spec (IGBlueprint.Lib.N21_1Pair.existsUnique_radialLaw_all hq hord).exists
    obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq ℝ≥0
    have hpad : ∀ᵐ x ∂κ, (Continuous x.1.W ∧ ∀ l, Continuous (x.1.V l)) ∧
        ∀ l : ℕ, l ≠ 0 → x.1.V l = fun _ => 0 := by
      let S : Set Radial := {r | (Continuous r.W ∧ ∀ l, Continuous (r.V l)) ∧
        ∀ (l k : ℕ), r.V (l + 1) (u k) = 0}
      have hS : MeasurableSet S := by
        have hm := IGBlueprint.Lib.RadTransfer.measurable_obs
        have hbit : MeasurableSet {r : Radial | Continuous r.W ∧ ∀ l, Continuous (r.V l)} := by
          have h1 : Measurable fun r : Radial =>
              decide (Continuous r.W ∧ ∀ l, Continuous (r.V l)) :=
            (comap_measurable (fun r : Radial => (r.W, r.V, r.life,
              decide (Continuous r.W ∧ ∀ l, Continuous (r.V l))))).snd.snd.snd
          have h2 := h1 (measurableSet_singleton true)
          simpa only [preimage, mem_singleton_iff, decide_eq_true_eq] using h2
        refine hbit.inter ?_
        have : {r : Radial | ∀ (l k : ℕ), r.V (l + 1) (u k) = 0} =
            ⋂ (l : ℕ) (k : ℕ), {r : Radial | r.V (l + 1) (u k) = 0} := by
          ext r
          simp
        change MeasurableSet {r : Radial | ∀ (l k : ℕ), r.V (l + 1) (u k) = 0}
        rw [this]
        refine MeasurableSet.iInter fun l => MeasurableSet.iInter fun k => ?_
        exact measurableSet_eq_fun
          ((measurable_pi_apply (u k)).comp ((measurable_pi_apply (l + 1)).comp hm.snd.fst))
          measurable_const
      have hae : ∀ᵐ r ∂radial p.q (0 / Real.sqrt p.q) a, r ∈ S := by
        obtain ⟨e, F, X, B, hs, hl⟩ := hspec
        rw [← hl.2]
        refine (ae_map_iff hl.1 hS).2 (hs.2.2.2.2.mono fun ω hsol => ?_)
        obtain ⟨⟨hW, hV, hz, -⟩, -⟩ := hsol
        refine ⟨⟨hW, hV⟩, fun l k => ?_⟩
        rw [hz (l + 1) (by change 1 ≤ l + 1; omega)]
      rw [← hrad] at hae
      have := ae_of_ae_map measurable_fst.aemeasurable hae
      filter_upwards [this] with x hx
      refine ⟨hx.1, fun l hl => ?_⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl
      exact (hx.1.2 (m + 1)).ext_on hu continuous_const (by
        rintro _ ⟨k, rfl⟩
        exact hx.2 m k)
    have e : T0 =ᵐ[κ] fun x => (IGBlueprint.Lib.N34_2.turnEquiv 0 x.1, IGBlueprint.Lib.N34_2.shiftEquiv (-s.P) x.2) := by
      filter_upwards [hpad] with x hx
      rw [← hT0]
      refine Prod.ext ?_ rfl
      show (⟨_, _, _⟩ : Radial) = IGBlueprint.Lib.N21_2.turnRadial 0 x.1
      unfold IGBlueprint.Lib.N21_2.turnRadial IGBlueprint.Lib.N20_1R.Sh
      simp only [add_zero, Radial.mk.injEq, and_true]
      refine ⟨by trivial, funext fun l => ?_⟩
      by_cases hl : l = 0
      · simp [hl]
      · simp only [ite_eq_right hl]
        exact (hx.2 l hl).symm
    exact ⟨_, ((IGBlueprint.Lib.N34_2.turnEquiv _).measurable.comp measurable_fst).prodMk
      ((IGBlueprint.Lib.N34_2.shiftEquiv _).measurable.comp measurable_snd), e⟩
  rw [← hn, ← h0, AEMeasurable.map_map_of_aemeasurable mS.aemeasurable mT0]
  congr 1
  rw [← hT0]
  funext x
  refine Prod.ext ?_ ?_
  · show (⟨_, _, _⟩ : Radial) = ⟨_, _, _⟩
    simp only [Function.comp_apply, Radial.mk.injEq, and_true, hS]
    refine ⟨by trivial, funext fun l => ?_⟩
    by_cases hl : l = 0
    · subst hl
      rfl
    · simp only [ite_eq_right hl]
  · show shift x.2 _ = shift (shift x.2 (-s.P)) k
    rw [add]
    congr 1
    have hr : s.r = π * (p.ρ + 2) / Real.sqrt p.q := by
      show (p.ρ + 2) * lam p.q = _
      rw [hlam]
      ring
    rw [hr, hk]
    ring

end IGBlueprint.Lib.N79_2KernelShift

#print axioms IGBlueprint.Lib.N79_2KernelShift.kernel_shift
