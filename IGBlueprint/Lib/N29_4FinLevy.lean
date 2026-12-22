import IGBlueprint.Lib.N29_4FinGlob
import InteractingSLE.Spec.Sec2.MartingaleFinal

/-! # Node 29.4: the driving Brownian motion and the evolution -/

set_option autoImplicit false
noncomputable section

open Set Metric Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_4Fin

open InteractingSLE InteractingSLE.Restart InteractingSLE.Ito InteractingSLE.MartChar
local notation "QH" => QuantumZipper.H

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
  {X : Ω → HalfPath} {w : Word} {G : Set Ω} {Wb : Ω → ℝ≥0 → ℝ} {e : Ω → ℝ} {M : ℝ} {ω : Ω}
  {q b : ℝ} {f : Ω → ℝ≥0 → ℝ}

/-- The normalised martingale read off the driver and the force points. -/
def Bm (X : Ω → HalfPath) (q : ℝ) (w : Word) (G : Set Ω) (Wb : Ω → ℝ≥0 → ℝ) : ℝ≥0 → Ω → ℝ :=
  fun t ω => martProc (jointρ w.ρL w.ρR) (Qp X G Wb)
    (jointV (geomL (Qp X G Wb) w.xL) (geomR (Qp X G Wb) w.xR)) t ω / Real.sqrt q

theorem mart_congr {𝓖 : Filtration ℝ≥0 mΩ} {A B : ℝ≥0 → Ω → ℝ} (hA : Martingale A 𝓖 P)
    (hB : StronglyAdapted 𝓖 B) (h : ∀ t, A t =ᵐ[P] B t) : Martingale B 𝓖 P :=
  ⟨hB, fun s t hst => ((condExp_congr_ae (h t)).symm.trans (hA.2 s t hst)).trans (h s)⟩

namespace Glob
variable (h : Glob P F X q w b G Wb) (hWc : ∀ ω ∈ G, Continuous (Wb ω)) (hw : w.legal) (hq : 0 < q)
  (hF : F.IsRightContinuous)
include h

theorem flatW : Flat X G Wb := fun ω hω => h.flat ω hω

theorem flatA (hw : w.legal) : Flat X G (Al X w Wb fun _ => 0) := fun ω hω r t hrt => by
  have ha := h.core.val ω hω
  unfold Al Ap AA
  rw [h.flat ω hω r t hrt, edge_fl ha .left r t hrt, edge_fl ha .right r t hrt]
  simp only [VV_fl ha hw _ r t hrt]

include hWc hw
theorem Bm_cap (hω : ω ∈ G) (t : ℝ≥0) : Bm X q w G Wb ((X ω).cap t) ω =
    cc q * (Al X w Wb (fun _ => 0) ω t - (∑ i, rr w i * xx w i) / 2) := by
  have ha := h.core.val ω hω
  have e0 : (0 : ℝ≥0) = (X ω).cap 0 := (cap_zero ha).symm
  unfold Bm martProc martValue
  rw [Fintype.sum_sum_type]
  simp only [jointρ, jointV, Sum.elim_inl, Sum.elim_inr]
  have h1 : Qp X G Wb 0 ω = 0 := by rw [e0, h.Qp_cap hω h.flatW, h.core.W0 hω]
  have h2 : ∀ i, geomL (Qp X G Wb) w.xL i 0 ω = w.xL i := fun i => by
    rw [e0, h.geomL_eq hw hWc hω]
    exact (((n29_3 _ ha).2.2.2.2.2.1 .left).2.2.2 _ (sign_xx hw (Sum.inl i))).1
  have h3 : ∀ i, geomR (Qp X G Wb) w.xR i 0 ω = w.xR i := fun i => by
    rw [e0, h.geomR_eq hw hWc hω]
    exact (((n29_3 _ ha).2.2.2.2.2.1 .right).2.2.2 _ (sign_xx hw (Sum.inr i))).1
  simp only [h1, h2, h3, h.Qp_cap hω h.flatW, h.geomL_eq hw hWc hω, h.geomR_eq hw hWc hω]
  unfold Al Ap AA cc
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  have e1 : ∀ i, w.ρL i * (VV (X ω) w t (Sum.inl i) - w.xL i) =
      rr w (Sum.inl i) * VV (X ω) w t (Sum.inl i) - rr w (Sum.inl i) * xx w (Sum.inl i) := fun i => by
    simp only [rr, xx, Sum.elim_inl, Word.ρL, Word.xL]; ring
  have e2 : ∀ i, w.ρR i * (VV (X ω) w t (Sum.inr i) - w.xR i) =
      rr w (Sum.inr i) * VV (X ω) w t (Sum.inr i) - rr w (Sum.inr i) * xx w (Sum.inr i) := fun i => by
    simp only [rr, xx, Sum.elim_inr, Word.ρR, Word.xR]; ring
  simp only [e1, e2, Finset.sum_sub_distrib]
  ring

theorem Qa : StronglyAdapted (h.Fc hF) (Qp X G Wb) := fun u =>
  (h.Qp_meas hF hw (fun M hM => h.core.regW hw hM) u).stronglyMeasurable

theorem Qc (ω : Ω) : Continuous fun u => Qp X G Wb u ω := h.Qp_cont h.flatW hWc ω

theorem Bc (ω : Ω) : Continuous fun u => Bm X q w G Wb u ω :=
  (continuous_martProc (h.Qc hWc hw) (fun j ω => by
    cases j with
    | inl i => exact (isForcePath_geomL (h.Qc hWc hw) w.xL ω i).1
    | inr i => exact (isForcePath_geomR (h.Qc hWc hw) w.xR ω i).1) ω).div_const _

theorem Ba : StronglyAdapted (h.Fc hF) (Bm X q w G Wb) := fun t =>
  ((stronglyAdapted_martProc (h.Qa hWc hw hF) (fun j => by
    cases j with
    | inl i => exact stronglyAdapted_geomL (h.Qa hWc hw hF) (h.Qc hWc hw) w.xL i
    | inr i => exact stronglyAdapted_geomR (h.Qa hWc hw hF) (h.Qc hWc hw) w.xR i) t).measurable.div_const _).stronglyMeasurable

omit h hWc hw in
theorem B0 (ω : Ω) : Bm X q w G Wb 0 ω = 0 := by simp [Bm, martProc, martValue]

include hq in
/-- **Lévy's theorem in the capacity clock.** -/
theorem levy [IsProbabilityMeasure P] : IsFilteredBrownianReal (h.Fc hF) (Bm X q w G Wb) P := by
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (A0 w)
  have hA : ∀ n : ℕ, A0 w ≤ ((n₀ + n : ℕ) : ℝ) := fun n => hn₀.trans (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n])
  set S : ℕ → Ω → ℝ≥0 := fun n => Sg X w G Wb (fun _ => 0) ((n₀ + n : ℕ) : ℝ) with hS
  have hSst : ∀ n, ST (nullAugmented F P) (S n) := fun n => h.core.Sst hw _
  set s : ℕ → Ω → ℝ≥0 := fun n ω => if ω ∈ G then (X ω).cap (S n ω) else n with hs
  set σ : ℕ → Ω → WithTop ℝ≥0 := fun n ω => ((s n ω : ℝ≥0) : WithTop ℝ≥0) with hσdef
  have hσst : ∀ n, IsStoppingTime (h.Fc hF) (σ n) := fun n => h.cap_st hF (hSst n) n
  have hSmono : ∀ n ω, S n ω ≤ S (n + 1) ω := fun n ω => h.core.Sg_mono hw (hA n) (by push_cast; linarith)
  have hsmono : ∀ ω, Monotone fun n => s n ω := fun ω => monotone_nat_of_le_succ fun n => by
    simp only [hs]
    by_cases hω : ω ∈ G
    · simp only [hω, if_true]; exact cap_mono (h.core.val ω hω) (hSmono n ω)
    · simp only [hω, if_false]; exact_mod_cast n.le_succ
  have hst : ∀ ω, Tendsto (fun n => s n ω) atTop atTop := fun ω => by
    refine tendsto_atTop_mono' atTop (f₁ := fun n => s n ω) (Eventually.of_forall fun n => le_rfl) ?_
    refine tendsto_atTop_atTop_of_monotone (hsmono ω) fun c => ?_
    by_cases hω : ω ∈ G
    · obtain ⟨t, ht⟩ := h.ends.2 ω hω c
      have ht' : c < (X ω).cap t := ht.resolve_right (notMem_empty _)
      obtain ⟨M₀, hM₀⟩ := h.core.exhaust hw ω t
      obtain ⟨n, hn⟩ := exists_nat_ge M₀
      refine ⟨n, ?_⟩
      simp only [hs, hω, if_true]
      exact ht'.le.trans (cap_mono (h.core.val ω hω) (hM₀ _ (hn.trans (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n₀]))))
    · obtain ⟨n, hn⟩ := exists_nat_ge c
      exact ⟨n, by simp only [hs, hω, if_false]; exact hn⟩
  have hσ : IsLocalizingSequence (h.Fc hF) σ P := {
    isStoppingTime := hσst
    mono := ae_of_all _ fun ω n m hnm => WithTop.coe_le_coe.2 (hsmono ω hnm)
    tendsto_top := ae_of_all _ fun ω => by
      rw [WithTop.tendsto_nhds_top_iff _]
      intro c
      filter_upwards [(hst ω).eventually (eventually_gt_atTop c)] with n hn using WithTop.coe_lt_coe.2 hn }
  have hstop : ∀ (Z : ℝ≥0 → Ω → ℝ) n, stoppedProcess Z (σ n) = fun u ω => Z (min u (s n ω)) ω := fun Z n => by
    funext u ω
    simp only [stoppedProcess, hσdef]
    rw [← WithTop.coe_min]; rfl
  set a0 : ℝ := (∑ i, rr w i * xx w i) / 2 with ha0
  have hBc := h.Bc (q := q) hWc hw
  have hBa := h.Ba (q := q) hWc hw hF
  have key : ∀ n u, ∀ ω ∈ G, Bm X q w G Wb (min u (s n ω)) ω =
      cc q * (Al X w Wb (fun _ => 0) ω (min (Rh X G ∅ u ω) (S n ω)) - a0) ∧
      ((X ω).cap (min (Rh X G ∅ u ω) (S n ω))) = min u (s n ω) := fun n u ω hω => by
    have h1 : (X ω).cap (min (Rh X G ∅ u ω) (S n ω)) = min u (s n ω) := by
      simp only [hs, hω, if_true]
      exact N29_4Fin.cap_Rh h.ends hω (h.core.val ω hω) (fun _ hx => absurd hx (notMem_empty _)) u
    refine ⟨?_, h1⟩
    rw [← h1, h.Bm_cap hWc hw hω]
  have mk : ∀ (Z : ℝ≥0 → Ω → ℝ) (f : Ω → ℝ≥0 → ℝ) (n : ℕ), StronglyAdapted (h.Fc hF) Z →
      (∀ ω, Continuous fun u => Z u ω) → Fair P F G (S n) f →
      (∀ u, ∀ ω ∈ G, Z (min u (s n ω)) ω = f ω (min (Rh X G ∅ u ω) (S n ω))) →
      Martingale (stoppedProcess Z (σ n)) (h.Fc hF) P ∧ ∀ ω, IsCadlag (stoppedProcess Z (σ n) · ω) :=
    fun Z f n hZa hZc hf hZf => by
      refine ⟨mart_congr (hf.martT h.core.ae (hSst n) (h.core.Rh_st hF h.ends) (Rh_mono h.ends))
        (hZa.stoppedProcess hZc (hσst n)) fun u => ?_, fun ω => ?_⟩
      · filter_upwards [h.core.ae] with ω hω
        rw [hstop]
        show St G (S n) f (Rh X G ∅ u ω) ω = _
        unfold St
        rw [if_pos hω]
        exact (hZf u ω hω).symm
      · rw [hstop]
        exact Continuous.isCadlag ((hZc ω).comp (continuous_id.min continuous_const))
  have hBloc : IsLocalMartingale (Bm X q w G Wb) (h.Fc hF) P := by
    refine ⟨σ, hσ, fun n => ?_⟩
    rw [stoppedProcess_indicator_eq_of_zero B0]
    refine mk _ (fun ω t => cc q * Al X w Wb (fun _ => 0) ω t + -(cc q * a0)) n hBa hBc
      (((fairA h.core hw hq (hA n)).cmul (cc q)).add h.core.ae (Fair.const h.core.Gt _)) fun u ω hω => ?_
    rw [(key n u ω hω).1]; ring
  have hB2loc : IsLocalMartingale (fun t ω => Bm X q w G Wb t ω ^ 2 - (t : ℝ)) (h.Fc hF) P := by
    refine ⟨σ, hσ, fun n => ?_⟩
    rw [stoppedProcess_indicator_eq_of_zero fun ω => by simp [B0]]
    refine mk _ (fun ω t => (cc q ^ 2 * Al X w Wb (fun _ => 0) ω t ^ 2 - ((X ω).cap t : ℝ)) +
        ((-2 * cc q ^ 2 * a0) * Al X w Wb (fun _ => 0) ω t + cc q ^ 2 * a0 ^ 2)) n
      (fun t => (((hBa t).measurable.pow_const 2).sub_const _).stronglyMeasurable)
      (fun ω => ((hBc ω).pow 2).sub NNReal.continuous_coe)
      ((fairAA h.core hw hq (hA n)).add h.core.ae
        (((fairA h.core hw hq (hA n)).cmul _).add h.core.ae (Fair.const h.core.Gt _))) fun u ω hω => ?_
    rw [(key n u ω hω).1, (key n u ω hω).2]; ring
  have hpre := MathFin.LevyCharacterization.isFilteredPreBrownian_of_localMartingale hBa hBc B0
    hBloc hB2loc
  have hbm := MathFin.LevyCharacterization.isBrownianReal_of_localMartingale hBa hBc B0
    hBloc hB2loc
  exact ⟨hbm, hBa.adapted, fun s t hst => hpre.indep s t hst⟩

end Glob

end IGBlueprint.Lib.N29_4Fin
