import IGBlueprint.Lib.N4_5ZM
import IGBlueprint.Lib.N2_1
import IGBlueprint.Lib.N2_3Stage
import IGBlueprint.Lib.N2_6Core
import IGBlueprint.Lib.N2_8Transfer
import IGBlueprint.Lib.N2_8Four

/-!
# Node 4.5: the conditional mean at a stop of the driving filtration

At a stop `τ < ζ` of the driving filtration, the conditional mean of the field tested against `Φ`
is the tested stage mean `∫ 𝔥_τ Φ` on the event where the support of `Φ` avoids the hull at `τ`
(`condExp_stop`). No protected stop is needed: the optional hull clause of the coupling (IG I,
Theorem 1.1) gives the conditional characteristic value of `h(tΦ)` with mean `t ∫ 𝔥_τ Φ`, node 2.2
gives it with mean `t M_τ(Φ)`, and Gaussian characteristic values at all rational `t` determine
the mean (`eq_of_char`).
-/

set_option autoImplicit false

open Filter Topology MeasureTheory Set ProbabilityTheory Complex
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N4_5ZN

open IGBlueprint

/-- **Gaussian characteristic values at every rational multiple determine the mean.** -/
theorem eq_of_char {a c : ℝ} {v E : ℚ → ℝ}
    (h : ∀ t : ℚ, Complex.exp (Complex.I * (((t : ℝ) * a : ℝ) : ℂ) - ((v t : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (((t : ℝ) * c : ℝ) : ℂ) - ((E t : ℝ) : ℂ))) : a = c := by
  have hsin : ∀ t : ℚ, Real.sin ((t : ℝ) * a - (t : ℝ) * c) = 0 := by
    intro t
    have e := h t
    have hre := congrArg Complex.re e
    have him := congrArg Complex.im e
    simp only [Complex.exp_re, Complex.exp_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im] at hre him
    ring_nf at hre him
    have hA : 0 < Real.exp (-v t) := Real.exp_pos _
    have hC : 0 < Real.exp (-E t) := Real.exp_pos _
    have hp : 0 < Real.exp (-v t) * Real.exp (-E t) := mul_pos hA hC
    have key : Real.exp (-v t) * Real.exp (-E t) *
        Real.sin ((t : ℝ) * a - (t : ℝ) * c) = 0 := by
      rw [Real.sin_sub]
      linear_combination (Real.exp (-E t) * Real.cos ((t : ℝ) * c)) * him -
        (Real.exp (-E t) * Real.sin ((t : ℝ) * c)) * hre
    rcases mul_eq_zero.1 key with h0 | h0
    · exact absurd h0 hp.ne'
    · exact h0
  by_contra hne
  have hd : a - c ≠ 0 := sub_ne_zero.2 hne
  obtain ⟨t, ht1, ht3⟩ : ∃ t : ℚ, 1 < (t : ℝ) * (a - c) ∧ (t : ℝ) * (a - c) < 3 := by
    rcases hd.lt_or_gt with hneg | hpos
    · have h31 : 3 / (a - c) < 1 / (a - c) := by
        have : 3 / (a - c) - 1 / (a - c) < 0 := by
          rw [← sub_div]
          exact div_neg_of_pos_of_neg (by norm_num) hneg
        linarith
      obtain ⟨t, h1, h2⟩ := exists_rat_btwn h31
      refine ⟨t, ?_, ?_⟩
      · have := mul_lt_mul_of_neg_right h2 hneg
        rwa [div_mul_cancel₀ _ hd] at this
      · have := mul_lt_mul_of_neg_right h1 hneg
        rwa [div_mul_cancel₀ _ hd] at this
    · obtain ⟨t, h1, h2⟩ := exists_rat_btwn (show 1 / (a - c) < 3 / (a - c) from
        div_lt_div_of_pos_right (by norm_num) hpos)
      refine ⟨t, ?_, ?_⟩
      · have := mul_lt_mul_of_pos_right h1 hpos
        rwa [div_mul_cancel₀ _ hd] at this
      · have := mul_lt_mul_of_pos_right h2 hpos
        rwa [div_mul_cancel₀ _ hd] at this
  have hpos : 0 < Real.sin ((t : ℝ) * (a - c)) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_gt_three])
  have h0 := hsin t
  rw [← mul_sub] at h0
  linarith

section Stop

open IGBlueprint.Lib.N4_5L IGBlueprint.Lib.N2_2Integrand

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {w : Word} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}

/-- **The conditional mean at a stop of the driving filtration is the tested stage mean**, where
the support of the test avoids the hull at the stop. -/
theorem condExp_stop (hC : SignedCoupling q w P F X B h) (hq : 0 < q) (hw : w.ordered)
    (r : RecordedDrive w X) {τ : Ω → ℝ≥0∞} (hτ : IsStoppingTime (driveInfo P w X r) τ)
    (hτζ : ∀ᵐ ω ∂P, τ ω < (X ω).life) (Φ : HTest) :
    ∀ᵐ ω ∂P, Disjoint (tsupport Φ)
        (QuantumZipper.fwdHull (fun s : ℝ => (X ω).W s.toNNReal) ((τ ω).toNNReal : ℝ)) →
      P[fun ω => h ω Φ | hτ.measurableSpace] ω =
        ∫ z, IGBlueprint.Lib.N4_5W.stageMean q w (X ω) (τ ω).toNNReal z * Φ z := by
  have : IsProbabilityMeasure P := hC.1
  obtain ⟨M, hM, -, hcf⟩ := exists_master hC hq hw r hτ hτζ
  have hc : ∀ φ : HTest, P[fun ω => cexp (I * (h ω φ : ℂ)) | hτ.measurableSpace] =ᵐ[P]
      fun ω => charGaussian (M ω φ) (greenCov (offAt (X ω) (τ ω)) φ φ) := fun φ => by
    filter_upwards [hcf φ, vcov_eq_greenCov hC hτζ φ φ] with ω h1 h2
    rw [h1, h2]
    rfl
  obtain ⟨-, -, -, hX', hfr⟩ := hC.2.1
  have key : ∀ t : ℚ, ∀ᵐ ω ∂P, Disjoint (tsupport ((t : ℝ) • Φ))
        (QuantumZipper.fwdHull (fun s : ℝ => (X ω).W s.toNNReal) ((τ ω).toNNReal : ℝ)) →
      P[fun ω => cexp (I * (h ω ((t : ℝ) • Φ) : ℂ)) | hτ.measurableSpace] ω =
        cexp (I * ((∫ z, InteractingSLE.couplingMean q (fun s : ℝ => (X ω).W s.toNNReal)
            ((τ ω).toNNReal : ℝ) (uExt q w X ω (τ ω).toNNReal) z * ((t : ℝ) • Φ) z : ℝ) : ℂ) -
          (((1 / 2 : ℝ) * InteractingSLE.loewnerGreenEnergy (fun s : ℝ => (X ω).W s.toNNReal)
            ((τ ω).toNNReal : ℝ) ((t : ℝ) • Φ) : ℝ) : ℂ)) := fun t =>
    (hfr τ hτ hτζ).2 (fun ω => uExt q w X ω (τ ω).toNNReal)
      (fun ω => uExt_spec q w X ω (τ ω).toNNReal) ((t : ℝ) • Φ)
  filter_upwards [IGBlueprint.Lib.N4_5T.condExp_master hC hτ hτζ hM hc Φ, ae_all_iff.2 key,
    ae_all_iff.2 fun t : ℚ => hc ((t : ℝ) • Φ)] with ω h1 h2 h3 hdis
  rw [h1]
  refine eq_of_char (v := fun t : ℚ => greenCov (offAt (X ω) (τ ω)) ((t : ℝ) • Φ) ((t : ℝ) • Φ) / 2)
    (E := fun t : ℚ => (1 / 2 : ℝ) * InteractingSLE.loewnerGreenEnergy
      (fun s : ℝ => (X ω).W s.toNNReal) ((τ ω).toNNReal : ℝ) ((t : ℝ) • Φ)) fun t => ?_
  have hd : Disjoint (tsupport ((t : ℝ) • Φ))
      (QuantumZipper.fwdHull (fun s : ℝ => (X ω).W s.toNNReal) ((τ ω).toNNReal : ℝ)) :=
    hdis.mono_left (tsupport_smul_subset_right (fun _ => (t : ℝ)) Φ)
  have e := (h3 t).symm.trans (h2 t hd)
  rw [charGaussian, map_smul, smul_eq_mul] at e
  have hint : (∫ z, InteractingSLE.couplingMean q (fun s : ℝ => (X ω).W s.toNNReal)
      ((τ ω).toNNReal : ℝ) (uExt q w X ω (τ ω).toNNReal) z * ((t : ℝ) • Φ) z) =
      (t : ℝ) * ∫ z, IGBlueprint.Lib.N4_5W.stageMean q w (X ω) (τ ω).toNNReal z * Φ z := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show _ * ((t : ℝ) • (Φ : ℂ → ℝ)) z = _
    rw [Pi.smul_apply, smul_eq_mul]
    show _ = (t : ℝ) * (IGBlueprint.Lib.N4_5W.stageMean q w (X ω) (τ ω).toNNReal z * Φ z)
    rw [show IGBlueprint.Lib.N4_5W.stageMean q w (X ω) (τ ω).toNNReal z =
      InteractingSLE.couplingMean q (fun s : ℝ => (X ω).W s.toNNReal) ((τ ω).toNNReal : ℝ)
        (uExt q w X ω (τ ω).toNNReal) z from rfl]
    ring
  rw [hint] at e
  convert e using 3
  push_cast
  ring

/-- **The law of the stage of a coupling is the stage law.** -/
theorem map_stageLaw (hk : 0 < q) (hw : w.ordered) (hC : SignedCoupling q w P F X B h)
    (hXm : Measurable X) (hfg : ∀ᵐ ω ∂P, (X ω).toDrive.frozen w ∧ (X ω).generated) :
    P.map X = stageLaw q w := by
  have hR : Runs q w P X := ⟨hXm, ⟨F, B, hC.1, hC.2.1.1⟩, hfg⟩
  exact IGBlueprint.Lib.N2_3.isStageLaw_unique hk hw ⟨⟨Ω, mΩ, P⟩, X, hR, hXm.aemeasurable, rfl⟩
    (IGBlueprint.Lib.N2_6.isStageLaw_stageLaw hk hw)

open IGBlueprint.Lib.N2_8 in
/-- **The mean at the end in a pocket closed at the lifetime.** Along an announcing sequence, the
conditional mean of the field given the end, tested against `Φ` in an eligible pocket closed at the
lifetime, is the pairing with any mean that has the point mean of the pocket. -/
theorem mean_end_late {k : ℝ} (hk : ordinary k) (hw : w.ready) (hC : SignedCoupling k w P F X B h)
    (hXm : Measurable X) (hfg : ∀ᵐ ω ∂P, (X ω).toDrive.frozen w ∧ (X ω).generated)
    (r : RecordedDrive w X) {S : ℕ → Ω → ℝ≥0∞} (hS : ∀ n, IsStoppingTime (driveInfo P w X r) (S n))
    (hmono : ∀ n, S n ≤ S (n + 1)) (hSl : ∀ n, ∀ᵐ ω ∂P, S n ω < (X ω).life)
    (hSt : ∀ᵐ ω ∂P, Tendsto (fun n => S n ω) atTop (𝓝 (X ω).life)) (Φ : HTest) :
    ∀ᵐ ω ∂P, ∀ p : Pocket, p.eligible w (X ω).path → tsupport Φ ⊆ points p.dom →
      IGBlueprint.Lib.N4_5ZE.closeTime (X ω) p = (X ω).life → ∀ m : ℂ → ℝ,
      IGBlueprint.Lib.N4_5J.PointMean k w p m →
      P[fun ω => h ω Φ | ⨆ n, (hS n).measurableSpace] ω = ∫ z, m z * Φ z := by
  have : IsProbabilityMeasure P := hC.1
  have hlaw := map_stageLaw hk.1 hw.1 hC hXm hfg
  have hfr : ∀ᵐ ω ∂P, (X ω).generated → (X ω).toDrive.frozen w → SimpleStage (X ω) →
      (X ω).W 0 = 0 → (X ω).toDrive.transports w → ∀ p : Pocket, p.eligible w (X ω).path →
      IGBlueprint.Lib.N4_5ZL.Frozen k w (X ω) p := by
    have h1 := IGBlueprint.Lib.N4_5ZL.ae_frozen k w hk.1
    rw [← hlaw] at h1
    exact ae_of_ae_map hXm.aemeasurable h1
  have hsimple : ∀ᵐ ω ∂P, SimpleStage (X ω) := by
    have h1 := IGBlueprint.Lib.N2_8Four.n2_8_of_transfer k w hk hw
      (IGBlueprint.Lib.N2_8Transfer.simpleTransfer hk hw)
    rw [← hlaw] at h1
    exact ae_of_ae_map hXm.aemeasurable h1
  have hW0 : ∀ᵐ ω ∂P, (X ω).W 0 = 0 := by
    filter_upwards [hC.2.1.1.2.2.2.2] with ω hω using hω.1
  have htr := IGBlueprint.Lib.N2_1.ae_reciprocal_transports (X := Stage.toDrive ∘ X)
    (F := F) (B := B) ⟨hC.1, hC.2.1.1⟩
  have hL := tendsto_ae_condExp (μ := P) (ℱ := IGBlueprint.Lib.N4_5L.stopFilt hS hmono)
    (fun ω => h ω Φ)
  have hst := fun n => condExp_stop hC hk.1 hw.1 r (hS n) (hSl n) Φ
  filter_upwards [hfr, hsimple, hW0, htr, hfg, hL, ae_all_iff.2 hst, ae_all_iff.2 hSl, hSt]
    with ω hF hs hW0 htr hfg hL hst hSl hSt
  intro p hp hΦ hσ m hm
  have hFr := hF hfg.2 hfg.1 hs hW0 htr.2 p hp
  have hcW := IGBlueprint.Lib.N4_5W.continuous_W_of_frozen hfg.1
  have hT := IGBlueprint.Lib.N4_5ZM.tendsto_pair_frozen k w hcW hW0 hp.1 hFr hm Φ hΦ
  have hlt : ∀ n, S n ω < IGBlueprint.Lib.N4_5ZE.closeTime (X ω) p := fun n => hσ ▸ hSl n
  have hne : ∀ n, S n ω ≠ ⊤ := fun n => ne_top_of_lt (hlt n)
  have hseq : Tendsto (fun n => (S n ω).toNNReal) atTop
      (Filter.comap (fun s : ℝ≥0 => (s : ℝ≥0∞))
        (𝓝[<] IGBlueprint.Lib.N4_5ZE.closeTime (X ω) p)) := by
    rw [tendsto_comap_iff]
    have e : ((fun s : ℝ≥0 => (s : ℝ≥0∞)) ∘ fun n => (S n ω).toNNReal) = fun n => S n ω :=
      funext fun n => ENNReal.coe_toNNReal (hne n)
    rw [e]
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hlt⟩
    rw [hσ]
    exact hSt
  have e1 : Tendsto (fun n => P[fun ω => h ω Φ | (hS n).measurableSpace] ω) atTop
      (𝓝 (∫ z, m z * Φ z)) := by
    refine (hT.comp hseq).congr fun n => ?_
    have hd := (IGBlueprint.Lib.N4_5ZM.disjoint_hull hp.1 hFr
      (show (((S n ω).toNNReal : ℝ≥0) : ℝ≥0∞) < _ by
        rw [ENNReal.coe_toNNReal (hne n)]; exact hlt n)).mono_left hΦ
    exact (hst n hd).symm
  exact tendsto_nhds_unique hL e1

end Stop

end IGBlueprint.Lib.N4_5ZN
