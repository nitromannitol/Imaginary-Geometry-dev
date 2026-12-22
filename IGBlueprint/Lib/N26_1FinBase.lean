import IGBlueprint.Lib.N26_1FinRead

/-!
# Node 26.1: one turn in terms of the stopped trace and the label

Let `J` be an exit law with passive separator, `τ` a stop and `L` a label (`Label`). The conditional
mean of the field given the stopped trace `Z` and `L` is `g (Z, L)` for a measurable `g`, and one
turn changes it by `r u`, `u` the plate increment of `Z` (`base`). The conditional expectation of
the density of the tilt is the discrete Gaussian weight (`cond_dens`), and the joint law of `(Z, L)`
is moved by `n` turns with this weight (`turn_measure`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N26_1Fin

open IGBlueprint IGBlueprint.Lib.N22_1Fin LQGMetric LQGMetric.MarkovHarm LQGMetric.MarkovZB

variable {U V : Window} {p : Seed} {m : ℂ → ℝ} {J : Measure (ExitPair U)}

theorem greenGiven_congr {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {h M M' : Ω → Fld U} {A A' : Ω → Set ℂ} (hG : GreenGiven P G h M A)
    (hM : ∀ᵐ x ∂P, M x = M' x) (hA : ∀ᵐ x ∂P, A x = A' x) : GreenGiven P G h M' A' := by
  refine ⟨hG.1.congr hM, fun B hB => ?_, fun φ => (hG.2.2 φ).trans ?_⟩
  · obtain ⟨C, hC, h⟩ := hG.2.1 B hB
    refine ⟨C, hC, ?_⟩
    filter_upwards [h, hM] with x h1 h2
    rw [← h1, mem_preimage, mem_preimage, h2]
  · filter_upwards [hM, hA] with x h1 h2
    rw [h1, h2]

/-- the conditional weight of the tilt -/
def wt (U : Window) (m g : ℂ → ℝ) (t : ℝ) (M : Fld U) (K : Set ℂ) : ℝ :=
  Real.exp (t * plateB m g M - t ^ 2 * capacity U K / 2)

theorem wt_turn (r : ℝ) (n : ℤ) (g : ℂ → ℝ) (M : Fld U) (K : Set ℂ) :
    wt U m g (-(n * r)) M K = discreteGaussian r (plateB m g M) (capacity U K) n := by
  unfold wt discreteGaussian
  congr 1; ring

/-- **The conditional expectation of the density.** -/
theorem cond_dens {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {h M : Ω → Fld U} (hU : properData U m) (hG : GFF P h m) (hGm : G ≤ mΩ)
    {K : Ω → Set ℂ} {g : ℂ → ℝ} (f : zsSub (U : Set ℂ)) (hf : f.1 = g)
    (hK : ∀ᵐ x ∂P, IsClosed (K x) ∧ plateau (K x) U g 1)
    (hM : GreenGiven P G h M fun x => points U \ K x) (t : ℝ) :
    P[fun x => dens m f t (h x) | G] =ᵐ[P] fun x => wt U m g t (M x) (K x) := by
  have hP := hG.1
  subst hf
  have hUz : ZBAdmissible U := hU.1.2
  have hloc := locallyIntegrableOn_of_proper hU
  have hA : Holes P U fun x => points U \ K x := hK.mono fun x hx => ⟨_, hx.1, rfl⟩
  have h1 := greenGiven_exp_real hGm hG.2.1 hUz hA hM (cmTestOn f) (gff_exp hG _) t
  set C : ℝ := Real.exp (-(t * ∫ z, m z * cmTestOn f z) - t ^ 2 * energy (points U) f.1 / 2)
  have e : (fun x => dens m f t (h x)) = C • fun x => Real.exp (t * h x (cmTestOn f)) := by
    funext x
    show Real.exp _ = C * _
    rw [Real.exp_add, mul_comm]
  rw [e]
  refine (condExp_smul C (fun x => Real.exp (t * h x (cmTestOn f))) G).trans ?_
  filter_upwards [h1, hK] with x h2 h3
  rw [Pi.smul_apply, h2, smul_eq_mul, ← Real.exp_add]
  unfold wt
  congr 1
  have h4 : plateB m f.1 (M x) = M x (cmTestOn f) - ∫ z, m z * cmTestOn f z := by
    unfold plateB
    rw [asTest_negLap f]
    show M x (cmTestOn f) - regular U m (cmTestOn f) = _
    rw [N25_2.regular_apply hloc]
  rw [h4, capacity_eq hUz h3.1 h3.2]
  unfold plateQ plateVar
  rw [← coe_cmTestOn f]
  ring

section Base

variable (hU : properData U m) (hV : exitWindow V U) (hq : 0 < p.q)
  (hJ : ExitPrescription p m V J) (hQ : UniqueExit p U m V)
  (hP : ∀ᵐ x ∂J, x.1.passiveTo (x.1.exitTime V))
  {τ : PlaneRay → ℝ} {L : PlaneRay → ℤ} (hL : Label V J τ L)
include hU hV hq hJ hQ hP hL

omit hU hV hq hQ hP in
theorem ae_trace : ∀ᵐ x ∂J, (x.1.prefixTo (τ x.1)).finiteTrace = x.1.trace (τ x.1) := by
  filter_upwards [ae_adm hJ, hL.stop.2] with x h1 h2
  exact finiteTrace_prefix (h1.geometricTo_le h2)

omit hU hq hQ hP in
/-- a plateau near the closure of the window is a plateau near the stopped trace -/
theorem ae_plate {g : ℂ → ℝ} (hg : plateau (closure (points V)) U g 1) :
    ∀ᵐ x ∂J, IsClosed (x.1.prefixTo (τ x.1)).finiteTrace ∧
      plateau (x.1.prefixTo (τ x.1)).finiteTrace U g 1 := by
  filter_upwards [ae_adm hJ, hL.stop.2, ae_trace hJ hL] with x h1 h2 h3
  rw [h3]
  exact ⟨N21_3.isClosed_trace _ _ h1.tendsto h1.continuous_η.continuousOn, plateau_trace h1 hV.1 hg h2⟩

/-- **The conditional mean given the stopped trace and the label.** -/
theorem base : ∃ gM : Curve × ℤ → Fld U, Measurable gM ∧
    GreenGiven J (readSigma J fun x => (x.1.prefixTo (τ x.1), L x.1)) Prod.snd
      (fun x => gM (x.1.prefixTo (τ x.1), L x.1))
      (fun x => points U \ (x.1.prefixTo (τ x.1)).finiteTrace) ∧
    ∀ g, plateau (closure (points V)) U g 1 → ∀ n : ℤ, ∀ᵐ x ∂J,
      gM (x.1.prefixTo (τ x.1), L x.1 + n) = gM (x.1.prefixTo (τ x.1), L x.1) +
        (n * p.r) • plateU U (x.1.prefixTo (τ x.1)).finiteTrace g := by
  have hprob := hJ.1.1
  have hUz : ZBAdmissible U := hU.1.2
  have : StandardBorelSpace (Fld U) := LQGMetric.standardBorelSpace_distOn U
  have : Nonempty (Fld U) := ⟨0⟩
  obtain ⟨M, -, hMG⟩ := hJ.2.2 τ hL.stop
  have htr := ae_trace hJ hL
  have hMG' := hMG
  rw [← readSigma_label hJ hP hL] at hMG'
  obtain ⟨gM, hgM, hMg⟩ := known_factor (P := J)
    (F := fun x : ExitPair U => (x.1.prefixTo (τ x.1), L x.1)) (M := M)
    fun B hB => known_read (hMG'.2.1 B hB)
  refine ⟨gM, hgM, greenGiven_congr hMG' hMg (htr.mono fun x hx => by rw [hx]), fun g hg n => ?_⟩
  set f : zsSub (U : Set ℂ) := ⟨g, zs_plateau hg⟩ with hf
  have hturn : (tilted J p m f n).map (turnPair p f.1 n) = J := turn_identity hU hV hq hJ hQ hg n
  obtain ⟨g₀, -, h1, h2⟩ := green_turn hU hJ f n (σ := τ) (τ := τ)
    ((hL.tau_turn n).mono fun _ h => h.symm) (by rw [hturn]; exact hL.stop.1.1) hMG
  rw [hturn] at h2
  have hu : M =ᵐ[J] fun x => g₀ (τ x.1, x.1.absolute (τ x.1)) :=
    mean_unique hUz (holes_trace (ae_adm hJ) τ) (fun φ => gff_integrable hJ.1 φ) hMG h2
  have pull : ∀ {q : ExitPair U → Prop}, (∀ᵐ x ∂J, q x) → ∀ᵐ x ∂J, q (turnPair p f.1 n x) := by
    intro q h
    rw [← hturn] at h
    exact (ac_tilted f n).ae_le (ae_of_ae_map (measurable_turnPair _ _).aemeasurable h)
  filter_upwards [h1, pull hu, pull hMg, hMg, hL.tau_turn n, hL.lab_turn n, htr]
    with x a1 a2 a3 a4 a5 a6 a7
  have a2' : M (turnPair p f.1 n x) = g₀ (τ (x.1.addIndex n),
    (x.1.addIndex n).absolute (τ (x.1.addIndex n))) := a2
  have a3' : M (turnPair p f.1 n x) =
      gM ((x.1.addIndex n).prefixTo (τ (x.1.addIndex n)), L (x.1.addIndex n)) := a3
  rw [← a1, a3', a5, a6, a4, ← a7] at a2'
  exact a2'

omit hP in
/-- **The joint law of trace and label is moved with the discrete Gaussian weight.** -/
theorem turn_measure {g : ℂ → ℝ} (hg : plateau (closure (points V)) U g 1)
    {M : ExitPair U → Fld U}
    (hM : GreenGiven J (readSigma J fun x => (x.1.prefixTo (τ x.1), L x.1)) Prod.snd M
      fun x => points U \ (x.1.prefixTo (τ x.1)).finiteTrace)
    (n : ℤ) {S : Set (Curve × ℤ)} (hS : MeasurableSet S) :
    J {x | (x.1.prefixTo (τ x.1), L x.1) ∈ S} =
      ∫⁻ x in {x | (x.1.prefixTo (τ x.1), L x.1 + n) ∈ S},
        ENNReal.ofReal (wt U m g (-(n * p.r)) (M x) (x.1.prefixTo (τ x.1)).finiteTrace) ∂J := by
  have hprob := hJ.1.1
  set f : zsSub (U : Set ℂ) := ⟨g, zs_plateau hg⟩ with hf
  set F : ExitPair U → Curve × ℤ := fun x => (x.1.prefixTo (τ x.1), L x.1) with hF
  have hFm : AEMeasurable F J := aemeasurable_pair hJ hL
  have hturn : (tilted J p m f n).map (turnPair p f.1 n) = J := turn_identity hU hV hq hJ hQ hg n
  -- a set of the σ-algebra
  set S' : Set (Curve × ℤ) := (fun z => (z.1, z.2 + n)) ⁻¹' S
  have hS' : MeasurableSet S' :=
    (measurable_fst.prodMk ((measurable_of_countable fun j : ℤ => j + n).comp measurable_snd)) hS
  set A : Set (ExitPair U) := hFm.mk F ⁻¹' S'
  have hA : MeasurableSet A := hFm.measurable_mk hS'
  have hAF : A =ᵐ[J] {x | F x ∈ S'} := by
    filter_upwards [hFm.ae_eq_mk] with x hx
    show (hFm.mk F x ∈ S') = (F x ∈ S')
    rw [hx]
  have hAG : MeasurableSet[readSigma J F] A :=
    mem_readSigma.2 ⟨hA, S', hS', hAF.mem_iff⟩
  have h1 : J {x | F x ∈ S} = tilted J p m f n A := by
    have hnull : NullMeasurableSet {x | F x ∈ S} ((tilted J p m f n).map (turnPair p f.1 n)) := by
      rw [hturn]; exact hFm.nullMeasurableSet_preimage hS
    conv_lhs => rw [← hturn]
    rw [Measure.map_apply₀ (measurable_turnPair _ _).aemeasurable hnull]
    refine measure_congr ((tilted_ac f n).ae_le ?_)
    filter_upwards [hAF.mem_iff, hL.tau_turn n, hL.lab_turn n] with x a1 a2 a3
    refine propext (Iff.trans ?_ a1.symm)
    show ((x.1.addIndex n).prefixTo (τ (x.1.addIndex n)), L (x.1.addIndex n)) ∈ S ↔ _
    rw [a2, a3]; rfl
  have hdi : Integrable (fun x : ExitPair U => dens m f (-(n * p.r)) x.2) J := by
    have : (fun x : ExitPair U => dens m f (-(n * p.r)) x.2) = fun x =>
        Real.exp (-(n * p.r) * x.2 (cmTestOn f)) * Real.exp (-(-(n * p.r) *
          ∫ z, m z * cmTestOn f z) - (-(n * p.r)) ^ 2 * energy (points U) f.1 / 2) := by
      funext ω; exact Real.exp_add _ _
    rw [this]; exact (gff_exp hJ.1 _ _).mul_const _
  have hle := N21_3.readSigma_le J F
  have hc := cond_dens hU hJ.1 hle f rfl (ae_plate hV hJ hL hg) hM (-(n * p.r))
  show J {x | F x ∈ S} = _
  rw [h1]
  unfold tilted
  rw [withDensity_apply _ hA, ← ofReal_integral_eq_lintegral_ofReal hdi.integrableOn
    (ae_of_all _ fun _ => (Real.exp_pos _).le), ← setIntegral_condExp hle hdi hAG]
  have h2 : ∫ x in A, (J[fun x : ExitPair U => dens m f (-(n * p.r)) x.2 | readSigma J F]) x ∂J =
      ∫ x in A, wt U m g (-(n * p.r)) (M x) (x.1.prefixTo (τ x.1)).finiteTrace ∂J :=
    integral_congr_ae (ae_restrict_of_ae hc)
  have h3 : Integrable (fun x => wt U m g (-(n * p.r)) (M x)
      (x.1.prefixTo (τ x.1)).finiteTrace) J := integrable_condExp.congr hc
  rw [h2, ofReal_integral_eq_lintegral_ofReal h3.integrableOn
    (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  exact setLIntegral_congr hAF

end Base

end IGBlueprint.Lib.N26_1Fin
