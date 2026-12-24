import IGBlueprint.S22
import IGBlueprint.Lib.N26_1FinShift
import IGBlueprint.Lib.N29_8PropLaw
import IGBlueprint.Lib.N29_12FinGrid
import IGBlueprint.Lib.PrintedP5LineDefs
import IGBlueprint.Lib.N25_6FinLate

/-!
# Turning the start angle by a multiple of the field period

Adding `m` turns to the driver of every line and `m r` to the field is a bijection of the
pairs. It carries the exit prescription for the data `μ` to the one for `μ + m r`, so by
uniqueness it carries the maximal law to the maximal law. Hence the lines with the angle
`θ + m r / σ` are the lines with the angle `θ` with `m` turns added.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedP8d

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N26_1Fin
  LQGMetric LQGMetric.MarkovHarm LQGMetric.MarkovZB

variable {U V : Window} {p : Seed} {μ : ℂ → ℝ}

/-- `m` turns for the driver and the constant `d` for the field -/
def deckPair (m : ℤ) (d : ℝ) (x : ExitPair U) : ExitPair U := (x.1.addIndex m, shift x.2 d)

theorem measurable_shift (d : ℝ) : Measurable fun h : Fld U => shift h d :=
  N25_2.measurable_add_fld _

theorem measurable_deckPair (m : ℤ) (d : ℝ) : Measurable (deckPair (U := U) m d) :=
  ((measurable_addIndex m).comp measurable_fst).prodMk
    ((measurable_shift d).comp measurable_snd)

theorem shift_eq_add (h : Fld U) (d : ℝ) : shift h d = h + regular U fun _ => d := rfl

theorem shift_back (h : Fld U) (d : ℝ) : shift (shift h d) (-d) = h := by
  refine N25_2.fld_ext fun φ => ?_
  rw [N25_2Pin.shift_apply, N25_2Pin.shift_apply]
  ring

theorem deckPair_back (m : ℤ) (d : ℝ) (x : ExitPair U) :
    deckPair (-m) (-d) (deckPair m d x) = x :=
  Prod.ext (addIndex_neg_cancel x.1 m) (shift_back x.2 d)

theorem deckPair_forth (m : ℤ) (d : ℝ) (x : ExitPair U) :
    deckPair m d (deckPair (-m) (-d) x) = x := by
  have h := deckPair_back (U := U) (-m) (-d) x
  rwa [neg_neg, neg_neg] at h

/-! ## The grounded field -/

/-- A grounded field gains the constant which the data gain, `m r`, together with the line. -/
theorem grounded_deck (hq : 0 < p.q)
    (hμ : Harmonic (points U) μ) {e : PlaneRay} {s : ℝ} (hK : IsClosed (e.trace s)) {M : Fld U}
    (hM : e.grounded p μ s M) (m : ℤ) :
    (e.addIndex m).grounded p (fun w => μ w + m * p.r) s (shift M (m * p.r)) := by
  have ho : IsOpen (e.outside s) := hK.isOpen_compl
  refine ⟨hasBanks_addIndex e m p hq hM.1 ho, fun ψ hψ φ hφ => ?_⟩
  change plateau (e.trace s) U ψ 1 at hψ
  change tsupport φ ⊆ points U \ e.trace s at hφ
  have h1 := hM.2 ψ hψ φ hφ
  have hmean : ∀ z ∈ e.outside s, (e.addIndex m).mean p s z = e.mean p s z + m * p.r :=
    fun z hz => mean_addIndex e m p hq hM.1 hz
  have hsrc : (e.addIndex m).sourceTerm p s (fun w => μ w + m * p.r) ψ =
      e.sourceTerm p s μ ψ := by
    funext z
    unfold PlaneRay.sourceTerm
    change (e.outside s).indicator _ z = _
    by_cases hz : z ∈ e.outside s
    · rw [indicator_of_mem hz, indicator_of_mem hz]
      have h4 : ψ * ((e.addIndex m).mean p s - fun w => μ w + m * p.r) =ᶠ[𝓝 z]
          ψ * (e.mean p s - μ) := by
        filter_upwards [ho.mem_nhds hz] with w hw
        show ψ w * ((e.addIndex m).mean p s w - (μ w + m * p.r)) = ψ w * (e.mean p s w - μ w)
        rw [hmean w hw]; ring
      rw [negLap_congr h4]
    · rw [indicator_of_notMem hz, indicator_of_notMem hz]
  rw [N25_2Pin.shift_apply, h1, hsrc]
  change _ = against ((fun w => μ w + m * p.r) +
    ψ * ((e.addIndex m).mean p s - fun w => μ w + m * p.r)) φ +
    greenCov (points U \ e.trace s) (e.sourceTerm p s μ ψ) φ
  have h7 : against ((fun w => μ w + m * p.r) +
        ψ * ((e.addIndex m).mean p s - fun w => μ w + m * p.r)) φ =
      against (μ + ψ * (e.mean p s - μ)) φ + (m * p.r) * mass φ := by
    have i1 : Integrable fun z => (μ + ψ * (e.mean p s - μ)) z * φ z :=
      integrable_mul_test φ fun z hz =>
        (HarmonicAt.analyticAt (hμ z (hφ hz).1)).continuousAt.add
          (contDiffAt_prod hμ hM.1.1 hψ (hφ hz).2).continuousAt
    have i2 : Integrable fun z => φ z :=
      φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
    unfold against mass
    rw [← integral_const_mul, ← integral_add i1 (i2.const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ tsupport φ
    · show (μ z + m * p.r + ψ z * ((e.addIndex m).mean p s z - (μ z + m * p.r))) * φ z =
        (μ z + ψ z * (e.mean p s z - μ z)) * φ z + m * p.r * φ z
      rw [hmean z (hφ hz).2]
      ring
    · simp only [image_eq_zero_of_notMem_tsupport hz, mul_zero, add_zero]
  rw [h7]
  ring

/-! ## The exit prescription -/

theorem gff_deck (hU : properData U μ) {J : Measure (ExitPair U)} (hG : GFF J Prod.snd μ)
    (m : ℤ) (d : ℝ) : GFF (J.map (deckPair m d)) Prod.snd fun w => μ w + d := by
  have hP := hG.1
  have hloc := locallyIntegrableOn_of_proper hU
  have hloc' := locallyIntegrableOn_of_proper (Lib.N29_8Prop.properData_add hU d)
  have hsm : Measurable fun x : ExitPair U => shift x.2 d :=
    (measurable_shift d).comp measurable_snd
  have h1 : GFF J (fun x => shift x.2 d) fun w => μ w + d := by
    refine ⟨hP, hsm, ?_⟩
    have e : (fun (φ : Test U) (x : ExitPair U) => shift x.2 d φ - ∫ z, (μ z + d) * φ z) =
        fun φ x => x.2 φ - ∫ z, μ z * φ z := by
      funext φ x
      have i1 : Integrable fun z => μ z * φ z :=
        integrable_mul_test φ fun z hz =>
          (HarmonicAt.analyticAt (hU.2.2.2.2 z (φ.tsupport_subset hz))).continuousAt
      have i2 : Integrable fun z => φ z :=
        φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
      have e2 : ∫ z, (μ z + d) * φ z = (∫ z, μ z * φ z) + d * ∫ z, φ z := by
        rw [← integral_const_mul, ← integral_add i1 (i2.const_mul _)]
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        show (μ z + d) * φ z = μ z * φ z + d * φ z
        ring
      rw [N25_2Pin.shift_apply, e2]
      unfold mass
      ring
    rw [e]
    exact hG.2.2
  have hJp : IsProbabilityMeasure (J.map (deckPair m d)) :=
    ⟨by rw [Measure.map_apply (measurable_deckPair m d) MeasurableSet.univ, preimage_univ]
        exact measure_univ⟩
  refine gff_map hloc' h1 hJp measurable_snd ?_
  rw [Measure.map_map measurable_snd (measurable_deckPair m d)]
  rfl

/-- **The exit prescription moves with the data.** -/
theorem prescription_deck (hU : properData U μ) (hq : 0 < p.q) {J : Measure (ExitPair U)}
    (hJ : ExitPrescription p μ V J) (m : ℤ) :
    ExitPrescription p (fun w => μ w + m * p.r) V (J.map (deckPair m (m * p.r))) := by
  have hadm := ae_adm hJ
  have hgood := ae_good hJ
  have hP : IsProbabilityMeasure J := hJ.1.1
  set T := deckPair (U := U) m (m * p.r) with hT
  have hTm : Measurable T := measurable_deckPair _ _
  have hg' : ∀ᵐ y ∂J.map T, y.1 ∈ Good :=
    (ae_map_iff hTm.aemeasurable (measurable_fst measurableSet_good)).2
      (hgood.mono fun x hx => good_addIndex hx m)
  have hback : ∀ {q : ExitPair U → Prop}, (∀ᵐ x ∂J, q (T x)) → ∀ᵐ y ∂J.map T, q y :=
    fun h => ae_map_of_ae' hTm (stdAe_pair hgood) (stdAe_pair hg') h
  refine ⟨gff_deck hU hJ.1 m _, hback (q := fun y => Adm p V y.1)
    (hadm.mono fun x hx => adm_addIndex hx m), fun τ hτ => ?_⟩
  obtain ⟨⟨hm, hk⟩, hle⟩ := hτ
  set σ : PlaneRay → ℝ := fun e => τ (e.addIndex m) with hσ
  have hfst : (J.map T).map Prod.fst = (J.map Prod.fst).map fun e => e.addIndex m := by
    rw [Measure.map_map measurable_fst hTm,
      Measure.map_map (measurable_addIndex m) measurable_fst]
    rfl
  have hle' : ∀ᵐ x ∂J, σ x.1 ≤ x.1.exitTime V := ae_of_ae_map hTm.aemeasurable hle
  have hstop : exitStop V J σ := by
    refine ⟨⟨?_, fun t => ?_⟩, hle'⟩
    · have h1 := hm
      rw [hfst] at h1
      exact h1.comp_measurable (measurable_addIndex m)
    · obtain ⟨C, hC, h⟩ := known_iff.1 (hk t)
      rw [hfst] at h
      refine known_iff.2 ⟨(fun e : PlaneRay => e.addIndex m) ⁻¹' C, measurable_addIndex m hC, ?_⟩
      exact ae_of_ae_map (measurable_addIndex m).aemeasurable h
  obtain ⟨M, hMg, hMG⟩ := hJ.2.2 σ hstop
  have h2 := greenGiven_add_const (regular U fun _ => m * p.r) hMG
  have hsig : readSigma J (fun x : ExitPair U => (σ x.1, x.1.absolute (σ x.1))) =
      readSigma J fun x : ExitPair U => (τ (T x).1, (T x).1.absolute (τ (T x).1)) := by
    refine le_antisymm
      (readSigma_mono (f := fun z : ℝ × PlaneRay => (z.1, z.2.addIndex (-m)))
        (measurable_fst.prodMk ((measurable_addIndex (-m)).comp measurable_snd))
        (ae_of_all _ fun x => ?_))
      (readSigma_mono (f := fun z : ℝ × PlaneRay => (z.1, z.2.addIndex m))
        (measurable_fst.prodMk ((measurable_addIndex m).comp measurable_snd))
        (ae_of_all _ fun x => rfl))
    show (σ x.1, ((x.1.absolute (σ x.1)).addIndex m).addIndex (-m)) = _
    rw [addIndex_neg_cancel]
  rw [hsig] at h2
  obtain ⟨g₀, hg₀, hgM, hgG⟩ := greenGiven_map (P := J) (f := T) hTm (stdAe_pair hgood)
    (stdAe_pair hg') (F' := fun y : ExitPair U => (τ y.1, y.1.absolute (τ y.1)))
    (aemeasurable_record hg' hm) (ae_of_all _ fun x => rfl) (h' := Prod.snd) measurable_snd
    (fun x => rfl) (A' := fun y => points U \ y.1.trace (τ y.1)) (ae_of_all _ fun x => rfl) h2
  refine ⟨fun y => g₀ (τ y.1, y.1.absolute (τ y.1)), ?_, hgG⟩
  refine hback (q := fun y => y.1.grounded p (fun w => μ w + m * p.r) (τ y.1)
    (g₀ (τ y.1, y.1.absolute (τ y.1)))) ?_
  filter_upwards [hMg, hgM, hadm] with x h1 h3 h4
  show (x.1.addIndex m).grounded p (fun w => μ w + m * p.r) (τ (x.1.addIndex m))
    (g₀ (τ (x.1.addIndex m), (x.1.addIndex m).absolute (τ (x.1.addIndex m))))
  have e : g₀ (τ (x.1.addIndex m), (x.1.addIndex m).absolute (τ (x.1.addIndex m))) =
      shift (M x) (m * p.r) := h3.symm
  rw [e]
  exact grounded_deck hq hU.2.2.2.2
    (IGBlueprint.Lib.N21_3.isClosed_trace _ _ h4.tendsto h4.continuous_η.continuousOn) h1 m

/-! ## The maximal law -/

theorem data_back (μ : ℂ → ℝ) (m : ℤ) (r : ℝ) :
    (fun w => (μ w + m * r) + ((-m : ℤ) : ℝ) * r) = μ := by
  funext w
  push_cast
  ring

/-- The exit law for the new data is the image of the old one. -/
theorem exitJoint_deck (hp : p.good) (hq : 0 < p.q) (hU : properData U μ)
    (hV : exitWindow V U) (m : ℤ) :
    exitJoint p (fun w => μ w + m * p.r) V U =
      (exitJoint p μ V U).map (deckPair m (m * p.r)) := by
  have hU' := Lib.N29_8Prop.properData_add hU (m * p.r)
  have h1 := ((n22_1 p U μ hp hU).1 V hV).1
  have h2 := ((n22_1 p U _ hp hU').1 V hV).1
  have e1 : ExitPrescription p μ V (exitJoint p μ V U) := Classical.epsilon_spec h1.exists
  have e2 : ExitPrescription p (fun w => μ w + m * p.r) V
      (exitJoint p (fun w => μ w + m * p.r) V U) := Classical.epsilon_spec h2.exists
  exact h2.unique e2 (prescription_deck hU hq e1 m)

theorem consistent_deck {V : ℕ → Window} {e : ℕ → PlaneRay} (h : Ray.consistent V e) (m : ℤ) :
    Ray.consistent V fun i => (e i).addIndex m := fun i => by
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h i
  refine ⟨⟨h1, h2, ?_⟩, ?_⟩
  · exact congrArg (fun e : PlaneRay => e.addIndex m) h3
  · exact congrArg (fun e : PlaneRay => e.addIndex m) h4

/-- `m` turns for every piece of a line and `m r` for the field -/
def deckMax (p : Seed) (m : ℤ) : MaxPair U ≃ᵐ MaxPair U where
  toFun x := (x.1.addIndex m, shift x.2 (m * p.r))
  invFun x := (x.1.addIndex (-m), shift x.2 (-(m * p.r)))
  left_inv x := Prod.ext
    (funext fun n => addIndex_neg_cancel (x.1 n) m) (shift_back x.2 _)
  right_inv x := by
    refine Prod.ext (funext fun n => ?_) ?_
    · have h := addIndex_neg_cancel (x.1 n) (-m)
      rwa [neg_neg] at h
    · have h := shift_back (U := U) x.2 (-(m * p.r))
      rwa [neg_neg] at h
  measurable_toFun :=
    (measurable_pi_iff.2 fun n =>
      (measurable_addIndex m).comp ((measurable_pi_apply n).comp measurable_fst)).prodMk
      ((measurable_shift _).comp measurable_snd)
  measurable_invFun :=
    (measurable_pi_iff.2 fun n =>
      (measurable_addIndex (-m)).comp ((measurable_pi_apply n).comp measurable_fst)).prodMk
      ((measurable_shift _).comp measurable_snd)

theorem maximal_deck (hp : p.good) (hq : 0 < p.q) (hU : properData U μ) (m : ℤ) :
    maximal p U (fun w => μ w + m * p.r) = (maximal p U μ).map (deckMax p m) := by
  have hU' := Lib.N29_8Prop.properData_add hU (m * p.r)
  have n1 := n22_1 p U μ hp hU
  have n2 := n22_1 p U _ hp hU'
  have hex : Exhausts U (exhauster U) := Classical.epsilon_spec n1.2.1
  have h1 := n1.2.2.1 _ hex
  have h2 := n2.2.2.1 _ hex
  have e1 : Maximal p U μ (exhauster U) (maximal p U μ) := Classical.epsilon_spec h1.exists
  have e2 : Maximal p U (fun w => μ w + m * p.r) (exhauster U)
      (maximal p U fun w => μ w + m * p.r) := Classical.epsilon_spec h2.exists
  refine h2.unique e2 ⟨?_, ?_, fun i => ?_⟩
  · have := e1.1
    exact ⟨by rw [(deckMax p m).map_apply, preimage_univ]; exact measure_univ⟩
  · exact (deckMax (U := U) p m).measurableEmbedding.ae_map_iff.2
      (e1.2.1.mono fun x hx => consistent_deck hx m)
  · have hL := e1.2.2 i
    have hV : exitWindow (exhauster U i) U := (hex.1 i).1
    have hf : Measurable fun x : MaxPair U => (x.1 i, x.2) :=
      ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd
    have hf' : Measurable fun x : MaxPair U => ((deckMax p m x).1 i, (deckMax p m x).2) :=
      hf.comp (deckMax (U := U) p m).measurable
    refine ⟨hf.aemeasurable, ?_⟩
    rw [Measure.map_map hf (deckMax p m).measurable, exitJoint_deck hp hq hU hV, ← hL.2,
      AEMeasurable.map_map_of_aemeasurable (measurable_deckPair _ _).aemeasurable hL.1]
    rfl


/-! ## The values on a line -/

theorem pos_deck (a : OffRay) (m : ℤ) : (⟨fun t => deck m (a.u t)⟩ : OffRay).pos = a.pos := by
  funext t
  show Complex.exp (a.u t + fullTurn * m * Complex.I) = Complex.exp (a.u t)
  have e : (fullTurn : ℂ) * m * Complex.I = m * (2 * π * Complex.I) := by
    unfold fullTurn
    push_cast
    ring
  rw [e]
  exact Complex.exp_periodic.int_mul m _

theorem piece_deck (a : OffRay) (m : ℤ) (s r : ℝ) :
    (⟨fun t => deck m (a.u t)⟩ : OffRay).piece s r = a.piece s r := by
  unfold OffRay.piece OffRay.passage
  rw [pos_deck a m]

/-- Turning the line changes the constant on it by the jump of the angle term. -/
theorem offArc_deck {U : Window} (p : Seed) (a : OffRay) (m : ℤ) (s r : ℝ) (E : PlaneRay)
    (T d : ℝ) (K : Set ℂ) (M : Fld U) :
    offArc p ⟨fun t => deck m (a.u t)⟩ s r E T d K M ↔
      offArc p a s r E T (d + p.A * (fullTurn * m)) K M := by
  have hper : ∀ w : ℂ, Complex.exp (w + fullTurn * m * Complex.I) = Complex.exp w := by
    intro w
    have e : (fullTurn : ℂ) * m * Complex.I = m * (2 * π * Complex.I) := by
      unfold fullTurn
      push_cast
      ring
    rw [e]
    exact Complex.exp_periodic.int_mul m _
  have him : ∀ w : ℂ, (w + fullTurn * m * Complex.I).im = w.im + fullTurn * m := fun w => by
    simp [Complex.mul_im]
  have hre : ∀ w : ℂ, (w + fullTurn * m * Complex.I).re = w.re := fun w => by
    simp [Complex.mul_re]
  unfold offArc
  rw [pos_deck a m]
  constructor
  · intro H f G R hR hf hfi hfd hfm hG hexp hbank ρ hρ
    have h1 := H f (fun z => G z + fullTurn * m * Complex.I) R hR hf hfi hfd hfm
      (hG.add continuousOn_const) (fun z hz => by rw [hper]; exact hexp z hz)
      (fun y hy => by
        obtain ⟨t, ht, e⟩ := hbank y hy
        exact ⟨t, ht, by show G y + _ = deck m (a.u t); rw [e]; rfl⟩) ρ hρ
    have e : (fun z => hvalue M (f z) - (E.mean (Seed.flow p.q 0 0) T (f z - a.pos s) +
          p.A * (G z + fullTurn * m * Complex.I).im +
          p.b * (G z + fullTurn * m * Complex.I).re + d)) =
        fun z => hvalue M (f z) - (E.mean (Seed.flow p.q 0 0) T (f z - a.pos s) +
          p.A * (G z).im + p.b * (G z).re + (d + p.A * (fullTurn * m))) := by
      funext z
      rw [him, hre]
      ring
    rw [e] at h1
    exact h1
  · intro H f G R hR hf hfi hfd hfm hG hexp hbank ρ hρ
    have h1 := H f (fun z => G z - fullTurn * m * Complex.I) R hR hf hfi hfd hfm
      (hG.sub continuousOn_const) (fun z hz => by
        rw [← hexp z hz, ← hper (G z - _), sub_add_cancel])
      (fun y hy => by
        obtain ⟨t, ht, e⟩ := hbank y hy
        refine ⟨t, ht, ?_⟩
        show G y - _ = a.u t
        rw [e]
        exact add_sub_cancel_right _ _) ρ hρ
    have e : (fun z => hvalue M (f z) - (E.mean (Seed.flow p.q 0 0) T (f z - a.pos s) +
          p.A * (G z - fullTurn * m * Complex.I).im +
          p.b * (G z - fullTurn * m * Complex.I).re + (d + p.A * (fullTurn * m)))) =
        fun z => hvalue M (f z) - (E.mean (Seed.flow p.q 0 0) T (f z - a.pos s) +
          p.A * (G z).im + p.b * (G z).re + d) := by
      funext z
      have h2 := him (G z - fullTurn * m * Complex.I)
      have h3 := hre (G z - fullTurn * m * Complex.I)
      rw [sub_add_cancel] at h2 h3
      rw [h2, h3]
      ring
    rw [e] at h1
    exact h1

end IGBlueprint.PrintedP8d

namespace IGBlueprint.PrintedIV

open IGBlueprint

/-! ## The sample -/

/-- The lines with the angle `θ + m r / σ` are the lines with the angle `θ`, `m` turns added. -/
theorem raySample_deck (b : Background) (p : Seed) (hp : p.good) (hk : p.q < 4) (hb : b.fits p)
    (hU : b.U ≠ ⊤) (h₀ : 0 ∈ points b.U) (θ : ℝ) (m : ℤ)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → Fld b.U) (γ : Ω → Ray)
    (hs : RaySample b p P 0 θ h γ) :
    RaySample b p P 0 (θ + m * p.r / p.σ) h (fun x => (γ x).addIndex m) := by
  have hσ : p.σ ≠ 0 := (Lib.N29_12Fin.σ_pos hp hk).ne'
  have hq : 0 < p.q := hp.1
  have hbU : Greenian b.U ∧ Harmonic (points b.U) b.m := by
    rcases hb.1 with h | h
    · exact ⟨h.1, h.2.2.1⟩
    · exact absurd h.1 hU
  obtain ⟨_, hγ, hs⟩ := hs
  have hγ' : AEMeasurable (fun x => (γ x).addIndex m) P := by
    have hm : Measurable fun γ : Ray => γ.addIndex m :=
      measurable_pi_iff.2 fun n =>
        (IGBlueprint.Lib.N26_1Fin.measurable_addIndex m).comp (measurable_pi_apply n)
    exact hm.comp_aemeasurable hγ
  refine ⟨h₀, hγ', ?_⟩
  simp only [ite_eq_right hU] at hs ⊢
  rw [IGBlueprint.Lib.N25_6Fin.around_zero] at hs ⊢
  have hVU : ∀ w ∈ points b.U, w + 0 ∈ points b.U := fun w hw => by rwa [add_zero]
  have hc : (θ + m * p.r / p.σ) * p.σ = θ * p.σ + m * p.r := by
    rw [add_mul, div_mul_cancel₀ _ hσ]
  have hmv : ∀ x, moveField b.U 0 ((θ + m * p.r / p.σ) * p.σ) (h x) =
      shift (moveField b.U 0 (θ * p.σ) (h x)) (m * p.r) := fun x => by
    refine IGBlueprint.Lib.N25_2.fld_ext fun φ => ?_
    rw [IGBlueprint.Lib.N25_2Pin.shift_apply, Lib.N28_2Fin.moveField_apply hVU,
      Lib.N28_2Fin.moveField_apply hVU, hc]
    ring
  have hμ : properData b.U fun w => b.m (w + 0) + θ * p.σ := by
    have e : (fun w => b.m (w + 0) + θ * p.σ) = fun w => b.m w + θ * p.σ := by
      funext w
      rw [add_zero]
    rw [e]
    exact Lib.N29_8Prop.properData_add ⟨hbU.1, hb.2.1, h₀, hU, hbU.2⟩ _
  have hdata : (fun w => b.m (w + 0) + (θ + m * p.r / p.σ) * p.σ) =
      fun w => (b.m (w + 0) + θ * p.σ) + m * p.r := by
    funext w
    rw [hc, add_assoc]
  have hpair : (fun x => ((γ x).addIndex m,
        moveField b.U 0 ((θ + m * p.r / p.σ) * p.σ) (h x))) =
      fun x => PrintedP8d.deckMax p m (γ x, moveField b.U 0 (θ * p.σ) (h x)) := by
    funext x
    rw [hmv x]
    rfl
  rw [hpair, hdata, PrintedP8d.maximal_deck hp hq hμ m]
  refine ⟨(PrintedP8d.deckMax (U := b.U) p m).measurable.comp_aemeasurable hs.1, ?_⟩
  rw [← hs.2, AEMeasurable.map_map_of_aemeasurable
    (PrintedP8d.deckMax (U := b.U) p m).measurable.aemeasurable hs.1]
  rfl


theorem offLine_deck {U : Window} (p : Seed) (a : OffRay) (m : ℤ) (J : Set ℝ) (v c : ℝ)
    (K : Set ℂ) (M : Fld U) :
    offLine p ⟨fun t => deck m (a.u t)⟩ J (v + m * p.r) c K M ↔ offLine p a J v c K M := by
  have hA : p.A * fullTurn = p.r - period p.q := by
    have h2 : (fullTurn : ℝ) ≠ 0 := by
      unfold fullTurn
      positivity
    unfold Seed.A
    rw [sub_mul, div_mul_cancel₀ _ h2]
    unfold period Seed.σ fullTurn
    ring
  have hd : ∀ n : ℤ, c + n * period p.q - (v + m * p.r) + p.A * (fullTurn * m) =
      c + ((n - m : ℤ) : ℝ) * period p.q - v := fun n => by
    rw [← mul_assoc, hA]
    push_cast
    ring
  unfold offLine
  refine forall_congr' fun s => forall_congr' fun r => imp_congr_right fun _ =>
    imp_congr_right fun _ => ?_
  rw [PrintedP8d.pos_deck a m, PrintedP8d.piece_deck a m]
  refine imp_congr_right fun _ => exists_congr fun E => exists_congr fun T => ?_
  constructor
  · rintro ⟨n, h1, h2, h3, h4⟩
    rw [PrintedP8d.offArc_deck, hd n] at h4
    exact ⟨n - m, h1, h2, h3, h4⟩
  · rintro ⟨n, h1, h2, h3, h4⟩
    refine ⟨n + m, h1, h2, h3, ?_⟩
    rw [PrintedP8d.offArc_deck, hd (n + m), add_sub_cancel_right]
    exact h4

end IGBlueprint.PrintedIV
