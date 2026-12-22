import IGBlueprint.Lib.N30_5FinMkBase
import IGBlueprint.Lib.N30_5FinMkAdd

/-!
# Node 30.5, step `MarkedOn`

`markedOn d m`: every schedule adapted to the full records, also with complete rays, has a mean which is read from its
record, is harmonic off the closed set on the event that the completed rays escape, and there the marked field is normal
given the record, with the Green covariance.

By `norAll_all` each test of the field is normal given the record. Its mean is the mean of node 25.1 for every test in a
proper window and for the tests of mass zero in the plane (`mean_eq`); in the plane the constant is that of one test of
mass one (`mean_add`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_5FinMk

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_5Fin

variable {n m : ℕ} {d : Survey n} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {r : SurveyRun d m Ω}

/-- A standard variable which is known from an observation is read from it. -/
theorem recovers_known {X E : Type} [MeasurableSpace X] [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    [IsFiniteMeasure P] {R : Ω → X} (hR : AEMeasurable R P) {M : Ω → E} (hM : AEMeasurable M P)
    (h : Measurable[Com (readSigma P R) P] M) : Recovers P R M := by
  let e := embeddingReal E
  have he := measurableEmbedding_embeddingReal E
  have h1 : Measurable[readSigma P (hR.mk R)] fun x => e (hM.mk M x) := fun B hB => by
    obtain ⟨S, hS, hS'⟩ := h (he.measurable hB)
    obtain ⟨-, C, hC, hC'⟩ := N22_1Fin.mem_readSigma.1 hS
    refine N22_1Fin.mem_readSigma.2 ⟨(he.measurable.comp hM.measurable_mk) hB, C, hC, ?_⟩
    filter_upwards [hS', hC', hM.ae_eq_mk, hR.ae_eq_mk] with x a1 a2 a3 a4
    rw [← a4, ← a2, ← a1]
    show e (hM.mk M x) ∈ B ↔ e (M x) ∈ B
    rw [a3]
  obtain ⟨g, hg, hge⟩ := N42_1Fin.exists_factor hR.measurable_mk h1.stronglyMeasurable.aestronglyMeasurable
  refine ⟨hR, he.invFun ∘ g, he.measurable_invFun.comp hg, ?_⟩
  filter_upwards [hge, hM.ae_eq_mk, hR.ae_eq_mk] with x a1 a2 a3
  show he.invFun (g (R x)) = M x
  rw [a3, ← a1, ← a2]
  exact he.leftInverse_invFun _

theorem norM_mono {Ω : Type} {G : MeasurableSpace Ω} [MeasurableSpace Ω] {P : Measure Ω} {E E' : Set Ω} {Y V V' c : Ω → ℝ} (h : NorM P G E Y V c)
    (hE : ∀ᵐ x ∂P, x ∈ E' → x ∈ E ∧ V x = V' x) : NorM P G E' Y V' c := by
  refine ⟨h.1, fun t => ?_⟩
  filter_upwards [h.2 t, hE] with x h2 h3 h4
  rw [h2 (h3 h4).1, (h3 h4).2]

theorem norM_smul {Ω : Type} {G : MeasurableSpace Ω} [MeasurableSpace Ω] {P : Measure Ω} {E : Set Ω} {Y V c : Ω → ℝ} (h : NorM P G E Y V c) (a : ℝ) :
    NorM P G E (fun x => a * Y x) (fun x => a ^ 2 * V x) fun x => a * c x := by
  refine ⟨h.1.const_mul a, fun t => ?_⟩
  have e : (fun y => cis (t * (a * Y y))) = fun y => cis ((t * a) * Y y) := funext fun y => by rw [mul_assoc]
  filter_upwards [h.2 (t * a)] with x h2 h3
  rw [e, h2 h3]
  congr 1 <;> ring

theorem mass_sub {U : Window} (φ ψ : Test U) (a : ℝ) : mass (φ - a • ψ) = mass φ - a * mass ψ := by
  have h : ∀ φ : Test U, regular U (fun _ => 1) φ = mass φ := fun φ => by rw [N25_2Pin.regular_const, one_mul]
  rw [← h, ← h, ← h, map_sub, map_smul, smul_eq_mul]

/-- **The mean of node 25.1** for a test whose value on the pinned mean is that on the mean. -/
theorem mean_split (hs : d.samples P r.h r.γ) (ha : Schedule.adapted d.b.U d.z P r.γ r.s .all)
    (hpos : ∀ᵐ x ∂P, x ∈ r.positive) {M₀ : Ω → Fld d.b.U}
    (hM : SplitMean d.b P (readSigma P fun x => (r.R x, d.b.gauge.pin (M₀ x))) r.h r.complement M₀)
    {E : Set Ω} (hE : MeasurableSet[readSigma P r.R] E) (hEe : ∀ᵐ x ∂P, x ∈ E → x ∈ good r) {φ : Test d.b.U} {c : Ω → ℝ}
    (hc : NorM P (readSigma P r.R) (good r) (Ys r φ) (Vs r φ) c) (h1 : ∀ x, d.b.gauge.pin (M₀ x) φ = M₀ x φ)
    (h2 : ∀ x, Ys r φ x = r.h x φ) : ∀ᵐ x ∂P, x ∈ E → M₀ x φ = c x := by
  have hP : IsProbabilityMeasure P := hs.2.2.2.2.1
  have hR : AEMeasurable r.R P := N30_2Rec.aemeasurable_record_all ha
  have hh : AEMeasurable r.h P := hs.2.2.2.2.2.1.1
  obtain ⟨v, hv, hve⟩ := exists_cov hs ha φ
  obtain ⟨-, hMm, hpin, -, hG⟩ := hM
  have hF : AEMeasurable (fun x => (r.R x, d.b.gauge.pin (M₀ x))) P := hR.prodMk hpin.1
  set F : Ω → Reports n × Fld d.b.U := fun x => (r.R x, d.b.gauge.pin (M₀ x)) with hFd
  have hb : Measurable[readSigma P F] fun x => (hF.mk F x).2 φ :=
    (N30_2Ker.measurable_eval_fld φ).comp (measurable_snd.comp (N30_2Ker.measurable_mk_readSigma hF))
  have hbe : ∀ᵐ x ∂P, (hF.mk F x).2 φ = M₀ x φ := by
    filter_upwards [hF.ae_eq_mk] with x hx
    rw [← hx]; exact h1 x
  have hYm : AEMeasurable (fun x => r.h x φ) P := (N30_2Ker.measurable_eval_fld φ).comp_aemeasurable hh
  have hMφ : AEMeasurable (fun x => M₀ x φ) P := (N30_2Ker.measurable_eval_fld φ).comp_aemeasurable hMm
  have k1 : NorM P (readSigma P F) E (fun x => r.h x φ - M₀ x φ) v fun _ => 0 := by
    refine ⟨measurable_const, fun t => ?_⟩
    have e2 : (fun y => cis (t * (r.h y φ - M₀ y φ))) = fun y => cis ((r.h y - M₀ y) (t • φ)) := funext fun y => by
      rw [map_smul]; rfl
    filter_upwards [hG.2.2 (t • φ), hve, N30_5FinMkCov.ae_adm hs, hpos] with x a1 a2 a3 a4 _
    rw [e2, a1, a2, mul_zero]
    exact congrArg (charGaussian 0) (gc_t (a3 m (r.s x) a4) t φ)
  have k2 : NorM P (readSigma P F) E (fun x => r.h x φ) v fun x => (hF.mk F x).2 φ := by
    have k3 : NorM P (readSigma P F) E (fun x => r.h x φ) v fun x => 0 - -(hF.mk F x).2 φ :=
      norM_sub k1 (hYm.sub hMφ) hYm hb.neg (hbe.mono fun x hx => by rw [hx]; ring)
    simpa using k3
  have k4 : NorM P (readSigma P r.R) E (fun x => r.h x φ) v c := by
    have e : Ys r φ = fun x => r.h x φ := funext h2
    rw [e] at hc
    refine norM_mono hc ?_
    filter_upwards [hEe, hve] with x a1 a2 a3
    exact ⟨a1 a3, a2.symm⟩
  have hle : readSigma P r.R ≤ readSigma P F := N30_2Ker.readSigma_mono measurable_fst (ae_of_all _ fun _ => rfl)
  filter_upwards [mean_eq hle (N30_2Ker.readSigma_le _) hE hYm k4 k2 hv, hbe] with x a1 a2 a3
  rw [← a2]; exact a1 a3

/-- **A field with the means of all tests.** -/
theorem exists_field (hs : d.samples P r.h r.γ) (ha : Schedule.adapted d.b.U d.z P r.γ r.s .all)
    (hpos : ∀ᵐ x ∂P, x ∈ r.positive) {E : Set Ω} (hE : MeasurableSet[readSigma P r.R] E)
    (hEe : ∀ᵐ x ∂P, x ∈ E → x ∈ good r) {c : Test d.b.U → Ω → ℝ}
    (hc : ∀ φ, NorM P (readSigma P r.R) (good r) (Ys r φ) (Vs r φ) (c φ)) :
    ∃ M : Ω → Fld d.b.U, AEMeasurable M P ∧ (∀ᵐ x ∂P, HarmonicDist (M x) (points (r.complement x))) ∧
      ∀ φ, ∀ᵐ x ∂P, x ∈ E → M x φ = c φ x := by
  have hP : IsProbabilityMeasure P := hs.2.2.2.2.1
  have hr : 0 < d.p.r := N21_3Fin.r_pos hs.1
  obtain ⟨M₀, ⟨-, hM⟩, -⟩ := N30_2Fin.compare hs.1 hs.2.2.2 ha hpos
  have hM' : SplitMean d.b P (readSigma P fun x => (r.R x, d.b.gauge.pin (M₀ x))) r.h r.complement M₀ := hM
  have key := fun (φ : Test d.b.U) => mean_split hs ha hpos hM' hE hEe (hc φ)
  obtain ⟨-, hMm, hpin, hharm, -⟩ := hM'
  rcases bg_cases hs.2.2.2.1 with ⟨hU, U, m', hb, -⟩ | ⟨hU, hb⟩
  · have hg : d.b.gauge = .absolute := by rw [hb]; rfl
    refine ⟨M₀, hMm, hharm, fun φ => key φ (fun x => by rw [hg]; rfl) fun x => ?_⟩
    have ho : r.origin x = 0 := ite_eq_right hU
    rw [Ys_eq, ho]; simp
  · have hg : d.b.gauge = .turns d.p.r := by rw [hb]; rfl
    have hne : (points d.b.U).Nonempty := by rw [hU]; exact ⟨0, trivial⟩
    have hpe : ∀ x, d.b.gauge.pin (M₀ x) = N25_2Pin.canon d.p.r (M₀ x) := fun x => by
      rw [hg]; exact N25_2Pin.pin_turns hne hr _
    set φ₀ : Test d.b.U := unitTest d.b.U with hφ₀
    have hm₀ : mass φ₀ = 1 := N25_2Pin.mass_unitTest hne
    have hc₀ : Measurable (c φ₀) := (hc φ₀).1.mono (N30_2Ker.readSigma_le _) le_rfl
    refine ⟨fun x => shift (d.b.gauge.pin (M₀ x)) (c φ₀ x - d.b.gauge.pin (M₀ x) φ₀),
      N25_1Fin.measurable_shift.comp_aemeasurable (hpin.1.prodMk (hc₀.aemeasurable.sub
        ((N30_2Ker.measurable_eval_fld φ₀).comp_aemeasurable hpin.1))), ?_, fun φ => ?_⟩
    · filter_upwards [hharm] with x hx
      rw [hpe]
      exact N30_2Ker.harmonicDist_shift (N30_2Ker.harmonicDist_shift hx _) _
    · set ψ : Test d.b.U := φ - mass φ • φ₀ with hψ
      have hmψ : mass ψ = 0 := by rw [hψ, mass_sub, hm₀]; ring
      have h1 : ∀ x, d.b.gauge.pin (M₀ x) ψ = M₀ x ψ := fun x => by
        rw [hpe]
        show shift (M₀ x) _ ψ = _
        rw [N25_2Pin.shift_apply, hmψ, mul_zero, add_zero]
      have h2 := key ψ h1 fun x => by rw [Ys_eq, hmψ]; ring
      have h3 := norM_smul (hc φ₀) (mass φ)
      have e : Ys r φ = fun x => Ys r ψ x + mass φ * Ys r φ₀ x := funext fun x => by
        unfold Ys
        rw [hψ, map_sub, map_smul, smul_eq_mul]; ring
      have h4 := hc φ
      rw [e] at h4
      have h5 := mean_add (N30_2Ker.readSigma_le r.R) (hc ψ) h3 h4 (aemeasurable_Ys hs ha.1 ψ)
        ((aemeasurable_Ys hs ha.1 φ₀).const_mul _)
      filter_upwards [h2, h5, hEe] with x a1 a2 a3 a4
      have h6 : d.b.gauge.pin (M₀ x) ψ = d.b.gauge.pin (M₀ x) φ - mass φ * d.b.gauge.pin (M₀ x) φ₀ := by
        rw [hψ, map_sub, map_smul, smul_eq_mul]
      have h7 := h1 x
      rw [h6, a1 a4] at h7
      rw [N25_2Pin.shift_apply, a2 (a3 a4)]
      linarith

theorem marked_core (hs : d.samples P r.h r.γ) (ha : Schedule.adapted d.b.U d.z P r.γ r.s .all)
    (hpos : ∀ᵐ x ∂P, x ∈ r.positive) : ∃ M : Ω → Fld d.b.U, Recovers P r.R M ∧
      (∀ᵐ x ∂P, x ∈ esc r → HarmonicDist (M x) (points (r.complement x))) ∧
      ∀ φ : Test d.b.U, ∀ᵐ x ∂P, x ∈ esc r → condExp (readSigma P r.R) P (fun y => cis (r.field y φ)) x =
        charGaussian (M x φ) (greenCov (points (r.complement x)) φ φ) := by
  have hP : IsProbabilityMeasure P := hs.2.2.2.2.1
  have hn : NeZero n := by
    obtain ⟨x, i, -⟩ := hpos.exists
    exact ⟨fun h => by subst h; exact (r.s x i).label.elim0⟩
  have hR : AEMeasurable r.R P := N30_2Rec.aemeasurable_record_all ha
  obtain ⟨hγ, hrg⟩ := N30_2FinG.ae_rays hs
  choose c hcm hc using norAll_all hs ha
  set E : Set Ω := hR.mk r.R ⁻¹' escR d.b.U d.z m with hEd
  have hE : MeasurableSet[readSigma P r.R] E := N30_2Ker.measurable_mk_readSigma hR measurableSet_escR
  have hEe : ∀ᵐ x ∂P, x ∈ E ↔ x ∈ esc r := by
    filter_upwards [hR.ae_eq_mk, hrg] with x h1 h2
    rw [hEd, mem_preimage, ← h1]; exact mem_escR h2 _
  obtain ⟨M, hMm, hMh, hMc⟩ := exists_field hs ha hpos hE
    (by filter_upwards [hEe, hpos] with x h1 h2 h3; exact ⟨h2, h1.1 h3⟩) (c := c) fun φ => ⟨hcm φ, hc φ⟩
  have hstd : StandardBorelSpace (Fld d.b.U) := LQGMetric.standardBorelSpace_distOn d.b.U
  have hEm : MeasurableSet E := N30_2Ker.readSigma_le _ _ hE
  refine ⟨E.indicator M, recovers_known hR (hMm.indicator hEm) ?_, ?_, fun φ => ?_⟩
  · refine (@N25_2.measurable_fld_iff _ _ (Com (readSigma P r.R) P) _).2 fun φ => ?_
    have h1 : Measurable[readSigma P r.R] (E.indicator (c φ)) := by
      let := readSigma P r.R
      exact (hcm φ).indicator hE
    refine measurable_com_congr ?_ (h1.mono le_com le_rfl)
    filter_upwards [hMc φ] with x hx
    by_cases h : x ∈ E
    · rw [indicator_of_mem h, indicator_of_mem h, hx h]
    · rw [indicator_of_notMem h, indicator_of_notMem h]; rfl
  · filter_upwards [hMh, hEe] with x h1 h2 h3
    rw [indicator_of_mem (h2.2 h3)]; exact h1
  · filter_upwards [hc φ 1, hMc φ, hEe, hpos] with x h1 h2 h3 h4 h5
    rw [indicator_of_mem (h3.2 h5), h2 (h3.2 h5)]
    have h6 := h1 ⟨h4, h5⟩
    simp only [one_mul, one_pow] at h6
    exact h6

end IGBlueprint.Lib.N30_5FinMk

namespace IGBlueprint.Lib.N30_5Fin
open IGBlueprint

/-- **The step `MarkedOn`.** -/
theorem markedOn {n : ℕ} (d : Survey n) (m : ℕ) : MarkedOn d m := by
  intro Ω _ P r hs ha
  have hP : IsProbabilityMeasure P := hs.2.2.2.2.1
  rcases N25_1Fin.seeds_or_positive ha with ⟨s₀, h0, hx⟩ | hpos
  · have hn : ∀ᵐ x ∂P, x ∈ r.positiveᶜ := hx.mono fun x h => by
      rintro ⟨i, hi⟩
      rw [h] at hi; exact hi (h0 i)
    have e1 : P.restrict r.positive = 0 := Measure.restrict_eq_zero.2 (by
      have := ae_iff.1 hn
      simpa using this)
    refine ⟨fun _ => 0, ?_⟩
    rw [e1]
    exact ⟨⟨aemeasurable_zero_measure, fun _ => 0, measurable_const, by simp⟩, by simp, fun φ => by simp⟩
  · have e1 : P.restrict r.positive = P := Measure.restrict_eq_self_of_ae_mem hpos
    obtain ⟨M, hM⟩ := N30_5FinMk.marked_core hs ha hpos
    refine ⟨M, ?_⟩
    rw [e1]
    exact hM

end IGBlueprint.Lib.N30_5Fin
