import IGBlueprint.Lib.PrintedP7M0

/-!
# P7: the two means for complete lines

`bank_full`: the bank values at one sample, with complete requests allowed. `two_means_of`: the marked mean `M` of
node 30.5 and the germ mean moved by the origin, `B`, which has the bank values; they agree on tests of mass zero, and
everywhere in a proper window. No cut at a time is taken to a limit: the comparison of 30.2 has no compactness.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real ENNReal NNReal

namespace IGBlueprint.Lib.PrintedP7
open IGBlueprint N22_1Fin N25_1Fin N30_2Fin N30_4Fin IGBlueprint.PrintedIV
open InteractingSLE.Sobolev (TestIdx testFam)

variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n} {P : Measure Ω} {r : SurveyRun d m Ω}

/-! ### The banks of one sample -/

omit [MeasurableSpace Ω] in
/-- A request which contains the time `t` has seen the trace of the ray up to `t`. -/
theorem trace_sub_seen {x : Ω} {j : Fin m} {t : ℝ} {k : ℕ}
    (hrg : Rg d.p (around d.b.U (d.z (r.s x j).label)) (r.γ x (r.s x j).label))
    (hfit : d.cutsFit (r.γ x) (r.s x)) (hjt : (r.s x j).atCut.containsTime t)
    (hk : t ≤ Ray.endTime (around d.b.U (d.z (r.s x j).label)) (r.γ x (r.s x j).label) k) :
    (· + d.z (r.s x j).label) '' (r.γ x (r.s x j).label k).trace t ⊆ (r.s x j).seen d.b.U d.z (r.γ x) := by
  unfold Request.seen
  have hfit := hfit j
  match hcut : (r.s x j).atCut with
  | .seed => rw [hcut] at hjt; exact absurd hjt id
  | .full =>
    refine subset_trans ?_ (subset_iUnion _ k)
    rw [hrg.geometry_trace]
    exact image_mono (insert_subset_insert (image_mono (Iic_subset_Iic.2 hk)))
  | .cut s =>
    rw [hcut] at hjt hfit
    obtain ⟨k', hk'⟩ := hfit
    exact past_sub_seen hrg hk hjt hk'

omit [MeasurableSpace Ω] in
/-- **The bank values at one sample**, complete requests allowed. -/
theorem bank_full {x : Ω} (hp : d.p.good) (hrg : ∀ i, Rg d.p (around d.b.U (d.z i)) (r.γ x i))
    (hfit : d.cutsFit (r.γ x) (r.s x)) {M : Fld d.b.U} (hM : HarmonicDist M (points (r.complement x)))
    (hb : ∀ (i : Fin n) (q : ℚ) (k : ℕ), let e := r.γ x i k
      let T := stp (some q) (exhauster (around d.b.U (d.z i)) k) e
      e.hasBanks d.p T ∧ (points (r.complement x) ⊆ points d.b.U \ (· + d.z i) '' e.trace T →
        ∀ (f : ℂ → ℂ) (R : ℝ), Chart f R → (∀ y ∈ Ioo (-R) R, f (y : ℂ) - d.z i ∈ e.trace T) →
          MapsTo f (halfDisk R) (points (r.complement x)) → ∀ y ∈ Ioo (-R) R,
            Tendsto (fun w => hvalue M (f w) - (e.mean d.p T (f w - d.z i) - d.θ i * d.p.σ))
              (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝 0))) :
    BankAt d (r.γ x) (r.s x) (shift M (-(r.origin x : ℝ) * d.p.r)) := by
  intro j t hjt i z U e hlive f R hR hfc hfi hfd hfm hfr u hu
  have hrgi : Rg d.p U (r.γ x i) := hrg i
  obtain ⟨k, hk⟩ := id hlive
  obtain ⟨hbk, hT⟩ := hb i t k
  have hTt : stp (some (t : ℝ)) (exhauster U k) (r.γ x i k) = t := min_eq_left hk
  change (r.γ x i k).hasBanks d.p (stp (some (t : ℝ)) (exhauster U k) (r.γ x i k)) at hbk
  simp only [show stp (some ((t : ℚ) : ℝ)) (exhauster (around d.b.U (d.z i)) k) (r.γ x i k) = t from hTt] at hT
  rw [hTt] at hbk
  have hsub : points (r.complement x) ⊆ points d.b.U \ (· + z) '' (r.γ x i k).trace t := by
    intro w hw
    rw [show r.complement x = Schedule.outside d.b.U d.z (r.γ x) (r.s x) from rfl, points_outside] at hw
    exact ⟨hw.1, fun h => hw.2 (subset_closure (mem_iUnion.2 ⟨j, trace_sub_seen (hrg _) hfit hjt hk h⟩))⟩
  set g := r.γ x i k with hg
  have hat : Ray.atClock U (r.γ x i) t = g.absolute t :=
    hrgi.level_absolute (Nat.sInf_le hk) (N25_1Fin.Rg.clock_le hlive)
  have hsp : SamePast g (g.absolute t) t := SamePast.absolute g t
  have h0 : Tendsto g.η atBot (𝓝 0) := (hrgi.adm k).tendsto
  have hco : ContinuousOn g.η (Iic (t : ℝ)) := (hrgi.adm k).continuous_η.continuousOn
  have hbk' : (g.absolute t).hasBanks d.p t := hsp.hasBanks h0 hco le_rfl d.p hbk
  have htr : e.trace t = g.trace t := by
    show (Ray.atClock U (r.γ x i) t).trace t = _
    rw [hat]; exact (hsp.trace le_rfl).symm
  have hmean : ∀ v ∈ g.outside t, e.mean d.p t v = g.mean d.p t v + -(r.origin x : ℝ) * d.p.r := fun v hv => by
    have hv' : v ∈ (g.absolute t).outside t := by rw [← hsp.outside le_rfl]; exact hv
    have h1 := N26_1Fin.mean_addIndex (g.absolute t) (-r.origin x) d.p hp.1 hbk' hv'
    rw [← hsp.mean h0 le_rfl d.p (ne_zero_of_outside hv)] at h1
    show ((Ray.atClock U (r.γ x i) t).addIndex (-r.origin x)).mean d.p t v = _
    rw [hat, h1]; push_cast; ring
  have hf : Chart f R := ⟨hR, hfc, hfi, hfd⟩
  have hfr' : ∀ y ∈ Ioo (-R) R, f (y : ℂ) - z ∈ g.trace t := fun y hy => htr ▸ hfr y hy
  have hlim := hT hsub f R hf hfr' hfm
  have hout : ∀ w ∈ halfDisk R, f w - z ∈ g.outside t := fun w hw h =>
    (hsub (hfm hw)).2 ⟨_, h, sub_add_cancel _ _⟩
  have hval := HD.value (r.complement x).isOpen (outside_le _ _ _ _) hM
  have hharm : Harmonic (halfDisk R) fun w => hvalue M (f w) - (g.mean d.p t (f w - z) - d.θ i * d.p.σ) := fun w hw => by
    have ha : AnalyticAt ℂ f w := hfd.analyticAt ((isOpen_halfDisk R).mem_nhds hw)
    have a1 : InnerProductSpace.HarmonicAt (fun w => hvalue M (f w)) w := N4_1.harmonicAt_comp (hval.1 _ (hfm hw)) ha
    have a2 : InnerProductSpace.HarmonicAt (fun w => g.mean d.p t (f w - z)) w :=
      N4_1.harmonicAt_comp (f := fun w => f w - z) (hbk.1 _ (hout w hw)) (ha.sub analyticAt_const)
    exact a1.sub (a2.sub (InnerProductSpace.harmonicAt_const _))
  refine oddAcross_congr (fun w hw => ?_) (odd_of_tendsto hharm hlim hu)
  have hwR := halfDisk_mono hu.2.le hw
  show _ = hvalue (shift M _) (f w) - (e.mean d.p t (f w - z) - d.θ i * d.p.σ)
  rw [hmean _ (hout w hwR), HD.value_shift (r.complement x).isOpen (outside_le _ _ _ _) hM _ (hfm hwR)]
  ring

/-! ### A distribution which vanishes on the countable family -/

section Fam
open LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm LQGMetric.MarkovExt LQGMetric.MarkovGerm
  InteractingSLE.Sobolev

theorem eq_of_testFam {U : Window} {T : Fld U} (h : ∀ i : TestIdx U, T (testFam i) = 0) : T = 0 := by
  ext φ
  exact eq_zero_off_of_testFam (T := T) (A := ∅) (by simp) (fun i _ => h i) φ (by simp)

end Fam

/-! ### The two means -/

/-- The germ mean moved by the origin, in a sample with a positive request. -/
theorem bank_mean (hr : r.legal P) (hpos : ∀ᵐ x ∂P, x ∈ r.positive) :
    ∃ M₀ : Ω → Fld d.b.U, SplitMean d.b P (readSigma P fun x => (r.R x, d.b.gauge.pin (M₀ x))) r.h r.complement M₀ ∧
      BankMean P r fun x => shift (M₀ x) (-(r.origin x : ℝ) * d.p.r) := by
  have hs : d.samples P r.h r.γ := hr.1
  have ha := N30_5Fin.adapted_of_legal hr
  have hP : IsProbabilityMeasure P := hs.2.2.2.2.1
  have hn : NeZero n := by
    obtain ⟨x, i, -⟩ := hpos.exists
    exact ⟨fun h => by subst h; exact (r.s x i).label.elim0⟩
  obtain ⟨M₀, ⟨-, hM₀⟩, hC⟩ := compare hs.1 hs.2.2.2 ha hpos
  have hM : SplitMean d.b P (readSigma P fun x => (r.R x, d.b.gauge.pin (M₀ x))) r.h r.complement M₀ := hM₀
  refine ⟨M₀, hM, ?_⟩
  obtain ⟨-, hMm, -, hharm, hG⟩ := hM
  have hR : AEMeasurable r.R P := N30_2Rec.aemeasurable_record_all ha
  have e1 : P.restrict r.positive = P := Measure.restrict_eq_self_of_ae_mem hpos
  have hfld : (fun x => r.field x - shift (M₀ x) (-(r.origin x : ℝ) * d.p.r)) = fun x => r.h x - M₀ x := by
    funext x
    refine N25_2.fld_ext fun φ => ?_
    show shift (r.h x) (-(r.origin x : ℝ) * d.p.r) φ - shift (M₀ x) (-(r.origin x : ℝ) * d.p.r) φ = r.h x φ - M₀ x φ
    rw [N25_2Pin.shift_apply, N25_2Pin.shift_apply]; ring
  have hc : AEMeasurable (fun x => -(r.origin x : ℝ) * d.p.r) P := by
    by_cases hU : d.b.U = ⊤
    · have hne : (points d.b.U).Nonempty := by rw [hU]; exact ⟨0, trivial⟩
      have h1 : AEMeasurable (fun x => r.field x (unitTest d.b.U) - r.h x (unitTest d.b.U)) P :=
        (N30_5FinMk.aemeasurable_Ys hs ha.1 (unitTest d.b.U)).sub
          ((N30_2Ker.measurable_eval_fld _).comp_aemeasurable hs.2.2.2.2.2.1.1)
      refine h1.congr (ae_of_all _ fun x => ?_)
      show shift (r.h x) (-(r.origin x : ℝ) * d.p.r) (unitTest d.b.U) - r.h x (unitTest d.b.U) = _
      rw [N25_2Pin.shift_apply, N25_2Pin.mass_unitTest hne]; ring
    · have h0 : (fun x => -(r.origin x : ℝ) * d.p.r) = fun _ => 0 := funext fun x => by
        have : r.origin x = 0 := ite_eq_right hU
        simp [this]
      rw [h0]; exact aemeasurable_const
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e1]
    exact N25_1Fin.measurable_shift.comp_aemeasurable (hMm.prodMk hc)
  · rw [e1]
    exact hharm.mono fun x hx => N30_2Ker.harmonicDist_shift hx _
  · rw [e1, hfld]
    refine ⟨aemeasurable_const, fun B _ => ?_, fun φ => ?_⟩
    · by_cases h0 : (0 : Fld d.b.U) ∈ B
      · exact ⟨univ, @MeasurableSet.univ _ (readSigma P r.R), ae_of_all _ fun _ => by simp [h0]⟩
      · exact ⟨∅, @MeasurableSet.empty _ (readSigma P r.R), ae_of_all _ fun _ => by simp [h0]⟩
    · obtain ⟨v, hv, hve⟩ := N30_5FinMk.exists_cov hs ha φ
      have hle : readSigma P r.R ≤ readSigma P (fun x => (r.R x, d.b.gauge.pin (M₀ x))) :=
        N30_2Ker.readSigma_mono measurable_fst (ae_of_all _ fun _ => rfl)
      have h1 : condExp (readSigma P fun x => (r.R x, d.b.gauge.pin (M₀ x))) P (fun x => cis ((r.h x - M₀ x) φ))
          =ᵐ[P] fun x => charGaussian 0 (v x) := by
        filter_upwards [hG.2.2 φ, hve] with x a1 a2
        rw [a1, a2]; rfl
      have h2 : Measurable[readSigma P r.R] fun x => charGaussian 0 (v x) := by
        let := readSigma P r.R
        exact N30_4Fin.measurable_charGaussian measurable_const hv
      have hint : Integrable (fun x => charGaussian 0 (v x)) P :=
        (integrable_condExp (μ := P) (m := readSigma P fun x => (r.R x, d.b.gauge.pin (M₀ x)))
          (f := fun x => cis ((r.h x - M₀ x) φ))).congr h1
      have h3 := condExp_condExp_of_le (μ := P) (f := fun x => cis ((r.h x - M₀ x) φ)) hle (N30_2Ker.readSigma_le _)
      refine h3.symm.trans ((condExp_congr_ae h1).trans ?_)
      rw [condExp_of_stronglyMeasurable (N30_2Ker.readSigma_le _) h2.stronglyMeasurable hint]
      filter_upwards [hve] with x a1
      show charGaussian 0 (v x) = charGaussian 0 _
      rw [a1]; rfl
  · rw [e1]
    have hrg : ∀ᵐ x ∂P, ∀ i, Rg d.p (around d.b.U (d.z i)) (r.γ x i) := (N30_2FinG.ae_rays hs).2
    have hb := fun (i : Fin n) (q : ℚ) (k : ℕ) =>
      sched_bank hs (A := r.complement) (fun s₁ => hC s₁) hharm (fun x => outside_le _ _ _ _) i (some q) k
    filter_upwards [hrg, hharm, ae_all_iff.2 fun j => (ha.2 j).1,
      ae_all_iff.2 fun i => ae_all_iff.2 fun q => ae_all_iff.2 (hb i q)] with x h1 h2 h3 h4 V j t hjt i z U e hl _
    exact bank_full hs.1 h1 h3 h2 h4 j t hjt hl

/-- **The two means.** -/
theorem two_means_of (P : Measure Ω) (r : SurveyRun d m Ω) (hr : r.legal P) (he : r.escapes P) :
    ∃ M B : Ω → Fld d.b.U, r.marked P M ∧ BankMean P r B ∧
      (∀ᵐ x ∂P.restrict r.positive, ∀ φ : Test d.b.U, mass φ = 0 → M x φ = B x φ) ∧
      (d.b.U ≠ ⊤ → ∀ᵐ x ∂P.restrict r.positive, M x = B x) := by
  have hs : d.samples P r.h r.γ := hr.1
  have ha := N30_5Fin.adapted_of_legal hr
  have hP : IsProbabilityMeasure P := hs.2.2.2.2.1
  obtain ⟨M, hM⟩ := N30_5Fin.markedFull (N30_5Fin.markedOn d m) P r (N30_5Fin.obs_of_legal hr he)
  rcases seeds_or_positive ha with ⟨s₀, h0, hx⟩ | hpos
  · have e1 : P.restrict r.positive = 0 := Measure.restrict_eq_zero.2 (by
      have hn : ∀ᵐ x ∂P, x ∉ r.positive := hx.mono fun x h => by
        rintro ⟨i, hi⟩
        rw [h] at hi; exact hi (h0 i)
      simpa using ae_iff.1 hn)
    refine ⟨M, M, hM, ⟨?_, ?_, ?_, ?_⟩, ?_, fun _ => ?_⟩
    · rw [e1]; exact aemeasurable_zero_measure
    · rw [e1]; simp
    · rw [e1]
      exact ⟨aemeasurable_zero_measure, fun B _ => ⟨∅, @MeasurableSet.empty _ (readSigma 0 r.R), by simp⟩,
        fun φ => by simp [Filter.EventuallyEq]⟩
    all_goals rw [e1]; simp
  have e1 : P.restrict r.positive = P := Measure.restrict_eq_self_of_ae_mem hpos
  obtain ⟨M₀, hM₀, hB⟩ := bank_mean hr hpos
  -- the two means agree wherever the pin and the origin do not enter
  have key : ∀ φ : Test d.b.U, (∀ x, d.b.gauge.pin (M₀ x) φ = M₀ x φ) → (∀ x, N30_5FinMk.Ys r φ x = r.h x φ) →
      ∀ᵐ x ∂P, M x φ = M₀ x φ := by
    intro φ h1 h2
    have hG := hM.2.2.2.2.2.2.1
    rw [e1] at hG
    have hn : NeZero n := by
      obtain ⟨x, i, -⟩ := hpos.exists
      exact ⟨fun h => by subst h; exact (r.s x i).label.elim0⟩
    obtain ⟨v, -, hve⟩ := N30_5FinMk.exists_cov hs ha φ
    choose c hcm hc using N30_5FinMk.norAll_all hs ha
    have hR : AEMeasurable r.R P := N30_2Rec.aemeasurable_record_all ha
    have hrg := (N30_2FinG.ae_rays hs).2
    set E : Set Ω := hR.mk r.R ⁻¹' N30_5FinMk.escR d.b.U d.z m with hEd
    have hE : MeasurableSet[readSigma P r.R] E :=
      N30_2Ker.measurable_mk_readSigma hR N30_5FinMk.measurableSet_escR
    have hEe : ∀ᵐ x ∂P, x ∈ E ↔ x ∈ N30_5Fin.esc r := by
      filter_upwards [hR.ae_eq_mk, hrg] with x h3 h4
      rw [hEd, mem_preimage, ← h3]; exact N30_5FinMk.mem_escR h4 _
    have hesc : ∀ᵐ x ∂P, x ∈ N30_5Fin.esc r := N30_5Fin.ae_esc he
    have hM₀φ := N30_5FinMk.mean_split hs ha hpos hM₀ hE
      (by filter_upwards [hEe, hpos] with x a1 a2 a3; exact ⟨a2, a1.1 a3⟩) (c := c φ) ⟨hcm φ, hc φ⟩ h1 h2
    have hMφ : ∀ t : ℝ, ∀ᵐ x ∂P, cis (t * M x φ) = cis (t * c φ x) := by
      intro t
      filter_upwards [hG.2.2 (t • φ), hc φ t, hEe, hesc, hpos, N30_5FinMkCov.ae_adm hs] with x a1 a2 a4 a5 a6 a7
      have e2 : (fun y => cis (r.field y (t • φ))) = fun y => cis (t * N30_5FinMk.Ys r φ y) := funext fun y => by
        rw [map_smul]; rfl
      have b2 := a2 ⟨a6, a5⟩
      rw [← e2, a1] at b2
      have b3 : greenCov (points (r.complement x)) (t • φ : Test d.b.U) (t • φ : Test d.b.U) =
          t ^ 2 * N30_5FinMk.Vs r φ x := N30_5FinMk.gc_t (a7 m (r.s x) a6) t φ
      simp only [Function.comp] at b2
      rw [b3, map_smul, smul_eq_mul] at b2
      unfold charGaussian at b2
      rw [Complex.exp_sub, Complex.exp_sub] at b2
      have b4 := div_left_injective₀ (Complex.exp_ne_zero _) b2
      unfold cis
      rw [mul_comm, b4, mul_comm]
    have hq : ∀ᵐ x ∂P, ∀ q : ℚ, cis (q * M x φ) = cis (q * c φ x) := ae_all_iff.2 fun q => hMφ q
    filter_upwards [hq, hM₀φ, hEe, hesc] with x a1 a2 a3 a4
    rw [a2 (a3.2 a4)]
    exact eq_of_cis a1
  refine ⟨M, _, hM, hB, ?_⟩
  rw [e1]
  have hB0 : ∀ x (φ : Test d.b.U), mass φ = 0 →
      shift (M₀ x) (-(r.origin x : ℝ) * d.p.r) φ = M₀ x φ := fun x φ hφ => by
    rw [N25_2Pin.shift_apply, hφ, mul_zero, add_zero]
  rcases bg_cases hs.2.2.2.1 with ⟨hU, U, m', hb, -⟩ | ⟨hU, hb⟩
  · have hg : d.b.gauge = .absolute := by rw [hb]; rfl
    have ho : ∀ x, r.origin x = 0 := fun x => ite_eq_right hU
    have hk := fun i : TestIdx d.b.U => key (testFam i) (fun x => by rw [hg]; rfl)
      (fun x => by rw [N30_5FinMk.Ys_eq, ho]; simp)
    have hMM : ∀ᵐ x ∂P, M x = M₀ x := by
      filter_upwards [ae_all_iff.2 hk] with x hx
      refine sub_eq_zero.1 (eq_of_testFam fun i => ?_)
      show M x (testFam i) - M₀ x (testFam i) = 0
      rw [hx i, sub_self]
    have hMB : ∀ᵐ x ∂P, M x = shift (M₀ x) (-(r.origin x : ℝ) * d.p.r) := hMM.mono fun x hx => by
      rw [hx]
      refine N25_2.fld_ext fun φ => ?_
      rw [N25_2Pin.shift_apply, ho]; simp
    exact ⟨hMB.mono fun x hx φ _ => by rw [hx], fun _ => hMB⟩
  · refine ⟨?_, fun h => absurd hU h⟩
    have hg : d.b.gauge = .turns d.p.r := by rw [hb]; rfl
    have hne : (points d.b.U).Nonempty := by rw [hU]; exact ⟨0, trivial⟩
    have hr0 : 0 < d.p.r := N21_3Fin.r_pos hs.1
    have hpe : ∀ x, d.b.gauge.pin (M₀ x) = N25_2Pin.canon d.p.r (M₀ x) := fun x => by
      rw [hg]; exact N25_2Pin.pin_turns hne hr0 _
    set φ₀ : Test d.b.U := unitTest d.b.U with hφ₀
    have hm₀ : mass φ₀ = 1 := N25_2Pin.mass_unitTest hne
    have hmψ : ∀ φ : Test d.b.U, mass (φ - mass φ • φ₀) = 0 := fun φ => by
      rw [N30_5FinMk.mass_sub, hm₀]; ring
    have hk := fun i : TestIdx d.b.U => key (testFam i - mass (testFam i : Test d.b.U) • φ₀)
      (fun x => by
        rw [hpe]
        show shift (M₀ x) _ _ = _
        rw [N25_2Pin.shift_apply, hmψ, mul_zero, add_zero])
      (fun x => by rw [N30_5FinMk.Ys_eq, hmψ]; ring)
    filter_upwards [ae_all_iff.2 hk] with x hx φ hφ
    rw [hB0 x φ hφ]
    have hT : shift (M x - M₀ x) (-(M x φ₀ - M₀ x φ₀)) = 0 := eq_of_testFam fun i => by
      have h1 := hx i
      rw [map_sub, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h1
      rw [N25_2Pin.shift_apply]
      show (M x (testFam i) - M₀ x (testFam i)) + _ = 0
      linear_combination h1
    have h2 := congrArg (fun T : Fld d.b.U => T φ) hT
    have h3 : (M x φ - M₀ x φ) + -(M x φ₀ - M₀ x φ₀) * mass φ = 0 := by
      have h4 := N25_2Pin.shift_apply (M x - M₀ x) (-(M x φ₀ - M₀ x φ₀)) φ
      exact h4.symm.trans h2
    rw [hφ, mul_zero, add_zero] at h3
    exact sub_eq_zero.1 h3

end IGBlueprint.Lib.PrintedP7
