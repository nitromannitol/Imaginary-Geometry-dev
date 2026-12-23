import IGBlueprint.Lib.N30_4FinBanBk
import IGBlueprint.Lib.N30_4FinAsm

/-!
# Node 30.4: the boundary values at the banks of the rays

`banks_of`: the step `BanksOf` of `N30_4FinDefs.lean`. On a standard space the mean of the schedule comes with its
comparisons (30.2) and has the asserted values at the banks (`sched_bank`). A run is placed on a standard space, and the mean
of the field given the record is unique (`green_unique`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real ENNReal

namespace IGBlueprint.Lib.N30_4Fin

open IGBlueprint N22_1Fin N25_1Fin N30_2Fin

/-! ### Uniqueness of the mean -/

theorem eq_of_cis {a b : ℝ} (h : ∀ q : ℚ, cis (q * a) = cis (q * b)) : a = b := by
  have h1 : ∀ s : ℝ, cis (s * (a - b)) = 1 := by
    have e : (fun s : ℝ => cis (s * (a - b))) = fun _ => 1 := by
      refine Rat.denseRange_cast.equalizer (f := ((↑) : ℚ → ℝ)) ?_ continuous_const (funext fun q => ?_)
      · unfold cis; fun_prop
      · have h2 : cis (q * (a - b)) * cis (q * b) = cis (q * a) := by
          unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [h q] at h2
        exact mul_eq_right₀ (Complex.exp_ne_zero _) |>.1 h2
    exact fun s => congrFun e s
  by_contra hab
  have h2 := h1 (π / (a - b))
  rw [div_mul_cancel₀ _ (sub_ne_zero.2 hab)] at h2
  unfold cis at h2
  rw [Complex.exp_pi_mul_I] at h2
  norm_num at h2

section Uniq

open LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm LQGMetric.MarkovExt LQGMetric.MarkovGerm InteractingSLE.Sobolev

/-- **The mean given a record is unique**, in every window. -/
theorem green_unique {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {U : Window}
    {h M M' : Ω → Fld U} {A : Ω → Set ℂ} (h1 : GreenGiven P G h M A) (h2 : GreenGiven P G h M' A) :
    ∀ᵐ x ∂P, M x = M' x := by
  have key : ∀ i : TestIdx U, ∀ q : ℚ, ∀ᵐ x ∂P, cis (q * M x (testFam i)) = cis (q * M' x (testFam i)) := by
    intro i q
    filter_upwards [(h1.2.2 ((q : ℝ) • testFam i)).symm.trans (h2.2.2 ((q : ℝ) • testFam i))] with x hx
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hx
    unfold charGaussian at hx
    rw [Complex.exp_sub, Complex.exp_sub] at hx
    have h3 := div_left_injective₀ (Complex.exp_ne_zero _) hx
    unfold cis
    rw [mul_comm, h3, mul_comm]
  filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 (key i)] with x hx
  apply sub_eq_zero.1
  ext φ
  exact eq_zero_off_of_testFam (T := M x - M' x) (A := ∅) (by simp)
    (fun i _ => by
      show M x (testFam i) - M' x (testFam i) = 0
      rw [eq_of_cis (hx i), sub_self]) φ (by simp)

end Uniq

/-! ### The banks of one sample -/

variable {n m : ℕ}

/-- The conclusion of `BanksOf` at one sample. -/
def BankAt (d : Survey n) (g : Fin n → Ray) (s : Schedule n m) (M : Fld d.b.U) : Prop :=
  ∀ j : Fin m, ∀ t : ℚ, (s j).atCut.containsTime t →
    let i := (s j).label
    let z := d.z i
    let U := around d.b.U z
    let e := (Ray.atClock U (g i) t).addIndex (-Request.origin d.b.U d.z g (List.ofFn s))
    Ray.live U (g i) t →
    ∀ f : ℂ → ℂ, ∀ R : ℝ, 0 < R →
      ContinuousOn f (closure (halfDisk R)) → InjOn f (closure (halfDisk R)) →
      DifferentiableOn ℂ f (halfDisk R) → MapsTo f (halfDisk R) (points (Schedule.outside d.b.U d.z g s)) →
      (∀ y ∈ Ioo (-R) R, f y - z ∈ e.trace t) →
      ∀ u ∈ Ioo 0 R, oddAcross u
        (fun w => hvalue M (f w) - (e.mean d.p t (f w - z) - d.θ i * d.p.σ))

/-- An earlier past of the ray lies in what the request sees. -/
theorem past_sub_seen {p : Seed} {U : Window} {z : ℂ} {g : Ray} (h : Rg p (around U z) g) {k k' : ℕ} {t s : ℝ}
    (ht : t ≤ Ray.endTime (around U z) g k) (hts : t ≤ s) (hs : s ≤ Ray.endTime (around U z) g k') :
    (· + z) '' (g k).trace t ⊆ (Ray.front U z g s).finiteTrace := by
  rw [seen_stage h hs, ← seen_stage h ht, seen_stage h (hts.trans hs)]
  refine image_mono (insert_subset_insert (image_mono ?_))
  exact Iic_subset_Iic.2 hts

variable {Ω : Type} [MeasurableSpace Ω] {d : Survey n} {P : Measure Ω} {r : SurveyRun d m Ω}

omit [MeasurableSpace Ω] in
theorem bank_at {x : Ω} (hp : d.p.good) (H : Reg r x) {M : Fld d.b.U} (hM : HarmonicDist M (points (r.complement x)))
    (hb : ∀ (i : Fin n) (q : ℚ) (k : ℕ), let e := r.γ x i k
      let T := stp (some q) (exhauster (around d.b.U (d.z i)) k) e
      e.hasBanks d.p T ∧ (points (r.complement x) ⊆ points d.b.U \ (· + d.z i) '' e.trace T →
        ∀ (f : ℂ → ℂ) (R : ℝ), Chart f R → (∀ y ∈ Ioo (-R) R, f (y : ℂ) - d.z i ∈ e.trace T) →
          MapsTo f (halfDisk R) (points (r.complement x)) → ∀ y ∈ Ioo (-R) R,
            Tendsto (fun w => hvalue M (f w) - (e.mean d.p T (f w - d.z i) - d.θ i * d.p.σ))
              (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝 0))) :
    BankAt d (r.γ x) (r.s x) (shift M (-(r.origin x : ℝ) * d.p.r)) := by
  intro j t hjt i z U e hlive f R hR hfc hfi hfd hfm hfr u hu
  have hrg : Rg d.p U (r.γ x i) := H.rg i
  obtain ⟨k, hk⟩ := id hlive
  obtain ⟨hbk, hT⟩ := hb i t k
  have hTt : stp (some (t : ℝ)) (exhauster U k) (r.γ x i k) = t := min_eq_left hk
  change (r.γ x i k).hasBanks d.p (stp (some (t : ℝ)) (exhauster U k) (r.γ x i k)) at hbk
  simp only [show stp (some ((t : ℚ) : ℝ)) (exhauster (around d.b.U (d.z i)) k) (r.γ x i k) = t from hTt] at hT
  rw [hTt] at hbk
  set g := r.γ x i k with hg
  have hat : Ray.atClock U (r.γ x i) t = g.absolute t :=
    hrg.level_absolute (Nat.sInf_le hk) (N25_1Fin.Rg.clock_le hlive)
  have hsp : SamePast g (g.absolute t) t := SamePast.absolute g t
  have h0 : Tendsto g.η atBot (𝓝 0) := (hrg.adm k).tendsto
  have hco : ContinuousOn g.η (Iic (t : ℝ)) := (hrg.adm k).continuous_η.continuousOn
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
  -- the window of the schedule lies in the one of the single request
  have hsub : points (r.complement x) ⊆ points d.b.U \ (· + z) '' g.trace t := by
    rw [H.points_complement]
    refine sdiff_subset_sdiff_right (subset_trans ?_ (subset_iUnion _ j))
    show _ ⊆ Request.seen _ _ _ _
    unfold Request.seen
    have hfull := H.full j
    have hfit := H.fits j
    match hcut : (r.s x j).atCut with
    | .seed => rw [hcut] at hjt; exact absurd hjt id
    | .full => exact absurd hcut hfull
    | .cut s =>
      rw [hcut] at hjt hfit
      obtain ⟨k', hk'⟩ := hfit
      exact past_sub_seen hrg hk hjt hk'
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

/-! ### A standard space -/

/-- **The mean on a standard space, with its banks.** -/
theorem banks_std (hP : StdAe P) (hF : Fit P r) (hpos : ∀ᵐ x ∂P, x ∈ r.positive) :
    ∃ M : Ω → Fld d.b.U, GreenGiven P (readSigma P r.R) r.field M (points ∘ r.complement) ∧
      ∀ᵐ x ∂P, BankAt d (r.γ x) (r.s x) (M x) := by
  have hreg := ae_reg hF
  obtain ⟨hs, ha, hc⟩ := hF
  have hf := hs.2.2.2
  have : IsProbabilityMeasure P := hf.2.1
  have : NeZero n := by
    obtain ⟨x, i, -⟩ := hpos.exists
    exact ⟨fun h => by subst h; exact (r.s x i).label.elim0⟩
  match compare hs.1 hf ha hpos with
  | ⟨M, ⟨_, hM⟩, hC⟩ =>
    have hrec := read_core (one_request d) (N30_2FinE.observed_thin d) N30_2FinD.seeds_removable
      (N30_1Proof.n30_1_of_n28_2 IGBlueprint.n28_2) N30_2FinC1.plane_mean N30_2FinC2.plane_unique hP hs ha hc hpos
      (fun s₁ => hC s₁) (N42_1Fin.readSigma_le _)
      (N42_1Fin.readSigma_mono_of (F := fun x => (Schedule.record d.b.U d.z (r.γ x) (r.s x) .all, d.b.gauge.pin (M x)))
        measurable_fst (ae_of_all _ fun _ => rfl)) hM
    have hmk : r.marked P fun x => shift (M x) (-(r.origin x : ℝ) * d.p.r) :=
      N30_2FinJ.marked_positive hs ha hpos hM hrec
    have hG := hmk.2.2.2.2.2.2.1
    rw [Measure.restrict_eq_self_of_ae_mem hpos] at hG
    refine ⟨_, hG, ?_⟩
    have hMh := hM.2.2.2.1
    have hb := fun (i : Fin n) (q : ℚ) (k : ℕ) =>
      sched_bank hs (A := r.complement) (fun s₁ => hC s₁) hMh (fun x => outside_le _ _ _ _) i (some q) k
    filter_upwards [hreg, hMh, ae_all_iff.2 fun i => ae_all_iff.2 fun q => ae_all_iff.2 (hb i q)] with x h1 h2 h3
    exact bank_at hs.1 h1 h2 h3

/-- **Step of node 30.4: the boundary values at the banks of the rays.** -/
theorem banks_of {n : ℕ} (d : Survey n) (m : ℕ) : BanksOf d m := by
  intro Ω _ P r M hF hmk
  obtain ⟨hs, ha, hc⟩ := id hF
  have hprob : IsProbabilityMeasure P := hs.2.2.2.2.1
  rcases seeds_or_positive ha with ⟨s₀, h0, hx⟩ | hpos
  · have hn : ∀ᵐ x ∂P, x ∉ r.positive := hx.mono fun x h => by
      rintro ⟨i, hi⟩
      rw [h] at hi; exact hi (h0 i)
    have e1 : P.restrict r.positive = 0 := Measure.restrict_eq_zero.2 (by simpa using ae_iff.1 hn)
    rw [e1]; simp
  have hG := hmk.2.2.2.2.2.2.1
  have e1 : P.restrict r.positive = P := Measure.restrict_eq_self_of_ae_mem hpos
  rw [e1] at hG ⊢
  obtain ⟨Ω', _, P', r', Ψ, hstd, hΨ, hP', hs', ha', hc', he⟩ := N30_2FinA1.canonical d m P r hs ha hc
  have hprob' : IsProbabilityMeasure P' := hs'.2.2.2.2.1
  have hpos' : ∀ᵐ y ∂P', y ∈ r'.positive := by
    rcases seeds_or_positive ha' with ⟨s₀, h0, hx⟩ | h
    · exfalso
      rw [← hP'] at hx
      obtain ⟨x, h1, h2, h3⟩ := (hpos.and (he.and (ae_of_ae_map hΨ hx))).exists
      obtain ⟨i, hi⟩ := h1
      rw [← h2.2.2, h3] at hi
      exact hi (h0 i)
    · exact h
  obtain ⟨M', hG', hb'⟩ := banks_std hstd ⟨hs', ha', hc'⟩ hpos'
  have hR' : AEMeasurable r'.R P' := N30_2Rec.aemeasurable_record_all ha'
  have eR : ∀ᵐ x ∂P, r'.R (Ψ x) = r.R x := he.mono fun x hx => by
    show Schedule.record _ _ _ _ _ = Schedule.record _ _ _ _ _
    rw [hx.2.1, hx.2.2]
  have eC : ∀ᵐ x ∂P, points (r'.complement (Ψ x)) = points (r.complement x) := he.mono fun x hx => by
    show points (Schedule.outside _ _ _ _) = points (Schedule.outside _ _ _ _)
    rw [hx.2.1, hx.2.2]
  have eF : ∀ᵐ x ∂P, r'.field (Ψ x) = r.field x := he.mono fun x hx => by
    show shift _ (-((Request.origin _ _ _ _ : ℤ) : ℝ) * _) = shift _ (-((Request.origin _ _ _ _ : ℤ) : ℝ) * _)
    rw [hx.1, hx.2.1, hx.2.2]
  have h2 := N30_2FinA2.green_pull hΨ hP' hR' hG'
  rw [N42_1Fin.readSigma_congr eR] at h2
  have h3 : GreenGiven P (readSigma P r.R) r.field (fun x => M' (Ψ x)) (points ∘ r.complement) := by
    refine ⟨h2.1, h2.2.1, fun φ => ?_⟩
    have h4 : (fun x => cis (r'.field (Ψ x) φ)) =ᵐ[P] fun x => cis (r.field x φ) :=
      eF.mono fun x hx => by beta_reduce; rw [hx]
    refine (condExp_congr_ae h4).symm.trans ((h2.2.2 φ).trans ?_)
    filter_upwards [eC] with x hx
    show charGaussian _ (greenCov (points (r'.complement (Ψ x))) φ φ) = _
    rw [hx]; rfl
  rw [← hP'] at hb'
  filter_upwards [green_unique hG h3, he, ae_of_ae_map hΨ hb'] with x h4 h5 h6 j t hj i z U e hl _
  rw [h5.2.1, h5.2.2, ← h4] at h6
  exact h6 j t hj hl

end IGBlueprint.Lib.N30_4Fin
