import IGBlueprint.Lib.N40_4FinRes

/-!
# Node 40.4: the field given the two walls and the past of the switched ray

`run_residual`: given the walls and the ray of a plan up to a fixed time `q`, the field of the sector is a harmonic function
off all three paths plus a free field with zero boundary values there.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_8Fin
open IGBlueprint.Lib.N22_1Fin (rayCode rayDecode RayPath rayDecode_good measurable_rayDecode measurable_rayCode rayDecode_rayCode good_absolute StopData Pit nearTest mass_nearTest)
open IGBlueprint.StrictPlan (run)

variable {p : Seed} {K : ℝ}

section
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {θ : Fin 2 → ℝ} {h : Ω → PlaneField}
  {γ₂ : Ω → Fin 2 → Ray} {e : Ω → Fin 2 → PlaneRay} {j : Ω → Fin 2 → ℤ} {γ : Ω → Fin 3 → Ray} {c : Ω → PlaneRay} {i : Ω → ℤ}

/-- The codes of the walls are read from the record. -/
theorem less_walls (S : N29_8Fin.Smp P p θ h γ₂ e j) (T : Tri P p γ (fun x => e x 0) (nu e j) c i) (q : ℝ) :
    readSigma P (rdc e j q) ≤ readSigma P (trc (fun x => e x 0) (nu e j) c q) := by
  obtain ⟨g, hg, hge⟩ := N29_7Fin.exists_dec S.good S.lt
  rw [← S.map_e 0] at hge
  have hF := T.aem_trc q
  set F := trc (fun x => e x 0) (nu e j) c q
  have hG : ∀ n : ℕ, AEMeasurable (fun z : Walls × RayPath => rayCode ((rayDecode (rayCode (z.1.2 n))).absolute q)) (P.map F) := fun n =>
    measurable_rayCode.comp_aemeasurable (N27_3K1.aemeas_absolute (measurable_rayDecode.comp (measurable_rayCode.comp
      ((measurable_pi_apply n).comp (measurable_snd.comp measurable_fst)))).aemeasurable
      (ae_of_all _ fun z => rayDecode_good _) aemeasurable_const)
  refine N26_1Fin.readSigma_mono (f := fun z : Walls × RayPath => (rayCode (g z.1.1),
    limUnder atTop fun n => (hG n).mk _ z)) ((measurable_rayCode.comp (hg.comp (measurable_fst.comp measurable_fst))).prodMk
      (StronglyMeasurable.limUnder fun n => (hG n).measurable_mk.stronglyMeasurable).measurable) ?_
  filter_upwards [ae_of_ae_map (S.meas_e 0) hge, ae_of_ae_map hF (ae_all_iff.2 fun n => (hG n).ae_eq_mk), T.shut] with x h1 h2 ⟨_, h3, _⟩
  refine Prod.ext (congrArg rayCode h1) (Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_))
  obtain ⟨N, hN⟩ := full_unbounded h3 q
  filter_upwards [eventually_ge_atTop N] with n hn
  refine Eq.trans ?_ (h2 n)
  show rayCode _ = rayCode ((rayDecode (rayCode ((nu e j x).sequence n))).absolute q)
  have hd : rayDecode (rayCode ((nu e j x).sequence n)) = (nu e j x).sequence n := rayDecode_rayCode (good_absolute h3.st.1 _)
  rw [hd]
  exact congrArg rayCode (absolute_late (hN n hn).le).symm

theorem vol_walls (S : N29_8Fin.Smp P p θ h γ₂ e j) : ∀ᵐ x ∂P, volume (range (e x 0).η) = 0 ∧ volume (range (nu e j x).η) = 0 := by
  have hd := N28_4Fin.ae_dimH_range S.good S.lt
  have hq : 1 + p.q / 8 < 2 := by linarith [S.lt]
  have h0 : ∀ k, ∀ᵐ x ∂P, volume (range (e x k).η) = 0 := fun k => by
    have h1 := hd
    rw [← S.map_e k] at h1
    exact (ae_of_ae_map (S.meas_e k) h1).mono fun x hx => volume_zero_of_dimH hq hx
  filter_upwards [h0 0, h0 1] with x h1 h2 using ⟨h1, h2⟩

end

variable {γ₂ : WPField p.r → Fin 2 → Ray} {e : WPField p.r → Fin 2 → PlaneRay} {j : WPField p.r → Fin 2 → ℤ}
  {γ : WPField p.r → Fin 3 → Ray} {c : WPField p.r → PlaneRay} {θ : Fin 2 → ℝ}

/-- **The residual of the survey.** The mean is known up to an integer. -/
theorem tri_survey (S : N29_8Fin.Smp (wpField p.r) p θ (fun x => x.rep) γ₂ e j)
    (T : Tri (wpField p.r) p γ (fun x => e x 0) (nu e j) c fun x => j x 0)
    (hloc : ∀ k, N40_2RepGrm.Local fun x => γ x k) (hrg : ∀ᵐ x ∂wpField p.r, ∀ k, N25_1Fin.Rg p ⊤ (γ x k))
    (hnt : ∀ᵐ x ∂wpField p.r, ∀ k m t, ∃ w ∈ (γ x k m).trace t, w ≠ 0) (q : ℝ) :
    ∃ (D pn : WPField p.r → PlaneField) (k : WPField p.r → ℤ), AEMeasurable D (wpField p.r) ∧
    AEMeasurable pn (wpField p.r) ∧ (∀ x, gr p (fun x => x.rep) j x - D x = shift (pn x) (k x * p.r)) ∧
    GreenGiven (wpField p.r) (readSigma (wpField p.r) fun x => (trc (fun x => e x 0) (nu e j) c q x, pn x)) D (fun _ => 0)
      (fun x => off3 (e x 0) (nu e j x) (c x) q) ∧
    ∀ᵐ x ∂wpField p.r, HarmonicDist (gr p (fun x => x.rep) j x - D x) (off3 (e x 0) (nu e j x) (c x) q) := by
  have := S.prob
  have hr := N21_3Fin.r_pos S.good
  let h : WPField p.r → PlaneField := fun x => x.rep
  set P := wpField p.r with hP
  set Z : WPField p.r → Reports 3 := fun x => Schedule.record ⊤ (fun _ => 0) (γ x) (tri q) .all with hZ
  set A : WPField p.r → Window := fun x => Schedule.outside ⊤ (fun _ => 0) (γ x) (tri q) with hA
  obtain ⟨M, hMm, hMh, hMg⟩ : ∃ M : WPField p.r → PlaneField, AEMeasurable M P ∧ (∀ᵐ x ∂P, HarmonicDist (M x) (points (A x))) ∧
      GreenGiven P (readSigma P fun x => (Z x, (reduceField p.r (M x)).rep)) (fun x => h x - M x) (fun _ => 0)
        (points ∘ A) := by
    obtain ⟨-, -, ⟨M, -, hM⟩, -⟩ := N40_2RepGrm.survey_field (p := p) hr hrg hnt hloc (T.adapted q) .all
    have e1 : {x : WPField p.r | Schedule.positive (tri q)} = univ := eq_univ_of_forall fun x => ⟨0, fun h => nomatch h⟩
    rw [e1, Measure.restrict_univ] at hM
    exact ⟨M, hM.2.1, hM.2.2.2.1, hM.2.2.2.2⟩
  have hout : ∀ᵐ x ∂P, points (A x) = off3 (e x 0) (nu e j x) (c x) q := T.out q
  have hrec : ∀ᵐ x ∂P, Z x = [e₀ (e x 0), e₁ (e x 0) (nu e j x), e₂ (e x 0) (c x) q] := T.recs.mono fun x hx => hx.2.2 q
  obtain ⟨G, hG, hGe⟩ := T.dec q
  set pn : WPField p.r → PlaneField := fun x => (reduceField p.r (M x)).rep with hpn
  have hpm : AEMeasurable pn P :=
    ((N21_2.measurable_rep hr).comp (show Measurable (reduceField (U := ⊤) p.r) from fun _ h => h)).comp_aemeasurable hMm
  have hle : readSigma P (fun x => (trc (fun x => e x 0) (nu e j) c q x, pn x)) ≤ readSigma P (fun x => (Z x, pn x)) := by
    refine N26_1Fin.readSigma_mono (f := fun y : Reports 3 × PlaneField => (G y.1, y.2))
      ((hG.comp measurable_fst).prodMk measurable_snd) ?_
    filter_upwards [hrec, hGe] with x h1 h2
    show (G (Z x), pn x) = _
    rw [h1, h2]
  have hle2 : readSigma P (fun x => (Z x, pn x)) ≤ ModField.instMeasurableSpace := N42_1Fin.readSigma_le (P := P) _
  choose m hm using fun x => N25_1Fin.exists_turn_rep hr (M x)
  refine ⟨fun x => h x - M x, pn, fun x => m x - j x 0, ?_, hpm, fun x => ?_, ?_, ?_⟩
  · have h1 := aem_fld S.meas_h hMm (aemeasurable_const (b := (0 : ℝ)))
    refine h1.congr (ae_of_all _ fun x => ?_)
    exact N25_2Pin.shift_zero _
  · refine DFunLike.ext _ _ fun φ => ?_
    have h1 : M x φ = pn x φ + m x * p.r * mass φ := by
      conv_lhs => rw [hm x]
      exact N25_2Pin.shift_apply _ _ _
    show shift (h x) (-(j x 0 : ℝ) * p.r) φ - (h x φ - M x φ) = _
    rw [N25_2Pin.shift_apply, N25_2Pin.shift_apply, h1]
    push_cast; ring
  · suffices h1 : GreenGiven P (readSigma P fun x => (trc (fun x => e x 0) (nu e j) c q x, pn x)) (fun x => h x - M x) (fun _ => 0)
        (points ∘ A) by
      refine ⟨h1.1, h1.2.1, fun φ => (h1.2.2 φ).trans ?_⟩
      filter_upwards [hout] with x hx
      show charGaussian _ (greenCov (points (A x)) φ φ) = _
      rw [hx]
    refine green_down hle hle2 hMg (fun φ => ?_)
    · have h2 : readSigma P (trc (fun x => e x 0) (nu e j) c q) ≤ readSigma P (fun x => (trc (fun x => e x 0) (nu e j) c q x, pn x)) :=
        N26_1Fin.readSigma_mono (f := Prod.fst) measurable_fst (ae_of_all _ fun _ => rfl)
      refine ((T.gc_known q φ).mono h2).congr ?_
      filter_upwards [hout] with x hx
      show _ = greenCov (points (A x)) φ φ
      rw [hx]
  · filter_upwards [hMh, hout] with x h1 h2
    have hO : IsOpen (off3 (e x 0) (nu e j x) (c x) q) := by rw [← h2]; exact (A x).isOpen
    obtain ⟨g, hg, hr⟩ := h1
    rw [h2] at hg hr
    refine ⟨fun z => g z + -(j x 0 : ℝ) * p.r, fun z hz => (hg z hz).add
      (InnerProductSpace.harmonicAt_const _), fun φ hφ => ?_⟩
    have h3 := hr φ hφ
    show shift (h x) (-(j x 0 : ℝ) * p.r) φ - (h x φ - M x φ) = _
    rw [N25_2Pin.shift_apply]
    have hgc : ContinuousOn g (off3 (e x 0) (nu e j x) (c x) q) := fun z hz => (hg z hz).1.continuousAt.continuousWithinAt
    have e2 : ∫ z, (g z + -(j x 0 : ℝ) * p.r) * φ z = (∫ z, g z * φ z) + ∫ z, -(j x 0 : ℝ) * p.r * φ z := by
      rw [← integral_add (integrable_mul hO hgc hφ) ((N25_1Fin.integrable_testC φ).const_mul _)]
      exact integral_congr_ae (ae_of_all _ fun z => by ring)
    rw [e2, ← h3, integral_const_mul]
    show _ = _ + _ * mass φ
    ring

/-- **The residual is free given the record and its own mean.** -/
theorem tri_safe (S : N29_8Fin.Smp (wpField p.r) p θ (fun x => x.rep) γ₂ e j)
    (T : Tri (wpField p.r) p γ (fun x => e x 0) (nu e j) c fun x => j x 0)
    (hloc : ∀ k, N40_2RepGrm.Local fun x => γ x k) (hrg : ∀ᵐ x ∂wpField p.r, ∀ k, N25_1Fin.Rg p ⊤ (γ x k))
    (hnt : ∀ᵐ x ∂wpField p.r, ∀ k m t, ∃ w ∈ (γ x k m).trace t, w ≠ 0) (q : ℝ) :
    ∃ D : WPField p.r → PlaneField, AEMeasurable D (wpField p.r) ∧
    GreenGiven (wpField p.r) (readSigma (wpField p.r) fun x => (trc (fun x => e x 0) (nu e j) c q x, gr p (fun x => x.rep) j x - D x))
      D (fun _ => 0) (fun x => off3 (e x 0) (nu e j x) (c x) q) ∧
    ∀ᵐ x ∂wpField p.r, HarmonicDist (gr p (fun x => x.rep) j x - D x) (off3 (e x 0) (nu e j x) (c x) q) := by
  have := S.prob
  have hJ := (N24_5.Closed.isEntrance S.good).2.1
  have hE : IsProbabilityMeasure (entrance p) := hJ.1
  obtain ⟨D, pn, k, hDm, hpm, hk, hg, hh⟩ := tri_survey S T hloc hrg hnt q
  obtain ⟨R, M, n, hRm, hS, hkn, hRg, -⟩ := S.one q
  refine ⟨D, hDm, ?_, hh⟩
  let h : WPField p.r → PlaneField := fun x => x.rep
  set P := wpField p.r with hP
  set F : WPField p.r → (Walls × RayPath) × PlaneField := fun x => (trc (fun x => e x 0) (nu e j) c q x, pn x) with hF
  have hFm : AEMeasurable F P := (T.aem_trc q).prodMk hpm
  have hle0 : readSigma P (trc (fun x => e x 0) (nu e j) c q) ≤ readSigma P F :=
    N26_1Fin.readSigma_mono (f := Prod.fst) measurable_fst (ae_of_all _ fun _ => rfl)
  have hle1 : readSigma P (rdc e j q) ≤ readSigma P F := (less_walls S T q).trans hle0
  have hle2 : readSigma P F ≤ ModField.instMeasurableSpace := N42_1Fin.readSigma_le (P := P) _
  have a1 := near_zero hle2 hDm (T.pit q (vol_walls S)) hg
  have a2 := near_zero (N42_1Fin.readSigma_le (P := P) _) hRm (A := fun x => (nu e j x).outside q) (by
    have h1 : ∀ᵐ y ∂P.map (frm p θ h e 1), Pit (y.1.outside q) := (S.law 1).2.symm ▸ N22_1Fin.ae_pit S.good hJ fun _ => q
    exact ae_of_ae_map (S.law 1).1 h1) hRg
  -- the integer
  set I : ℕ → WPField p.r → ℝ := fun i x => shift (M (frm p θ h e 1 x))
    ((j x 1 - j x 0 - n (frm p θ h e 1 x)) * p.r - θ 1 * p.σ) (nearTest i) - pn x (nearTest i) with hI
  have hIm : ∀ i, AEStronglyMeasurable[readSigma P F] (I i) P := fun i =>
    ((S.one_known q hS _).mono hle1).sub (aesm_read (f := fun y : (Walls × RayPath) × PlaneField => y.2 (nearTest i)) hFm
      ((LQGMetric.measurable_distOn_apply _).comp measurable_snd))
  have hlim : ∀ᵐ x ∂P, Tendsto (fun i => I i x) atTop (𝓝 (p.r * k x)) := by
    filter_upwards [a1, a2, hkn] with x h1 h2 h3
    have h4 := (h1.sub h2).add_const (p.r * k x)
    rw [sub_zero, zero_add] at h4
    refine h4.congr fun i => ?_
    have h5 := DFunLike.congr_fun h3 (nearTest i)
    have h6 := DFunLike.congr_fun (hk x) (nearTest i)
    rw [N25_2Pin.shift_apply, mass_nearTest] at h6
    change gr p h j x (nearTest i) - R x (nearTest i) = _ at h5
    change gr p h j x (nearTest i) - D x (nearTest i) = _ at h6
    simp only [hI]
    rw [← h5]
    linear_combination -h6
  have hkm : AEStronglyMeasurable[readSigma P F] (fun x => p.r * k x) P := by
    let N := fun i => (hIm i).mk (I i)
    refine ⟨fun x => limUnder atTop fun i => N i x,
      (@meas_limR (WPField p.r) (readSigma P F) _ fun i => (hIm i).stronglyMeasurable_mk.measurable).stronglyMeasurable, ?_⟩
    filter_upwards [hlim, ae_all_iff.2 fun i => (hIm i).ae_eq_mk] with x h1 h2
    exact (Tendsto.limUnder_eq (h1.congr h2)).symm
  have hFk : Measurable[readSigma P F] (hFm.mk F) := by
    intro B hB
    refine N22_1Fin.mem_readSigma.2 ⟨hFm.measurable_mk hB, B, hB, ?_⟩
    filter_upwards [hFm.ae_eq_mk] with x hx
    rw [hx]; rfl
  have hsafe : readSigma P (fun x => (trc (fun x => e x 0) (nu e j) c q x, gr p h j x - D x)) ≤ readSigma P F := by
    have hV : Measurable fun y : ((Walls × RayPath) × PlaneField) × ℝ => (y.1.1, shift y.1.2 y.2) := by
      refine (measurable_fst.comp measurable_fst).prodMk (N25_2.measurable_fld_iff.2 fun φ => ?_)
      simp only [N25_2Pin.shift_apply]
      exact ((LQGMetric.measurable_distOn_apply φ).comp (measurable_snd.comp measurable_fst)).add
        (measurable_snd.mul_const _)
    refine read_le (V := fun x => ((hFm.mk F x).1, shift (hFm.mk F x).2 (hkm.mk _ x)))
      (@Measurable.comp _ _ _ (_) _ _ _ _ hV (@Measurable.prodMk _ _ _ _ _ (_) _ _ hFk
        hkm.stronglyMeasurable_mk.measurable)) ?_
    filter_upwards [hFm.ae_eq_mk, hkm.ae_eq_mk] with x h1 h2
    rw [← h1, ← h2, hk x, mul_comm]
  refine green_down hsafe hle2 hg fun φ => (T.gc_known q φ).mono ?_
  exact N26_1Fin.readSigma_mono (f := Prod.fst) measurable_fst (ae_of_all _ fun _ => rfl)

/-- The points off the walls and the past of the ray of a plan. -/
def offRun (u : StrictPlan) (p : Seed) (q : ℝ) (x : WPField p.r) : Set ℂ :=
  offL (cds (walls p x, rayCode ((run u p (sectorField p x)).e.absolute q)))

/-- **The field given the walls and the past of the ray of a plan.** -/
theorem run_residual (hp : p.sector K) {u : StrictPlan} (hu : u.valid) (q : ℝ) :
    ∃ D : WPField p.r → PlaneField, AEMeasurable D (wpField p.r) ∧
    AEMeasurable (fun x => (walls p x, rayCode ((run u p (sectorField p x)).e.absolute q))) (wpField p.r) ∧
    AEMeasurable (sectorField p) (wpField p.r) ∧
    GreenGiven (wpField p.r) (readSigma (wpField p.r) fun x =>
      ((walls p x, rayCode ((run u p (sectorField p x)).e.absolute q)), sectorField p x - D x)) D (fun _ => 0) (offRun u p q) ∧
    ∀ᵐ x ∂wpField p.r, HarmonicDist (sectorField p x - D x) (offRun u p q x) := by
  obtain ⟨γ, e, j, γ₂, S, T, h1, h2, h3, h4⟩ := exists_tri hp hu
  obtain ⟨D, hD, hg, hh⟩ := tri_safe S T h1 h2 h3 q
  have e1 : ∀ᵐ x ∂wpField p.r, trc (fun x => e x 0) (nu e j) (fun x => (run u p (sectorField p x)).e) q x =
      (walls p x, rayCode ((run u p (sectorField p x)).e.absolute q)) := h4.mono fun x h => Prod.ext h.2.symm rfl
  have e2 : ∀ᵐ x ∂wpField p.r, offRun u p q x = off3 (e x 0) (nu e j x) (run u p (sectorField p x)).e q := by
    filter_upwards [T.offL q, e1] with x a1 a2
    rw [← a1, a2]; rfl
  have e3 : readSigma (wpField p.r) (fun x => (trc (fun x => e x 0) (nu e j) (fun x => (run u p (sectorField p x)).e) q x,
      gr p (fun x => x.rep) j x - D x)) = readSigma (wpField p.r) fun x =>
      ((walls p x, rayCode ((run u p (sectorField p x)).e.absolute q)), sectorField p x - D x) := by
    refine le_antisymm (N26_1Fin.readSigma_mono (f := id) measurable_id ?_) (N26_1Fin.readSigma_mono (f := id) measurable_id ?_)
    · filter_upwards [e1, h4] with x a1 a2
      exact Prod.ext a1.symm (by rw [a2.1]; rfl)
    · filter_upwards [e1, h4] with x a1 a2
      exact Prod.ext a1 (by rw [a2.1]; rfl)
  refine ⟨D, hD, (T.aem_trc q).congr e1, (aem_gr S).congr (h4.mono fun x h => h.1.symm), ?_, ?_⟩
  · rw [← e3]
    refine ⟨hg.1, hg.2.1, fun φ => (hg.2.2 φ).trans ?_⟩
    filter_upwards [e2] with x a1
    rw [a1]
  · filter_upwards [hh, e2, h4] with x a1 a2 a3
    have a4 : sectorField p x - D x = gr p (fun x => x.rep) j x - D x := by rw [a3.1]
    rw [a2, a4]; exact a1

end IGBlueprint.Lib.N40_4Fin
