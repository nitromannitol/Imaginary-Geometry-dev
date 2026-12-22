import IGBlueprint.Lib.N25_6FinChn
import IGBlueprint.Lib.N22_1FinMean
import IGBlueprint.Lib.N28_1FinClose
import IGBlueprint.Lib.N24_1FinPlane
import IGBlueprint.Lib.N30_2FinReflect
import IGBlueprint.Lib.N25_6FinGsn

/-!
# Node 25.6: the mean of the proper field on the bank

`PlRec`: the data of a plane ray at the time `s` with a usable unforced opening at its tip.
`mean_reads`: the grounded mean, read in the opening with the correction of the frozen comparison,
has on the bank of the middle cap the boundary height of the chordal word.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology Metric TopologicalSpace
open scoped NNReal ENNReal ComplexConjugate Classical

namespace IGBlueprint.Lib.N25_6Fin

open IGBlueprint LQGMetric IGBlueprint.Lib IGBlueprint.Lib.N24_1Fin
open IGBlueprint.Lib.N21_2Fin (IsPush)
open IGBlueprint.Lib.N22_1Fin (Pit Anch)
open IGBlueprint.Lib.N4_1Chain (clos)

/-! ### The boundary of the exterior chart -/

/-- Near the circle the exterior chart is near the trace. -/
theorem near_trace {e : PlaneRay} (he : e.generated) (s : ℝ) {O : Set ℂ} (hO : IsOpen O)
    (hK : e.trace s ⊆ O) {ζ : ℂ} (hζ : ‖ζ‖ = 1) : ∀ᶠ v in 𝓝[D] ζ, localCoord (e.inv s) v ∈ O := by
  have hf := N21_2Fin.rd he s
  have hzc : pt ζ ∈ unitCircle := ⟨ζ, by simpa [circle] using hζ, rfl⟩
  have hfr := ArcNonconstancy.mapsTo_frontier hf.1 hzc
  have hcl : IsClosed (pt '' e.trace s) := (N28_1Fin.isCompact_trace he s).image
    OnePoint.continuous_coe |>.isClosed
  have h1 : e.inv s (pt ζ) ∈ pt '' e.trace s := by
    have := N23_1Fin.frontier_component_subset hcl.isOpen_compl _ hfr
    rwa [compl_compl] at this
  have h2 : pt '' O ∈ 𝓝 (e.inv s (pt ζ)) :=
    (OnePoint.isOpenEmbedding_coe.isOpenMap _ hO).mem_nhds (image_mono hK h1)
  have h3 : Tendsto (fun v : ℂ => e.inv s (pt v)) (𝓝[D] ζ) (𝓝 (e.inv s (pt ζ))) := by
    refine (hf.1.2 _ (ArcNonconstancy.unitCircle_subset hzc)).tendsto.comp ?_
    refine tendsto_nhdsWithin_iff.2 ⟨OnePoint.continuous_coe.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with v hv
    exact subset_closure ⟨v, hv, rfl⟩
  filter_upwards [h3 h2] with v hv
  obtain ⟨w, hw, e1⟩ := hv
  show value (e.inv s (pt v)) ∈ O
  rw [show e.inv s (pt v) = pt w from e1.symm]; exact hw

/-- The opening map at a real point. -/
theorem tendsto_f_real {o : Opening} (hz : 0 < o.z.im) (u : ℝ) :
    Tendsto o.f (𝓝[H] (u : ℂ)) (𝓝[D] (o.f u)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · refine ((continuousOn_f hz) (u : ℂ) (by simp)).tendsto.mono_left (nhdsWithin_mono _ ?_)
    intro w hw; exact le_of_lt (show 0 < w.im from hw)
  · filter_upwards [self_mem_nhdsWithin] with w hw using f_mem_D hz hw

/-! ### The profile at the bank -/

theorem continuousOn_prof {l : ℂ → ℂ} {A : Cap} (hl : ContinuousOn l (dbl A)) (α b : ℝ) :
    ContinuousOn (prof l α b) (dbl A) := by
  have h1 : ContinuousOn (fun w => l (conj w)) (dbl A) :=
    hl.comp Complex.continuous_conj.continuousOn fun w hw => conj_mem_dbl hw
  have e : prof l α b = fun w => α * ((l w).im - (l (conj w)).im) + b * ((l w).re - (l (conj w)).re) :=
    funext fun w => prof_eq l α b w
  rw [e]
  exact (continuousOn_const.mul ((Complex.continuous_im.comp_continuousOn hl).sub
    (Complex.continuous_im.comp_continuousOn h1))).add (continuousOn_const.mul
      ((Complex.continuous_re.comp_continuousOn hl).sub (Complex.continuous_re.comp_continuousOn h1)))

theorem prof_real (l : ℂ → ℂ) (α b u : ℝ) : prof l α b u = 0 := by
  have h := prof_conj l α b (u : ℂ)
  rw [Complex.conj_ofReal] at h
  linarith

variable {o o' : Opening} {N : Nest}

theorem Bank.real_mem (h : Bank o N o') {u : ℝ} (hu : u ∈ tsupport (bumpIn o'.interval)) :
    (u : ℂ) ∈ clos N.middle := by
  obtain ⟨hI, hδ, -, -, hψ, -, -⟩ := BankTest.bump_spec h.valid
  have hu' := hψ hu
  have hd := hδ.1
  rw [hI] at hu'
  have h1 := (hδ.2 u ⟨hu'.1.le, hu'.2.le⟩).1.2
  have h2 : halfDisk (2 * o'.R) ∈ 𝓝[H] (u : ℂ) :=
    N30_2Fin.halfDisk_mem_nhdsWithin (abs_lt.1 h1)
  have h3 : (𝓝[H] (u : ℂ)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, show closure (IGBlueprint.H : Set ℂ) = {z | 0 ≤ z.im} from
      Complex.closure_setOfPred_lt_im 0]
    simp
  rw [clos_eq_closure]
  refine mem_closure_iff_frequently.2 ?_
  refine (Eventually.frequently (f := 𝓝[H] (u : ℂ)) ?_).filter_mono nhdsWithin_le_nhds
  filter_upwards [h2] with w hw
  exact h.sub (by rw [BankTest.points_hCap]; exact hw)

/-! ### The record of a plane ray with an opening -/

/-- The correction of the middle cap in the plane. -/
def tm (p : Seed) (e : PlaneRay) (s : ℝ) (o : Opening) (N : Nest) (z : ℂ) : ℝ :=
  o.windowTerm N p.q p.b z - e.chartTerm p s (fx e s o z)

/-- A plane ray at the time `s` with a usable unforced opening at its tip. -/
structure PlRec (p : Seed) (e : PlaneRay) (s : ℝ) (U : Window) (o : Opening) (N : Nest) : Prop where
  hp : p.good
  gen : e.generated
  pit : Pit (e.outside s)
  adm : ZBAdmissible U
  sub : e.trace s ⊆ points U
  a : o.a = e.lifted p.ρ s
  use : o.usable N
  unf : o.unforced
  maps : MapsTo (fx e s o) (points N.middle.inside) (points U)

namespace PlRec

variable {p : Seed} {e : PlaneRay} {s : ℝ} {U : Window} (h : PlRec p e s U o N)
include h

theorem calib : o.calibration p.q p.b p.C = 0 :=
  calibration_zero h.hp h.use.1 h.unf (((h.gen s).2.2.2 s le_rfl).1) h.a

/-- The mean in the opening is the chordal mean up to a term which vanishes at the bank. -/
theorem term_value : ∃ F : ℂ → ℝ, ContinuousOn F (points N.middle.inside) ∧
    (∀ u : ℝ, (u : ℂ) ∈ clos N.middle → Tendsto F (𝓝[H] (u : ℂ)) (𝓝 0)) ∧
    ContinuousOn (tm p e s o N) (points N.middle.inside) ∧
    ∀ z ∈ points N.middle.inside,
      e.mean p s (fx e s o z) + tm p e s o N z = o.word.mean p.q z + F z := by
  obtain ⟨l, hl, h0, hw⟩ := exists_branch h.use
  have hN := h.use.2.1
  have hO := hN.2.2.1
  have hMO := hN.2.2.2.2
  have hV := middle_le hN
  have hmO : points N.middle.inside ⊆ clos N.outer := fun z hz =>
    clos_mono hMO (subset_closure ⟨z, hz, rfl⟩)
  have hF := continuousOn_prof hl (o.a.strength p.q) p.b
  have hwt : ∀ z ∈ points N.middle.inside, o.windowTerm N p.q p.b z =
      o.word.mean p.q z + prof l (o.a.strength p.q) p.b z - o.a.harmonic p.q p.C (o.f z) := by
    intro z hz
    have := windowTerm_eq h.use hl h0 hw p.q p.b p.C (hmO hz) (hV hz)
    rwa [h.calib, sub_zero] at this
  have hfm := f_mid h.use
  have hFm := hF.mono (hmO.trans (clos_sub_dbl hO))
  have hfc := (opening_conf h.use).1.continuousOn
  have hch : ContinuousOn (fun z => e.chartTerm p s (fx e s o z)) (points N.middle.inside) := by
    have h1 := (N21_2Fin.contOn_chart_back h.gen p s).comp hfc hfm
    have h2 := h1.neg
    refine h2.congr fun z _ => ?_
    show _ = - -_
    rw [neg_neg]; rfl
  have hhar : ContinuousOn (fun z => o.a.harmonic p.q p.C (o.f z)) (points N.middle.inside) := by
    refine (N21_3.harmonicOnNhd_harmonic o.a p.q p.C).continuousOn.comp hfc fun z hz => ?_
    have := hfm hz
    rw [PlaneTurn.points_punctured] at this
    exact this.1
  refine ⟨prof l (o.a.strength p.q) p.b, hFm, fun u hu => ?_, ?_, fun z hz => ?_⟩
  · have h1 := dbl_sub_interior hO hMO (clos_sub_dbl hN.2.1 hu)
    have h2 := (hF.continuousAt (mem_interior_iff_mem_nhds.1 h1)).tendsto
    rw [prof_real] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  · refine ContinuousOn.sub ?_ hch
    exact ((((N2_2Integrand.continuousOn_mean o.word p.q).mono hV).add hFm).sub hhar).congr hwt
  · have hf := N21_2Fin.rd h.gen s
    have h1 := hfm hz
    rw [N21_2Fin.points_punctured] at h1
    have h2 : fx e s o z ∈ e.exterior s := (fx_conf h.use h.gen).2.2 hz
    have h3 : e.mean p s (fx e s o z) = e.extMean p s (fx e s o z) := ite_eq_left h2
    have h4 : e.jCoord s (fx e s o z) = o.f z := N21_3.jCoord_chart hf h1
    rw [h3, PlaneRay.extMean, h4, ← h.a, tm, hwt z hz]
    ring

/-- The push of the bank reaches the trace. -/
theorem near {φ : ℕ → Test U} (hB : Bank o N o')
    (hs : ∀ n, tsupport (φ n : ℂ → ℝ) ⊆ fx e s o '' tsupport (bank N o' n : ℂ → ℝ))
    {O : Set ℂ} (hO : IsOpen O) (hK : e.trace s ⊆ O) :
    ∀ᶠ n in atTop, tsupport (φ n : ℂ → ℝ) ⊆ O := by
  have hz : 0 < o.z.im := (geo_of_valid h.use.1).z_pos
  have h1 := hB.support (A := {z | fx e s o z ∈ O}) fun u _ =>
    (tendsto_f_real hz u) (near_trace h.gen s hO hK (norm_f_real hz u))
  filter_upwards [h1] with n hn
  exact (hs n).trans (image_subset_iff.2 hn)

/-- **The mean on the bank.** -/
theorem mean_reads (hB : Bank o N o') {m : ℂ → ℝ} (hm : Harmonic (points U) m) {M : Fld U}
    (hM : e.grounded p m s M) {φ : ℕ → Test U}
    (hφ : ∀ n, IsPush (fx e s o) N.middle.inside (bank N o' n) (φ n))
    (hs : ∀ n, tsupport (φ n : ℂ → ℝ) ⊆ fx e s o '' tsupport (bank N o' n : ℂ → ℝ))
    (hv : ∀ n, greenCov (points U \ e.trace s) (φ n) (φ n) ≤
      greenCov QuantumZipper.H (bank N o' n) (bank N o' n)) :
    Tendsto (fun n => M (φ n) + ∫ z, tm p e s o N z * bank N o' n z) atTop
      (𝓝 (o.word.heights p.q o'.x)) := by
  obtain ⟨hd, hi, hex⟩ := fx_conf h.use h.gen (s := s)
  have hKc := N28_1Fin.isCompact_trace h.gen s
  have hKcl := hKc.isClosed
  obtain ⟨ψ, hψ⟩ := N26_1Fin.exists_plateau hKc h.sub
  obtain ⟨S, hS⟩ := N26_1Fin.exists_source (p := p) hKcl hm hM.1.1 hψ
  obtain ⟨O, hO, hKO, hO1⟩ := hψ.2.2.2
  obtain ⟨F, hFc, hF0, htc, hval⟩ := h.term_value
  have hNv := h.use.2.1
  have hsub : ∀ n, tsupport (φ n : ℂ → ℝ) ⊆ points U \ e.trace s := fun n y hy => by
    obtain ⟨z, hz, rfl⟩ := hs n hy
    have hz' := (bank N o' n).tsupport_subset hz
    exact ⟨h.maps hz', N21_3.exterior_subset_outside (N21_2Fin.rd h.gen s) (hex hz')⟩
  let A : Window := ⟨points U \ e.trace s, U.isOpen.sdiff hKcl⟩
  have hAU : A ≤ U := fun z hz => hz.1
  -- the source term
  have hsrc : Tendsto (fun n => greenCov (points U \ e.trace s) (e.sourceTerm p s m ψ) (φ n)) atTop
      (𝓝 0) := by
    obtain ⟨C, hC, hvar⟩ := hB.variance
    have h1 : Tendsto (fun n : ℕ => √(greenCov (points A) S S) * √(C * (1 / 2 : ℝ) ^ n)) atTop
        (𝓝 0) := by
      have h2 : Tendsto (fun n : ℕ => C * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
          (by norm_num : (1 / 2 : ℝ) < 1)).const_mul C
      have h3 := ((Real.continuous_sqrt.tendsto _).comp h2).const_mul √(greenCov (points A) S S)
      simpa using h3
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [hvar] with n hn
    have h4 := N22_1Fin.cs_green h.adm hAU S (φ n)
    rw [show (S : ℂ → ℝ) = e.sourceTerm p s m ψ from funext hS] at h4
    rw [Real.norm_eq_abs]
    refine h4.trans ?_
    rw [show (S : ℂ → ℝ) = e.sourceTerm p s m ψ from funext hS]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ((hv n).trans hn)) (Real.sqrt_nonneg _)
  -- the chordal mean
  have hmain : Tendsto (fun n => ∫ z, (o.word.mean p.q z + F z) * bank N o' n z) atTop
      (𝓝 (o.word.heights p.q o'.x)) := by
    refine hB.tendsto_value (((N2_2Integrand.continuousOn_mean o.word p.q).mono
      (middle_le hNv)).add hFc) fun u hu => ?_
    obtain ⟨-, h1, h2⟩ := hB.mem_interval hu
    have h3 := ((N2_2Integrand.mean_ext o.word p.q).2.2 u h1).add (hF0 u (hB.real_mem hu))
    rw [add_zero] at h3
    rw [← h2 p.q]
    exact h3
  have hsum := hsrc.add hmain
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [h.near hB hs hO hKO] with n hn
  have e1 : M (φ n) = (∫ y, e.mean p s y * φ n y) +
      greenCov (points U \ e.trace s) (e.sourceTerm p s m ψ) (φ n) := by
    rw [hM.2 ψ hψ (φ n) (hsub n)]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    show (m y + ψ y * (e.mean p s y - m y)) * φ n y = _
    by_cases hy : y ∈ tsupport (φ n : ℂ → ℝ)
    · rw [hO1 (hn hy)]; ring
    · have h0 : φ n y = 0 := image_eq_zero_of_notMem_tsupport hy
      show _ = e.mean p s y * φ n y
      rw [h0, mul_zero, mul_zero]
  have e2 := (hφ n).integral hd hi h.maps (e.mean p s)
  have hc1 : ContinuousOn (fun z => e.mean p s (fx e s o z)) (points N.middle.inside) := by
    have h1 := (((N2_2Integrand.continuousOn_mean o.word p.q).mono (middle_le hNv)).add hFc).sub htc
    refine h1.congr fun z hz => ?_
    show _ = o.word.mean p.q z + F z - tm p e s o N z
    rw [← hval z hz]; ring
  have i1 := N4_6FieldCompose.integrable_mul_test hc1 (bank N o' n)
  have i2 := N4_6FieldCompose.integrable_mul_test htc (bank N o' n)
  have e3 : ∫ z, (o.word.mean p.q z + F z) * bank N o' n z =
      (∫ z, e.mean p s (fx e s o z) * bank N o' n z) + ∫ z, tm p e s o N z * bank N o' n z := by
    rw [← integral_add i1 i2]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show (o.word.mean p.q z + F z) * bank N o' n z =
      e.mean p s (fx e s o z) * bank N o' n z + tm p e s o N z * bank N o' n z
    by_cases hz : z ∈ points N.middle.inside
    · rw [← hval z hz]; ring
    · have h0 : bank N o' n z = 0 :=
        image_eq_zero_of_notMem_tsupport fun h' => hz ((bank N o' n).tsupport_subset h')
      rw [h0]; ring
  rw [e1, e2, e3]
  ring

/-- **A Gaussian field with the grounded mean has the correct reading.** -/
theorem ae_reads (hB : Bank o N o') {m : ℂ → ℝ} (hm : Harmonic (points U) m) {M : Fld U}
    (hM : e.grounded p m s M) {Ω : Type} [MeasurableSpace Ω] {Γ : Measure Ω} [IsProbabilityMeasure Γ]
    {g : Ω → Fld U} (hg : Measurable g)
    (hc : ∀ φ : Test U, ∫ x, cis (g x φ) ∂Γ =
      charGaussian (M φ) (greenCov (points U \ e.trace s) φ φ)) :
    ∀ᵐ x ∂Γ, Tendsto (fun n => pullAdd N.middle.inside (fx e s o) (tm p e s o N) (g x)
      (bank N o' n)) atTop (𝓝 (o.word.heights p.q o'.x)) := by
  obtain ⟨hd, hi, -⟩ := fx_conf h.use h.gen (s := s)
  choose φ hφ hs hv using fun n => exists_chain h.use h.gen h.pit h.maps (bank N o' n)
  obtain ⟨C, hC, hvar⟩ := hB.variance
  obtain ⟨-, -, -, htc, -⟩ := h.term_value
  let A : Window := ⟨points U \ e.trace s, U.isOpen.sdiff (N28_1Fin.isCompact_trace h.gen s).isClosed⟩
  have h1 := tendsto_read (A := A) h.adm (fun z hz => hz.1) hg hc φ
    (hvar.mono fun n hn => (hv n).trans hn)
  have h2 := h.mean_reads hB hm hM hφ hs hv
  filter_upwards [h1] with x hx
  have h3 := hx.add h2
  rw [zero_add] at h3
  refine h3.congr fun n => ?_
  rw [(hφ n).apply hd hi h.maps htc]
  ring

end PlRec

end IGBlueprint.Lib.N25_6Fin
