import IGBlueprint.Lib.N66_3FinMas
import IGBlueprint.Lib.N48_3FinKrs

/-!
# Node 66.3: the laws at the observed times

`drv_det`: the driver up to a time is determined by the path up to this time. `Knl`: for each code a finer σ-algebra with a Gaussian kernel, whose means
are force means of the path up to a multiple of `p` at the edges. `Knl.lawn`: then the observed times have the laws `LawN` of node 48.3.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N66_3Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_4Fin
open IGBlueprint.Lib.N44_2Fin (Lab gp gp_of gp_mem hk data_congr)
open IGBlueprint.Lib.N40_4Fin (Rdb rd_of_det)
open IGBlueprint.Lib.N48_3Fin (Fe LawN force_congr nz_shift fe_tst fe_int)

theorem track_of {a c : HalfPath} {t : ℝ≥0} (h : ∀ s ≤ t, a.η s = c.η s) : a.track t = c.track t :=
  image_congr fun s hs => h s hs.2

/-- **The driver is determined by the path.** -/
theorem drv_det {a c : HalfPath} (hsa : StrictMono a.cap) (hsc : StrictMono c.cap) {W V : ℝ≥0 → ℝ} (hW : ∀ T, ∃ u, Drv a u W T) (hV : ∀ T, ∃ u, Drv c u V T)
    (cW : Continuous W) (cV : Continuous V) (h0 : W 0 = V 0) {T : ℝ≥0} (h : ∀ s ≤ T, a.η s = c.η s) : W T = V T := by
  rcases eq_or_ne T 0 with rfl | hT
  · exact h0
  have hT0 : 0 < T := pos_iff_ne_zero.2 hT
  have key : ∀ t < T, W t = V t := fun t ht => by
    obtain ⟨u, hu⟩ := hW T
    obtain ⟨v, hv⟩ := hV T
    have ha := hu.val
    obtain ⟨M, hM⟩ := (isCompact_Icc.image (ha.1.norm)).isBounded.bddAbove (s := (fun s => ‖a.η s‖) '' Icc 0 T)
    set z : ℂ := ((2 * max M 1 + 1 : ℝ) : ℂ) * Complex.I with hz
    have hzi : z.im = 2 * max M 1 + 1 := by simp [hz]
    have hz1 : z ∈ QuantumZipper.H \ Kf a T := mem_ext (le_max_of_le_right zero_le_one) (fun r hr => (hM ⟨r, ⟨zero_le, hr⟩, rfl⟩).trans (le_max_left _ _))
      (by rw [hzi]; positivity) (by rw [hz, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith [le_max_right M 1])
    have e : ∀ s ≤ T, a.track s = c.track s := fun s hs => track_of fun r hr => h r (hr.trans hs)
    have eK : ∀ s ≤ T, Kf a s = Kf c s := fun s hs => congrArg InteractingSLE.fillH (e s hs)
    have eG : ∀ s ≤ T, Gf a s = Gf c s := fun s hs => by unfold Gf; rw [eK s hs]
    have eC : ∀ s ≤ T, a.cap s = c.cap s := fun s hs => (data_congr (e s hs)).2.1
    have h1 := N29_8Fin.driver_lim hu hsa ht hz1
    have h2 := N29_8Fin.driver_lim hv hsc ht (z := z) (by rw [← eK T le_rfl]; exact hz1)
    have h3 := h1.congr' (f₂ := fun s => Gf c t z - 2 * ((c.cap s : ℂ) - c.cap t) / (Gf c s z - Gf c t z)) (by
      filter_upwards [Ioo_mem_nhdsGT ht] with s hs
      rw [eG t ht.le, eG s hs.2.le, eC t ht.le, eC s hs.2.le])
    exact Complex.ofReal_injective (tendsto_nhds_unique h3 h2)
  have hb : (𝓝[<] T).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    rw [closure_Iio' (a := T) ⟨0, hT0⟩]; exact self_mem_Iic
  have := hb
  exact tendsto_nhds_unique (l := 𝓝[<] T) (f := W) ((cW.tendsto T).mono_left nhdsWithin_le_nhds) (((cV.tendsto T).mono_left nhdsWithin_le_nhds).congr' (by
    filter_upwards [self_mem_nhdsWithin] with t ht using (key t ht).symm))

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {Y : Type} [MeasurableSpace Y] {c : ℕ → Ω → Y} {s : ℕ → ℝ≥0} {S : Set Ω} {E : ℕ → Set Ω}
  {T : ℕ → Ω → ℝ≥0} {X : Ω → HalfPath} {ω₀ : Ω}

/-- **The kernels at the observed times.** -/
structure Knl (P : Measure Ω) (c : ℕ → Ω → Y) (S : Set Ω) (E : ℕ → Set Ω) (T : ℕ → Ω → ℝ≥0) (X : Ω → HalfPath) (K : ℝ) (w : Word) (b p : ℝ)
    (f : Ω → HField) (W : Ω → ℝ≥0 → ℝ) (n : ℕ → Ω → ℤ) (ℋ : ℕ → MeasurableSpace Ω) (M : ℕ → Ω → HField) (D : ℕ → Ω → Set ℂ) : Prop where
  legal : w.legal
  pos : 0 < K
  gff : ∃ μ, GFF P f μ
  strict : ∀ ω ∈ S, StrictMono (X ω).cap
  drv : ∀ ω ∈ S, ∀ T, ∃ u, Drv (X ω) u (W ω) T
  cont : ∀ ω ∈ S, Continuous (W ω)
  zero : ∀ ω ∈ S, W ω 0 = 0
  num : ∀ i, ∀ ω ∈ S, ∀ ω' ∈ S, ω ∈ E i → c i ω = c i ω' → 0 < T i ω → n i ω = n i ω'
  fine : ∀ i, readSigma P (c i) ≤ ℋ i
  le : ∀ i, ℋ i ≤ mΩ
  mM : ∀ i, Measurable (M i)
  char : ∀ i φ, ∀ᵐ ω ∂P, condExp (ℋ i) P (fun ω => cis (f ω φ)) ω = charGaussian (M i ω φ) (greenCov (D i ω) φ φ)
  mean : ∀ i, ∀ ω ∈ S, ω ∈ E i → ∀ φ : HTest, (X ω).survives φ (T i ω) →
    M i ω φ = Fe (X ω) K w b (T i ω) (W ω (T i ω)) (n i ω * p) φ ∧ greenCov (D i ω) φ φ = greenCov ((X ω).exterior (T i ω)) φ φ

/-- **The harmonic parts of the kernels.** -/
structure Knh (P : Measure Ω) (S : Set Ω) (E : ℕ → Set Ω) (T : ℕ → Ω → ℝ≥0) (X : Ω → HalfPath) (W : Ω → ℝ≥0 → ℝ) (M : ℕ → Ω → HField)
    (D : ℕ → Ω → Set ℂ) : Prop where
  capc : ∀ ω ∈ S, (X ω).capContinuous (W ω)
  sub : ∀ i ω, D i ω ⊆ H
  opn : ∀ i, ∀ᵐ ω ∂P, IsOpen (D i ω)
  harm : ∀ i, ∀ᵐ ω ∂P, HarmonicDist (M i ω) (D i ω)
  ext : ∀ i, ∀ ω ∈ S, ω ∈ E i → (X ω).exterior (T i ω) ⊆ D i ω

theorem fe_congr {a c : HalfPath} {t : ℝ≥0} (h : a.track t = c.track t) (q : ℝ) (w : Word) (b W e : ℝ) (φ : HTest) :
    Fe a q w b t W e φ = Fe c q w b t W e φ := by
  unfold Fe; rw [force_congr h]

variable [IsProbabilityMeasure P] [StandardBorelSpace Ω] [StandardBorelSpace Y] {K : ℝ} {w : Word} {b p : ℝ}
    {f : Ω → HField} {W : Ω → ℝ≥0 → ℝ} {n : ℕ → Ω → ℤ} {ℋ : ℕ → MeasurableSpace Ω} {M : ℕ → Ω → HField} {D : ℕ → Ω → Set ℂ}
  (h : Obs P c s S E T X) (k : Knl P c S E T X K w b p f W n ℋ M D)
include h k

/-- The force mean with its mass is determined by the code. -/
theorem Knl.det (i : ℕ) {ω ω' : Ω} (hω : ω ∈ S) (hω' : ω' ∈ S) (hE : ω ∈ E i) (hc : c i ω = c i ω') (φ : HTest) :
    ((X ω).survives φ (T i ω) ↔ (X ω').survives φ (T i ω')) ∧ (X ω).exterior (T i ω) = (X ω').exterior (T i ω') ∧
      ((X ω).survives φ (T i ω) → M i ω φ = M i ω' φ ∧ greenCov (D i ω) φ φ = greenCov (D i ω') φ φ) := by
  obtain ⟨h1, h2, h3⟩ := h.det i ω hω ω' hω' hE hc
  have ht : (X ω).track (T i ω) = (X ω').track (T i ω) := track_of h3
  have hx : (X ω).exterior (T i ω) = (X ω').exterior (T i ω') := by rw [← h2]; exact (data_congr ht).1
  have hs : (X ω).survives φ (T i ω) ↔ (X ω').survives φ (T i ω') := by
    show tsupport φ ⊆ _ ↔ tsupport φ ⊆ _
    rw [hx]
  refine ⟨hs, hx, fun hs1 => ?_⟩
  obtain ⟨a1, a2⟩ := k.mean i ω hω hE φ hs1
  obtain ⟨b1, b2⟩ := k.mean i ω' hω' h1 φ (hs.1 hs1)
  refine ⟨?_, by rw [a2, b2, hx]⟩
  have hW : W ω (T i ω) = W ω' (T i ω) := drv_det (k.strict _ hω) (k.strict _ hω') (k.drv _ hω) (k.drv _ hω') (k.cont _ hω) (k.cont _ hω')
    ((k.zero _ hω).trans (k.zero _ hω').symm) h3
  rw [a1, b1, ← h2, ← hW, fe_congr ht]
  rcases eq_or_ne (T i ω) 0 with h0 | h0
  · have hv := h.val _ hω'
    have hs2 := hs.1 hs1
    rw [← h2] at hs2
    unfold Fe
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ tsupport φ
    · show _ * _ = _ * _
      rw [forceMean_eq hv _ _ _ _ _ (hs2 hz), forceMean_eq hv _ _ _ _ _ (hs2 hz), nz_shift hv fun h5 => ?_]
      rw [h0, cap_zero hv] at h5; exact absurd h5 (lt_irrefl _)
    · simp only [image_eq_zero_of_notMem_tsupport hz, mul_zero]
  · rw [k.num i ω hω ω' hω' hE hc (pos_iff_ne_zero.2 h0)]

theorem Knl.surv_ev (h0 : ω₀ ∈ S) (i : ℕ) {C : Set ℂ} (hC : IsCompact C) : MeasurableSet[readSigma P (c i)] (S ∩ (E i ∩ {ω | C ⊆ (X ω).exterior (T i ω)})) := by
  have h1 := (h.lab h0).surv i hC
  have h2 : MeasurableSet[readSigma P (c i)] S := by
    have := @MeasurableSet.compl _ _ (readSigma P (c i)) (N42_1Fin.readSigma_null (F := c i) Sᶜ h.good.compl h.full)
    rwa [compl_compl] at this
  have h3 := @MeasurableSet.inter _ (readSigma P (c i)) _ _ h2 h1
  convert h3 using 1
  ext ω
  refine and_congr_right fun hω => ?_
  show ω ∈ E i ∧ _ ↔ gp S ω₀ ω ∈ E i ∧ C ⊆ (X (gp S ω₀ ω)).exterior ((E i).indicator (T i) (gp S ω₀ ω))
  rw [gp_of hω]
  refine and_congr_right fun hE => ?_
  rw [indicator_of_mem hE]; rfl

/-- **The laws at the observed times.** -/
theorem Knl.lawn (h0 : ω₀ ∈ S) : LawN P (fun i => readSigma P (c i)) (fun i => gp S ω₀ ⁻¹' E i) (fun i ω => (E i).indicator (T i) (gp S ω₀ ω))
    (fun ω => X (gp S ω₀ ω)) K w b p f (fun i ω => W (gp S ω₀ ω) ((E i).indicator (T i) (gp S ω₀ ω)))
    (fun i ω => open scoped Classical in if 0 < (E i).indicator (T i) (gp S ω₀ ω) then n i (gp S ω₀ ω) else 0) := by
  classical
  have hL := h.lab h0
  have hm := gp_mem h0
  have ind : ∀ i ω, gp S ω₀ ω ∈ E i → (E i).indicator (T i) (gp S ω₀ ω) = T i (gp S ω₀ ω) := fun i ω h => indicator_of_mem h _
  have hW := drv_lab hL (fun ω => k.strict _ (hm ω)) (W := fun ω => W (gp S ω₀ ω)) (fun ω => k.drv _ (hm ω)) (fun ω => k.cont _ (hm ω)) fun ω => k.zero _ (hm ω)
  have hgm : ∀ i, @Measurable _ _ (readSigma P (c i)) (readSigma P (c i)) (gp S ω₀) := fun i => gp_meas h.good h.full ω₀
  -- the mean at a surviving test is known
  have hMk : ∀ i (φ : HTest), Measurable[readSigma P (c i)] fun ω => (S ∩ (E i ∩ {ω | tsupport φ ⊆ (X ω).exterior (T i ω)})).indicator (fun ω => M i ω φ) (gp S ω₀ ω) := fun i φ => by
    have hev := k.surv_ev h h0 i φ.hasCompactSupport.isCompact
    have hR : Measurable fun ω => M i ω φ := (LQGMetric.measurable_distOn_apply φ).comp (k.mM i)
    have h1 := ind_rdb (h.rd i (N42_1Fin.readSigma_le _ _ hev) hR (q := fun _ => True) (ae_of_all _ fun _ => trivial) fun ω a ω' b' _ _ c' d => by
      obtain ⟨g1, -, g3⟩ := k.det h i a b' c'.2.1 d φ
      exact ⟨⟨b', (h.det i ω a ω' b' c'.2.1 d).1, g1.1 c'.2.2⟩, (g3 c'.2.2).1⟩)
    exact @Measurable.comp _ _ _ (readSigma P (c i)) (readSigma P (c i)) _ _ _ h1 (hgm i)
  refine ⟨hL, k.gff, hW, fun i => ?_, fun i ω hi => ?_, fun i φ => ?_⟩
  · -- the mass
    set N : ℕ → Ω → ℝ := fun j ω => if hj : closedBall (hk j) 1 ⊆ (hWin : Set ℂ) then
      (S ∩ (E i ∩ {ω | tsupport (tst (hk j) hj) ⊆ (X ω).exterior (T i ω)})).indicator (fun ω => M i ω (tst (hk j) hj)) (gp S ω₀ ω) / N29_4Fin.mass else 0 with hN
    have hNm : ∀ j, Measurable[readSigma P (c i)] (N j) := fun j => by
      by_cases hj : closedBall (hk j) 1 ⊆ (hWin : Set ℂ)
      · simp only [hN, dite_eq_left hj]; exact (hMk i _).div_const _
      · simp only [hN, dite_eq_right hj]; exact @measurable_const _ _ _ (readSigma P (c i)) _
    have h1 := mass_lab hL i k.legal k.pos (b := b) (e := fun ω => n i (gp S ω₀ ω) * p) (hW i) hNm (fun ω hω j hj => by
      have hω : gp S ω₀ ω ∈ E i := hω
      rw [ind i ω hω] at hj ⊢
      have hj' : closedBall (hk j) 1 ⊆ (hWin : Set ℂ) := hj.trans sdiff_subset
      have hsv := tst_survives hj' hj
      simp only [hN, dite_eq_left hj']
      rw [indicator_of_mem (show gp S ω₀ ω ∈ S ∩ (E i ∩ {ω | tsupport (tst (hk j) hj') ⊆ (X ω).exterior (T i ω)}) from ⟨hm ω, hω, hsv⟩), (k.mean i _ (hm ω) hω _ hsv).1, fe_tst (h.val _ (hm ω)) hj' hj]
      exact mul_div_cancel_right₀ _ N29_4Fin.mass_pos.ne')
    convert h1 using 1
    funext ω
    by_cases hω : gp S ω₀ ω ∈ E i
    swap
    · rw [indicator_of_notMem (show ω ∉ gp S ω₀ ⁻¹' E i from hω), indicator_of_notMem fun h' => hω h'.1]
    rw [indicator_of_mem (show ω ∈ gp S ω₀ ⁻¹' E i from hω)]
    by_cases h2 : 0 < (E i).indicator (T i) (gp S ω₀ ω)
    · have hv := h.val _ (hm ω)
      have h3 : 0 < (X (gp S ω₀ ω)).cap ((E i).indicator (T i) (gp S ω₀ ω)) := by
        have := k.strict _ (hm ω) h2; rwa [cap_zero hv] at this
      have h4 : ω ∈ gp S ω₀ ⁻¹' E i ∩ {ω | 0 < (E i).indicator (T i) (gp S ω₀ ω) ∧ (X (gp S ω₀ ω)).edge .left ((E i).indicator (T i) (gp S ω₀ ω)) <
          (X (gp S ω₀ ω)).edge .right ((E i).indicator (T i) (gp S ω₀ ω))} := ⟨hω, h2, (n29_3 _ hv).2.2.2.2.2.2.1 _ h3⟩
      rw [indicator_of_mem h4, ite_eq_left h2]
    · rw [ite_eq_right h2, indicator_of_notMem fun h' => h2 h'.2.1]; simp
  · obtain ⟨u, hu⟩ := k.drv _ (hm ω) ((E i).indicator (T i) (gp S ω₀ ω))
    exact hu.mem _ le_rfl
  · -- the law
    set A : Set Ω := S ∩ (E i ∩ {ω | tsupport φ ⊆ (X ω).exterior (T i ω)}) with hA
    have hev : MeasurableSet[readSigma P (c i)] A := k.surv_ev h h0 i φ.hasCompactSupport.isCompact
    have hle := N42_1Fin.readSigma_le (P := P) (c i)
    set ψ := condExp (ℋ i) P (fun ω => cis (f ω φ)) with hψ
    have hψm : Measurable ψ := (stronglyMeasurable_condExp.mono (k.le i)).measurable
    have h1 : Measurable[readSigma P (c i)] (A.indicator ψ) := ind_rdb (h.rd i (hle _ hev) hψm (k.char i φ) fun ω a ω' b' q q' c' d => by
      obtain ⟨g1, -, g3⟩ := k.det h i a b' c'.2.1 d φ
      obtain ⟨g4, g5⟩ := g3 c'.2.2
      exact ⟨⟨b', (h.det i ω a ω' b' c'.2.1 d).1, g1.1 c'.2.2⟩, by
        rw [show ψ ω = _ from q, show ψ ω' = _ from q', g4, g5]⟩)
    obtain ⟨μ, hμ⟩ := k.gff
    have iF : Integrable (fun ω => cis (f ω φ)) P := by
      have := N44_2Fin.cis_int (P := P) (N29_8Fin.memLp_gff hμ φ).1 1
      simpa using this
    have e1 : condExp (readSigma P (c i)) P (fun ω => cis (f ω φ)) =ᵐ[P] condExp (readSigma P (c i)) P ψ := (condExp_condExp_of_le (k.fine i) (k.le i)).symm
    have iψ : Integrable ψ P := integrable_condExp
    have e2 := condExp_indicator iψ hev
    have e3 : condExp (readSigma P (c i)) P (A.indicator ψ) = A.indicator ψ := condExp_of_stronglyMeasurable hle h1.stronglyMeasurable (iψ.indicator (hle _ hev))
    filter_upwards [e1, e2, k.char i φ, h.ae] with ω a1 a2 a3 a4 a5 a6
    have a5 : gp S ω₀ ω ∈ E i := a5
    rw [ind i ω a5] at a6 ⊢
    rw [gp_of a4] at a5 a6 ⊢
    have hωA : ω ∈ A := ⟨a4, a5, a6⟩
    rw [e3, indicator_of_mem hωA, indicator_of_mem hωA] at a2
    rw [a1, ← a2, show ψ ω = _ from a3, (k.mean i ω a4 a5 φ a6).1, (k.mean i ω a4 a5 φ a6).2]
    congr 1
    by_cases h2 : 0 < T i ω
    · rw [ite_eq_left h2]
    · have h3 : T i ω = 0 := le_antisymm (not_lt.1 h2) bot_le
      rw [ite_eq_right h2]
      have hv := h.val _ a4
      unfold Fe
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      by_cases hz : z ∈ tsupport φ
      · show _ * _ = _ * _
        rw [forceMean_eq hv _ _ _ _ _ (a6 hz), forceMean_eq hv _ _ _ _ _ (a6 hz), nz_shift hv fun h5 => ?_]
        rw [h3, cap_zero hv] at h5; exact absurd h5 (lt_irrefl _)
      · simp only [image_eq_zero_of_notMem_tsupport hz, mul_zero]

end IGBlueprint.Lib.N66_3Fin
