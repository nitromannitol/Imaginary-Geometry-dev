import IGBlueprint.Lib.N37_3Transfer
import IGBlueprint.Lib.N37_3Norm

/-!
# Node 37.3: the stopped stage is good on the cap event

Item 1 of report 04955. Along the fast collar subsequence, almost surely on the event that the
stopped stage has not met the inner edge of cap `j`, the stopped stage is in `goodS`:
* its chart domain holds every collar test (`collar_stopped`);
* the deterministic part `dk` of the observation converges. Indeed `h ψ_k − b_k` converges
  (`ae_tendsto_of_fast` under the law of mean `u₀`), and it is the Gaussian part
  `(F − regular (meanK a)) (pullT a ψ_k)` plus `dk a k`. The Gaussian part converges under the
  conditional law `gffLaw (meanK a)` (`fast_pullT`, `ae_tendsto_of_fast`), hence under the joint
  law (`ae_pair_of_given`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N37_3Gd

open IGBlueprint QuantumZipper IGBlueprint.Lib.N37_3Gm IGBlueprint.Lib.N37_3Nm

/-! ### Almost sure statements through a disintegration -/

/-- **A joint event whose every section is conditionally almost sure is almost sure.** -/
theorem ae_pair_of_given {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    {Q : Measure Ω} [IsFiniteMeasure Q] {Z : Ω → X} {F : Ω → Y} {K : X → Measure Y}
    (hZ : Measurable Z) (hF : Measurable F) (hK : Measurable K) [∀ x, IsProbabilityMeasure (K x)]
    (h : Given Q Z F K) {C : Set (X × Y)} (hC : MeasurableSet C)
    (hsec : ∀ x, ∀ᵐ y ∂K x, (x, y) ∈ C) : ∀ᵐ ω ∂Q, (Z ω, F ω) ∈ C := by
  have hm : Measurable (Cᶜ.indicator fun _ : X × Y => (1 : ℝ≥0∞)) :=
    measurable_const.indicator hC.compl
  have hin : ∀ x, ∫⁻ y, Cᶜ.indicator (fun _ => (1 : ℝ≥0∞)) (x, y) ∂K x = 0 := fun x => by
    have e : (fun y => Cᶜ.indicator (fun _ => (1 : ℝ≥0∞)) (x, y)) =ᵐ[K x] 0 :=
      (hsec x).mono fun y hy => indicator_of_notMem (show (x, y) ∉ Cᶜ from fun h' => h' hy) _
    rw [lintegral_congr_ae e]
    simp
  have h0 := N37_3Kr.lintegral_pair hZ hF hK h hm
  simp only [hin, lintegral_zero] at h0
  have hae := (lintegral_eq_zero_iff (hm.comp (hZ.prodMk hF))).1 h0
  filter_upwards [hae] with ω hω
  by_contra hn
  have h1 : Cᶜ.indicator (fun _ : X × Y => (1 : ℝ≥0∞)) (Z ω, F ω) = 1 := indicator_of_mem hn _
  have h2 : Cᶜ.indicator (fun _ : X × Y => (1 : ℝ≥0∞)) (Z ω, F ω) = 0 := hω
  rw [h1] at h2
  exact one_ne_zero h2

/-! ### Fast pairings converge under every law with a regular mean -/

/-- **Pairings with summable `L²` steps converge almost surely**, after removing the mean. -/
theorem ae_tendsto_of_fast {m : ℂ → ℝ} (hm : LocallyIntegrableOn m (points hWin))
    {φ : ℕ → HTest}
    (hfast : ∀ k, eLpNorm (fun T : HField => T (φ (k + 1)) - T (φ k)) 2 nu0 ≤
      (1 / 2 : ℝ≥0∞) ^ k) :
    ∀ᵐ F ∂gffLaw hWin m, ∃ l, Tendsto (fun k => F (φ k) - regular hWin m (φ k)) atTop (𝓝 l) := by
  obtain ⟨-, -, hae, -⟩ := fast_coordinate φ hfast
  have hS : MeasurableSet {F : HField |
      ∃ l, Tendsto (fun k => F (φ k) - regular hWin m (φ k)) atTop (𝓝 l)} :=
    measurableSet_exists_tendsto fun k => (N25_2.measurable_eval _).sub_const _
  rw [N37_3.gffLaw_eq_map_add hm]
  refine (ae_map_iff (N25_2.measurable_add_fld _).aemeasurable hS).2 ?_
  filter_upwards [hae] with T hT
  refine ⟨Yl φ T, hT.congr fun k => ?_⟩
  show T (φ k) = (T + regular hWin m) (φ k) - regular hWin m (φ k)
  rw [ContinuousLinearMap.add_apply, add_sub_cancel_right]

/-- **The pulled tests keep fast steps** when the chart domain holds every test. -/
theorem fast_pullT (a : Stage) {ψ : ℕ → HTest} (hdom : ∀ k, tsupport (ψ k) ⊆ (chartS a).dom)
    (hfast : ∀ k, eLpNorm (fun T : HField => T (ψ (k + 1)) - T (ψ k)) 2 nu0 ≤
      (1 / 2 : ℝ≥0∞) ^ k) (k : ℕ) :
    eLpNorm (fun T : HField => T (pullT a (ψ (k + 1))) - T (pullT a (ψ k))) 2 nu0 ≤
      (1 / 2 : ℝ≥0∞) ^ k := by
  have e : (fun T : HField => T (pullT a (ψ (k + 1))) - T (pullT a (ψ k))) =
      fun T : HField => T (pullT a (ψ (k + 1) - ψ k)) := by
    funext T
    rw [pullT_sub a _ _ (hdom _) (hdom _), map_sub]
  have e' : (fun T : HField => T (ψ (k + 1)) - T (ψ k)) =
      fun T : HField => T (ψ (k + 1) - ψ k) := by
    funext T
    rw [map_sub]
  rw [e]
  refine (eLpNorm_pullT_le a _
    ((tsupport_sub_testH _ _).trans (union_subset (hdom _) (hdom _)))).trans ?_
  rw [← e']
  exact hfast k

/-! ### The collar tests at a stopped stage -/

/-- **The collar tests at a stopped stage** before the inner edge of cap `j` is met: they lie in
the chart domain, and the collar pairing of the field is the pairing of the active field with the
pulled test, less that of the zero field. -/
theorem collar_stopped {d : RootData} {v : ℂ → ℝ} (hd : d.valid v) {I : Set ℝ}
    (E : N37_3Ed.Exhaust I) {w : ℕ → ℂ → ℝ}
    (hwK : ∀ j, ∀ z ∈ E.K j, 0 < z.im → w j z = v z - d.word.mean d.k z) (j : ℕ)
    (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (w j)) (hGc : HasCompactSupport (w j))
    {a : Stage} {t t' : ℝ≥0} (htt' : t < t') (ht' : (t' : ℝ≥0∞) < a.life)
    (hgen : (RootData.stopped a t').generated) (hac : N37_3Kl.AllCont a) (ha0 : a.W 0 = 0)
    (hcap : RootData.stopped a t ∈ N37_3Rs.capA (E.N j).inner.edge.trace) (q : ℝ) (h : HField)
    (n : ℕ) :
    tsupport (N37_3Ob.collarT hG hGc n) ⊆ (chartS (RootData.stopped a t)).dom ∧
    h (N37_3Ob.collarT hG hGc n) =
      a.active q h t (pullT (RootData.stopped a t) (N37_3Ob.collarT hG hGc n)) -
        (N37_3Hc.cleanStage (RootData.stopped a t)).active q 0
          (N37_3K0.lifeT (RootData.stopped a t))
          (pullT (RootData.stopped a t) (N37_3Ob.collarT hG hGc n)) := by
  set a' := RootData.stopped a t' with ha'
  have hac' := N37_3Kl.allCont_stopped hac t'
  have ha'0 : a'.W 0 = 0 := by
    show a.W (min t' 0) = 0
    rw [min_eq_right (show (0 : ℝ≥0) ≤ t' from bot_le), ha0]
  have hlt : (t : ℝ≥0∞) < a'.life := ENNReal.coe_lt_coe.2 htt'
  have hT : IsClosed (E.N j).inner.edge.trace := N9_8.isClosed_trace _
  have hTne : (E.N j).inner.edge.trace.Nonempty :=
    ⟨_, Set.mem_image_of_mem _ unitInterval.zero_mem⟩
  have hmiss0 := (N37_3Rs.stopped_mem_capA_iff hT hTne hac.2 t).1 hcap
  have hmiss : ∀ u ≤ t, pt (a'.η u) ∉ (E.N j).inner.edge.trace := fun u hu => by
    have e : a'.η u = a.η u := by
      show a.η (min t' u) = a.η u
      rw [min_eq_right (hu.trans htt'.le)]
    rw [e]
    exact hmiss0 u hu
  have hst : RootData.stopped a' t = RootData.stopped a t := N37_3Kl.stopped_stopped _ htt'.le
  have hact : a'.active q h t = a.active q h t := by
    rw [N37_3Hc.active_stopped hac'.1.1, hst, ← N37_3Hc.active_stopped hac.1.1]
  have hW : Continuous a'.toDrive.realDriver := hac'.1.1.comp continuous_real_toNNReal
  have hW0 : a'.toDrive.realDriver 0 = 0 := by simp [Drive.realDriver, ha'0]
  have hb : N37_3Stage.DriveCont (RootData.stopped a' t) :=
    ⟨N37_3K0.continuous_stopped_W hac'.1.1 t, N37_3K0.continuous_stopped_V hac'.1.2 t⟩
  have hb0 : (RootData.stopped a' t).W 0 = 0 := by
    show a'.W (min t 0) = 0
    rw [min_eq_right (show (0 : ℝ≥0) ≤ t from bot_le), ha'0]
  have hch : chartS (RootData.stopped a' t) = N37_3.lchart a'.toDrive.realDriver t := by
    rw [chartS, N37_3Hc.clean_of hb hb0, N37_3K0.lifeT_stopped, lchart_stopped hac'.1.1]
  refine ⟨?_, ?_⟩
  · rw [← hst, hch]
    exact N37_3Cr.collar_subset_dom hd E hwK j hG hGc n hgen hW hW0 hlt hmiss
  · rw [collar_eq_pullT hd E hwK j hG hGc n hgen hac'.1 ha'0 hlt hmiss q h, hst, hact]

/-! ### The stopped stage is good -/

/-- The pairs (stage, field) along which the Gaussian part of the pulled pairings converges
whenever the chart domain holds every test. -/
def cpair (Mn : Stage → ℂ → ℝ) (ψ : ℕ → HTest) : Set (Stage × HField) :=
  {p | (∀ k, tsupport (ψ k) ⊆ (chartS p.1).dom) → ∃ l,
    Tendsto (fun k => p.2 (pullT p.1 (ψ k)) - regular hWin (Mn p.1) (pullT p.1 (ψ k))) atTop
      (𝓝 l)}

theorem measurableSet_cpair {Mn : Stage → ℂ → ℝ}
    (hloc : ∀ a, LocallyIntegrableOn (Mn a) (points hWin))
    (hmeas : ∀ φ : HTest, Measurable fun a => ∫ z, Mn a z * φ z) (ψ : ℕ → HTest) :
    MeasurableSet (cpair Mn ψ) := by
  have hreg := measurable_regular_Mn hloc hmeas
  have h1 : MeasurableSet {p : Stage × HField | ∀ k, tsupport (ψ k) ⊆ (chartS p.1).dom} := by
    rw [setOf_forall]
    exact MeasurableSet.iInter fun k => measurable_fst (measurableSet_dom _)
  have h2 : MeasurableSet {p : Stage × HField | ∃ l, Tendsto (fun k =>
      p.2 (pullT p.1 (ψ k)) - regular hWin (Mn p.1) (pullT p.1 (ψ k))) atTop (𝓝 l)} := by
    refine measurableSet_exists_tendsto fun k => ?_
    have hT : ∀ z, Measurable fun p : Stage × HField => pullT p.1 (ψ k) z := fun z =>
      (measurable_pullT _ z).comp measurable_fst
    exact (InteractingSLE.RandomTest.measurable_apply_of_forall_measurable measurable_snd
      hT).sub (InteractingSLE.RandomTest.measurable_apply_of_forall_measurable
        (hreg.comp measurable_fst) hT)
  have e : cpair Mn ψ = {p : Stage × HField | ∀ k, tsupport (ψ k) ⊆ (chartS p.1).dom}ᶜ ∪
      {p : Stage × HField | ∃ l, Tendsto (fun k =>
        p.2 (pullT p.1 (ψ k)) - regular hWin (Mn p.1) (pullT p.1 (ψ k))) atTop (𝓝 l)} := by
    ext p
    simp only [cpair, mem_setOf_eq, mem_union, mem_compl_iff]
    exact imp_iff_not_or
  rw [e]
  exact h1.compl.union h2

/-- **The stopped stage is good on the cap event** (item 1). Along a fast collar subsequence, under
the reference law restricted to `{S < life}` and given the reference kernel at the stop, almost
surely, if the stopped stage has not met the inner edge of cap `j`, it is in `goodS`. -/
theorem stopped_goodS {d : RootData} {v : ℂ → ℝ} (hd : d.valid v) {I : Set ℝ}
    (E : N37_3Ed.Exhaust I) {w : ℕ → ℂ → ℝ}
    (hwK : ∀ j, ∀ z ∈ E.K j, 0 < z.im → w j z = v z - d.word.mean d.k z) (j : ℕ)
    (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (w j)) (hGc : HasCompactSupport (w j))
    {ns : ℕ → ℕ}
    (hfast : ∀ k, eLpNorm (fun T : HField => T (N37_3Ob.collarT hG hGc (ns (k + 1))) -
      T (N37_3Ob.collarT hG hGc (ns k))) 2 nu0 ≤ (1 / 2 : ℝ≥0∞) ^ k)
    {G : HField → Stage} (hc : ∀ g, N37_3Kl.AllCont (G g))
    (htr : ∀ᵐ h ∂gffLaw hWin (d.word.mean d.k), d.trace (G h)) {S : Stage → ℝ≥0}
    (hLm : MeasurableSet {h | (S (G h) : ℝ≥0∞) < (G h).life})
    (hZm : Measurable fun h => RootData.stopped (G h) (S (G h)))
    (hFm : Measurable fun h => (G h).active d.k h (S (G h)))
    (hgiv : Given ((gffLaw hWin (d.word.mean d.k)).restrict {h | (S (G h) : ℝ≥0∞) < (G h).life})
      (fun h => RootData.stopped (G h) (S (G h))) (fun h => (G h).active d.k h (S (G h)))
      fun a => gffLaw hWin (N37_3K0.meanK d.k d.word a)) :
    ∀ᵐ h ∂(gffLaw hWin (d.word.mean d.k)).restrict {h | (S (G h) : ℝ≥0∞) < (G h).life},
      RootData.stopped (G h) (S (G h)) ∈ N37_3Rs.capA (E.N j).inner.edge.trace →
      RootData.stopped (G h) (S (G h)) ∈ goodS (N37_3K0.meanK d.k d.word) d.k
        (fun k => N37_3Ob.collarT hG hGc (ns k))
        (fun k => ∫ z, d.word.mean d.k z * N37_3Ob.collarT hG hGc (ns k) z) := by
  have hm := N37_3.locInt_mean d.k d.word
  have : IsProbabilityMeasure (gffLaw hWin (d.word.mean d.k)) :=
    N25_2.isProbabilityMeasure_gffLaw N37_3.hWin_adm hm
  have : ∀ a, IsProbabilityMeasure (gffLaw hWin (N37_3K0.meanK d.k d.word a)) := fun a =>
    N25_2.isProbabilityMeasure_gffLaw N37_3.hWin_adm (N37_3K0.locInt_meanK _ _ a)
  -- the collar pairings converge under the reference law
  have hA := ae_tendsto_of_fast (φ := fun k => N37_3Ob.collarT hG hGc (ns k)) hm hfast
  -- the Gaussian part converges under the joint law
  have hCm := measurableSet_cpair (N37_3K0.locInt_meanK d.k d.word)
    (N37_3K0.measurable_integral_meanK d.k d.word) (fun k => N37_3Ob.collarT hG hGc (ns k))
  have hsec : ∀ a, ∀ᵐ F ∂gffLaw hWin (N37_3K0.meanK d.k d.word a),
      (a, F) ∈ cpair (N37_3K0.meanK d.k d.word) fun k => N37_3Ob.collarT hG hGc (ns k) := by
    intro a
    by_cases hdom : ∀ k, tsupport (N37_3Ob.collarT hG hGc (ns k)) ⊆ (chartS a).dom
    · have h1 := ae_tendsto_of_fast (φ := fun k => pullT a (N37_3Ob.collarT hG hGc (ns k)))
        (N37_3K0.locInt_meanK d.k d.word a)
        (fast_pullT a (ψ := fun k => N37_3Ob.collarT hG hGc (ns k)) hdom hfast)
      filter_upwards [h1] with F hF
      exact fun _ => hF
    · exact Eventually.of_forall fun F h => absurd h hdom
  have hJ := ae_pair_of_given hZm hFm (N37_3K0.measurable_kernel d.k d.word) hgiv hCm hsec
  filter_upwards [hJ, ae_restrict_of_ae hA, ae_restrict_of_ae htr, ae_restrict_mem hLm]
    with h hJh hAh htrh hlife hcap
  obtain ⟨t', htt', ht'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hlife
  have hgen := (htrh.2.2.2.2.1 t' ht').1
  have key := fun n => collar_stopped hd E hwK j hG hGc (ENNReal.coe_lt_coe.1 htt') ht' hgen
    (hc h) htrh.2.2.1 hcap d.k h n
  have hdom : ∀ k, tsupport (N37_3Ob.collarT hG hGc (ns k)) ⊆
      (chartS (RootData.stopped (G h) (S (G h)))).dom := fun k => (key (ns k)).1
  refine ⟨hdom, ?_⟩
  obtain ⟨l₁, hl₁⟩ := hAh
  obtain ⟨l₂, hl₂⟩ := hJh hdom
  refine ⟨l₁ - l₂, (hl₁.sub hl₂).congr fun k => ?_⟩
  unfold dk
  rw [(key (ns k)).2, N25_2.regular_apply hm]
  ring

/-! ### The cap kernels with the mean identified almost surely (item 2) -/

/-- **`Given` up to a change of the kernel on a null set of the conditioning variable.** -/
theorem given_congrKer {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] {Q : Measure Ω} {Z : Ω → X} {F : Ω → Y} {K K' : X → Measure Y}
    (h : Given Q Z F K) (hK' : Measurable K') (hK'p : ∀ x, IsProbabilityMeasure (K' x))
    (he : ∀ᵐ ω ∂Q, K (Z ω) = K' (Z ω)) : Given Q Z F K' := by
  obtain ⟨h1, h2, -, -, h5⟩ := h
  refine ⟨h1, h2, hK'.aemeasurable, Eventually.of_forall fun x => hK'p x, fun A B hA hB => ?_⟩
  rw [h5 A B hA hB]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [he] with ω hω
  rw [hω]

section CapAe

open IGBlueprint.RootData IGBlueprint.Lib.N37_3Kr IGBlueprint.Lib.N37_3K0
open IGBlueprint.Lib.N37_3Ed IGBlueprint.Lib.N37_3Rs IGBlueprint.Lib.N37_3Hc

/-- **The cap kernels with `hM` on a carried set** (item 2). As `hcap_of_obs_meas`, with the
observation asked only at measurable record stops and the identification `hM` of the moved kernels
asked only on measurable sets `B j` of stages that carry the stopped stage on the cap event. -/
theorem hcap_indexed {d : RootData} {v : ℂ → ℝ} (hd : d.valid v) {G : HField → Stage}
    (hGm : Measurable G) {w : ℕ → ℂ → ℝ} (hw : ∀ j, Cutoff (w j))
    {A : ℕ → Set Stage} (hA : ∀ j, MeasurableSet (A j))
    {K₀ : Stage → Measure HField} (hK₀ : Measurable K₀) [∀ a, IsProbabilityMeasure (K₀ a)]
    (hgiv₀ : ∀ S, RecordStop ((gffLaw hWin (d.word.mean d.k)).map G) history S →
      Given ((gffLaw hWin (d.word.mean d.k)).restrict {h | (S (G h) : ℝ≥0∞) < (G h).life})
        (fun h => stopped (G h) (S (G h))) (fun h => (G h).active d.k h (S (G h))) K₀)
    {N : ℕ → Stage → Measure HField} (hNm : ∀ j, Measurable (N j))
    (hNp : ∀ j a, IsProbabilityMeasure (N j a))
    (hobs : ∀ j (Y : HField → ℝ) (c : ℝ), Measurable Y →
      gffLaw hWin (d.word.mean d.k + w j) = (gffLaw hWin (d.word.mean d.k)).withDensity
        (fun T => ENNReal.ofReal (Real.exp (Y (T - regular hWin (d.word.mean d.k)) - c / 2))) →
      ∀ S, Measurable S → RecordStop ((gffLaw hWin (d.word.mean d.k)).map G) history S →
      ∃ g : Stage → HField → ℝ≥0∞, Measurable (Function.uncurry g) ∧
        (∀ᵐ h ∂(gffLaw hWin (d.word.mean d.k)).restrict
            ({h | stopped (G h) (S (G h)) ∈ A j} ∩ {h | (S (G h) : ℝ≥0∞) < (G h).life}),
          ENNReal.ofReal (Real.exp (Y (h - regular hWin (d.word.mean d.k)) - c / 2)) =
            g (stopped (G h) (S (G h))) ((G h).active d.k h (S (G h)))) ∧
        (∀ a, ∫⁻ y, g a y ∂K₀ a ≠ 0) ∧ (∀ a, ∫⁻ y, g a y ∂K₀ a ≠ ∞) ∧
        ∀ a, (K₀ a).withDensity (fun y => g a y / ∫⁻ y', g a y' ∂K₀ a) = N j a)
    (hc : ∀ g, N37_3Kl.AllCont (G g))
    (htr : ∀ᵐ h ∂gffLaw hWin (d.word.mean d.k), d.trace (G h))
    {B : ℕ → Set Stage}
    (hB : ∀ j S, Measurable S → RecordStop ((gffLaw hWin (d.word.mean d.k)).map G) history S →
      ∀ᵐ h ∂(gffLaw hWin (d.word.mean d.k)).restrict
          ({h | stopped (G h) (S (G h)) ∈ A j} ∩ {h | (S (G h) : ℝ≥0∞) < (G h).life}),
        stopped (G h) (S (G h)) ∈ B j)
    {M : ℕ → Stage → ℂ → ℝ}
    (hM : ∀ j, ∀ a ∈ B j,
      (N j a).map (· + rsh d.k (regular hWin (v - d.word.mean d.k - w j)) a) =
        gffLaw hWin (M j a)) :
    ∀ j Sj, Measurable Sj →
      RecordStop ((gffLaw hWin v).map fun h => capG (d := d) (v := v) G w h j) history Sj →
      Given (((gffLaw hWin v).restrict
          {h | (Sj (capG (d := d) (v := v) G w h j) : ℝ≥0∞) <
            (capG (d := d) (v := v) G w h j).life}).restrict
          {h | stopped (capG (d := d) (v := v) G w h j) (Sj (capG (d := d) (v := v) G w h j)) ∈
            A j})
        (fun h => stopped (capG (d := d) (v := v) G w h j) (Sj (capG (d := d) (v := v) G w h j)))
        (fun h => (capG (d := d) (v := v) G w h j).active d.k h
          (Sj (capG (d := d) (v := v) G w h j)))
        (fun a => gffLaw hWin (M j a)) := by
  intro j Sj hSm hSj
  set u₀ := d.word.mean d.k with hu₀
  set P₀ := gffLaw hWin u₀ with hP₀
  set Pv := gffLaw hWin v with hPv
  have : IsProbabilityMeasure P₀ :=
    N25_2.isProbabilityMeasure_gffLaw N37_3.hWin_adm (N37_3.locInt_mean d.k d.word)
  have : IsProbabilityMeasure Pv :=
    N25_2.isProbabilityMeasure_gffLaw N37_3.hWin_adm (locInt_of_harmonic hd.2.2.2.2.2.2.1)
  set T := capShift d v (w j) with hTdef
  have hT : Measurable T := measurable_sub_hfld _
  have hmapT : Pv.map T = gffLaw hWin (u₀ + w j) := map_capShift hd hw (hw j)
  have hSj' : RecordStop ((gffLaw hWin (u₀ + w j)).map G) history Sj := by
    rw [← hmapT, Measure.map_map hGm hT]
    exact hSj
  obtain ⟨Y, c, hYm, hY⟩ := gffLaw_add_eq_withDensity (N37_3.locInt_mean d.k d.word) (hw j).1
    (hw j).2.1 (hw j).2.2
  set D : HField → ℝ≥0∞ := fun T => ENNReal.ofReal (Real.exp (Y (T - regular hWin u₀) - c / 2))
    with hDdef
  have hDm : Measurable D :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((hYm.comp (measurable_sub_hfld _)).sub_const _))
  have hDpos : ∀ T, D T ≠ 0 := fun T => (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have hS₀ : RecordStop (P₀.map G) history Sj :=
    recordStop_of_withDensity hDm hDpos hGm (by rw [← hY]; exact hSj')
  have hL1 : MeasurableSet {h | (Sj (G h) : ℝ≥0∞) < (G h).life} :=
    measurableSet_lt (measurable_coe_nnreal_ennreal.comp (hSm.comp hGm))
      (N37_3Kl.measurable_lifeK.comp hGm)
  have hZm : Measurable fun h => stopped (G h) (Sj (G h)) :=
    N37_3Kl.measurable_stopped_at hGm hc (hSm.comp hGm)
  have hL2 : MeasurableSet {h | stopped (G h) (Sj (G h)) ∈ A j} := hZm (hA j)
  have hL := hL2.inter hL1
  obtain ⟨g, hg, hgD, hN0, hNt, hgN⟩ := hobs j Y c hYm hY Sj hSm hS₀
  have hg0 := N37_3Kl.given_restrictK (hgiv₀ Sj hS₀) (hA j) hL2.nullMeasurableSet
    (Eventually.of_forall fun h => Iff.rfl)
  rw [Measure.restrict_restrict hL2] at hg0
  have htilt := given_cap_tilt hL hK₀ hg0 hg hgD hN0 hNt hgN
  rw [← hY, ← hmapT] at htilt
  have := hNp j
  set f := regular hWin (v - d.word.mean d.k - w j) with hf
  have htr' : ∀ᵐ y ∂gffLaw hWin (u₀ + w j), (G y).W 0 = 0 := by
    rw [hY]
    exact (withDensity_absolutelyContinuous _ _).ae_le (htr.mono fun y hy => hy.2.2.1)
  rw [← hmapT] at htr'
  have htrP : ∀ᵐ x ∂Pv, (G (T x)).W 0 = 0 := ae_of_ae_map hT.aemeasurable htr'
  -- the stopped stage lies in `B j` after the move
  have hBP : ∀ᵐ x ∂Pv.restrict (T ⁻¹' ({h | stopped (G h) (Sj (G h)) ∈ A j} ∩
      {h | (Sj (G h) : ℝ≥0∞) < (G h).life})), stopped (G (T x)) (Sj (G (T x))) ∈ B j := by
    have h1 := hB j Sj hSm hS₀
    have h2 : ∀ᵐ y ∂(P₀.withDensity D).restrict ({h | stopped (G h) (Sj (G h)) ∈ A j} ∩
        {h | (Sj (G h) : ℝ≥0∞) < (G h).life}), stopped (G y) (Sj (G y)) ∈ B j := by
      rw [restrict_withDensity hL]
      exact (withDensity_absolutelyContinuous _ _).ae_le h1
    rw [← hY, ← hmapT, Measure.restrict_map hT hL] at h2
    exact ae_of_ae_map hT.aemeasurable h2
  have hmv := given_cap_move hT hL (hNm j) htilt (measurable_rsh d.k f) (F' := fun h =>
    (capG (d := d) (v := v) G w h j).active d.k h (Sj (capG (d := d) (v := v) G w h j)))
    (ae_restrict_of_ae (htrP.mono fun h hh => ?_))
  · have hmv' := N37_3Kl.given_on_continuous (K' := fun a => gffLaw hWin (M j a)) hmv
      (Eventually.of_forall fun x => N37_3Kl.allCont_stopped (hc (T x)) _)
      (hBP.mono fun x hx => hM j _ hx)
    rw [Measure.restrict_restrict (s := {h | stopped (capG (d := d) (v := v) G w h j)
      (Sj (capG (d := d) (v := v) G w h j)) ∈ A j}) (hT hL2)]
    exact hmv'
  · show (G (T h)).active d.k h (Sj (G (T h))) = _
    have e : h = T h + f := by
      rw [hTdef, capShift, sub_add_cancel]
    have h1 := active_add_rsh (hc (T h)).1 hh d.k (T h) f (Sj (G (T h)))
    rw [← e] at h1
    exact h1

theorem hcap_of_obs_ae {d : RootData} {v : ℂ → ℝ} (hd : d.valid v) {G : HField → Stage}
    (hGm : Measurable G) {w : ℕ → ℂ → ℝ} (hw : ∀ j, Cutoff (w j))
    {A : ℕ → Set Stage} (hA : ∀ j, MeasurableSet (A j))
    {K₀ : Stage → Measure HField} (hK₀ : Measurable K₀) [∀ a, IsProbabilityMeasure (K₀ a)]
    (hgiv₀ : ∀ S, RecordStop ((gffLaw hWin (d.word.mean d.k)).map G) history S →
      Given ((gffLaw hWin (d.word.mean d.k)).restrict {h | (S (G h) : ℝ≥0∞) < (G h).life})
        (fun h => stopped (G h) (S (G h))) (fun h => (G h).active d.k h (S (G h))) K₀)
    {N : ℕ → Stage → Measure HField} (hNm : ∀ j, Measurable (N j))
    (hNp : ∀ j a, IsProbabilityMeasure (N j a))
    (hobs : ∀ j (Y : HField → ℝ) (c : ℝ), Measurable Y →
      gffLaw hWin (d.word.mean d.k + w j) = (gffLaw hWin (d.word.mean d.k)).withDensity
        (fun T => ENNReal.ofReal (Real.exp (Y (T - regular hWin (d.word.mean d.k)) - c / 2))) →
      ∀ S, Measurable S → RecordStop ((gffLaw hWin (d.word.mean d.k)).map G) history S →
      ∃ g : Stage → HField → ℝ≥0∞, Measurable (Function.uncurry g) ∧
        (∀ᵐ h ∂(gffLaw hWin (d.word.mean d.k)).restrict
            ({h | stopped (G h) (S (G h)) ∈ A j} ∩ {h | (S (G h) : ℝ≥0∞) < (G h).life}),
          ENNReal.ofReal (Real.exp (Y (h - regular hWin (d.word.mean d.k)) - c / 2)) =
            g (stopped (G h) (S (G h))) ((G h).active d.k h (S (G h)))) ∧
        (∀ a, ∫⁻ y, g a y ∂K₀ a ≠ 0) ∧ (∀ a, ∫⁻ y, g a y ∂K₀ a ≠ ∞) ∧
        ∀ a, (K₀ a).withDensity (fun y => g a y / ∫⁻ y', g a y' ∂K₀ a) = N j a)
    (hc : ∀ g, N37_3Kl.AllCont (G g))
    (htr : ∀ᵐ h ∂gffLaw hWin (d.word.mean d.k), d.trace (G h))
    {B : ℕ → Set Stage}
    (hB : ∀ j S, Measurable S → RecordStop ((gffLaw hWin (d.word.mean d.k)).map G) history S →
      ∀ᵐ h ∂(gffLaw hWin (d.word.mean d.k)).restrict
          ({h | stopped (G h) (S (G h)) ∈ A j} ∩ {h | (S (G h) : ℝ≥0∞) < (G h).life}),
        stopped (G h) (S (G h)) ∈ B j)
    {M : Stage → ℂ → ℝ} (hMm : Measurable fun a => gffLaw hWin (M a))
    (hMp : ∀ a, IsProbabilityMeasure (gffLaw hWin (M a)))
    (hM : ∀ j, ∀ a ∈ B j,
      (N j a).map (· + rsh d.k (regular hWin (v - d.word.mean d.k - w j)) a) =
        gffLaw hWin (M a)) :
    ∀ j Sj, Measurable Sj →
      RecordStop ((gffLaw hWin v).map fun h => capG (d := d) (v := v) G w h j) history Sj →
      Given (((gffLaw hWin v).restrict
          {h | (Sj (capG (d := d) (v := v) G w h j) : ℝ≥0∞) <
            (capG (d := d) (v := v) G w h j).life}).restrict
          {h | stopped (capG (d := d) (v := v) G w h j) (Sj (capG (d := d) (v := v) G w h j)) ∈
            A j})
        (fun h => stopped (capG (d := d) (v := v) G w h j) (Sj (capG (d := d) (v := v) G w h j)))
        (fun h => (capG (d := d) (v := v) G w h j).active d.k h
          (Sj (capG (d := d) (v := v) G w h j)))
        (fun a => gffLaw hWin (M a)) := by
  exact hcap_indexed hd hGm hw hA hK₀ hgiv₀ hNm hNp hobs hc htr hB
    (M := fun _ => M) hM

end CapAe

/-! ### The observation of the patched kernels (items 1 and 2 together) -/

/-- `density_eq_gP`, with the collar subsequence named. -/
theorem density_eq_gP_ns {d : RootData} {v : ℂ → ℝ} (hd : d.valid v) {I : Set ℝ}
    (E : N37_3Ed.Exhaust I) {w : ℕ → ℂ → ℝ}
    (hwK : ∀ j, ∀ z ∈ E.K j, 0 < z.im → w j z = v z - d.word.mean d.k z) (j : ℕ)
    (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (w j)) (hGc : HasCompactSupport (w j))
    (hG0 : ∀ x : ℝ, w j x = 0) (Mn : Stage → ℂ → ℝ) (G : HField → Stage) :
    ∃ (ns : ℕ → ℕ) (c' : ℝ), StrictMono ns ∧
      (∀ k, eLpNorm (fun T : HField => T (N37_3Ob.collarT hG hGc (ns (k + 1))) -
        T (N37_3Ob.collarT hG hGc (ns k))) 2 nu0 ≤ (1 / 2 : ℝ≥0∞) ^ k) ∧
      ∀ (Y : HField → ℝ) (c : ℝ), Measurable Y →
        gffLaw hWin (d.word.mean d.k + w j) = (gffLaw hWin (d.word.mean d.k)).withDensity
          (fun T => ENNReal.ofReal (Real.exp (Y (T - regular hWin (d.word.mean d.k)) - c / 2))) →
        ∀ᵐ h ∂gffLaw hWin (d.word.mean d.k),
        ∀ t t' : ℝ≥0, t < t' → (t' : ℝ≥0∞) < (G h).life →
          (RootData.stopped (G h) t').generated → N37_3Kl.AllCont (G h) → (G h).W 0 = 0 →
          RootData.stopped (G h) t ∈ N37_3Rs.capA (E.N j).inner.edge.trace →
          RootData.stopped (G h) t ∈ goodS Mn d.k (fun k => N37_3Ob.collarT hG hGc (ns k))
            (fun k => ∫ z, d.word.mean d.k z * N37_3Ob.collarT hG hGc (ns k) z) →
          ENNReal.ofReal (Real.exp (Y (h - regular hWin (d.word.mean d.k)) - c / 2)) =
            gP Mn d.k (fun k => N37_3Ob.collarT hG hGc (ns k))
              (fun k => ∫ z, d.word.mean d.k z * N37_3Ob.collarT hG hGc (ns k) z) c'
              (RootData.stopped (G h) t) ((G h).active d.k h t) := by
  classical
  obtain ⟨ns, c', hns, hfast, hall⟩ :=
    exists_collar_seq (N37_3.locInt_mean d.k d.word) hG hGc hG0
  refine ⟨ns, c', hns, hfast, fun Y c hYm hD => ?_⟩
  filter_upwards [hall Y c hYm hD] with h ⟨y, hy, hdy⟩ t t' htt' ht' hgen hac ha0 hcap hgood
  rw [hdy]
  unfold gP
  rw [if_pos hgood]
  unfold gObs
  congr 3
  exact obsV_eq_of hd E hwK j hG hGc ns G h hy htt' ht' hgen hac ha0 hcap

section Obs

open IGBlueprint.RootData

/-- **The observation clause and the carried sets for the patched kernels.** Along the collar
subsequences, with `g = gP` and the kernels `NP` of the means `meanK`, the observation clause of
`hcap_of_obs_ae` holds on the cap events `capA`, and the stopped stage is almost surely in the
measurable sets `goodS` there. -/
theorem obs_good {d : RootData} {v : ℂ → ℝ} (hd : d.valid v) {I : Set ℝ}
    (E : N37_3Ed.Exhaust I) {w : ℕ → ℂ → ℝ}
    (hwK : ∀ j, ∀ z ∈ E.K j, 0 < z.im → w j z = v z - d.word.mean d.k z)
    (hw : ∀ j, N37_3Ed.Cutoff (w j)) {G : HField → Stage} (hGm : Measurable G)
    (hc : ∀ g, N37_3Kl.AllCont (G g)) (hW0 : ∀ g, (G g).W 0 = 0)
    (htr : ∀ᵐ h ∂gffLaw hWin (d.word.mean d.k), d.trace (G h))
    (hgiv₀ : ∀ S, RecordStop ((gffLaw hWin (d.word.mean d.k)).map G) history S →
      Given ((gffLaw hWin (d.word.mean d.k)).restrict {h | (S (G h) : ℝ≥0∞) < (G h).life})
        (fun h => stopped (G h) (S (G h))) (fun h => (G h).active d.k h (S (G h)))
        fun a => gffLaw hWin (N37_3K0.meanK d.k d.word a)) :
    ∃ (ψ : ℕ → ℕ → HTest) (b : ℕ → ℕ → ℝ) (c' : ℕ → ℝ),
      (∃ ns : ℕ → ℕ → ℕ, (∀ j, StrictMono (ns j)) ∧
        ∀ j k, ψ j k = N37_3Ob.collarT (hw j).1 (hw j).2.1 (ns j k)) ∧
      (∀ j k, eLpNorm (fun T : HField => T (ψ j (k + 1)) - T (ψ j k)) 2 nu0 ≤
        (1 / 2 : ℝ≥0∞) ^ k) ∧
      (∀ j (Y : HField → ℝ) (c : ℝ), Measurable Y →
        gffLaw hWin (d.word.mean d.k + w j) = (gffLaw hWin (d.word.mean d.k)).withDensity
          (fun T => ENNReal.ofReal (Real.exp (Y (T - regular hWin (d.word.mean d.k)) - c / 2))) →
        ∀ S, Measurable S → RecordStop ((gffLaw hWin (d.word.mean d.k)).map G) history S →
        ∃ g : Stage → HField → ℝ≥0∞, Measurable (Function.uncurry g) ∧
          (∀ᵐ h ∂(gffLaw hWin (d.word.mean d.k)).restrict
              ({h | stopped (G h) (S (G h)) ∈ N37_3Rs.capA (E.N j).inner.edge.trace} ∩
                {h | (S (G h) : ℝ≥0∞) < (G h).life}),
            ENNReal.ofReal (Real.exp (Y (h - regular hWin (d.word.mean d.k)) - c / 2)) =
              g (stopped (G h) (S (G h))) ((G h).active d.k h (S (G h)))) ∧
          (∀ a, ∫⁻ y, g a y ∂gffLaw hWin (N37_3K0.meanK d.k d.word a) ≠ 0) ∧
          (∀ a, ∫⁻ y, g a y ∂gffLaw hWin (N37_3K0.meanK d.k d.word a) ≠ ∞) ∧
          ∀ a, (gffLaw hWin (N37_3K0.meanK d.k d.word a)).withDensity
            (fun y => g a y / ∫⁻ y', g a y' ∂gffLaw hWin (N37_3K0.meanK d.k d.word a)) =
              NP (N37_3K0.meanK d.k d.word) d.k (ψ j) (b j) (c' j) a) ∧
      ∀ j S, Measurable S → RecordStop ((gffLaw hWin (d.word.mean d.k)).map G) history S →
        ∀ᵐ h ∂(gffLaw hWin (d.word.mean d.k)).restrict
            ({h | stopped (G h) (S (G h)) ∈ N37_3Rs.capA (E.N j).inner.edge.trace} ∩
              {h | (S (G h) : ℝ≥0∞) < (G h).life}),
          stopped (G h) (S (G h)) ∈ goodS (N37_3K0.meanK d.k d.word) d.k (ψ j) (b j) := by
  have hloc := N37_3K0.locInt_meanK d.k d.word
  have hmeas := N37_3K0.measurable_integral_meanK d.k d.word
  have hpick : ∀ j, ∃ (ns : ℕ → ℕ) (c' : ℝ), StrictMono ns ∧
      (∀ k, eLpNorm (fun T : HField => T (N37_3Ob.collarT (hw j).1 (hw j).2.1 (ns (k + 1))) -
        T (N37_3Ob.collarT (hw j).1 (hw j).2.1 (ns k))) 2 nu0 ≤ (1 / 2 : ℝ≥0∞) ^ k) ∧
      ∀ (Y : HField → ℝ) (c : ℝ), Measurable Y →
        gffLaw hWin (d.word.mean d.k + w j) = (gffLaw hWin (d.word.mean d.k)).withDensity
          (fun T => ENNReal.ofReal (Real.exp (Y (T - regular hWin (d.word.mean d.k)) - c / 2))) →
        ∀ᵐ h ∂gffLaw hWin (d.word.mean d.k),
        ∀ t t' : ℝ≥0, t < t' → (t' : ℝ≥0∞) < (G h).life →
          (RootData.stopped (G h) t').generated → N37_3Kl.AllCont (G h) → (G h).W 0 = 0 →
          RootData.stopped (G h) t ∈ N37_3Rs.capA (E.N j).inner.edge.trace →
          RootData.stopped (G h) t ∈ goodS (N37_3K0.meanK d.k d.word) d.k
            (fun k => N37_3Ob.collarT (hw j).1 (hw j).2.1 (ns k))
            (fun k => ∫ z, d.word.mean d.k z * N37_3Ob.collarT (hw j).1 (hw j).2.1 (ns k) z) →
          ENNReal.ofReal (Real.exp (Y (h - regular hWin (d.word.mean d.k)) - c / 2)) =
            gP (N37_3K0.meanK d.k d.word) d.k (fun k => N37_3Ob.collarT (hw j).1 (hw j).2.1 (ns k))
              (fun k => ∫ z, d.word.mean d.k z * N37_3Ob.collarT (hw j).1 (hw j).2.1 (ns k) z) c'
              (RootData.stopped (G h) t) ((G h).active d.k h t) := fun j =>
    density_eq_gP_ns hd E hwK j (hw j).1 (hw j).2.1 (hw j).2.2 (N37_3K0.meanK d.k d.word) G
  choose ns c' hns hfast hall using hpick
  have hsets : ∀ S : Stage → ℝ≥0, Measurable S →
      MeasurableSet {h | (S (G h) : ℝ≥0∞) < (G h).life} ∧
      Measurable (fun h => stopped (G h) (S (G h))) ∧
      Measurable (fun h => (G h).active d.k h (S (G h))) := fun S hSm =>
    ⟨measurableSet_lt (measurable_coe_nnreal_ennreal.comp (hSm.comp hGm))
      (N37_3Kl.measurable_lifeK.comp hGm),
     N37_3Kl.measurable_stopped_at hGm hc (hSm.comp hGm),
     N37_3K0.measurable_active hGm (fun g => (hc g).1.1) hW0 (hSm.comp hGm) d.k⟩
  have hgood : ∀ j (S : Stage → ℝ≥0), Measurable S →
      RecordStop ((gffLaw hWin (d.word.mean d.k)).map G) history S →
      ∀ᵐ h ∂(gffLaw hWin (d.word.mean d.k)).restrict {h | (S (G h) : ℝ≥0∞) < (G h).life},
        stopped (G h) (S (G h)) ∈ N37_3Rs.capA (E.N j).inner.edge.trace →
        stopped (G h) (S (G h)) ∈ goodS (N37_3K0.meanK d.k d.word) d.k
          (fun k => N37_3Ob.collarT (hw j).1 (hw j).2.1 (ns j k))
          (fun k => ∫ z, d.word.mean d.k z * N37_3Ob.collarT (hw j).1 (hw j).2.1 (ns j k) z) :=
    fun j S hSm hS => stopped_goodS hd E hwK j (hw j).1 (hw j).2.1 (hfast j) hc htr
      (hsets S hSm).1 (hsets S hSm).2.1 (hsets S hSm).2.2 (hgiv₀ S hS)
  refine ⟨fun j k => N37_3Ob.collarT (hw j).1 (hw j).2.1 (ns j k),
    fun j k => ∫ z, d.word.mean d.k z * N37_3Ob.collarT (hw j).1 (hw j).2.1 (ns j k) z, c',
    ⟨ns, hns, fun j k => rfl⟩, hfast, fun j Y c hYm hY S hSm hS => ?_, fun j S hSm hS => ?_⟩
  · have hL : MeasurableSet ({h | stopped (G h) (S (G h)) ∈
        N37_3Rs.capA (E.N j).inner.edge.trace} ∩ {h | (S (G h) : ℝ≥0∞) < (G h).life}) :=
      ((hsets S hSm).2.1 (N37_3Rs.measurableSet_capA (N9_8.isClosed_trace _))).inter
        (hsets S hSm).1
    have hint := lintegral_gP (q := d.k)
      (ψ := fun k => N37_3Ob.collarT (hw j).1 (hw j).2.1 (ns j k))
      (b := fun k => ∫ z, d.word.mean d.k z * N37_3Ob.collarT (hw j).1 (hw j).2.1 (ns j k) z)
      (c' := c' j) hloc hmeas (hfast j)
    refine ⟨gP (N37_3K0.meanK d.k d.word) d.k
        (fun k => N37_3Ob.collarT (hw j).1 (hw j).2.1 (ns j k))
        (fun k => ∫ z, d.word.mean d.k z * N37_3Ob.collarT (hw j).1 (hw j).2.1 (ns j k) z) (c' j),
      measurable_gP d.k (fun k => N37_3Ob.collarT (hw j).1 (hw j).2.1 (ns j k))
        (fun k => ∫ z, d.word.mean d.k z * N37_3Ob.collarT (hw j).1 (hw j).2.1 (ns j k) z) (c' j)
        hloc hmeas, ?_,
      fun a => (hint a).1, fun a => (hint a).2, fun a => rfl⟩
    filter_upwards [ae_restrict_of_ae (hall j Y c hYm hY),
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (hgood j S hSm hS),
      ae_restrict_mem hL, ae_restrict_of_ae htr] with h h1 h2 hmem htrh
    obtain ⟨t', htt', ht'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hmem.2
    exact h1 (S (G h)) t' (ENNReal.coe_lt_coe.1 htt') ht' (htrh.2.2.2.2.1 t' ht').1 (hc h)
      htrh.2.2.1 hmem.1 (h2 hmem.1)
  · have hL : MeasurableSet ({h | stopped (G h) (S (G h)) ∈
        N37_3Rs.capA (E.N j).inner.edge.trace} ∩ {h | (S (G h) : ℝ≥0∞) < (G h).life}) :=
      ((hsets S hSm).2.1 (N37_3Rs.measurableSet_capA (N9_8.isClosed_trace _))).inter
        (hsets S hSm).1
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_right (hgood j S hSm hS),
      ae_restrict_mem hL] with h h2 hmem
    exact h2 hmem.1

end Obs

section Close

open IGBlueprint.RootData IGBlueprint.Lib.N37_3K0 IGBlueprint.Lib.N37_3Ed IGBlueprint.Lib.N37_3Rs
open IGBlueprint.Lib.N37_3Hc

/-- **The cap kernels up to the identification of the means at good stages.** With IG I's
reference kernel, there are fast collar sequences such that every indexed family of laws
`gffLaw ∘ M` that the moved patched kernels `NP` reach at the good stages is the kernel of every
cap graph at every record stop on the cap event. -/
theorem cap_laws_ref {d : RootData} {v : ℂ → ℝ} (hd : d.valid v)
    {I : Set ℝ} (E : N37_3Ed.Exhaust I) {w : ℕ → ℂ → ℝ}
    (hwK : ∀ j, ∀ z ∈ E.K j, 0 < z.im → w j z = v z - d.word.mean d.k z)
    (hw : ∀ j, Cutoff (w j)) {G : HField → Stage} (hGm : Measurable G)
    (hW0 : ∀ g, (G g).W 0 = 0) (hgiv₀ : N37_3Kl.RefLaw d G)
    (hc : ∀ g, N37_3Kl.AllCont (G g))
    (htr : ∀ᵐ h ∂gffLaw hWin (d.word.mean d.k), d.trace (G h)) :
    ∃ (ψ : ℕ → ℕ → HTest) (b : ℕ → ℕ → ℝ) (c' : ℕ → ℝ),
      (∃ ns : ℕ → ℕ → ℕ, (∀ j, StrictMono (ns j)) ∧
        ∀ j k, ψ j k = N37_3Ob.collarT (hw j).1 (hw j).2.1 (ns j k)) ∧
      (∀ j k, eLpNorm (fun T : HField => T (ψ j (k + 1)) - T (ψ j k)) 2 nu0 ≤
        (1 / 2 : ℝ≥0∞) ^ k) ∧
      ∀ {M : ℕ → Stage → ℂ → ℝ},
        (∀ j, ∀ a ∈ goodS (meanK d.k d.word) d.k (ψ j) (b j),
          (NP (meanK d.k d.word) d.k (ψ j) (b j) (c' j) a).map
            (· + rsh d.k (regular hWin (v - d.word.mean d.k - w j)) a) = gffLaw hWin (M j a)) →
        ∀ j Sj, RecordStop ((gffLaw hWin v).map fun h => capG (d := d) (v := v) G w h j)
            history Sj →
          Given (((gffLaw hWin v).restrict
              {h | (Sj (capG (d := d) (v := v) G w h j) : ℝ≥0∞) <
                (capG (d := d) (v := v) G w h j).life}).restrict
              {h | stopped (capG (d := d) (v := v) G w h j)
                (Sj (capG (d := d) (v := v) G w h j)) ∈ capA (E.N j).inner.edge.trace})
            (fun h => stopped (capG (d := d) (v := v) G w h j)
              (Sj (capG (d := d) (v := v) G w h j)))
            (fun h => (capG (d := d) (v := v) G w h j).active d.k h
              (Sj (capG (d := d) (v := v) G w h j)))
            (fun a => gffLaw hWin (M j a)) := by
  have : ∀ a, IsProbabilityMeasure (gffLaw hWin (meanK d.k d.word a)) := fun a =>
    N25_2.isProbabilityMeasure_gffLaw N37_3.hWin_adm (locInt_meanK _ _ a)
  have hloc := locInt_meanK d.k d.word
  have hmeas := measurable_integral_meanK d.k d.word
  obtain ⟨ψ, b, c', hns, hfast, hobs, hB⟩ := obs_good hd E hwK hw hGm hc hW0 htr hgiv₀
  refine ⟨ψ, b, c', hns, hfast, fun {M} hM j Sj hSj => ?_⟩
  obtain ⟨S', hS'm, hSS'⟩ := hSj.1
  have hSj' := recordStop_congr hSj hS'm.aemeasurable hSS'
  have hG : Measurable fun h => capG (d := d) (v := v) G w h j :=
    hGm.comp (measurable_sub_hfld _)
  have hmain := hcap_indexed hd hGm hw (A := fun j => capA (E.N j).inner.edge.trace)
    (fun j => measurableSet_capA (N9_8.isClosed_trace _)) (measurable_kernel d.k d.word) hgiv₀
    (N := fun j => NP (meanK d.k d.word) d.k (ψ j) (b j) (c' j))
    (fun j => measurable_NP hloc hmeas (hfast j)) (fun j a => isProb_NP hloc hmeas (hfast j) a)
    hobs hc htr (B := fun j => goodS (meanK d.k d.word) d.k (ψ j) (b j)) hB (M := M) hM j S' hS'm
    hSj'
  exact given_stop_congr (A := fun h t => stopped (capG (d := d) (v := v) G w h j) t)
    (B := fun h t => (capG (d := d) (v := v) G w h j).active d.k h t) hG hSS' hmain

theorem hcap_good {d : RootData} {v : ℂ → ℝ} (hd : d.valid v) (hk : 0 < d.k)
    (hwr : d.word.ready) {I : Set ℝ} (E : N37_3Ed.Exhaust I) {w : ℕ → ℂ → ℝ}
    (hwK : ∀ j, ∀ z ∈ E.K j, 0 < z.im → w j z = v z - d.word.mean d.k z)
    (hw : ∀ j, Cutoff (w j)) {G : HField → Stage} (hGm : Measurable G)
    (hW0 : ∀ g, (G g).W 0 = 0) (hGX : ∀ᵐ a ∂coupled d.k d.word, G a.2 = a.1)
    (hc : ∀ g, N37_3Kl.AllCont (G g))
    (htr : ∀ᵐ h ∂gffLaw hWin (d.word.mean d.k), d.trace (G h)) :
    ∃ (ψ : ℕ → ℕ → HTest) (b : ℕ → ℕ → ℝ) (c' : ℕ → ℝ),
      (∃ ns : ℕ → ℕ → ℕ, (∀ j, StrictMono (ns j)) ∧
        ∀ j k, ψ j k = N37_3Ob.collarT (hw j).1 (hw j).2.1 (ns j k)) ∧
      (∀ j k, eLpNorm (fun T : HField => T (ψ j (k + 1)) - T (ψ j k)) 2 nu0 ≤
        (1 / 2 : ℝ≥0∞) ^ k) ∧
      ∀ {M : Stage → ℂ → ℝ}, Measurable (fun a => gffLaw hWin (M a)) →
        (∀ a, IsProbabilityMeasure (gffLaw hWin (M a))) →
        (∀ j, ∀ a ∈ goodS (meanK d.k d.word) d.k (ψ j) (b j),
          (NP (meanK d.k d.word) d.k (ψ j) (b j) (c' j) a).map
            (· + rsh d.k (regular hWin (v - d.word.mean d.k - w j)) a) = gffLaw hWin (M a)) →
        ∀ j Sj, RecordStop ((gffLaw hWin v).map fun h => capG (d := d) (v := v) G w h j)
            history Sj →
          Given (((gffLaw hWin v).restrict
              {h | (Sj (capG (d := d) (v := v) G w h j) : ℝ≥0∞) <
                (capG (d := d) (v := v) G w h j).life}).restrict
              {h | stopped (capG (d := d) (v := v) G w h j)
                (Sj (capG (d := d) (v := v) G w h j)) ∈ capA (E.N j).inner.edge.trace})
            (fun h => stopped (capG (d := d) (v := v) G w h j)
              (Sj (capG (d := d) (v := v) G w h j)))
            (fun h => (capG (d := d) (v := v) G w h j).active d.k h
              (Sj (capG (d := d) (v := v) G w h j)))
            (fun a => gffLaw hWin (M a)) := by
  have href : N37_3Kl.RefLaw d G := fun _ hS =>
    given_u0 hk hwr hGm (fun g => (hc g).1.1) (fun g => (hc g).1.2) hW0 hGX htr hS
  obtain ⟨ψ, b, c', hns, hfast, hcap⟩ := cap_laws_ref hd E hwK hw hGm hW0 href hc htr
  exact ⟨ψ, b, c', hns, hfast, fun {M} _ _ hM => hcap (M := fun _ => M) hM⟩

end Close

end IGBlueprint.Lib.N37_3Gd
