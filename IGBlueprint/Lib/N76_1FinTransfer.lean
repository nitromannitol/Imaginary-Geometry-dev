import IGBlueprint.Lib.N76_1FinDefs
import IGBlueprint.Lib.N76_1FinWindowIff

/-!
# Node 76.1: the window property depends on the law of the process only

* `ext e w`: the process rebuilt from its values `w` on a dense sequence `e` of parameters.
* `exists_windowEvent`: a Borel set of sequences `w` which decides, for continuous processes, whether the
  window property holds with some limit measure.
* `window_transfer`: two almost surely continuous processes whose values on a dense sequence have the same
  law have the window property together.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal Classical

namespace IGBlueprint.Lib.N76_1Fin

open N76_1VagueLocal N76_1VagueCertificate N76_1VagueReader N76_1FreeWindowCore QuantumZipper.E6

variable {X : Type} [MetricSpace X] [ProperSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

/-- The process rebuilt from its values on a sequence of parameters. -/
def ext (e : ℕ → X × ℝ) (w : ℕ → ℝ) (x : X) (r : ℝ) : ℝ :=
  limUnder atTop fun N => w (SimpleFunc.nearestPtInd e N (x, r))

theorem measurable_ext (e : ℕ → X × ℝ) :
    Measurable fun q : (ℕ → ℝ) × X × ℝ => ext e q.1 q.2.1 q.2.2 := by
  unfold ext
  refine (StronglyMeasurable.limUnder fun N => Measurable.stronglyMeasurable ?_).measurable
  have h1 : Measurable fun q : (ℕ → ℝ) × ℕ => q.1 q.2 :=
    measurable_from_prod_countable_left fun n => measurable_pi_apply n
  exact h1.comp (measurable_fst.prodMk ((SimpleFunc.nearestPtInd e N).measurable.comp measurable_snd))

theorem ext_eq {D : Set X} {e : ℕ → X × ℝ} (heS : ∀ n, e n ∈ D ×ˢ Ioi (0 : ℝ))
    (hd : D ×ˢ Ioi (0 : ℝ) ⊆ closure (range e)) {Z : X → ℝ → ℝ}
    (hZ : ContinuousOn (fun p : X × ℝ => Z p.1 p.2) (D ×ˢ Ioi 0)) {x : X} {r : ℝ}
    (hp : (x, r) ∈ D ×ˢ Ioi (0 : ℝ)) : ext e (fun n => Z (e n).1 (e n).2) x r = Z x r := by
  have h1 := SimpleFunc.tendsto_nearestPt (hd hp)
  have h2 : Tendsto (fun N => SimpleFunc.nearestPt e N (x, r)) atTop (𝓝[D ×ˢ Ioi 0] (x, r)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h1
      (Eventually.of_forall fun N => heS _)
  exact ((hZ (x, r) hp).tendsto.comp h2).limUnder_eq

/-! ### Merging two sequences of measures -/

def mrg (α β : ℕ → Measure X) (n : ℕ) : Measure X := if Even n then α (n / 2) else β (n / 2)

theorem tendsto_half : Tendsto (fun n : ℕ => n / 2) atTop atTop :=
  Nat.tendsto_div_const_atTop two_ne_zero

theorem mrg_even (α β : ℕ → Measure X) (n : ℕ) : mrg α β (2 * n) = α n := by
  simp [mrg]

theorem mrg_odd (α β : ℕ → Measure X) (n : ℕ) : mrg α β (2 * n + 1) = β n := by
  have h1 : ¬ Even (2 * n + 1) := by simp [parity_simps]
  have h2 : (2 * n + 1) / 2 = n := by omega
  simp [mrg, h1, h2]

theorem localVague_mrg {D : Set X} {α β : ℕ → Measure X} {μ : Measure X} :
    LocalVague D (mrg α β) μ ↔ LocalVague D α μ ∧ LocalVague D β μ := by
  have t0 : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n => by simp only [id]; omega) tendsto_id
  have t1 : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => by simp only [id]; omega) tendsto_id
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨⟨h1, h2, fun K hK hKc => ?_, fun f hf hfc hfD => ?_⟩,
      ⟨h1, h2, fun K hK hKc => ?_, fun f hf hfc hfD => ?_⟩⟩
    · exact (t0.eventually (h3 K hK hKc)).mono fun n hn => by rwa [mrg_even] at hn
    · exact ((h4 f hf hfc hfD).comp t0).congr fun n => by
        simp only [Function.comp_apply, mrg_even]
    · exact (t1.eventually (h3 K hK hKc)).mono fun n hn => by rwa [mrg_odd] at hn
    · exact ((h4 f hf hfc hfD).comp t1).congr fun n => by
        simp only [Function.comp_apply, mrg_odd]
  · rintro ⟨⟨h1, h2, h3, h4⟩, -, -, h3', h4'⟩
    refine ⟨h1, h2, fun K hK hKc => ?_, fun f hf hfc hfD => ?_⟩
    · filter_upwards [tendsto_half.eventually (h3 K hK hKc),
        tendsto_half.eventually (h3' K hK hKc)] with n ha hb
      unfold mrg
      split_ifs
      exacts [ha, hb]
    · refine (((h4 f hf hfc hfD).comp tendsto_half).if' (p := fun n : ℕ => Even n)
        ((h4' f hf hfc hfD).comp tendsto_half)).congr fun n => ?_
      unfold mrg
      split_ifs <;> rfl

theorem measurable_mrg {A : Type} [MeasurableSpace A] {α β : ℕ → A → Measure X}
    (hα : ∀ n, Measurable (α n)) (hβ : ∀ n, Measurable (β n)) (n : ℕ) :
    Measurable fun a => mrg (fun j => α j a) (fun j => β j a) n := by
  unfold mrg
  split_ifs
  exacts [hα _, hβ _]

/-- The integral of a fixed function is a Borel function of the measure. -/
theorem measurable_integral_right {f : X → ℝ} (hf : Measurable f) :
    Measurable fun m : Measure X => ∫ x, f x ∂m := by
  have hE : MeasurableSet {m : Measure X | Integrable f m} := by
    have : {m : Measure X | Integrable f m} = {m | ∫⁻ x, ‖f x‖ₑ ∂m < ⊤} := by
      ext m
      exact ⟨fun h => h.2, fun h => ⟨hf.aestronglyMeasurable, h⟩⟩
    rw [this]
    exact measurableSet_lt (Measure.measurable_lintegral hf.enorm) measurable_const
  have he : (fun m : Measure X => ∫ x, f x ∂m) = fun m => if Integrable f m then
      (∫⁻ x, ENNReal.ofReal (f x) ∂m).toReal - (∫⁻ x, ENNReal.ofReal (-f x) ∂m).toReal else 0 := by
    funext m
    split_ifs with h
    · exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part h
    · exact integral_undef h
  rw [he]
  exact Measurable.ite hE
    ((Measure.measurable_lintegral hf.ennreal_ofReal).ennreal_toReal.sub
      (Measure.measurable_lintegral hf.neg.ennreal_ofReal).ennreal_toReal) measurable_const

theorem measurable_dMeas {A : Type} [MeasurableSpace A] {vol : Measure X} [SFinite vol] {D : Set X}
    {C : ℝ} {g : A × X → ℝ≥0∞} (hg : Measurable g) :
    Measurable fun a => dMeas vol D C fun x => g (a, x) := by
  unfold dMeas
  exact measurable_withDensity (μ := vol.restrict D) (f := fun a x => ENNReal.ofReal C * g (a, x))
    (hg.const_mul _)

/-! ### The event -/

/-- The dyadic measures, the window suprema and the window infima, merged into one sequence. -/
def allMeas (vol : Measure X) (D : Set X) (a b : ℝ) (c c' : ℕ → ℝ) (e : ℕ → X × ℝ) (N n : ℕ)
    (w : ℕ → ℝ) : Measure X :=
  mrg (fun j => qMeasure vol D a b (ext e w) ((2 : ℝ) ^ j)⁻¹)
    (mrg (fun j => dMeas vol D (c (N + 1)) (supDens a b (ext e w) (N + 1) j))
      (fun j => dMeas vol D (c' (N + 1)) (infDens a b (ext e w) (N + 1) j))) n

theorem measurable_dyadic {vol : Measure X} [SFinite vol] (D : Set X) (a b : ℝ) (e : ℕ → X × ℝ)
    (r : ℝ) : Measurable fun w => qMeasure vol D a b (ext e w) r := by
  have h1 : Measurable fun q : (ℕ → ℝ) × X => qDens a b (ext e q.1) r q.2 := by
    unfold qDens
    exact measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul
      ((measurable_ext e).comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))))
  exact measurable_withDensity (μ := vol.restrict D)
    (f := fun (w : ℕ → ℝ) (x : X) => ENNReal.ofReal (qDens a b (ext e w) r x)) h1.ennreal_ofReal

theorem measurable_supM {vol : Measure X} [SFinite vol] (D : Set X) (a b C : ℝ) (e : ℕ → X × ℝ)
    (N j : ℕ) : Measurable fun w => dMeas vol D C (supDens a b (ext e w) N j) :=
  measurable_dMeas (g := fun q : (ℕ → ℝ) × X => supDens a b (ext e q.1) N j q.2)
    (measurable_supDens (Z := ext e) (measurable_ext e) a b N j)

theorem measurable_infM {vol : Measure X} [SFinite vol] (D : Set X) (a b C : ℝ) (e : ℕ → X × ℝ)
    (N j : ℕ) : Measurable fun w => dMeas vol D C (infDens a b (ext e w) N j) :=
  measurable_dMeas (g := fun q : (ℕ → ℝ) × X => infDens a b (ext e q.1) N j q.2)
    (measurable_infDens (Z := ext e) (measurable_ext e) a b N j)

theorem measurable_allMeas {vol : Measure X} [SFinite vol] (D : Set X) (a b : ℝ) (c c' : ℕ → ℝ)
    (e : ℕ → X × ℝ) (N n : ℕ) : Measurable (allMeas vol D a b c c' e N n) := by
  unfold allMeas
  refine measurable_mrg (fun j => measurable_dyadic D a b e _) (fun m => ?_) n
  exact measurable_mrg (fun j => measurable_supM D a b _ e _ j) (fun j => measurable_infM D a b _ e _ j) m

theorem allMeas_iff {vol : Measure X} [IsFiniteMeasureOnCompacts vol] {D : Set X} (hD : IsOpen D)
    {a b : ℝ} {c c' : ℕ → ℝ} {e : ℕ → X × ℝ} {w : ℕ → ℝ}
    (hw : ContinuousOn (fun p : X × ℝ => ext e w p.1 p.2) (D ×ˢ Ioi 0)) (μ : Measure X) :
    HasWindowProperty vol D a b c c' (ext e w) μ ↔
      diffuseSupport D μ ∧ ∀ N, LocalVague D (fun n => allMeas vol D a b c c' e N n w) μ := by
  have hwm : Measurable fun p : X × ℝ => ext e w p.1 p.2 := (measurable_ext e).comp measurable_prodMk_left
  rw [window_iff hD hw hwm]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, fun N => localVague_mrg.2 ⟨h2, localVague_mrg.2 (h3 (N + 1) (by omega))⟩⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, (localVague_mrg.1 (h2 0)).1, fun N hN => ?_⟩
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    exact localVague_mrg.1 (localVague_mrg.1 (h2 M)).2

/-- Borel events for sequences of measures with a common local vague limit. -/
theorem exists_limitEvent [Nonempty X] [NoncompactSpace X] {D : Set X} (hD : IsOpen D)
    {T : ℕ → ℕ → (ℕ → ℝ) → Measure X} (hT : ∀ N n, Measurable (T N n))
    (hcom : ∀ w μ ν N, LocalVague D (fun n => T 0 n w) μ → LocalVague D (fun n => T N n w) ν → ν = μ) :
    ∃ E : Set (ℕ → ℝ), MeasurableSet E ∧ ∀ w : ℕ → ℝ,
      (w ∈ E ↔ ∃ μ, diffuseSupport D μ ∧ ∀ N, LocalVague D (fun n => T N n w) μ) := by
  obtain ⟨E2, hE2, hdiff⟩ := measurableSet_diffuse hD
  have hI : ∀ N, ∀ f : X → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ D →
      ∀ n, Measurable fun w => ∫ z, f z ∂T N n w := fun N f hf _ _ n =>
    (measurable_integral_right hf.measurable).comp (hT N n)
  have hE := fun N => measurableSet_exists_localVague hD (hT N) (hI N)
  have hch := measurable_measure_choice hD (hT 0) (hI 0)
  refine ⟨_, (MeasurableSet.iInter hE).inter (hch hE2), fun w => ?_⟩
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : ∃ μ, LocalVague D (fun n => T 0 n w) μ := mem_iInter.1 h1 0
    have h2' : h3.choose ∈ E2 := by
      have := h2
      simp only [mem_preimage, h3, ↓reduceDIte] at this
      exact this
    have h4 := h3.choose_spec
    refine ⟨h3.choose, (hdiff _ h4.1 h4.2.1).1 h2', fun N => ?_⟩
    obtain ⟨ν, hν⟩ : ∃ μ, LocalVague D (fun n => T N n w) μ := mem_iInter.1 h1 N
    rw [← hcom w _ ν N h4 hν]
    exact hν
  · rintro ⟨μ, h1, h4⟩
    refine ⟨mem_iInter.2 fun N => ⟨μ, h4 N⟩, ?_⟩
    have h5 : ∃ μ, LocalVague D (fun n => T 0 n w) μ := ⟨μ, h4 0⟩
    have h6 : h5.choose = μ := localVague_unique hD h5.choose_spec (h4 0)
    simp only [mem_preimage, h5, ↓reduceDIte, h6]
    exact (hdiff μ (h4 0).1 (h4 0).2.1).2 h1

/-- A Borel set of sequences which decides the window property. -/
theorem exists_windowEvent [Nonempty X] [NoncompactSpace X] {vol : Measure X} [SFinite vol]
    [IsFiniteMeasureOnCompacts vol] {D : Set X} (hD : IsOpen D) (a b : ℝ) (c c' : ℕ → ℝ)
    (e : ℕ → X × ℝ) :
    ∃ E : Set (ℕ → ℝ), MeasurableSet E ∧ ∀ w : ℕ → ℝ,
      ContinuousOn (fun p : X × ℝ => ext e w p.1 p.2) (D ×ˢ Ioi 0) →
      (w ∈ E ↔ ∃ μ, HasWindowProperty vol D a b c c' (ext e w) μ) := by
  obtain ⟨E, hE, h⟩ := exists_limitEvent hD
    (T := allMeas vol D a b c c' e) (measurable_allMeas D a b c c' e) fun w μ ν N h1 h2 =>
      localVague_unique hD (localVague_mrg.1 h2).1 (localVague_mrg.1 h1).1
  exact ⟨E, hE, fun w hw => (h w).trans (exists_congr fun μ => (allMeas_iff hD hw μ).symm)⟩

/-- The window property only sees the values on `D × (0, ∞)`. -/
theorem hasWindow_congr {vol : Measure X} {D : Set X} (hD : IsOpen D) {a b : ℝ} {c c' : ℕ → ℝ}
    {Z Z' : X → ℝ → ℝ} (h : ∀ x ∈ D, ∀ r : ℝ, 0 < r → Z' x r = Z x r) {μ : Measure X}
    (hZ : HasWindowProperty vol D a b c c' Z μ) : HasWindowProperty vol D a b c c' Z' μ := by
  obtain ⟨h1, h2, h3, h4⟩ := hZ
  have hq : ∀ x ∈ D, ∀ r : ℝ, 0 < r → qDens a b Z' r x = qDens a b Z r x := fun x hx r hr => by
    simp only [qDens, h x hx r hr]
  refine ⟨h1.congr fun p hp => h p.1 hp.1 p.2 hp.2, ?_, h3, fun N hN f hf hfc hfD hf0 => ?_⟩
  · have he : (fun n : ℕ => qMeasure vol D a b Z' ((2 : ℝ) ^ n)⁻¹) =
        fun n => qMeasure vol D a b Z ((2 : ℝ) ^ n)⁻¹ := by
      funext n
      unfold qMeasure weight
      refine withDensity_congr_ae ?_
      filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
      rw [hq x hx _ (by positivity)]
    rw [he]
    exact h2
  · obtain ⟨k1, k2⟩ := h4 N hN f hf hfc hfD hf0
    refine ⟨k1.congr fun j => ?_, k2.congr fun j => ?_⟩
    · congr 1
      refine setLIntegral_congr_fun hD.measurableSet fun x hx => ?_
      have : qSupWinENN a b Z' N j x = qSupWinENN a b Z N j x := by
        unfold qSupWinENN
        exact iSup_congr fun ρ => iSup_congr fun hρ => by rw [hq x hx ρ ((QuantumZipper.E6.winLo_pos N j).trans_le hρ.1)]
      simp only [this]
    · congr 1
      refine setLIntegral_congr_fun hD.measurableSet fun x hx => ?_
      have : qInfWinENN a b Z' N j x = qInfWinENN a b Z N j x := by
        unfold qInfWinENN
        exact iInf_congr fun ρ => iInf_congr fun hρ => by rw [hq x hx ρ ((QuantumZipper.E6.winLo_pos N j).trans_le hρ.1)]
      simp only [this]

/-- **The window property passes between processes with the same law.** -/
theorem window_transfer [Nonempty X] [NoncompactSpace X] {vol : Measure X} [SFinite vol]
    [IsFiniteMeasureOnCompacts vol] {D : Set X} (hD : IsOpen D) {a b : ℝ} {c c' : ℕ → ℝ}
    {e : ℕ → X × ℝ} (heS : ∀ n, e n ∈ D ×ˢ Ioi (0 : ℝ))
    (hd : D ×ˢ Ioi (0 : ℝ) ⊆ closure (range e))
    {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {A : Ω → X → ℝ → ℝ} {B : Ω' → X → ℝ → ℝ}
    (hAm : AEMeasurable (fun ω n => A ω (e n).1 (e n).2) P)
    (hBm : AEMeasurable (fun ω n => B ω (e n).1 (e n).2) Q)
    (hlaw : P.map (fun ω n => A ω (e n).1 (e n).2) = Q.map (fun ω n => B ω (e n).1 (e n).2))
    (hBc : ∀ᵐ ω ∂Q, ContinuousOn (fun p : X × ℝ => B ω p.1 p.2) (D ×ˢ Ioi 0))
    (hA : ∀ᵐ ω ∂P, ∃ μ, HasWindowProperty vol D a b c c' (A ω) μ) :
    ∀ᵐ ω ∂Q, ∃ μ, HasWindowProperty vol D a b c c' (B ω) μ := by
  obtain ⟨E, hE, hiff⟩ := exists_windowEvent (vol := vol) hD a b c c' e
  have key : ∀ Z : X → ℝ → ℝ, ContinuousOn (fun p : X × ℝ => Z p.1 p.2) (D ×ˢ Ioi 0) →
      ((fun n => Z (e n).1 (e n).2) ∈ E ↔ ∃ μ, HasWindowProperty vol D a b c c' Z μ) := by
    intro Z hZ
    have h1 : ∀ x ∈ D, ∀ r : ℝ, 0 < r → ext e (fun n => Z (e n).1 (e n).2) x r = Z x r :=
      fun x hx r hr => ext_eq heS hd hZ ⟨hx, hr⟩
    rw [hiff _ (hZ.congr fun p hp => h1 p.1 hp.1 p.2 hp.2)]
    exact ⟨fun ⟨μ, hμ⟩ => ⟨μ, hasWindow_congr hD (fun x hx r hr => (h1 x hx r hr).symm) hμ⟩,
      fun ⟨μ, hμ⟩ => ⟨μ, hasWindow_congr hD h1 hμ⟩⟩
  have h1 : ∀ᵐ w ∂P.map (fun ω n => A ω (e n).1 (e n).2), w ∈ E :=
    (ae_map_iff hAm hE).2 (hA.mono fun ω hω => (key _ hω.choose_spec.1).2 hω)
  rw [hlaw] at h1
  filter_upwards [(ae_map_iff hBm hE).1 h1, hBc] with ω h2 h3
  exact (key _ h3).1 h2

end IGBlueprint.Lib.N76_1Fin
