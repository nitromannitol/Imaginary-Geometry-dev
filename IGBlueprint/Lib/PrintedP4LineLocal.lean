import IGBlueprint.Lib.PrintedP4UnionLaw
import IGBlueprint.Lib.N2_3Restrict
import IGBlueprint.Lib.N14_3StrictClosed
import InteractingSLE.Spec.Coupling.WholeField9Entr
import InteractingSLE.GFF.LocalSets.GermCutoff

/-!
# The boundary flow line before it enters a disk is read from the field away from the disk

`linePast_of_farField`: let `σ` be a stopping time of the boundary flow line, and `O` a window which
contains the half plane minus a closed disk. There is one Borel function of the restriction of the
field to `O` which, on the event that the line up to `σ` does not enter a slightly larger disk, gives
`σ` and the line stopped at `σ`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal

namespace IGBlueprint.PrintedIV.LineLocal

open IGBlueprint IGBlueprint.PrintedIV
open InteractingSLE InteractingSLE.Restart InteractingSLE.Sec6 IGBlueprint.Lib
open LQGMetric (DistOn TestOn CondIndepEv)

/-! ### Almost surely a function of `Y` -/

/-- The events which are almost surely events of `m`. -/
@[instance_reducible] def aeSigma {Ω : Type} (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) : MeasurableSpace Ω where
  MeasurableSet' A := Known P m A
  measurableSet_empty := ⟨∅, @MeasurableSet.empty Ω m, ae_of_all _ fun _ => Iff.rfl⟩
  measurableSet_compl A := fun ⟨B, hB, h⟩ => ⟨Bᶜ, MeasurableSet.compl (m := m) hB, h.mono fun _ hx => not_congr hx⟩
  measurableSet_iUnion f hf := by
    choose B hB h using hf
    refine ⟨⋃ i, B i, @MeasurableSet.iUnion Ω ℕ m _ B hB, ?_⟩
    filter_upwards [ae_all_iff.2 h] with x hx
    simp only [mem_iUnion]
    exact exists_congr hx

section Factor

variable {Ω S : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω} {Y : Ω → S}

/-- A variable with almost surely `Y`-measurable events is almost surely a function of `Y`. -/
theorem exists_factor {T : Type} [MeasurableSpace T] [StandardBorelSpace T] [Nonempty T] {f : Ω → T}
    (hf : ∀ B, MeasurableSet B → Known P (observed Y) (f ⁻¹' B)) :
    ∃ F : S → T, Measurable F ∧ ∀ᵐ ω ∂P, f ω = F (Y ω) := by
  obtain ⟨e, he⟩ := exists_measurableEmbedding_real T
  obtain ⟨inv, hinv, hie⟩ := he.exists_measurable_extend measurable_id (fun _ => inferInstance)
  have h1 (q : ℚ) : ∃ C : Set S, MeasurableSet C ∧ ∀ᵐ ω ∂P, e (f ω) < q ↔ Y ω ∈ C := by
    obtain ⟨A, ⟨C, hC, rfl⟩, h⟩ := hf (e ⁻¹' Iio (q : ℝ)) (he.measurable measurableSet_Iio)
    exact ⟨C, hC, h⟩
  choose C hC h using h1
  let G : S → EReal := fun s => ⨅ q : ℚ, if s ∈ C q then ((q : ℝ) : EReal) else ⊤
  have hG : Measurable G := Measurable.iInf fun q => Measurable.ite (hC q) measurable_const measurable_const
  refine ⟨fun s => inv (G s).toReal, hinv.comp (measurable_ereal_toReal.comp hG), ?_⟩
  filter_upwards [ae_all_iff.2 h] with ω hω
  have h2 : G (Y ω) = (e (f ω) : EReal) := by
    refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun a ha => ?_) (le_iInf fun q => ?_)
    · obtain ⟨q, h3, h4⟩ := EReal.lt_iff_exists_rat_btwn.1 ha
      refine (iInf_le _ q).trans ?_
      rw [if_pos ((hω q).1 (EReal.coe_lt_coe_iff.1 h3))]
      exact h4.le
    · split_ifs with h3
      · exact EReal.coe_le_coe_iff.2 ((hω q).2 h3).le
      · exact le_top
  show f ω = inv (G (Y ω)).toReal
  rw [h2, EReal.toReal_coe]
  exact (congrFun hie (f ω)).symm

end Factor

/-! ### Conditional independence and determination -/

/-- An event of `mG ⊔ mB` which is conditionally independent of `mB` given `mG` is almost surely an
event of `mG`. -/
theorem known_of_condIndep {Ω : Type} {mG mB : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hG : mG ≤ mΩ) (hB : mB ≤ mΩ) {a : Set Ω}
    (h : ∀ b, MeasurableSet[mB] b → P[(a ∩ b).indicator (fun _ => (1 : ℝ)) | mG] =ᵐ[P]
      fun x => (P[a.indicator (fun _ => (1 : ℝ)) | mG]) x * (P[b.indicator (fun _ => (1 : ℝ)) | mG]) x)
    (hs : MeasurableSet[mG ⊔ mB] a) : Known P mG a := by
  have hsup : mG ⊔ mB ≤ mΩ := sup_le hG hB
  have haΩ : MeasurableSet a := hsup _ hs
  set p : Ω → ℝ := P[a.indicator (fun _ => (1 : ℝ)) | mG]
  have hpm : StronglyMeasurable[mG] p := stronglyMeasurable_condExp
  have hpi : Integrable p P := integrable_condExp
  have hai : Integrable (a.indicator fun _ => (1 : ℝ)) P := (integrable_const 1).indicator haΩ
  have hp0 : ∀ᵐ x ∂P, 0 ≤ p x := condExp_nonneg (ae_of_all _ fun x => indicator_nonneg (fun _ _ => zero_le_one) x)
  have hp1 : ∀ᵐ x ∂P, p x ≤ 1 := by
    have := condExp_mono (m := mG) hai (integrable_const (1 : ℝ))
      (ae_of_all P fun x => indicator_le_self' (fun _ _ => zero_le_one) x)
    rwa [condExp_const hG] at this
  -- the two set functions agree on the generators of `mG ⊔ mB`
  have key : ∀ u, MeasurableSet[mG ⊔ mB] u → ∫ x in u, p x ∂P = P.real (u ∩ a) := by
    have gen : ∀ g b, MeasurableSet[mG] g → MeasurableSet[mB] b → ∫ x in g ∩ b, p x ∂P = P.real (g ∩ b ∩ a) := by
      intro g b hg hb
      have hbΩ : MeasurableSet b := hB _ hb
      have h1 : P[fun x => p x * b.indicator (fun _ => (1 : ℝ)) x | mG] =ᵐ[P]
          fun x => p x * (P[b.indicator (fun _ => (1 : ℝ)) | mG]) x := by
        refine condExp_mul_of_stronglyMeasurable_left hpm ?_ ((integrable_const (1 : ℝ)).indicator hbΩ)
        have e : (p * b.indicator fun _ => (1 : ℝ)) = b.indicator p := by
          funext x
          by_cases hx : x ∈ b <;> simp [hx]
        rw [e]
        exact hpi.indicator hbΩ
      have h2 := h b hb
      have h3 : ∫ x in g, p x * b.indicator (fun _ => (1 : ℝ)) x ∂P =
          ∫ x in g, (a ∩ b).indicator (fun _ => (1 : ℝ)) x ∂P := by
        have hi : Integrable (fun x => p x * b.indicator (fun _ => (1 : ℝ)) x) P := by
          have e : (fun x => p x * b.indicator (fun _ => (1 : ℝ)) x) = b.indicator p := by
            funext x
            by_cases hx : x ∈ b <;> simp [hx]
          rw [e]
          exact hpi.indicator hbΩ
        rw [← setIntegral_condExp hG hi hg,
          ← setIntegral_condExp hG ((integrable_const (1 : ℝ)).indicator (haΩ.inter hbΩ)) hg]
        refine setIntegral_congr_ae (hG _ hg) ?_
        filter_upwards [h1, h2] with x hx1 hx2 _
        rw [hx1, hx2]
      have h4 : (fun x => p x * b.indicator (fun _ => (1 : ℝ)) x) = b.indicator p := by
        funext x
        by_cases hx : x ∈ b <;> simp [hx]
      rw [h4, setIntegral_indicator hbΩ, setIntegral_indicator (haΩ.inter hbΩ), setIntegral_const] at h3
      rw [h3, smul_eq_mul, mul_one, inter_comm a b, inter_assoc]
    have huniv : ∫ x, p x ∂P = P.real a := by
      rw [integral_condExp hG, integral_indicator_const _ haΩ, smul_eq_mul, mul_one]
    intro u hu
    refine MeasurableSpace.induction_on_inter (m := mG ⊔ mB)
      (s := {u | ∃ g b, MeasurableSet[mG] g ∧ MeasurableSet[mB] b ∧ u = g ∩ b})
      (C := fun u _ => ∫ x in u, p x ∂P = P.real (u ∩ a)) ?_ ?_ ?_ ?_ ?_ ?_ u hu
    · refine le_antisymm (sup_le (fun g hg => ?_) fun b hb => ?_) (MeasurableSpace.generateFrom_le ?_)
      · exact MeasurableSpace.measurableSet_generateFrom ⟨g, univ, hg, MeasurableSet.univ, (inter_univ g).symm⟩
      · exact MeasurableSpace.measurableSet_generateFrom ⟨univ, b, MeasurableSet.univ, hb, (univ_inter b).symm⟩
      · rintro _ ⟨g, b, hg, hb, rfl⟩
        exact (le_sup_left (a := mG) (b := mB) g hg).inter (le_sup_right (a := mG) (b := mB) b hb)
    · rintro _ ⟨g, b, hg, hb, rfl⟩ _ ⟨g', b', hg', hb', rfl⟩ -
      exact ⟨g ∩ g', b ∩ b', hg.inter hg', hb.inter hb', inter_inter_inter_comm g b g' b'⟩
    · simp
    · rintro _ ⟨g, b, hg, hb, rfl⟩
      exact gen g b hg hb
    · intro t ht ih
      have h1 := integral_add_compl (hsup _ ht) hpi
      have h2 : P.real (tᶜ ∩ a) = P.real a - P.real (t ∩ a) := by
        have := measureReal_inter_add_sdiff (μ := P) (s := a) (hsup _ ht)
        rw [sdiff_eq, inter_comm a t, inter_comm a tᶜ] at this
        linarith
      rw [h2, ← ih, ← huniv, ← h1]
      ring
    · intro f hd hf ih
      rw [integral_iUnion (fun i => hsup _ (hf i)) hd hpi.integrableOn, iUnion_inter,
        measureReal_def, measure_iUnion (fun i j hij => (hd hij).mono inter_subset_left inter_subset_left)
          fun i => (hsup _ (hf i)).inter haΩ, ENNReal.tsum_toReal_eq fun i => measure_ne_top _ _]
      exact tsum_congr ih
  -- `p` vanishes off `a` and is one on `a`
  have h1 : ∀ᵐ x ∂P, x ∈ aᶜ → p x = 0 := by
    have h2 : P.real (aᶜ ∩ a) = 0 := by rw [compl_inter_self, measureReal_empty]
    have h3 := (key aᶜ hs.compl).trans h2
    exact (ae_restrict_iff' haΩ.compl).1
      ((setIntegral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_ae hp0) hpi.integrableOn).1 h3)
  have h4 : ∀ᵐ x ∂P, x ∈ a → p x = 1 := by
    have h3 : ∫ x in a, (1 - p x) ∂P = 0 := by
      rw [integral_sub (integrable_const _).integrableOn hpi.integrableOn, setIntegral_const,
        key a hs, inter_self, smul_eq_mul, mul_one, sub_self]
    have h5 := (setIntegral_eq_zero_iff_of_nonneg_ae
      (ae_restrict_of_ae (hp1.mono fun x hx => sub_nonneg.2 hx))
      ((integrable_const _).sub hpi).integrableOn).1 h3
    filter_upwards [(ae_restrict_iff' haΩ).1 h5] with x hx hxa
    have : 1 - p x = 0 := hx hxa
    linarith
  refine ⟨{x | p x = 1}, hpm.measurable (measurableSet_singleton 1), ?_⟩
  filter_upwards [h1, h4] with x h1x h4x
  refine ⟨h4x, fun hp => ?_⟩
  by_contra hxa
  have := h1x hxa
  rw [hp] at this
  exact one_ne_zero this

/-! ### Dyadic times from below -/

def dyad (n : ℕ) (s : ℝ≥0) : ℚ≥0 := (⌊s * 2 ^ n⌋₊ : ℚ≥0) / 2 ^ n

theorem coe_dyad (n : ℕ) (s : ℝ≥0) : ((dyad n s : ℚ≥0) : ℝ≥0) = (⌊s * 2 ^ n⌋₊ : ℝ≥0) / 2 ^ n := by
  simp [dyad]

theorem dyad_le (n : ℕ) (s : ℝ≥0) : ((dyad n s : ℚ≥0) : ℝ≥0) ≤ s := by
  rw [coe_dyad, div_le_iff₀ (by positivity)]
  exact Nat.floor_le zero_le

theorem tendsto_dyad (s : ℝ≥0) : Tendsto (fun n => ((dyad n s : ℚ≥0) : ℝ≥0)) atTop (𝓝 s) := by
  have h : Tendsto (fun n : ℕ => (⌊(s : ℝ) * 2 ^ n⌋₊ : ℝ) / 2 ^ n) atTop (𝓝 s) :=
    (tendsto_nat_floor_mul_div_atTop s.2).comp (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ)))
  refine NNReal.tendsto_coe.1 (h.congr fun n => ?_)
  have : ⌊(s : ℝ) * 2 ^ n⌋₊ = ⌊s * 2 ^ n⌋₊ := by
    refine Nat.floor_congr fun m => ?_
    rw [← NNReal.coe_le_coe]; simp
  rw [coe_dyad, this]
  simp

/-! ### The lemma -/

/-- **The boundary line before it enters a disk is read from the field away from the disk.** -/
theorem linePast_of_farField {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k x φ : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞)
    (hη : InteractingSLE.IsFlowLine k b.value b.changes x φ P h η ζ)
    (σ : Ω → ℝ≥0∞) (hσζ : ∀ᵐ ω ∂P, σ ω ≤ ζ ω)
    (hσ : ∀ t : ℝ≥0∞, Known P (observed (linePast η ζ t)) {ω | σ ω ≤ t})
    (c : ℂ) (t r : ℝ) (ht : 0 < t) (htr : t < r) (hr : r < c.im)
    (O : Window) (hO : ∀ z : ℂ, 0 < z.im → z ∉ Metric.closedBall c t → z ∈ points O) (hOH : O ≤ hWin) :
    ∃ F : Fld O → ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ)), Measurable F ∧
      ∀ᵐ ω ∂P, (∀ s : ℝ≥0, (s : ℝ≥0∞) ≤ σ ω → η ω s ∉ Metric.ball c r) →
        F (restrictField O (h ω)) = (σ ω, linePast η ζ (σ ω) ω) := by
  obtain ⟨u₀, hu₀, -⟩ := InteractingSLE.PiecewiseConstant.existsUnique_isBoundedHarmonicExtension hb
  set h₀ : Ω → HField := InteractingSLE.WholeField.centredField h u₀ with hh₀
  have hz : LQGMetric.IsZeroBoundaryGFF hWin h₀ P :=
    InteractingSLE.Restart.isZeroBoundaryGFF_centredField_of_isGFFWithBoundaryData hh hu₀
  have hh₀m : Measurable h₀ := hz.measurable
  set U : TopologicalSpace.Opens ℂ := ⟨Metric.ball c r, Metric.isOpen_ball⟩ with hU
  have hUH : (U : Set ℂ) ⊆ QuantumZipper.H := by
    intro z hz'
    have h1 : ‖z - c‖ < r := by simpa [hU, dist_eq_norm] using hz'
    have h2 := (Complex.abs_im_le_norm (z - c)).trans_lt h1
    rw [Complex.sub_im, abs_lt] at h2
    show 0 < z.im
    linarith
  obtain ⟨G, hGm, hGd⟩ := InteractingSLE.GFF.exists_markovMap_upperHalfPlane hUH
  have hd := hGd hz
  set Y : Ω → Fld O := fun ω => restrictField O (h ω)
  have hYm : Measurable Y := (N2_3R.measurable_restrictField hOH).comp hh.1
  -- the part of the field outside the disk is a function of the field on `O`
  set χ : ContDiffBump c := ⟨(2 * t + r) / 3, (t + 2 * r) / 3, by linarith, by linarith⟩ with hχ
  have hχW : tsupport (χ : ℂ → ℝ) ⊆ U := by
    rw [χ.tsupport_eq]
    exact Metric.closedBall_subset_ball (show (t + 2 * r) / 3 < r by linarith)
  have hχO : tsupport (fun z => 1 - χ z) ∩ QuantumZipper.H ⊆ points O := by
    rintro z ⟨h1, h2⟩
    refine hO z h2 fun h3 => ?_
    have h4 : tsupport (fun z => 1 - χ z) ⊆ (Metric.ball c ((2 * t + r) / 3))ᶜ := by
      refine closure_minimal (fun w hw hw' => hw ?_) Metric.isOpen_ball.isClosed_compl
      show 1 - χ w = 0
      rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hw'), sub_self]
    exact h4 h1 (Metric.closedBall_subset_ball (show t < (2 * t + r) / 3 by linarith) h3)
  have hsig : InteractingSLE.LocalSets.fieldSigmaOn h₀ (points O) ≤ aeSigma (observed Y) P := by
    refine iSup₂_le fun ψ hψ => ?_
    have hm : Measurable[observed Y] fun ω => h₀ ω ψ := by
      let ψ' : Test O := ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, hψ⟩
      have e : (fun ω => h₀ ω ψ) = fun ω => Y ω ψ' - ∫ z, u₀ z * ψ z := by
        funext ω
        rw [hh₀, InteractingSLE.WholeField.centredField_apply h hu₀.1]
        congr 1
        rw [show Y ω ψ' = h ω (asTest hWin ψ') from N2_3R.restrictField_apply hOH _ _, N2_3R.asTest_eq hOH]
        congr 1
        ext z
        simp [N2_3R.incl, TestFunction.monoCLM_apply, hOH, ψ']
        rfl
      rw [e]
      exact (((LQGMetric.measurable_distOn_apply ψ').comp (comap_measurable Y))).sub_const _
    rintro _ ⟨B, hB, rfl⟩
    exact ⟨_, hm hB, ae_of_all _ fun _ => Iff.rfl⟩
  have hcompl : MeasurableSpace.comap (fun ω => InteractingSLE.LocalSets.markovCompl G (h₀ ω)) inferInstance ≤
      aeSigma (observed Y) P := by
    refine Measurable.comap_le ?_
    refine (@LQGMetric.measurable_distOn_iff _ Ω (aeSigma (observed Y) P) _).2 fun Φ => ?_
    obtain ⟨Z, hZ, hZe⟩ := InteractingSLE.LocalSets.exists_measurable_markovCompl_germ (W := U) (O := points O)
      hz hUH hd χ.contDiff (fun z => ⟨χ.nonneg, χ.le_one⟩) χ.hasCompactSupport hχW hχO Φ
    intro B hB
    obtain ⟨A, hA, hAe⟩ := hsig _ (hZ hB)
    refine ⟨A, hA, ?_⟩
    filter_upwards [hZe, hAe] with ω h1 h2
    rw [← h2]
    show _ ∈ B ↔ Z ω ∈ B
    rw [← h1]
  have hcomplm : Measurable fun ω => InteractingSLE.LocalSets.markovCompl G (h₀ ω) :=
    (InteractingSLE.LocalSets.measurable_markovCompl hGm).comp hh₀m
  -- the capped histories are functions of the field on `O`
  have hist : ∀ m : ℕ, ∃ (ηc : Ω → ℝ≥0 → ℂ) (F : Fld O → KHist), Measurable F ∧ (∀ ω, Continuous (ηc ω)) ∧
      (∀ ω, ηc ω 0 = x) ∧ (∀ᵐ ω ∂P, ∀ s, ηc ω s = η ω (capTime m (ζ ω) s)) ∧
      ∀ᵐ ω ∂P, khistOf (pathCoord (ηc ω)) (cutLife (ζ ω) m) (firstEntrance U (pathCoord (ηc ω))) = F (Y ω) := by
    intro m
    obtain ⟨ηc, hc, hm, h0, -, hae, hcoord, hlife⟩ := exists_capped_version IGBlueprint.Lib.N14_3Strict.lemma75_closed
      hk.1 hk.2 hb hh hη u₀ (m : ℝ≥0)
    set Hm : Ω → KHist := fun ω =>
      khistOf (pathCoord (ηc ω)) (cutLife (ζ ω) m) (firstEntrance U (pathCoord (ηc ω)))
    have hloc := InteractingSLE.WholeField.retainedRangeEntranceStatement k hk.1 hk.2 b.value b.changes hb x φ P h
      hh η ζ hη u₀ hu₀ (m : ℝ≥0) ηc hc hm hae U G hUH hGm hd
    have havoid : ∀ ω, AvoidsUpTo (ηc ω) (firstEntrance U (pathCoord (ηc ω))) U := by
      intro ω s hs hsU
      have hs0 : s ≠ 0 := by
        rintro rfl
        rw [h0] at hsU
        have := hUH hsU
        change 0 < (x : ℂ).im at this
        simp at this
      have hopen : IsOpen (ηc ω ⁻¹' U) := U.isOpen.preimage (hc ω)
      obtain ⟨l, hl, hlu⟩ := exists_Ioc_subset_of_mem_nhds (hopen.mem_nhds hsU) ⟨0, pos_iff_ne_zero.2 hs0⟩
      obtain ⟨q, hq1, hq2⟩ : ∃ q : ℚ≥0, l < (q : ℝ≥0) ∧ (q : ℝ≥0) < s := by
        obtain ⟨n, hn⟩ := ((tendsto_order.1 (tendsto_dyad ((l + s) / 2))).1 l
          (left_lt_add_div_two.2 hl)).exists
        exact ⟨_, hn, (dyad_le _ _).trans_lt (add_div_two_lt_right.2 hl)⟩
      have h1 : firstEntrance U (pathCoord (ηc ω)) ≤ ((q : ℝ≥0) : ℝ≥0∞) :=
        iInf₂_le q (show ηc ω q ∈ U from hlu ⟨hq1, hq2.le⟩)
      exact absurd (hs.trans h1) (not_le.2 (ENNReal.coe_lt_coe.2 hq2))
    -- the history is a measurable function of the centred field
    choose f hf hfe using fun q : ℚ≥0 => hcoord q
    obtain ⟨fl, hfl, hfle⟩ := hlife
    set Φ : HField → KHist := fun g =>
      khistOf (fun q => f q g) (fl g) (firstEntrance U fun q => f q g)
    have hΦ : Measurable Φ := by
      have h1 : Measurable fun g : HField => fun q => f q g := measurable_pi_iff.2 hf
      have h2 : Measurable fun g : HField => firstEntrance U fun q => f q g :=
        (measurable_firstEntrance U.isOpen.measurableSet).comp h1
      exact (measurable_histOf.comp (h2.prodMk h1)).prodMk (measurable_lifeRec.comp (hfl.prodMk h2))
    have hHΦ : ∀ᵐ ω ∂P, Hm ω = Φ (h₀ ω) := by
      filter_upwards [ae_all_iff.2 hfe, hfle] with ω h1 h2
      have h3 : pathCoord (ηc ω) = fun q => f q (h₀ ω) := funext h1
      simp only [Hm, Φ]
      rw [h3, h2]
    have hknown : ∀ B, MeasurableSet B → Known P (observed Y) (Hm ⁻¹' B) := by
      intro B hB
      have hsplit : MeasurableSet[MeasurableSpace.comap (fun ω => InteractingSLE.LocalSets.markovCompl G (h₀ ω))
          inferInstance ⊔ MeasurableSpace.comap (fun ω => G (h₀ ω)) inferInstance] (h₀ ⁻¹' (Φ ⁻¹' B)) := by
        refine (show Measurable[MeasurableSpace.comap (fun ω => InteractingSLE.LocalSets.markovCompl G (h₀ ω))
            inferInstance ⊔ MeasurableSpace.comap (fun ω => G (h₀ ω)) inferInstance] h₀ from ?_) (hΦ hB)
        refine (@LQGMetric.measurable_distOn_iff _ Ω (MeasurableSpace.comap
          (fun ω => InteractingSLE.LocalSets.markovCompl G (h₀ ω)) inferInstance ⊔
          MeasurableSpace.comap (fun ω => G (h₀ ω)) inferInstance) _).2 fun ψ => ?_
        have e : (fun ω => h₀ ω ψ) = fun ω =>
            InteractingSLE.LocalSets.markovCompl G (h₀ ω) ψ + G (h₀ ω) ψ := by
          funext ω
          show h₀ ω ψ = (h₀ ω ψ - G (h₀ ω) ψ) + G (h₀ ω) ψ
          ring
        rw [e]
        refine Measurable.add ?_ ?_
        · exact (LQGMetric.measurable_distOn_apply ψ).comp
            ((comap_measurable _).mono le_sup_left le_rfl)
        · exact (LQGMetric.measurable_distOn_apply ψ).comp
            ((comap_measurable _).mono le_sup_right le_rfl)
      have ha : MeasurableSet[markedHistSigma {ω | AvoidsUpTo (ηc ω) (firstEntrance U (pathCoord (ηc ω))) U} Hm]
          (Hm ⁻¹' B) := by
        refine MeasurableSpace.measurableSet_generateFrom ⟨B, hB, ?_⟩
        rw [eq_univ_of_forall (s := {ω | AvoidsUpTo (ηc ω) (firstEntrance U (pathCoord (ηc ω))) U}) havoid,
          univ_inter]
      have hae' : (Hm ⁻¹' B) =ᵐ[P] h₀ ⁻¹' (Φ ⁻¹' B) := by
        filter_upwards [hHΦ] with ω h1
        show (Hm ω ∈ B) = (Φ (h₀ ω) ∈ B)
        rw [h1]
      have hci : ∀ b, MeasurableSet[MeasurableSpace.comap (fun ω => G (h₀ ω)) inferInstance] b →
          P[(h₀ ⁻¹' (Φ ⁻¹' B) ∩ b).indicator (fun _ => (1 : ℝ)) |
              MeasurableSpace.comap (fun ω => InteractingSLE.LocalSets.markovCompl G (h₀ ω)) inferInstance] =ᵐ[P]
            fun x => (P[(h₀ ⁻¹' (Φ ⁻¹' B)).indicator (fun _ => (1 : ℝ)) |
              MeasurableSpace.comap (fun ω => InteractingSLE.LocalSets.markovCompl G (h₀ ω)) inferInstance]) x *
              (P[b.indicator (fun _ => (1 : ℝ)) |
              MeasurableSpace.comap (fun ω => InteractingSLE.LocalSets.markovCompl G (h₀ ω)) inferInstance]) x := by
        intro b hb
        have e1 : (Hm ⁻¹' B ∩ b).indicator (fun _ => (1 : ℝ)) =ᵐ[P]
            (h₀ ⁻¹' (Φ ⁻¹' B) ∩ b).indicator (fun _ => (1 : ℝ)) :=
          indicator_ae_eq_of_ae_eq_set (hae'.inter (Filter.EventuallyEq.refl _ b))
        have e2 : (Hm ⁻¹' B).indicator (fun _ => (1 : ℝ)) =ᵐ[P]
            (h₀ ⁻¹' (Φ ⁻¹' B)).indicator (fun _ => (1 : ℝ)) := indicator_ae_eq_of_ae_eq_set hae'
        filter_upwards [hloc _ b ha hb, condExp_congr_ae e1, condExp_congr_ae e2] with x h1 h2 h3
        rw [← h2, ← h3]
        exact h1
      obtain ⟨g, hg, hge⟩ := known_of_condIndep hcomplm.comap_le (hGm.comp hh₀m).comap_le hci hsplit
      obtain ⟨A, hA, hAe⟩ := hcompl g hg
      refine ⟨A, hA, ?_⟩
      filter_upwards [hae', hge, hAe] with ω h1 h2 h3
      exact (iff_of_eq h1).trans (h2.trans h3)
    obtain ⟨F, hF, hFe⟩ := exists_factor hknown
    exact ⟨ηc, F, hF, hc, h0, hae, hFe⟩
  choose ηc F hF hc h0 hae hFe using hist
  have hσ' : ∀ s : ℚ≥0, ∃ C : Set (ℝ≥0∞ × (ℚ≥0 → ℂ)), MeasurableSet C ∧
      ∀ᵐ ω ∂P, σ ω ≤ ((s : ℝ≥0) : ℝ≥0∞) ↔ linePast η ζ ((s : ℝ≥0) : ℝ≥0∞) ω ∈ C := by
    intro s
    obtain ⟨A, ⟨C, hC, rfl⟩, hA⟩ := hσ ((s : ℝ≥0) : ℝ≥0∞)
    exact ⟨C, hC, hA⟩
  choose C hC hCe using hσ'
  -- the record read from the capped histories
  set lp : ℕ → ℚ≥0 → Fld O → ℝ≥0∞ × (ℚ≥0 → ℂ) := fun m s y =>
    (if (F m y).2 ≤ ((s : ℝ≥0) : ℝ≥0∞) then (F m y).2 else ⊤, fun q => (F m y).1.2 (min q s))
  have hlp : ∀ m s, Measurable (lp m s) := by
    intro m s
    refine Measurable.prodMk (Measurable.ite (measurableSet_le (measurable_snd.comp (hF m)) measurable_const)
      (measurable_snd.comp (hF m)) measurable_const) (measurable_pi_iff.2 fun q => ?_)
    exact (measurable_pi_apply _).comp (measurable_snd.comp (measurable_fst.comp (hF m)))
  set good : ℕ → ℚ≥0 → Set (Fld O) := fun m s =>
    {y | (s : ℝ≥0) ≤ (m : ℝ≥0) ∧ ((F m y).1.1 ≤ ((s : ℝ≥0) : ℝ≥0∞) ∨ lp m s y ∈ C s)}
  have hgood : ∀ m s, MeasurableSet (good m s) := by
    intro m s
    have h1 : Measurable fun y => (F m y).1.1 := measurable_fst.comp (measurable_fst.comp (hF m))
    show MeasurableSet ({_y : Fld O | (s : ℝ≥0) ≤ (m : ℝ≥0)} ∩
      ({y | (F m y).1.1 ≤ ((s : ℝ≥0) : ℝ≥0∞)} ∪ lp m s ⁻¹' C s))
    exact (MeasurableSet.const _).inter ((measurableSet_le h1 measurable_const).union (hlp m s (hC s)))
  set S : Fld O → ℝ≥0∞ := fun y =>
    ⨅ (m : ℕ) (s : ℚ≥0), if y ∈ good m s then ((s : ℝ≥0) : ℝ≥0∞) else ⊤ with hS
  have hSm : Measurable S :=
    Measurable.iInf fun m => Measurable.iInf fun s => Measurable.ite (hgood m s) measurable_const measurable_const
  set Z : Fld O → ℝ≥0∞ := fun y => ⨅ m : ℕ, if (F m y).2 ≤ S y then (F m y).2 else ⊤
  have hZm : Measurable Z := Measurable.iInf fun m =>
    Measurable.ite (measurableSet_le (measurable_snd.comp (hF m)) hSm) (measurable_snd.comp (hF m)) measurable_const
  set V : Fld O → ℚ≥0 → ℂ := fun y q =>
    limUnder atTop fun n => (F ⌈q⌉₊ y).1.2 (dyad n (min ((q : ℝ≥0) : ℝ≥0∞) (S y)).toNNReal)
  have hVm : Measurable V := by
    refine measurable_pi_iff.2 fun q => ?_
    refine (StronglyMeasurable.limUnder (l := atTop) fun n => Measurable.stronglyMeasurable ?_).measurable
    have h1 : Measurable fun p : Fld O × ℕ => (F ⌈q⌉₊ p.1).1.2 ((p.2 : ℚ≥0) / 2 ^ n) :=
      measurable_from_prod_countable_left fun j => by
        show Measurable fun y => (F ⌈q⌉₊ y).1.2 ((j : ℚ≥0) / 2 ^ n)
        exact (measurable_pi_apply ((j : ℚ≥0) / 2 ^ n)).comp
          (measurable_snd.comp (measurable_fst.comp (hF ⌈q⌉₊)))
    have h2 : Measurable fun y => ⌊(min ((q : ℝ≥0) : ℝ≥0∞) (S y)).toNNReal * 2 ^ n⌋₊ :=
      Nat.measurable_floor.comp ((ENNReal.measurable_toNNReal.comp (measurable_const.min hSm)).mul_const _)
    exact h1.comp (measurable_id.prodMk h2)
  refine ⟨fun y => (S y, (Z y, V y)), hSm.prodMk (hZm.prodMk hVm), ?_⟩
  filter_upwards [hσζ, ae_all_iff.2 hae, ae_all_iff.2 hFe, ae_all_iff.2 hCe] with ω hle hae' hFe' hCe' hav
  -- the capped path enters the disk only after `σ`
  have hcap : ∀ (m : ℕ) (s : ℝ≥0), (s : ℝ≥0∞) ≤ σ ω → s ≤ m → ηc m ω s = η ω s := by
    intro m s hs hsm
    rw [hae' m s]
    congr 1
    refine min_eq_left ?_
    have h1 : (s : ℝ≥0∞) ≤ min (ζ ω) ((m : ℝ≥0) : ℝ≥0∞) := le_min (hs.trans hle) (ENNReal.coe_le_coe.2 hsm)
    have h2 : min (ζ ω) ((m : ℝ≥0) : ℝ≥0∞) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _)
    simpa using ENNReal.toNNReal_mono h2 h1
  have hT : ∀ m : ℕ, σ ω ≤ firstEntrance U (pathCoord (ηc m ω)) := by
    intro m
    refine le_iInf₂ fun q hq => ?_
    by_contra hlt
    rw [not_le] at hlt
    have h1 : ηc m ω q = η ω (capTime m (ζ ω) q) := hae' m q
    have h2 : ((capTime m (ζ ω) q : ℝ≥0) : ℝ≥0∞) ≤ σ ω := by
      refine le_trans (ENNReal.coe_le_coe.2 (min_le_left _ _)) hlt.le
    exact hav _ h2 (by rw [← h1]; exact hq)
  have hF1 : ∀ m, (F m (Y ω)).1.1 = firstEntrance U (pathCoord (ηc m ω)) := fun m => by
    rw [← hFe' m]; rfl
  have hF2 : ∀ (m : ℕ) (q : ℚ≥0), ((q : ℝ≥0) : ℝ≥0∞) ≤ firstEntrance U (pathCoord (ηc m ω)) →
      (F m (Y ω)).1.2 q = ηc m ω q := fun m q hq => by
    rw [← hFe' m]
    exact if_pos hq
  have hF3 : ∀ m : ℕ, (F m (Y ω)).2 =
      lifeRec (cutLife (ζ ω) m) (firstEntrance U (pathCoord (ηc m ω))) := fun m => by
    rw [← hFe' m]; rfl
  -- the stopping time
  have hiff : ∀ (m : ℕ) (s : ℚ≥0), (s : ℝ≥0) ≤ (m : ℝ≥0) →
      (((F m (Y ω)).1.1 ≤ ((s : ℝ≥0) : ℝ≥0∞) ∨ lp m s (Y ω) ∈ C s) ↔ σ ω ≤ ((s : ℝ≥0) : ℝ≥0∞)) := by
    intro m s hsm
    rw [hF1]
    by_cases hTs : firstEntrance U (pathCoord (ηc m ω)) ≤ ((s : ℝ≥0) : ℝ≥0∞)
    · exact iff_of_true (Or.inl hTs) ((hT m).trans hTs)
    have hsT := (not_le.1 hTs).le
    have e : lp m s (Y ω) = linePast η ζ ((s : ℝ≥0) : ℝ≥0∞) ω := by
      refine Prod.ext ?_ (funext fun q => ?_)
      · show (if (F m (Y ω)).2 ≤ ((s : ℝ≥0) : ℝ≥0∞) then (F m (Y ω)).2 else ⊤) =
          if ζ ω ≤ ((s : ℝ≥0) : ℝ≥0∞) then ζ ω else ⊤
        rw [hF3]
        have hsm' : ((s : ℝ≥0) : ℝ≥0∞) ≤ ((m : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_le_coe.2 hsm
        by_cases hζ : ζ ω ≤ ((s : ℝ≥0) : ℝ≥0∞)
        · have h1 : cutLife (ζ ω) m = ζ ω := if_pos (hζ.trans hsm')
          have h2 : lifeRec (cutLife (ζ ω) m) (firstEntrance U (pathCoord (ηc m ω))) = ζ ω := by
            rw [h1]; exact if_pos (hζ.trans hsT)
          rw [h2]
        · rw [if_neg hζ]
          refine ite_eq_right_iff.2 fun h1 => ?_
          unfold lifeRec cutLife at h1 ⊢
          split_ifs at h1 ⊢ <;> first | rfl | exact absurd h1 hζ
      · show (F m (Y ω)).1.2 (min q s) = η ω (min (min ((q : ℝ≥0) : ℝ≥0∞) ((s : ℝ≥0) : ℝ≥0∞)) (ζ ω)).toNNReal
        have hq : ((min q s : ℚ≥0) : ℝ≥0) ≤ (s : ℝ≥0) := NNRat.cast_le.2 (min_le_right _ _)
        rw [hF2 m _ ((ENNReal.coe_le_coe.2 hq).trans hsT), hae' m]
        congr 1
        show min ((min q s : ℚ≥0) : ℝ≥0) (min (ζ ω) ((m : ℝ≥0) : ℝ≥0∞)).toNNReal = _
        have h1 : ((min q s : ℚ≥0) : ℝ≥0) = min (q : ℝ≥0) (s : ℝ≥0) :=
          (NNRat.cast_mono (K := ℝ≥0)).map_min
        have h2 : min (ζ ω) ((m : ℝ≥0) : ℝ≥0∞) ≠ ⊤ :=
          ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _)
        have h3 : min (min ((q : ℝ≥0) : ℝ≥0∞) ((s : ℝ≥0) : ℝ≥0∞)) (ζ ω) =
            min (((min q s : ℚ≥0) : ℝ≥0) : ℝ≥0∞) (min (ζ ω) ((m : ℝ≥0) : ℝ≥0∞)) := by
          rw [h1, ENNReal.coe_min, ← min_assoc]
          refine (min_eq_left ?_).symm
          exact (min_le_left _ _).trans ((min_le_right _ _).trans (ENNReal.coe_le_coe.2 hsm))
        rw [h3]
        conv_rhs => rw [← ENNReal.coe_toNNReal h2, ← ENNReal.coe_min, ENNReal.toNNReal_coe]
    rw [e]
    exact ⟨fun h' => h'.elim (fun h'' => absurd h'' hTs) (hCe' s).2, fun h' => Or.inr ((hCe' s).1 h')⟩
  have hSσ : S (Y ω) = σ ω := by
    refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun a ha => ?_)
      (le_iInf fun m => le_iInf fun s => ?_)
    · obtain ⟨q, hq0, h1, h2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 ha
      set s : ℚ≥0 := q.toNNRat
      have hs : ((s : ℝ≥0) : ℝ≥0∞) = (Real.toNNReal q : ℝ≥0∞) := by
        congr 1
        apply NNReal.eq
        rw [Real.coe_toNNReal _ (by exact_mod_cast hq0)]
        show (((s : ℚ≥0) : ℝ≥0) : ℝ) = (q : ℝ)
        have : ((s : ℚ≥0) : ℚ) = q := Rat.coe_toNNRat q hq0
        conv_rhs => rw [← this]
        norm_cast
      rw [← hs] at h1 h2
      have hm : (s : ℝ≥0) ≤ (⌈s⌉₊ : ℝ≥0) := by
        have := NNRat.cast_mono (K := ℝ≥0) (Nat.le_ceil s)
        simpa using this
      have hmem : Y ω ∈ good ⌈s⌉₊ s := ⟨hm, (hiff _ _ hm).2 h1.le⟩
      refine (iInf₂_le ⌈s⌉₊ s).trans ?_
      rw [if_pos hmem]
      exact h2.le
    · split_ifs with hmem
      · exact (hiff m s hmem.1).1 hmem.2
      · exact le_top
  have hZζ : Z (Y ω) = if ζ ω ≤ σ ω then ζ ω else ⊤ := by
    have hterm : ∀ m : ℕ, (F m (Y ω)).2 ≤ S (Y ω) → (F m (Y ω)).2 = ⊤ ∨ (F m (Y ω)).2 = ζ ω := by
      intro m _
      rw [hF3]
      unfold lifeRec cutLife
      split_ifs <;> simp
    split_ifs with hζ
    · by_cases htop : ζ ω = ⊤
      · rw [htop]
        refine iInf_eq_top.2 fun m => ?_
        split_ifs with h1
        · rcases hterm m h1 with h2 | h2
          · exact h2
          · rw [h2, htop]
        · rfl
      refine le_antisymm ?_ (le_iInf fun m => ?_)
      · obtain ⟨m, hm⟩ := ENNReal.exists_nat_gt htop
        have h1 : (F m (Y ω)).2 = ζ ω := by
          have h2 : cutLife (ζ ω) m = ζ ω := if_pos (by simpa using hm.le)
          rw [hF3, h2]
          exact if_pos (hζ.trans (hT m))
        refine (iInf_le _ m).trans ?_
        rw [h1, hSσ, if_pos hζ]
      · split_ifs with h1
        · rcases hterm m h1 with h2 | h2
          · rw [h2]; exact le_top
          · rw [h2]
        · exact le_top
    · refine iInf_eq_top.2 fun m => ?_
      split_ifs with h1
      · rcases hterm m h1 with h2 | h2
        · exact h2
        · rw [h2, hSσ] at h1
          exact absurd h1 hζ
      · rfl
  have hV : V (Y ω) = fun q : ℚ≥0 => η ω (min (min ((q : ℝ≥0) : ℝ≥0∞) (σ ω)) (ζ ω)).toNNReal := by
    funext q
    have hs : min ((q : ℝ≥0) : ℝ≥0∞) (σ ω) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _)
    set s : ℝ≥0 := (min ((q : ℝ≥0) : ℝ≥0∞) (σ ω)).toNNReal with hsdef
    have hsc : (s : ℝ≥0∞) = min ((q : ℝ≥0) : ℝ≥0∞) (σ ω) := ENNReal.coe_toNNReal hs
    have hsq : s ≤ (q : ℝ≥0) := ENNReal.coe_le_coe.1 (hsc.le.trans (min_le_left _ _))
    have hsσ : (s : ℝ≥0∞) ≤ σ ω := hsc.le.trans (min_le_right _ _)
    have hsm : s ≤ (⌈q⌉₊ : ℝ≥0) := hsq.trans (by
      have := NNRat.cast_mono (K := ℝ≥0) (Nat.le_ceil q)
      simpa using this)
    have hrhs : (min (min ((q : ℝ≥0) : ℝ≥0∞) (σ ω)) (ζ ω)).toNNReal = s := by
      rw [min_eq_left ((min_le_right _ _).trans hle)]
    rw [hrhs, ← hcap ⌈q⌉₊ s hsσ hsm]
    refine Tendsto.limUnder_eq ?_
    refine (((hc ⌈q⌉₊ ω).tendsto s).comp (tendsto_dyad s)).congr fun n => ?_
    rw [hSσ, ← hsdef]
    exact (hF2 _ _ ((ENNReal.coe_le_coe.2 (dyad_le n s)).trans (hsσ.trans (hT _)))).symm
  show (S (Y ω), (Z (Y ω), V (Y ω))) = (σ ω, linePast η ζ (σ ω) ω)
  rw [hZζ, hV, hSσ]
  rfl

end IGBlueprint.PrintedIV.LineLocal
