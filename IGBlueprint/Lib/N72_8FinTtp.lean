import IGBlueprint.Lib.N72_8FinTsnDefs
import IGBlueprint.Lib.N6_4FinCorr
import IGBlueprint.Lib.N42_1FinWMean
import IGBlueprint.Lib.N42_1FinMWord
import IGBlueprint.Lib.N37_3Opening
import IGBlueprint.Lib.AeFactor
import IGBlueprint.S04Local

/-!
# Node 72.8, `Tsn.TubePartner`: partners in tube charts

`tube_ac`: if the word `v` in the tube has the heights of `w` near the window, then the field of `w`, seen in the tube, is equivalent to the field of `v` on the window (4.1, second clause,
with the half-plane as the domain). At the root the difference of the means is bounded and vanishes at the other points, so it vanishes (`HarmRemovable`).
`tubePartner`: one Borel set of samples. For each tube and word there is a Borel set `B` of full measure of fields on the window which have a partner; a sample is asked to be in `B`
whenever this is almost sure for its word. That condition on the word is Borel, since the law of the field is measurable in the word.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Tsn

open IGBlueprint IGBlueprint.Lib

variable {τ : Tube}

/-- The chart is continuous up to the line. -/
theorem Tube.Good.lim (h : τ.Good) (t : ℝ) : Tendsto τ.ψ (𝓝[H] (t : ℂ)) (𝓝 (τ.ψ t)) := by
  obtain ⟨F, Fc, -, Fe, -⟩ := h.ext
  have h0 : pt (t : ℂ) ∈ closure half := N4_5.pt_mem_closure_half (by simp)
  have h1 : Tendsto (fun z : ℂ => pt z) (𝓝[H] (t : ℂ)) (𝓝[closure half] (pt (t : ℂ))) :=
    tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.tendsto _).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun z hz => N4_5.pt_mem_closure_half (le_of_lt hz)⟩
  have h2 := (Fc _ h0).tendsto.comp h1
  rw [Fe t (by simp)] at h2
  refine OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff.2 (h2.congr' (eventually_nhdsWithin_of_forall fun z hz => ?_))
  exact Fe z (le_of_lt hz)

theorem Tube.Good.inj (h : τ.Good) : InjOn τ.ψ H := fun z hz w hw e => by
  obtain ⟨F, -, Fi, Fe, -⟩ := h.ext
  exact OnePoint.coe_injective (Fi (N4_5.pt_mem_closure_half (le_of_lt hz)) (N4_5.pt_mem_closure_half (le_of_lt hw))
    ((Fe z (le_of_lt hz)).trans ((congrArg pt e).trans (Fe w (le_of_lt hw)).symm)))

/-- The chart goes to the line at the points in `J`. -/
theorem Tube.Good.lim_real (h : τ.Good) {t : ℝ} (ht : t ∈ τ.J) : Tendsto τ.ψ (𝓝[H] (t : ℂ)) (𝓝[H] (((τ.ψ t).re : ℝ) : ℂ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun z hz => h.maps hz⟩
  have e : (((τ.ψ t).re : ℝ) : ℂ) = τ.ψ t := Complex.ext (by simp) (by simp [(h.real t ht).1])
  rw [e]; exact h.lim t

/-- **The two fields are equivalent on the window.** -/
theorem tube_ac {k : ℝ} (hk : 0 < k) (h : τ.Good) {v w : Word} (hv : v.ordered) (hm : Matched k τ v w) :
    Equivalent ((w.field k).map (coordField τ.V τ.ψ τ.β (chi k))) ((v.field k).map (restrictField τ.V)) := by
  obtain ⟨r₀, hr₀, hroot⟩ := h.root
  have hnear : ∀ t : ℝ, |t| < r₀ → (t : ℂ) ∈ closure (points τ.V) := fun t ht => by
    have h1 : (t : ℂ) ∈ closure (halfDisk r₀) := by
      refine Metric.mem_closure_iff.2 fun ε hε => ?_
      obtain ⟨η, h0, h1, h2⟩ : ∃ η : ℝ, 0 < η ∧ η < ε ∧ |t| + η < r₀ :=
        ⟨min (ε / 2) ((r₀ - |t|) / 2), lt_min (half_pos hε) (by linarith), (min_le_left _ _).trans_lt (half_lt_self hε), by linarith [min_le_right (ε / 2) ((r₀ - |t|) / 2)]⟩
      have e : ‖(η : ℂ) * Complex.I‖ = η := by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg h0.le]
      refine ⟨(t : ℂ) + (η : ℂ) * Complex.I, ⟨show 0 < ((t : ℂ) + (η : ℂ) * Complex.I).im by simpa using h0, mem_ball_zero_iff.2 ?_⟩, by rw [dist_self_add_right, e]; exact h1⟩
      refine (norm_add_le _ _).trans_lt ?_
      rwa [e, Complex.norm_real, Real.norm_eq_abs]
    exact closure_mono hroot h1
  have hcon : ∀ t : ℝ, |t| < r₀ → t ∈ interior {x : ℝ | (x : ℂ) ∈ closure (points τ.V)} := fun t ht =>
    mem_interior_iff_mem_nhds.2 (mem_of_superset ((isOpen_lt continuous_abs continuous_const).mem_nhds ht) hnear)
  let C : Corridor := ⟨hWin, τ.V, 0, r₀ / 2, τ.ψ, τ.β⟩
  have hfits : C.fits hWin := by
    refine ⟨N6_4Fin.greenian_hWin, N6_4Fin.isRegion_H, Subset.rfl, h.reg, h.bdd, inter_subset_right, h.up, ?_, hcon 0 (by simpa using hr₀),
      hcon (r₀ / 2) (by rw [abs_of_pos (half_pos hr₀)]; linarith), h.diff, h.inj, h.maps, h.lift, fun x hx => ?_⟩
    · show (0 : ℝ) ≠ r₀ / 2
      linarith
    · obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 h.opn x (h.flat x hx)
      rw [Real.ball_eq_Ioo] at hb
      refine ⟨r, hr, inter_subset_right, fun t ht K hK hKc => ?_⟩
      have h1 : τ.ψ t ∉ K := fun h2 => by
        have h3 : 0 < (τ.ψ t).im := hK h2
        rw [(h.real t (hb ht)).1] at h3; exact lt_irrefl _ h3
      exact (h.lim t).eventually (hKc.isClosed.isOpen_compl.mem_nhds h1)
  have hmw := N4_1.mean_spec' k w
  have hmh := N4_1.mean_spec' k v
  obtain ⟨M₁, hM₁⟩ := hmw.2.1
  obtain ⟨M₂, hM₂⟩ := hmh.2.1
  have hharm : InnerProductSpace.HarmonicOnNhd (fun z => w.mean k (τ.ψ z) - chi k * τ.β z - v.mean k z) QuantumZipper.H := by
    intro z hz
    have h1 := N4_1.harmonicAt_comp (hmw.1 (τ.ψ z) (h.maps hz)) (h.diff.analyticAt (QuantumZipper.isOpen_H.mem_nhds hz))
    have h2 := (InteractingSLE.Impl.harmonicOnNhd_const_mul (chi k) (N4_1.harmonicOnNhd_lift QuantumZipper.isOpen_H h.diff h.lift)) z hz
    exact (h1.sub h2).sub (hmh.1 z hz)
  have hmatch : C.matched k v (w.mean k) := by
    intro x hx
    obtain ⟨r₁, hr₁, hb⟩ := Metric.isOpen_iff.1 h.opn x (h.flat x hx)
    rw [Real.ball_eq_Ioo] at hb
    obtain ⟨r₂, hr₂, hh⟩ := hm x hx
    have hsub : ∀ t ∈ Ioo (x - min r₁ r₂) (x + min r₁ r₂), t ∈ τ.J ∧ t ∈ Ioo (x - r₂) (x + r₂) := fun t ht =>
      ⟨hb ⟨by linarith [ht.1, min_le_left r₁ r₂], by linarith [ht.2, min_le_left r₁ r₂]⟩, by linarith [ht.1, min_le_right r₁ r₂], by linarith [ht.2, min_le_right r₁ r₂]⟩
    refine ⟨min r₁ r₂, lt_min hr₁ hr₂, HarmRemovable.tendsto_zero_of_finite (finite_singleton (0 : ℝ)) (hharm.mono inter_subset_right) ?_ fun t ht ht0 => ?_⟩
    · intro t _ ht
      obtain ⟨δ, hδ, h1⟩ := Metric.tendsto_nhdsWithin_nhds.1 (h.real t (hsub t ht).1).2 1 one_pos
      refine ⟨δ, hδ, M₁ + |chi k| * 1 + M₂, fun z hz => ?_⟩
      have h2 := hM₁ (τ.ψ z) (h.maps hz.2)
      have h3 := hM₂ z hz.2
      have h4 : |τ.β z| ≤ 1 := by
        have := h1 hz.2 hz.1
        rw [Real.dist_eq, sub_zero] at this; exact this.le
      calc |w.mean k (τ.ψ z) - chi k * τ.β z - v.mean k z|
          ≤ |w.mean k (τ.ψ z)| + |chi k * τ.β z| + |v.mean k z| := (abs_sub _ _).trans (add_le_add_left (abs_sub _ _) _)
        _ ≤ M₁ + |chi k| * 1 + M₂ := by
            rw [abs_mul]
            have := mul_le_mul_of_nonneg_left h4 (abs_nonneg (chi k))
            linarith
    · obtain ⟨a1, a2, a3⟩ := hh t (hsub t ht).2 ht0
      have h3 := ((hmw.2.2 _ a2).comp (h.lim_real (hsub t ht).1)).sub ((h.real t (hsub t ht).1).2.const_mul (chi k)) |>.sub (hmh.2.2 t a1)
      rw [a3, mul_zero, sub_zero, sub_self] at h3
      exact h3
  exact (IGBlueprint.n4_1 k hk).2 C hWin v (w.mean k) hfits hv hmw.1 hmatch

/-- **Partners in tube charts.** -/
theorem tubePartner : TubePartner := by
  intro k hk 𝒯 h𝒯 hg 𝒲 h𝒲 hr A hA
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  -- the good fields on the window
  have key : ∀ τ ∈ 𝒯, ∀ v ∈ 𝒲, ∃ B : Set (Fld τ.V), MeasurableSet B ∧ (∀ᵐ y ∂(v.field k).map (restrictField τ.V), y ∈ B) ∧ ∀ y ∈ B, ∃ h' ∈ A v, restrictField τ.V h' = y := fun τ hτ v hv => by
    have : StandardBorelSpace (Fld τ.V) := LQGMetric.standardBorelSpace_distOn _
    have : IsProbabilityMeasure (v.field k) := N7_1F.isProb_word k v
    obtain ⟨D, hD, hDm, hDA⟩ := (hA v hv).exists_measurable_mem
    have h1 : ∀ᵐ y ∂(v.field k).map (restrictField τ.V), ∃ h' ∈ A v, restrictField τ.V h' = y :=
      AeFactor.ae_map_of_image (N2_3R.measurable_restrictField (hg τ hτ).up) hDm (mem_ae_iff.1 hD) fun G hG => ⟨G, hDA G hG, rfl⟩
    obtain ⟨B, hB, hBm, hBP⟩ := h1.exists_measurable_mem
    exact ⟨B, hBm, hB, hBP⟩
  choose! B hBm hB hBP using key
  have mc : ∀ τ ∈ 𝒯, Measurable (coordField τ.V τ.ψ τ.β (chi k) : HField → Fld τ.V) := fun τ hτ =>
    N27_1Fin.coord_meas _ ((hg τ hτ).diff.mono (hg τ hτ).up) ((hg τ hτ).inj.mono (hg τ hτ).up) (fun z hz => (hg τ hτ).maps ((hg τ hτ).up hz)) ((hg τ hτ).lift.1.mono (hg τ hτ).up)
  set Z : Tube → Word → Set Word := fun τ v => {w | w.field k (coordField τ.V τ.ψ τ.β (chi k) ⁻¹' (B τ v)ᶜ) = 0} with hZ
  have mZ : ∀ τ ∈ 𝒯, ∀ v ∈ 𝒲, MeasurableSet (Z τ v) := fun τ hτ v hv =>
    ((Measure.measurable_coe (mc τ hτ (hBm τ hτ v hv).compl)).comp (N42_1Fin.measurable_wfield k)) (measurableSet_singleton 0)
  set P : Tube → Word → Set StS := fun τ v => {q | q.1 ∈ Z τ v → coordField τ.V τ.ψ τ.β (chi k) q.2.2 ∈ B τ v} with hP
  refine ⟨⋂ τ ∈ 𝒯, ⋂ v ∈ 𝒲, P τ v, ⟨MeasurableSet.biInter h𝒯 fun τ hτ => MeasurableSet.biInter h𝒲 fun v hv => ?_, fun w hw => ?_⟩, fun w X h hq τ hτ v hv hm => ?_⟩
  · exact (measurable_fst (mZ τ hτ v hv)).himp (((mc τ hτ).comp (measurable_snd.comp measurable_snd)) (hBm τ hτ v hv))
  · have h0 : ∀ τ ∈ 𝒯, ∀ v ∈ 𝒲, ∀ᵐ z ∂coupled k w, (w, z) ∈ P τ v := fun τ hτ v hv => by
      by_cases hz : w ∈ Z τ v
      · have h1 : ∀ᵐ g ∂w.field k, coordField τ.V τ.ψ τ.β (chi k) g ∈ B τ v := hz
        rw [← N37_3.coupled_snd hk.1 hw.1] at h1
        filter_upwards [ae_of_ae_map measurable_snd.aemeasurable h1] with u hu _
        exact hu
      · exact Eventually.of_forall fun _ h1 => absurd h1 hz
    filter_upwards [(ae_ball_iff h𝒯).2 fun τ hτ => (ae_ball_iff h𝒲).2 (h0 τ hτ)] with z hz
    exact mem_iInter₂.2 fun τ hτ => mem_iInter₂.2 fun v hv => hz τ hτ v hv
  · have h1 : w ∈ Z τ v := by
      have h2 := (tube_ac hk.1 (hg τ hτ) (hr v hv).1 hm).1.ae_le (hB τ hτ v hv)
      exact ae_of_ae_map (mc τ hτ).aemeasurable h2
    exact hBP τ hτ v hv _ (mem_iInter₂.1 (mem_iInter₂.1 hq τ hτ) v hv h1)

end IGBlueprint.Lib.N72_8Fin.Tsn
