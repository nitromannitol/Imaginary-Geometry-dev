import MoT.S07H
import MoT.S07IB
import MoT.S07IC

/-!
# S07I: Lemma 7.2, the field in the current disk (text §7, `l:diskkernel`, piece 7.9)

`field_in_disk` is the numbered statement `Anc.anc_7_2`, with its exact type. The proof is that of the text: the identity of characters of 7.8 from the time
`t` to the time `T`, then `T → ∞` along the integers. The limit is a statement about one generated ray (`tendsto_mean_var`; files `S07IA`, `S07IB`,
`S07IC`). Used from 7.8: `S07H.condExp_char`, and `S07H.mean_martingale` for the sign of the variance.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S07I

theorem ae_generated {γ w : ℝ} (hγ : 0 < γ) (hw : 0 < w) : ∀ᵐ a ∂wpLaw (γ ^ 2) (w - 2) 0, a.generated :=
  (S07F.planeLaw (pow_pos hγ 2) hw).2.1.mono fun _ h => h.1

/-- **The limit `T → ∞`** (lines 267 to 285), for almost every single ray: the tested mean and the tested variance at the time `T`, read
in the frame of the reverse time `t`, tend to those of `Φ_t^*(G - α₀ log|z|)`. -/
theorem tendsto_mean_var {γ w : ℝ} (hγ : 0 < γ) (hw : 0 < w) (t : ℝ) :
    ∀ᵐ a ∂wpLaw (γ ^ 2) (w - 2) 0, ∀ φ : Test dWin, ∫ z, φ z = 0 →
      Tendsto (fun T => S07H.meanAt γ w a t T φ) atTop
        (𝓝 (∫ z, (Anc7.planeMean γ w (Anc7.rayChart a t z) + corr γ (Anc7.rayChart a t) z) * φ z)) ∧
      Tendsto (fun T => S07H.varAt a t T φ) atTop
        (𝓝 (S03F1.pair (fun z z' => S03F1.kerC (Anc7.rayChart a t z) (Anc7.rayChart a t z')) φ φ)) :=
  (ae_generated hγ hw).mono fun _ ha _ hφ => ⟨tendsto_mean ha γ w t hφ, tendsto_var ha t hφ⟩

section Pair

variable {γ w : ℝ} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {a : Ω → PlaneRay} {h : Ω → PlaneField}

theorem ae_conf (hγ : 0 < γ) (hw : 0 < w) (E : Anc7.InwardPair γ w P a h) (t : ℝ) :
    ∀ᵐ ω ∂P, Conf (Anc7.rayChart (a ω) t) dWin ⊤ := by
  have h1 := ae_generated hγ hw
  rw [← E.law] at h1
  exact (ae_of_ae_map E.meas.aemeasurable h1).mono fun ω h => conf_chart h t

theorem known_chart (hγ : 0 < γ) (hw : 0 < w) (E : Anc7.InwardPair γ w P a h) (t : ℝ) {z : ℂ} (hz : z ∈ points dWin) :
    S05M6.KnownBy (MeasurableSpace.comap a inferInstance) P fun ω => Anc7.rayChart (a ω) t z := by
  rw [pts] at hz
  have h1 := aemeasurable_chart (ae_generated hγ hw) t hz
  rw [← E.law] at h1
  obtain ⟨g, hg, he⟩ := h1
  exact ⟨g ∘ a, hg.comp (comap_measurable a), ae_of_ae_map E.meas.aemeasurable he⟩

/-- Given the whole ray, the field in the current disk has the characters of `Φ_t^*(G - α₀ log|z|)`. -/
theorem condExp_ray (hγ : 0 < γ) (hw : 0 < w) (E : Anc7.InwardPair γ w P a h) (t : ℝ) (φ : Test dWin) (hφ : ∫ z, φ z = 0) :
    P[fun ω => cis (Anc7.fieldInDisk γ (a ω) (h ω) t φ) | MeasurableSpace.comap a inferInstance] =ᵐ[P] fun ω =>
      charGaussian (∫ z, (Anc7.planeMean γ w (Anc7.rayChart (a ω) t z) + corr γ (Anc7.rayChart (a ω) t) z) * φ z)
        (S03F1.pair (fun z z' => S03F1.kerC (Anc7.rayChart (a ω) t z) (Anc7.rayChart (a ω) t z')) φ φ) := by
  have hs : ⇑(asTest ⊤ φ) = ⇑φ := Lib.N2_3.coe_asTest φ (subset_univ _)
  have e : asTest dWin φ = φ := Lib.N2_3.asTest_self φ
  have hpl : LocallyIntegrableOn (Anc7.planeMean γ w) (points ⊤) :=
    ((S05M6.locInt_log 0 (points ⊤)).smul (-(Q γ - w / (2 * γ)))).congr
      (Eventually.of_forall fun z => by simp [Anc7.planeMean])
  have hi : ∀ z, S05M6.KnownBy (MeasurableSpace.comap a inferInstance) P fun ω => (points dWin).indicator (Anc7.rayChart (a ω) t) z := fun z => by
    by_cases hz : z ∈ points dWin
    · simpa only [indicator_of_mem hz] using known_chart hγ hw E t hz
    · simpa only [indicator_of_notMem hz] using S05M6.KnownBy.of_measurable (@measurable_const _ _ _ (MeasurableSpace.comap a inferInstance) _)
  have h1 := S05M6.freeze_chg γ E.field (S03F1.ker_kerC ⊤) (Eventually.of_forall fun _ _ => hpl) (V := fun _ => dWin)
    (F := fun ω => Anc7.rayChart (a ω) t) (T := fun _ => asTest ⊤ φ)
    (S05M6.KnownBy.of_measurable (@measurable_const _ _ _ (MeasurableSpace.comap a inferInstance) _)) hi
    ((ae_conf hγ hw E t).mono fun _ h _ => h)
    (fun z => S05M6.KnownBy.of_measurable (@measurable_const _ _ _ (MeasurableSpace.comap a inferInstance) _))
    (Eventually.of_forall fun ω _ => by rw [hs]; exact φ.tsupport_subset) (Eventually.of_forall fun ω _ => by rw [hs]; exact hφ)
  simp only [hs, e, indicator_univ] at h1
  exact h1.mono fun ω h => h (mem_univ ω)

theorem norm_charGaussian (m v : ℝ) : ‖charGaussian m v‖ = Real.exp (-v / 2) := by
  rw [charGaussian, Complex.norm_exp]; congr 1; simp [neg_div]

/-- **Lemma 7.2**, exactly the numbered statement `Anc.anc_7_2`: given the marked driver up to the reverse time `t`, the field `Φ_t^* h` is the free
field on the disk plus the mean `m_t`, modulo constants. -/
theorem field_in_disk : ∀ {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {a : Ω → PlaneRay} {h : Ω → PlaneField} (E : MoT.Anc7.InwardPair γ w P a h) (t : ℝ),
    Anc6.FreeGiven ((MoT.Anc7.drivenBy t).comap a) P dWin S03F1.kerD
      (fun ω => Anc6.Frame.disk.mean γ (w + 2) (MoT.Anc7.rayTip (a ω) t) (MoT.Anc7.rayForce (a ω) t))
      (fun ω => MoT.Anc7.fieldInDisk γ (a ω) (h ω) t) := by
  intro γ w hγ' hw Ω mΩ P a h E t
  have hγ := hγ'.1
  have hP : IsProbabilityMeasure P := E.field.prob
  have hle := E.meas.comap_le
  have hD : (Anc7.drivenBy t).comap a ≤ MeasurableSpace.comap a inferInstance := MeasurableSpace.comap_mono (S07G.drivenBy_le t)
  refine ⟨hP, hD.trans hle, MeasurableSet.univ, ?_, fun φ hφ => ?_⟩
  · rw [Measure.restrict_univ]
    have h1 := E.field.meas
    rw [Measure.restrict_univ] at h1
    exact S05M6.aemeasurable_chg γ h1 (ae_conf hγ hw E t) fun z hz => (known_chart hγ hw E t hz).aemeasurable hle
  let f (n : ℕ) (ω : Ω) : ℂ := charGaussian (S07H.meanAt γ w (a ω) t (t + n) φ) (S07H.varAt (a ω) t (t + n) φ)
  have hf (n : ℕ) := S07H.condExp_char hγ hw E.meas E.law (t₀ := t) (T := t + n) (by simp) φ hφ
  have hfi (n : ℕ) : Integrable (f n) P := by
    by_contra hn
    have h1 := hf n
    rw [condExp_of_not_integrable hn] at h1
    obtain ⟨ω, hω⟩ := h1.exists
    exact Complex.exp_ne_zero _ hω.symm
  have hf1 (n : ℕ) : ∀ᵐ ω ∂P, ‖f n ω‖ ≤ 1 := by
    obtain ⟨M, C, h1, h2, -⟩ := S07H.mean_martingale hγ hw E.meas E.law t φ hφ
    filter_upwards [h1, h2] with ω a1 a2
    have a3 := a2.2.2 n
    rw [(a1 n).2] at a3
    rw [norm_charGaussian, Real.exp_le_one_iff]
    simp only [NNReal.coe_natCast] at a3
    linarith
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop
      (𝓝 (charGaussian (∫ z, (Anc7.planeMean γ w (Anc7.rayChart (a ω) t z) + corr γ (Anc7.rayChart (a ω) t) z) * φ z)
        (S03F1.pair (fun z z' => S03F1.kerC (Anc7.rayChart (a ω) t z) (Anc7.rayChart (a ω) t z')) φ φ))) := by
    have h1 := tendsto_mean_var hγ hw t
    rw [← E.law] at h1
    filter_upwards [ae_of_ae_map E.meas.aemeasurable h1] with ω h2
    obtain ⟨a1, a2⟩ := h2 φ hφ
    have hT : Tendsto (fun n : ℕ => t + (n : ℝ)) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
    exact (S05M6.continuous_charGaussian.tendsto _).comp ((a1.comp hT).prodMk_nhds (a2.comp hT))
  have h3 := tendsto_condExp_unique (m := (Anc7.drivenBy t).comap a) f (fun _ => P[f 0 | (Anc7.drivenBy t).comap a]) _ _ hfi
    (fun _ => integrable_condExp) hlim (Eventually.of_forall fun _ => tendsto_const_nhds) (fun _ => 1) (integrable_const _)
    (fun ω => ‖P[f 0 | (Anc7.drivenBy t).comap a] ω‖) integrable_condExp.norm hf1 (fun _ => Eventually.of_forall fun _ => le_rfl)
    fun n => ((hf n).trans (hf 0).symm).trans (condExp_condExp_of_le le_rfl (hD.trans hle)).symm
  have h4 := (condExp_condExp_of_le (f := fun ω => cis (Anc7.fieldInDisk γ (a ω) (h ω) t φ)) (μ := P) hD hle).symm.trans
    ((condExp_congr_ae (condExp_ray hγ hw E t φ hφ)).trans (h3.trans ((condExp_condExp_of_le le_rfl (hD.trans hle)).trans (hf 0))))
  filter_upwards [h4] with ω h5 _
  simp only [indicator_univ]
  exact h5

end Pair

end MoT.S07I
