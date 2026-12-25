import MoT.S07HP
import MoT.S05M6
import MoT.S07HM

/-!
# S07H: the identity for the disk (, piece 7.8; text §7, proof of Lemma 7.2, "the finite-duration identity")

`mean_martingale`: along the reverse radial flow the means of the pinned disk field, tested by `φ` of mass zero, are martingales with the
bracket `-dC_t(φ)`. `condExp_char`: hence the identity of characters between two reverse times. `disk_identity`: the same for a field
which is free given the driver.

Readings. Every `γ > 0` and `w > 0` is allowed, `r = w + 2`. The martingales are stated for versions `M`, `C`, equal to the tested mean
and kernel outside one null set at all times: on a null set the ray is not a curve and the flow has no meaning. Nothing is weaker than
the plan. In `disk_identity` the field `K` is any field which is free with mean `m_T` given `𝒟_T`; `disk_identity_free` is the case
`K = G + m_T` with `G` independent of `𝒟_T`, as in the plan.

Files: A flow, B dependence on the point, C measurability in the driver, D observables, E the algebra of the generator, F limits of
martingales, G state process, H Itô formula, I generator zero and bounds, J martingales at two points, K Fubini, L tested mean and
kernel, M the three martingales, N the flow of the ray, O the driver of the ray, P links, Q the field `G + m_T`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S07H

open InteractingSLE.Ito (nullAugmented)

variable {γ w : ℝ} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {a : Ω → PlaneRay}

/-- **The tested means are martingales with the right bracket** (text, proof of Lemma 7.2). For a test `φ` of mass zero, from the
reverse time `t₀` on and for the marked driver only, `M_t(φ)`, `M_t(φ)² + C_t(φ)` and `exp (i M_t(φ) - C_t(φ)/2)` are martingales with
continuous paths. (`M`, `C` are versions: outside one null set they are equal to `meanAt`, `varAt` at all times.) -/
theorem mean_martingale (hγ : 0 < γ) (hw : 0 < w) (ha : Measurable a) (hP : P.map a = wpLaw (γ ^ 2) (w - 2) 0) (t₀ : ℝ)
    (φ : Test dWin) (hφ : ∫ z, φ z = 0) :
    ∃ M C : ℝ≥0 → Ω → ℝ,
      (∀ᵐ ω ∂P, ∀ s : ℝ≥0, M s ω = meanAt γ w (a ω) t₀ (t₀ + s) φ ∧ C s ω = varAt (a ω) t₀ (t₀ + s) φ) ∧
      (∀ᵐ ω ∂P, Continuous (M · ω) ∧ Continuous (C · ω) ∧ ∀ s, 0 ≤ C s ω) ∧
      Martingale M (nullAugmented (S07G.drivenFrom ha t₀) P) P ∧
      Martingale (fun s ω => M s ω ^ 2 + C s ω) (nullAugmented (S07G.drivenFrom ha t₀) P) P ∧
      Martingale (fun s ω => charGaussian (M s ω) (C s ω)) (nullAugmented (S07G.drivenFrom ha t₀) P) P := by
  have := prob_of_law hγ hw ha hP
  obtain ⟨B, u₀, v₀, c, H, hl⟩ := exists_drive hγ hw ha hP t₀
  obtain ⟨ρ, h0, h1, hs⟩ := exists_radius φ
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := H.mart_all hγ.ne' h0 h1 hs hφ (al γ (w + 2) * ∫ z, S03F1.kerC 0 z * φ z)
    (M := fun t ω => tM γ (w + 2) ρ φ (uu γ (w + 2) B u₀ c ω) (bet v₀ c t ω) t + al γ (w + 2) * ∫ z, S03F1.kerC 0 z * φ z)
    (C := fun t ω => tC ρ φ (uu γ (w + 2) B u₀ c ω) t + S03F1.pair S03F1.kerC φ φ) (fun _ _ => rfl) (fun _ _ => rfl)
  refine ⟨_, _, ?_, Eventually.of_forall fun ω => ⟨c1 ω, c2 ω, fun s => c3 s ω⟩, c4, c5, c6⟩
  filter_upwards [hl] with ω h s
  exact ⟨(meanAt_eq (H.contU ω) h.2 hφ h0 h1 hs s).symm, (varAt_eq (H.contU ω) (fun s => (h.2 s).1) hφ h0 h1 hs s).symm⟩

/-- **7.8, the identity of characters**: for `t₀ ≤ T`, `E[exp (i M_T(φ) - C_T(φ)/2) | 𝒟_{t₀}] = exp (i (m_{t₀}, φ) - C_𝔻(φ,φ)/2)`,
where `M_T`, `C_T` are the mean and the kernel at the time `T` read in the frame of the time `t₀`. -/
theorem condExp_char (hγ : 0 < γ) (hw : 0 < w) (ha : Measurable a) (hP : P.map a = wpLaw (γ ^ 2) (w - 2) 0) {t₀ T : ℝ} (hT : t₀ ≤ T)
    (φ : Test dWin) (hφ : ∫ z, φ z = 0) :
    P[fun ω => charGaussian (meanAt γ w (a ω) t₀ T φ) (varAt (a ω) t₀ T φ) | (Anc7.drivenBy t₀).comap a] =ᵐ[P] fun ω =>
      charGaussian (∫ z, Anc6.Frame.disk.mean γ (w + 2) (Anc7.rayTip (a ω) t₀) (Anc7.rayForce (a ω) t₀) z * φ z)
        (S03F1.pair S03F1.kerD φ φ) := by
  have := prob_of_law hγ hw ha hP
  obtain ⟨M, C, hMC, -, -, -, hE⟩ := mean_martingale hγ hw ha hP t₀ φ hφ
  obtain ⟨L, rfl⟩ : ∃ L : ℝ≥0, T = t₀ + L := ⟨(T - t₀).toNNReal, by rw [Real.coe_toNNReal _ (sub_nonneg.2 hT)]; ring⟩
  have h1 := InteractingSLE.Sec7.Lemma71D.condExp_nullAugmented_ae_eq (𝓐 := S07G.drivenFrom ha t₀) (hE.integrable L) 0
  have h2 := hE.2 0 L zero_le
  have e0 : (S07G.drivenFrom ha t₀) 0 = (Anc7.drivenBy t₀).comap a := by
    show (Anc7.drivenBy (t₀ + ((0 : ℝ≥0) : ℝ))).comap a = _
    rw [NNReal.coe_zero, add_zero]
  rw [e0] at h1
  have h3 : (fun ω => charGaussian (meanAt γ w (a ω) t₀ (t₀ + L) φ) (varAt (a ω) t₀ (t₀ + L) φ)) =ᵐ[P]
      fun ω => charGaussian (M L ω) (C L ω) := by
    filter_upwards [hMC] with ω h
    rw [(h L).1, (h L).2]
  refine (condExp_congr_ae h3).trans (h1.symm.trans (h2.trans ?_))
  filter_upwards [hMC, ae_contU hγ hw ha hP] with ω h hu
  rw [(h 0).1, (h 0).2, NNReal.coe_zero, add_zero, meanAt_self hu, varAt_self hu]

/-- **7.8, the disk identity for a finite time.** Let `K` be a field on the disk which, given the marked driver up to the reverse time `T`,
is the free field plus the mean `m_T`, modulo constants (for instance `G + m_T` with `G` free and independent of `𝒟_T`). Then for `t₀ ≤ T`,
given the marked driver up to `t₀`, the field `K ∘ g_{t₀,T} + Q log|g_{t₀,T}'|` is the free field plus the mean `m_{t₀}`, modulo constants. -/
theorem disk_identity (hγ : 0 < γ) (hw : 0 < w) (ha : Measurable a) (hP : P.map a = wpLaw (γ ^ 2) (w - 2) 0) {t₀ T : ℝ} (hT : t₀ ≤ T)
    {K : Ω → Fld dWin} (hK : Anc6.FreeGiven ((Anc7.drivenBy T).comap a) P dWin S03F1.kerD
      (fun ω => Anc6.Frame.disk.mean γ (w + 2) (Anc7.rayTip (a ω) T) (Anc7.rayForce (a ω) T)) K) :
    Anc6.FreeGiven ((Anc7.drivenBy t₀).comap a) P dWin S03F1.kerD
      (fun ω => Anc6.Frame.disk.mean γ (w + 2) (Anc7.rayTip (a ω) t₀) (Anc7.rayForce (a ω) t₀))
      (fun ω => chg γ dWin (revFlow (a ω) t₀ T) (K ω)) := by
  have hc : ∀ᵐ ω ∂P, Conf (revFlow (a ω) t₀ T) dWin dWin := (ae_contU hγ hw ha hP).mono fun ω h => conf_revFlow h hT
  have hF : ∀ z ∈ points dWin, S05M6.KnownBy ((Anc7.drivenBy T).comap a) P fun ω => revFlow (a ω) t₀ T z := fun z hz =>
    known_revFlow hγ hw ha hP hT (points_dWin ▸ hz)
  have hle : (Anc7.drivenBy t₀).comap a ≤ (Anc7.drivenBy T).comap a := MeasurableSpace.comap_mono (S07G.drivenBy_mono hT)
  have hprob := hK.prob
  refine ⟨hprob, hle.trans hK.le, MeasurableSet.univ, ?_, fun φ hφ => ?_⟩
  · have hm := hK.meas
    rw [Measure.restrict_univ] at hm ⊢
    exact S05M6.aemeasurable_chg γ hm hc fun z hz => (hF z hz).aemeasurable hK.le
  · have hs : ⇑(asTest ⊤ φ) = ⇑φ := Lib.N2_3.coe_asTest φ (subset_univ _)
    have hcst {α : Type} [MeasurableSpace α] (x : α) : S05M6.KnownBy ((Anc7.drivenBy T).comap a) P fun _ : Ω => x :=
      S05M6.KnownBy.of_measurable (@measurable_const _ _ _ ((Anc7.drivenBy T).comap a) _)
    have hi : ∀ z, S05M6.KnownBy ((Anc7.drivenBy T).comap a) P fun ω => (points dWin).indicator (revFlow (a ω) t₀ T) z := fun z => by
      by_cases hz : z ∈ points dWin
      · simpa only [indicator_of_mem hz] using hF z hz
      · simpa only [indicator_of_notMem hz] using hcst (0 : ℂ)
    have h1 := S05M6.freeze_chg γ hK S03F1.ker_kerD
      (Eventually.of_forall fun ω _ => S05M6.locInt_mean .disk γ (w + 2) (Anc7.rayTip (a ω) T) (Anc7.rayForce (a ω) T))
      (V := fun _ => dWin) (T := fun _ => asTest ⊤ φ) (hcst _) hi (hc.mono fun _ h _ => h) (fun z => hcst _)
      (Eventually.of_forall fun ω _ => by rw [hs]; exact φ.tsupport_subset) (Eventually.of_forall fun ω _ => by rw [hs]; exact hφ)
    have e : asTest dWin φ = φ := Lib.N2_3.asTest_self φ
    simp only [hs, e] at h1
    have h2 := condExp_condExp_of_le (f := univ.indicator fun ω => cis (chg γ dWin (revFlow (a ω) t₀ T) (K ω) φ)) (μ := P) hle hK.le
    have h3 := condExp_congr_ae (m := (Anc7.drivenBy t₀).comap a) (h1.mono fun ω h => h (mem_univ ω))
    filter_upwards [h2, h3, condExp_char hγ hw ha hP hT φ hφ] with ω a1 a2 a3 _
    rw [← a1, a2]
    exact a3

end MoT.S07H
