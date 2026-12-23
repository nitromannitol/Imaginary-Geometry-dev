import IGBlueprint.Lib.N79_1RulPstCndIdn
import IGBlueprint.Lib.AeFactor
import IGBlueprint.Lib.N42_1FinRead

/-!
# `CondStep`: conditional means read from set integrals, and the good stops

`cond_read`: a conditional mean, given an observation, is recognized on an event from the integrals over the smaller events.
`Sit.exists_good`: the stops which count are, up to a null set, a Borel set on which the path is a Borel function of the stop.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1RulPst

open IGBlueprint IGBlueprint.Lib

section
variable {Ω X : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace X] [StandardBorelSpace X] {κ : Measure Ω} [IsFiniteMeasure κ]
  {L : Ω → X} (hL : Measurable L)
include hL

/-- A property of the observation holds on a Borel set of full measure. -/
theorem exists_full {P : X → Prop} (h : ∀ᵐ x ∂κ, P (L x)) : ∃ G, MeasurableSet G ∧ (∀ y ∈ G, P y) ∧ ∀ᵐ x ∂κ, L x ∈ G := by
  obtain ⟨N, h1, h2, h3⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have h4 : ∀ᵐ y ∂κ.map L, P y := AeFactor.ae_map_of_image hL h2.compl (by rw [compl_compl]; exact h3) fun x hx =>
    by_contra fun h5 => hx (h1 h5)
  obtain ⟨N', k1, k2, k3⟩ := exists_measurable_superset_of_null (ae_iff.1 h4)
  refine ⟨N'ᶜ, k2.compl, fun y hy => by_contra fun h5 => hy (k1 h5), ae_of_ae_map hL.aemeasurable ?_⟩
  exact measure_eq_zero_iff_ae_notMem.1 k3

/-- **A conditional mean read from set integrals.** -/
theorem cond_read {E : Set X} (hE : MeasurableSet E) {f R : Ω → ℂ} (hf : Integrable f κ) (hR : Integrable R κ) {r : X → ℂ}
    (hr : ∀ᵐ x ∂κ, L x ∈ E → R x = r (L x)) (key : ∀ G, MeasurableSet G → G ⊆ E → ∫ x in L ⁻¹' G, f x ∂κ = ∫ x in L ⁻¹' G, R x ∂κ) :
    ∀ᵐ x ∂κ, L x ∈ E → condExp (readSigma κ L) κ f x = r (L x) := by
  have hle := N42_1Fin.readSigma_le (P := κ) L
  have hEm : MeasurableSet[readSigma κ L] (L ⁻¹' E) := N42_1Fin.observed_le_readSigma hL _ ⟨E, hE, rfl⟩
  have hRi : Integrable ((L ⁻¹' E).indicator R) κ := hR.indicator (hL hE)
  obtain ⟨g, hg, -, hge⟩ := AeFactor.ae_factor (P := κ) hL (φ := hRi.1.mk _) hRi.1.stronglyMeasurable_mk.measurable (ψ := E.indicator r) (by
    filter_upwards [hRi.1.ae_eq_mk, hr] with x a1 a2
    rw [← a1]
    by_cases hx : L x ∈ E
    · rw [indicator_of_mem (show x ∈ L ⁻¹' E from hx), indicator_of_mem hx, a2 hx]
    · rw [indicator_of_notMem (show x ∉ L ⁻¹' E from hx), indicator_of_notMem hx])
  have hge' : (fun x => g (L x)) =ᵐ[κ] (L ⁻¹' E).indicator R := (hRi.1.ae_eq_mk.trans hge).symm
  have hgi : Integrable (fun x => g (L x)) κ := hRi.congr hge'.symm
  have h1 : (fun x => g (L x)) =ᵐ[κ] condExp (readSigma κ L) κ ((L ⁻¹' E).indicator f) := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hle (hf.indicator (hL hE)) (fun s _ _ => hgi.integrableOn) (fun s hs _ => ?_)
      (N21_3.measurable_readSigma κ hg (hg.comp hL) fun _ => rfl).stronglyMeasurable.aestronglyMeasurable
    obtain ⟨-, u, ⟨v, hv, rfl⟩, hu⟩ := N42_1Fin.mem_readSigma.1 hs
    have hsu : s =ᵐ[κ] L ⁻¹' v := by filter_upwards [hu] with x hx; exact propext hx
    rw [setIntegral_congr_set hsu, setIntegral_congr_set hsu, setIntegral_indicator (hL hE),
      setIntegral_congr_ae (hL hv) (hge'.mono fun x hx _ => hx), setIntegral_indicator (hL hE)]
    exact (key (v ∩ E) (hv.inter hE) inter_subset_right).symm
  filter_upwards [h1, hge', condExp_indicator hf hEm, hr] with x a1 a2 a3 a4 hx
  have hx' : x ∈ L ⁻¹' E := hx
  rw [indicator_of_mem hx'] at a2 a3
  rw [← a3, ← a1, a2, a4 hx]

end

namespace Sit
open IGBlueprint.Lib.N79_1Rul N79_1RulPst LQGMetric
open IGBlueprint.Lib.N44_2Fin (cut_track)

attribute [local instance] LQGMetric.standardBorelSpace_distOn

variable {p : PairParameters} {I : AnnularCut} {second : Bool} {A : Curve} {D : Chamber} {a : ℂ → ℝ} {w : Word} {Lv : Set Curve}
  {E : ℕ → Set (Curve × Curve)} {M : ℕ → Fld I.window → Fld I.window} {W : Curve → ℝ} {κ : Measure (Fld I.window)} {S : Fld I.window → Curve}

/-- The good stops. The path `Y C` is read from the stop, and has the time axis `[0,1]`. -/
structure Good (D : Chamber) (Lv : Set Curve) (G : Set Curve) (Y : Curve → HalfPath) : Prop where
  meas : MeasurableSet G
  live : G ⊆ Lv
  val : ∀ C ∈ G, (Y C).valid
  eta : ∀ s ≤ 1, Measurable fun C => (Y C).η s
  has : ∀ C ∈ G, ∃ X t, At D C X t
  same : ∀ C ∈ G, ∀ X t, At D C X t → (Y C).track 1 = X.track t

/-- **The good stops have full measure.** -/
theorem exists_good (T : Sit p I second A D a w Lv E M W κ S) {L : Fld I.window → Curve} (hL : Measurable L) (hLe : L =ᵐ[κ] S) (hLv : MeasurableSet Lv)
    (hAt : ∀ᵐ h ∂κ, L h ∈ Lv → ∃ X t, At D (L h) X t) : ∃ G Y, Good D Lv G Y ∧ ∀ᵐ h ∂κ, L h ∈ Lv → L h ∈ G := by
  have := T.prob
  obtain ⟨clk, e, c1, c2, c3⟩ := exists_cut T.disk.2.1
  obtain ⟨G, g1, g2, g3⟩ := exists_full hL (P := fun C => C ∈ Lv → (∃ X t, At D C X t) ∧ ∀ X t, At D C X t → 0 < t) (by
    filter_upwards [hAt, hLe, T.val] with h b1 b2 b3 b4
    exact ⟨b1 b4, fun X t hX => (b3 (b2 ▸ b4) X t (b2 ▸ hX)).1⟩)
  have hfine : ∀ C ∈ G ∩ Lv, ∀ X t, At D C X t → ∃ X' : HalfPath, X'.valid ∧ 0 < clk C ∧ (∀ u, e C u = X'.η (min u (clk C))) ∧ X'.track (clk C) = X.track t :=
    fun C hC X t hX => c3 C X t hX.1 hX.2.1 ((g2 C hC.1 hC.2).2 X t hX) hX.2.2
  have hf : ∀ C ∈ G ∩ Lv, Fine clk e C := fun C hC => by
    obtain ⟨X, t, hX⟩ := (g2 C hC.1 hC.2).1
    obtain ⟨X', v1, v2, v3, -⟩ := hfine C hC X t hX
    exact ⟨X', v1, v2, v3⟩
  refine ⟨G ∩ Lv, Cut clk e (G ∩ Lv), ⟨g1.inter hLv, inter_subset_right, cut_val hf, cut_meas c1 c2 (g1.inter hLv) hf, fun C hC => (g2 C hC.1 hC.2).1,
    fun C hC X t hX => ?_⟩, g3.mono fun h h1 h2 => ⟨h1, h2⟩⟩
  obtain ⟨X', v1, v2, v3, v4⟩ := hfine C hC X t hX
  rw [cut_fine hC v3, cut_track, v4]

end Sit
end IGBlueprint.Lib.N79_1RulPst
