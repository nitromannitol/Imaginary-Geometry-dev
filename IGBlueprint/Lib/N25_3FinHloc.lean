import IGBlueprint.Lib.N25_3FinConst
import IGBlueprint.Lib.N25_3FinTrunc
import QuantumZipper.Proofs.Probability.GermZeroOne

/-!
# Node 25.3: locality of the remaining part of a pairing without a margin

`core_loc_closed`: if `T` is relatively closed in the window and contained in the open set `O`,
then the part of an allowed pairing orthogonal to `rg (U \ T)` is read from the field on `O`. No
uniform neighbourhood of `T` in `O` is needed: `T` is exhausted by compact sets, and the
corresponding projections converge (`tendsto_rv_anti`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped Real RealInnerProductSpace ENNReal

namespace IGBlueprint.Lib.N25_3Fin

open LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm LQGMetric.MarkovExt LQGMetric.MarkovGerm
  N25_1Fin QuantumZipper

/-- Riesz vectors along a decreasing family of windows. -/
theorem tendsto_rv_anti {U W : Opens ℂ} (hU : ZBAdmissible U) {V : ℕ → Opens ℂ}
    (hVU : ∀ k, V k ≤ U) (hWV : ∀ k, W ≤ V k) (hanti : Antitone V)
    (hc : ∀ K : Set ℂ, IsCompact K → K ⊆ U → ∃ k, (V k : Set ℂ) ∩ K ⊆ W) (φ : TestC) :
    Tendsto (fun k => rv (V k) φ) atTop (𝓝 (rv W φ)) := by
  obtain ⟨w, hw, hwm⟩ := GermZeroOne.exists_tendsto_starProjection_antitone (fun k => rg (V k))
    (fun a b hab => rg_mono (hanti hab)) (rv U φ)
  have hw' : Tendsto (fun k => rv (V k) φ) atTop (𝓝 w) :=
    hw.congr fun k => starProjection_rv (hVU k) hU φ
  have hW : W ≤ U := (hWV 0).trans (hVU 0)
  have hwW : w ∈ rg W := by
    by_cases hne : (U : Set ℂ).Nonempty
    · exact mem_rg_of_forall hU hne hW hVU hc hwm
    · have e : V 0 ≤ W := fun x hx => (hne ⟨x, hVU 0 hx⟩).elim
      exact rg_mono e (hwm 0)
  have e : w = rv W φ := by
    refine eq_of_inner_gd hwW (rv_mem _ _) fun f => ?_
    refine tendsto_nhds_unique (hw'.inner tendsto_const_nhds) ?_
    refine tendsto_const_nhds.congr fun k => ?_
    exact (inner_rv_of_le (hWV k) (InteractingSLE.GFF.zbAdmissible_mono (hVU k) hU) φ
      (gd_mem f)).symm
  rwa [e] at hw'

variable {Ω : Type} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {b : Background} {h : Ω → Fld b.U}

/-- Almost sure limits, for a smaller σ-algebra. -/
theorem aesm_lim {Ω E : Type} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [CompleteSpace E] {f : ℕ → Ω → E} {g : Ω → E}
    (hf : ∀ k, AEStronglyMeasurable[m] (f k) P)
    (h : ∀ᵐ x ∂P, Tendsto (fun k => f k x) atTop (𝓝 (g x))) : AEStronglyMeasurable[m] g P := by
  choose u hu hfu using hf
  refine ⟨fun x => limUnder atTop fun k => u k x,
    @StronglyMeasurable.limUnder _ _ _ m _ _ _ _ _ _ _ hu, ?_⟩
  filter_upwards [ae_all_iff.2 hfu, h] with x h1 h2
  exact (h2.congr h1).limUnder_eq.symm

omit [IsProbabilityMeasure P] in
/-- Characters of a pairing minus an element of the isometry pass to limits. -/
theorem meas_cis_lim (C : Core b P h) {φ : Test b.U}
    {v : ℕ → HH} {w : HH} (hv : Tendsto v atTop (𝓝 w))
    (h1 : ∀ k, AEStronglyMeasurable[m] (fun x => cis (h x φ - C.L (v k) x)) P) :
    AEStronglyMeasurable[m] (fun x => cis (h x φ - C.L w x)) P := by
  have h2 : TendstoInMeasure P (fun k => (C.L (v k) : Ω → ℝ)) atTop (C.L w) :=
    tendstoInMeasure_of_tendsto_Lp ((C.L.continuous.tendsto w).comp hv)
  obtain ⟨ns, -, hns⟩ := h2.exists_seq_tendsto_ae
  refine aesm_lim (fun k => h1 (ns k)) ?_
  filter_upwards [hns] with x hx
  exact (continuous_cis.tendsto _).comp (tendsto_const_nhds.sub hx)

theorem core_loc_closed (C : Core b P h) {T T₀ : Set ℂ} (hT : IsClosed T) (hT₀ : IsCompact T₀)
    (h0T : T₀ ⊆ T) (hadm : ZBAdmissible (off b.U T₀ hT₀.isClosed))
    (hint : b.U = ⊤ → (interior T₀).Nonempty) {O : Window} (hO : O ≤ b.U)
    (hTO : points b.U ∩ T ⊆ points O) (h0O : T₀ ⊆ points O) {φ : Test b.U} (hφ : Fr b φ) :
    AEStronglyMeasurable[sees b h O]
      (fun x => cis (h x φ - C.L (rv (off b.U T hT) (extC b.U φ)) x)) P := by
  let K : ℕ → Set ℂ := fun k => exhaustK b.U k
  have hKc : ∀ k, IsCompact (K k) := fun k => (exhaustK b.U k).isCompact
  have hKU : ∀ k, K k ⊆ b.U := fun k => exhaustK_subset b.U k
  let T' : ℕ → Set ℂ := fun k => T ∩ K k ∪ T₀
  have hTc : ∀ k, IsCompact (T' k) := fun k => ((hKc k).inter_left hT).union hT₀
  have hTO' : ∀ k, T' k ⊆ points O := fun k =>
    union_subset (fun x hx => hTO ⟨hKU k hx.2, hx.1⟩) h0O
  have hTm : ∀ {a c}, a ≤ c → T' a ⊆ T' c := fun {a c} hac =>
    union_subset_union_left _ (inter_subset_inter_right _ (exhaustK_mono b.U hac))
  have hlim : Tendsto (fun k => rv (off b.U (T' k) (hTc k).isClosed) (extC b.U φ)) atTop
      (𝓝 (rv (off b.U T hT) (extC b.U φ))) := by
    refine tendsto_rv_anti (V := fun k => off b.U (T' k) (hTc k).isClosed) hadm
      (fun k x (hx : x ∈ (b.U : Set ℂ) \ T' k) => ⟨hx.1, fun h' => hx.2 (Or.inr h')⟩)
      (fun k x (hx : x ∈ (b.U : Set ℂ) \ T) => ⟨hx.1, fun h' => hx.2 (h'.elim (fun h' => h'.1) fun h' => h0T h')⟩)
      (fun a c hac x (hx : x ∈ (b.U : Set ℂ) \ T' c) => ⟨hx.1, fun h' => hx.2 (hTm hac h')⟩) (fun D hD hDU => ?_) _
    obtain ⟨k, hk⟩ := exists_exhaustK_superset b.U hD (hDU.trans (off_le _ _))
    exact ⟨k, fun x hx => ⟨hx.1.1, fun h' => hx.1.2 (Or.inl ⟨h', hk hx.2⟩)⟩⟩
  refine meas_cis_lim C hlim fun k => ?_
  obtain ⟨ε, hε, hεO⟩ := (hTc k).exists_thickening_subset_open O.isOpen (hTO' k)
  refine C.loc (T' k) (hTc k).isClosed ε (points O) O hε hεO (Or.inl (hTc k).isBounded) ?_ ?_ hO
    inter_subset_right φ hφ
  · exact InteractingSLE.GFF.zbAdmissible_mono (D := off b.U T₀ hT₀.isClosed)
      (fun x (hx : x ∈ (b.U : Set ℂ) \ T' k) => ⟨hx.1, fun h' => hx.2 (Or.inr h')⟩) hadm
  · exact fun hU => (hint hU).mono (interior_mono subset_union_right)

end IGBlueprint.Lib.N25_3Fin
