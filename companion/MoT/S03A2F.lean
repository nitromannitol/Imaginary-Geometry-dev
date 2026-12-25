import MoT.S03A2C
import MoT.S03A2D
import MoT.S03A2E
import MoT.S03A2Def

/-!
# A2, part F: the deterministic statements

For one field: the rule of additions (`area_weyl`, `edge_weyl`), windows (`area_loc`, `edge_loc`) and gluing over a countable cover
(`area_glue`, `edge_glue`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S03A2

open MoT.Anc MoT.S03A1B

variable {γ : ℝ} {U V : Window} {h : Fld U}

/-! ## Area -/

theorem area_rep (γ : ℝ) (h : Fld U) : Rep (areaS γ) volume h (points U) (areaSeq γ h) := by
  intro K hK hKU j
  unfold areaSeq areaApp Sch.den
  rw [restrict_withDensity hK.measurableSet, Measure.restrict_restrict hK.measurableSet, inter_eq_left.2 hKU]
  simp only [areaS_D]

theorem area_bd (γ : ℝ) (h : Fld U) : Bd (areaS γ) volume h (points U) ↔ ∀ (M : ℝ) (K : Set ℂ), IsCompact K → K ⊆ points U →
    Tendsto (fun j : ℕ => ((2 : ℝ≥0∞) ^ j)⁻¹ * ∫⁻ s in ends M (2 ^ j), ∫⁻ z in K, ENNReal.ofReal (areaDens γ h s z)) atTop (𝓝 0) := by
  unfold Bd; simp only [areaS_D]

theorem qArea_unique {μ : Measure ℂ} (H : Vg (points U) (areaSeq γ h) μ) : qArea γ h = μ :=
  Vg.unique U.isOpen (qArea_eq H) H

theorem area_u {u : ℂ → ℝ} (hu : ContinuousOn u (points U)) : ContinuousOn u (points U ∪ (areaS γ).e '' points U) := by
  have : (areaS γ).e '' points U = points U := image_id _
  rwa [this, union_self]

theorem area_weyl (H : AreaGood γ h) {u : ℂ → ℝ} (hu : ContinuousOn u (points U)) : AreaGood γ (h + regular U u) ∧
    qArea γ (h + regular U u) = (qArea γ h).withDensity fun z => ENNReal.ofReal (Real.exp (γ * u z)) := by
  have hF := areaS_fits γ U
  have h1 : Vg (points U) (areaSeq γ (h + regular U u)) ((qArea γ h).withDensity fun z => ENNReal.ofReal (Real.exp (γ * u z))) :=
    Rep.weyl hF (area_u hu) (area_rep γ h) (area_rep γ _) H.lim
  have he := qArea_unique h1
  refine ⟨⟨by rw [he]; exact h1, (area_bd γ _).1 (((area_bd γ h).2 H.bands).add hF (area_u hu)), Circ.add H.circle hu, ?_⟩, he⟩
  obtain ⟨d1, d2⟩ := dyadic_iff.1 H.dyadic
  have hw : ContinuousOn (fun z => Real.exp (γ * u z)) (points U) := Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hu)
  have hn := circ_near (γ := γ) H.circle hu
  rw [he]
  exact dyadic_iff.2 ⟨d1.weyl U.isOpen hw (fun z => (Real.exp_pos _).le) d2 hn, hn.locFin hw d2⟩

theorem area_loc (hVU : V ≤ U) (H : AreaGood γ h) :
    AreaGood γ (restrictField V h) ∧ qArea γ (restrictField V h) = (qArea γ h).restrict (points V) := by
  have hF := areaS_fits γ V
  have h1 : Vg (points V) (areaSeq γ (restrictField V h)) ((qArea γ h).restrict (points V)) :=
    (Vg.restrict H.lim V.isOpen hVU).congr (Rep.window hVU hF hVU (area_rep γ h) (area_rep γ _))
  have he := qArea_unique h1
  refine ⟨⟨by rw [he]; exact h1, (area_bd γ _).1 (((area_bd γ h).2 H.bands).window hVU hF hVU), Circ.window hVU H.circle, ?_⟩, he⟩
  obtain ⟨d1, d2⟩ := dyadic_iff.1 H.dyadic
  have hw := fun K hK hKV => localArea_window γ hVU h (K := K) hK hKV
  rw [he]
  refine dyadic_iff.2 ⟨(d1.restrict V.isOpen hVU).congr hw, fun K hK hKV => ?_⟩
  filter_upwards [hw K hK hKV, d2 K hK (hKV.trans hVU)] with k hk hk'
  rwa [← Measure.restrict_apply_univ, ← hk, Measure.restrict_apply_univ]

theorem area_glue {W : ℕ → Window} (hW : ∀ i, W i ≤ U) (hUW : points U ⊆ ⋃ i, points (W i))
    (H : ∀ i, AreaGood γ (restrictField (W i) h)) : AreaGood γ h := by
  have hF := fun i => areaS_fits γ (W i)
  obtain ⟨μ, hμ⟩ := Rep.glue (areaS_fits γ U) (area_rep γ h) hW hF hUW (fun i => area_rep γ _) fun i => (H i).lim
  have hlim : Vg (points U) (areaSeq γ h) (qArea γ h) := qArea_eq hμ
  have hc : Circ h (points U) := Circ.glue hW hUW fun i => (H i).circle
  refine ⟨hlim, (area_bd γ h).1 (Bd.glue hW hF hUW fun i => (area_bd γ _).2 (H i).bands), hc, ?_⟩
  have hd := fun i => dyadic_iff.1 (H i).dyadic
  have hr : ∀ i, qArea γ (restrictField (W i) h) = (qArea γ h).restrict (points (W i)) := fun i =>
    qArea_unique ((hlim.restrict (W i).isOpen (hW i)).congr (Rep.window (hW i) (hF i) (hW i) (area_rep γ h) (area_rep γ _)))
  have hw := fun i K hK hKV => localArea_window γ (hW i) h (K := K) hK hKV
  have hfin : LocFin (points U) fun k => localArea γ h (rad k) := by
    intro K hK hKU
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover _ (fun i => (W i).isOpen) (hKU.trans hUW)
    obtain ⟨L, hL, hLB, rfl⟩ := hK.finite_compact_cover t _ (fun i _ => (W i).isOpen) ht
    have h1 : ∀ i ∈ t, ∀ᶠ k : ℕ in atTop, localArea γ h (rad k) (L i) < ⊤ := fun i _ => by
      filter_upwards [hw i _ (hL i) (hLB i), (hd i).2 _ (hL i) (hLB i)] with k h1 h2
      rwa [← Measure.restrict_apply_univ, h1, Measure.restrict_apply_univ]
    filter_upwards [(eventually_all_finset t).2 h1] with k hk
    exact (measure_biUnion_finset_le t L).trans_lt (ENNReal.sum_lt_top.2 hk)
  have hv : ∀ i, Vg (points (W i)) (fun k => localArea γ h (rad k)) (qArea γ (restrictField (W i) h)) := fun i =>
    (hd i).1.congr fun K hK hKV => (hw i K hK hKV).mono fun k hk => hk.symm
  have hg := Vg.glue (fun i => (W i).isOpen) hW hUW hfin hv
  have hg' : Vg (points U) (areaSeq γ h) (glued (fun i => points (W i)) fun i => qArea γ (restrictField (W i) h)) :=
    Vg.glue (fun i => (W i).isOpen) hW hUW ((area_rep γ h).locFin (areaS_fits γ U)) fun i =>
      (H i).lim |> fun hl => Vg.congr hl fun K hK hKV =>
        (Rep.window (hW i) (hF i) (hW i) (area_rep γ h) (area_rep γ _) K hK hKV).mono fun k hk => hk.symm
  rw [qArea_unique hg']
  exact dyadic_iff.2 ⟨hg, hfin⟩

theorem area_circles (H : AreaGood γ h) : qArea γ h = areaLimit γ h := by
  have he : ∃ μ, dyadicVague (points U) (localArea γ h) μ := ⟨_, H.dyadic⟩
  have h1 : dyadicVague (points U) (localArea γ h) (areaLimit γ h) := by
    unfold areaLimit dyadicMeasure
    rw [dite_eq_left he]; exact he.choose_spec
  exact (dyadic_iff.1 H.dyadic).1.unique U.isOpen (dyadic_iff.1 h1).1

/-! ## Length -/

variable {I J : Set ℝ}

theorem edge_rep (γ : ℝ) (h : Fld U) (J : Set ℝ) : Rep (edgeS γ) volume h J (edgeSeq γ h) := by
  intro K hK _ j
  unfold edgeSeq edgeApp Sch.den
  rw [restrict_withDensity hK.measurableSet]
  simp only [edgeS_D]

theorem edge_bd (γ : ℝ) (h : Fld U) (J : Set ℝ) : Bd (edgeS γ) volume h J ↔ ∀ (M : ℝ) (K : Set ℝ), IsCompact K → K ⊆ J →
    Tendsto (fun j : ℕ => ((2 : ℝ≥0∞) ^ j)⁻¹ * ∫⁻ s in ends M (2 ^ j), ∫⁻ x in K, ENNReal.ofReal (edgeDens γ h s x)) atTop (𝓝 0) := by
  unfold Bd; simp only [edgeS_D]

theorem edgeLen_spec {ν : Measure ℝ} (H : Vg J (edgeSeq γ h) ν) : Vg J (edgeSeq γ h) (edgeLen γ J h) := by
  have he : ∃ ν, QuantumZipper.IsVagueLimitOnR J (edgeSeq γ h) ν := ⟨ν, H⟩
  unfold edgeLen
  rw [dite_eq_left he]
  exact he.choose_spec

theorem edge_weyl (hJ : FlatEdge U J) (H : EdgeEvent γ J h) {u : ℂ → ℝ} (hu : ContinuousOn u (points U ∪ onLine J)) :
    EdgeEvent γ J (h + regular U u) ∧
      edgeLen γ J (h + regular U u) = (edgeLen γ J h).withDensity fun x => ENNReal.ofReal (Real.exp (γ / 2 * u x)) := by
  have hF := edgeS_fits γ hJ
  have h1 : Vg J (edgeSeq γ (h + regular U u)) ((edgeLen γ J h).withDensity fun x => ENNReal.ofReal (Real.exp (γ / 2 * u x))) :=
    Rep.weyl hF hu (edge_rep γ h J) (edge_rep γ _ J) H.lim
  exact ⟨⟨edgeLen_spec h1, (edge_bd γ _ J).1 (((edge_bd γ h J).2 H.bands).add hF hu)⟩, (edgeLen_spec h1).unique hJ.1 h1⟩

theorem edge_loc (hVU : V ≤ U) (hI : FlatEdge V I) (hIJ : I ⊆ J) (H : EdgeEvent γ J h) :
    EdgeEvent γ I (restrictField V h) ∧ edgeLen γ I (restrictField V h) = (edgeLen γ J h).restrict I := by
  have hF := edgeS_fits γ hI
  have h1 : Vg I (edgeSeq γ (restrictField V h)) ((edgeLen γ J h).restrict I) :=
    (Vg.restrict H.lim hI.1 hIJ).congr (Rep.window hVU hF hIJ (edge_rep γ h J) (edge_rep γ _ I))
  exact ⟨⟨edgeLen_spec h1, (edge_bd γ _ I).1 (((edge_bd γ h J).2 H.bands).window hVU hF hIJ)⟩, (edgeLen_spec h1).unique hI.1 h1⟩

theorem edge_glue (hJ : FlatEdge U J) {W : ℕ → Window} {B : ℕ → Set ℝ} (hW : ∀ i, W i ≤ U) (hB : ∀ i, FlatEdge (W i) (B i))
    (hJB : J ⊆ ⋃ i, B i) (H : ∀ i, EdgeEvent γ (B i) (restrictField (W i) h)) : EdgeEvent γ J h := by
  have hF := fun i => edgeS_fits γ (hB i)
  obtain ⟨μ, hμ⟩ := Rep.glue (edgeS_fits γ hJ) (edge_rep γ h J) hW hF hJB (fun i => edge_rep γ _ (B i)) fun i => (H i).lim
  exact ⟨edgeLen_spec hμ, (edge_bd γ h J).1 (Bd.glue hW hF hJB fun i => (edge_bd γ _ (B i)).2 (H i).bands)⟩

end MoT.S03A2
