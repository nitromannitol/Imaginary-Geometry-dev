import MoTWeld.EdgeCell
import MoTWeld.EdgeCellLength
import MoTWeld.EvenDisk

/-!
# The boundary length of a field with free boundary, as a limit along all radii

* `model_cell`, `dom_cell`: the mixed field of a half-disk, and almost every field which is locally such a field plus a continuous
  function, has the good form.
* `patch_strip`, `len_strip`: gluing along the line.
* `edgeAll`: almost every field on the strip with free boundary has inward averages, and its approximate lengths converge to
  `edgeLen`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open IGBlueprint.Lib.N76_1CirclePatch IGBlueprint.Lib.N76_1Fin MoT.Anc MoT.S03A2 MoT.S03A1B
open scoped NNReal ENNReal Real Classical

namespace MoT.Weld.Edge

variable {γ x r : ℝ} {g : Fld quantumStrip}

/-! ## The class -/

theorem even_restrict (Z : Fld (ballW x r)) :
    restrictField (halfBallW x r) (S03F1.evenFld (ballW x r) Z) = S03F1.evenFld (halfBallW x r) Z := by
  have hle : halfBallW x r ≤ ballW x r := inf_le_left
  refine S03S2.fext fun φ => ?_
  rw [Lib.N2_3R.restrictField_apply hle, S03F1.evenFld_eval S03S2.ball_star le_rfl, S03F1.evenFld_eval S03S2.ball_star hle]
  congr 1
  unfold S03F1.evenTest
  have e : (asTest (ballW x r) φ : ℂ → ℝ) = φ := funext (S03F1.asTest_apply hle φ)
  rw [e]

theorem even_even (Z : Fld (ballW x r)) (φ : Test (ballW x r)) :
    S03F1.evenFld (ballW x r) Z (asTest (ballW x r) fun z => φ (star z)) = S03F1.evenFld (ballW x r) Z φ := by
  have a : ∀ ψ : Test (ballW x r), asTest (ballW x r) (ψ : ℂ → ℝ) = ψ := fun ψ => by ext z; exact S03F1.asTest_apply le_rfl ψ z
  have e : (fun z => (asTest (ballW x r) fun z => φ (star z) : Test (ballW x r)) (star z)) = φ := by
    funext z
    rw [S03F1.exists_flip S03S2.ball_star le_rfl, star_star]
  rw [S03F1.evenFld_eval S03S2.ball_star le_rfl, S03F1.evenFld_eval S03S2.ball_star le_rfl]
  unfold S03F1.evenTest
  rw [e, a, a, add_comm]

/-- The mixed field of a half-disk, free on the diameter, has the good form. -/
theorem model_cell (hγ : γ ∈ Ioo (0 : ℝ) 2) (hr : 0 < r) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Fld (ballW x r)}
    (hZ : GFF P Z fun _ => 0) : ∀ᵐ ω ∂P, ∃ E u, IsCell γ x r (S03F1.evenFld (halfBallW x r) (Z ω)) E u := by
  have hle : halfBallW x r ≤ ballW x r := inf_le_left
  have hz := (S03S2.gff_iff_zb.1 hZ).2
  have hE := ((fields_edge hγ).2.1 x r (fun ω => S03F1.evenFld (halfBallW x r) (Z ω))
    ⟨(S03F1.measurable_evenFld S03S2.ball_star hle).comp hz.measurable, Ω, _, P, Z, hz, rfl⟩).1
  filter_upwards [EvenDisk.evenDisk γ hγ x r hr Ω _ P Z hZ, hE] with ω ⟨h1, h2, h3⟩ h4
  refine ⟨S03F1.evenFld (ballW x r) (Z ω), fun _ => 0, continuousOn_const, ?_, even_even _, h1, h2, ?_, ?_⟩
  · rw [even_restrict, Lib.N25_2.regular_zero, add_zero]
  · rw [even_restrict]; exact h4
  · rw [even_restrict]; exact h3

/-- Every field of the class. -/
theorem dom_cell (hγ : γ ∈ Ioo (0 : ℝ) 2) (hr : 0 < r) {μ : Measure (Fld (halfBallW x r))} (H : DomMixed x r μ) :
    ∀ᵐ h ∂μ, ∃ E u, IsCell γ x r h E u := by
  have hcl : IsClosed {z : ℂ | 0 ≤ z.im} := isClosed_le continuous_const Complex.continuous_im
  have : LocallyCompactSpace (halfA x r) := (Metric.isOpen_ball.isLocallyClosed.inter hcl.isLocallyClosed).locallyCompactSpace
  exact dom_event (A := halfA x r) (Good := fun h => ∃ E u, IsCell γ x r h E u)
    (Metric.isOpen_ball.measurableSet.inter hcl.measurableSet) (half_sub x r) (halfA_closure x r)
    (S03F1.measurable_evenFld S03S2.ball_star inf_le_left) (fun h u hu ⟨E, v, hh⟩ => ⟨E, _, hh.add hu⟩)
    (fun Ω _ P Z hZ => model_cell hγ hr hZ) (S03S2.domMixed_iff.1 H)

section

variable {γ x r : ℝ} {g : Fld quantumStrip}

/-! ## Gluing -/

/-- `x` is a good point of the strip field, with the radius `r`. -/
def GoodAt (γ : ℝ) (g : Fld quantumStrip) (x r : ℝ) : Prop := ∃ E u, IsCell γ x r (restrictField (halfBallW x r) g) E u

theorem patch_near (hr : 0 < r) (hr1 : r ≤ 1) (H : GoodAt γ g x r) {K : Set ℝ} (hK : IsCompact K) (hKI : K ⊆ iv x (r / 2)) :
    ∃ δ ∈ Ioc (0 : ℝ) 1, ContinuousOn (fun p : ℝ × ℝ => inwardAverage g p.1 p.2) (K ×ˢ Ioo 0 δ) ∧
      ∀ y ∈ K, ∀ ε ∈ Ioo 0 δ, InwardConverges g y ε := by
  obtain ⟨E, u, H⟩ := H
  obtain ⟨v, hv, hvu⟩ := exists_ext hr H.cont
  obtain ⟨δ, hδ, h1, h2⟩ := cell_avg hr hr1 H hv hvu hK hKI
  refine ⟨δ, hδ, ?_, fun y hy ε hε => (h2 y hy ε hε).1⟩
  refine (h1.add ((StripSum.sc_cont hv.continuousOn).mono fun p hp => ⟨mem_univ _, hp.2.1, hp.2.2.trans_le hδ.2⟩)).congr fun p hp => ?_
  exact (h2 p.1 hp.1 p.2 hp.2).2

theorem patch_strip (H : ∀ y : ℝ, ∃ x r : ℝ, 0 < r ∧ r ≤ 1 ∧ GoodAt γ g x r ∧ y ∈ iv x (r / 2)) : InwardPatch g := by
  have loc : ∀ y : ℝ, ∃ ρ : ℝ, 0 < ρ ∧ ∃ δ ∈ Ioc (0 : ℝ) 1,
      ContinuousOn (fun p : ℝ × ℝ => inwardAverage g p.1 p.2) (Metric.closedBall y ρ ×ˢ Ioo 0 δ) ∧
      ∀ z ∈ Metric.closedBall y ρ, ∀ ε ∈ Ioo 0 δ, InwardConverges g z ε := fun y => by
    obtain ⟨x, r, hr, hr1, h, hy⟩ := H y
    obtain ⟨ρ, hρ, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.1 ((isOpen_Ioo : IsOpen (iv x (r / 2))).mem_nhds hy)
    exact ⟨ρ, hρ, patch_near hr hr1 h (isCompact_closedBall y ρ) hs⟩
  intro K hK
  choose ρ hρ δ hδ hc ht using loc
  obtain ⟨t, -, hcov⟩ := hK.elim_nhds_subcover (fun z => Metric.ball z (ρ z)) fun z _ => Metric.ball_mem_nhds z (hρ z)
  obtain ⟨η, hη, hηt⟩ : ∃ η ∈ Ioc (0 : ℝ) 1, ∀ z ∈ t, η ≤ δ z := by
    rcases t.eq_empty_or_nonempty with h0 | hne
    · exact ⟨1, ⟨one_pos, le_rfl⟩, by simp [h0]⟩
    · obtain ⟨z, hz⟩ := hne
      exact ⟨t.inf' ⟨z, hz⟩ δ, ⟨(Finset.lt_inf'_iff _).2 fun w _ => (hδ w).1, (Finset.inf'_le _ hz).trans (hδ z).2⟩,
        fun w hw => Finset.inf'_le _ hw⟩
  refine ⟨η, hη, fun p hp => ?_, fun y hy ε hε => ?_⟩
  · obtain ⟨z, hz, hpz⟩ := mem_iUnion₂.1 (hcov hp.1)
    refine ((hc z).continuousAt (prod_mem_nhds ?_ ?_)).continuousWithinAt
    · exact mem_of_superset (Metric.isOpen_ball.mem_nhds hpz) Metric.ball_subset_closedBall
    · exact Ioo_mem_nhds hp.2.1 (hp.2.2.trans_le (hηt z hz))
  · obtain ⟨w, hw, hyw⟩ := mem_iUnion₂.1 (hcov hy)
    exact ht w y (Metric.ball_subset_closedBall hyw) ε ⟨hε.1, hε.2.trans_le (hηt w hw)⟩

/-- The approximate lengths of a compact set are finite, for small radii. -/
theorem approx_fin (hP : InwardPatch g) {K : Set ℝ} (hK : IsCompact K) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), stripLengthApprox γ g ε K < ⊤ := by
  obtain ⟨δ, hδ, h1, -⟩ := hP K hK
  filter_upwards [Ioo_mem_nhdsGT hδ.1] with ε hε
  have e : stripLengthApprox γ g ε = AllRadii.apx volume (fun _ => univ) (γ / 2) (γ ^ 2 / 4) (fun ε y => inwardAverage g y ε) ε := by
    unfold stripLengthApprox AllRadii.apx
    have hε1 : ε ∈ Ioo (0 : ℝ) 1 := ⟨hε.1, hε.2.trans_le hδ.2⟩
    rw [ite_eq_left hε1, Measure.restrict_univ]
    simp only [show ∀ t : ℝ, γ * t / 2 = γ / 2 * t from fun t => by ring]
  rw [e]
  exact AllRadii.apx_fin hK (subset_univ _) (h1.comp (f := fun y : ℝ => (y, ε)) (by fun_prop) fun y hy => ⟨hy, hε⟩)

theorem len_strip {x r : ℕ → ℝ} (hr : ∀ i, 0 < r i) (hr1 : ∀ i, r i ≤ 1) (hc : univ ⊆ ⋃ i, iv (x i) (r i / 2))
    (H : ∀ i, GoodAt γ g (x i) (r i)) (hP : InwardPatch g) (hg : EdgeEvent γ univ g) : StripLengthLimit γ g (edgeLen γ univ g) := by
  have hI : ∀ i, IsOpen (iv (x i) (r i / 2)) := fun _ => isOpen_Ioo
  have h1 : ∀ i, vagueLocal (iv (x i) (r i / 2)) (stripLengthApprox γ g) ((edgeLen γ univ g).restrict (iv (x i) (r i / 2))) := fun i => by
    obtain ⟨E, u, h⟩ := H i
    obtain ⟨v, hv, hvu⟩ := exists_ext (hr i) h.cont
    exact cell_len (hr i) (hr1 i) h hv hvu hg
  have e : glued (fun i => iv (x i) (r i / 2)) (fun i => (edgeLen γ univ g).restrict (iv (x i) (r i / 2))) = edgeLen γ univ g := by
    have hD : ∀ i, MeasurableSet (disjointed (fun i => iv (x i) (r i / 2)) i) := fun i =>
      MeasurableSet.disjointed (fun n => (hI n).measurableSet) i
    unfold glued
    simp only [Measure.restrict_restrict (hD _), inter_eq_left.2 (disjointed_subset _ _)]
    rw [← Measure.restrict_iUnion (disjoint_disjointed _) hD, iUnion_disjointed, univ_subset_iff.1 hc, Measure.restrict_univ]
  refine AllRadii.vagueLocal_iff.2 fun e' he => ?_
  have := Vg.glue (U := univ) hI (fun _ => subset_univ _) hc (fun K hK _ => he.eventually (approx_fin (γ := γ) hP hK))
    fun i => AllRadii.vagueLocal_iff.1 (h1 i) e' he
  rwa [e] at this

/-! ## The theorem -/

/-- **The boundary length along all radii**: almost every field on the strip with free boundary has inward averages, and its approximate lengths
converge to `edgeLen`. -/
theorem edgeAll :
    ∀ γ ∈ Ioo (0 : ℝ) 2, ∀ μ : Measure (Fld quantumStrip), LocGFFEdge quantumStrip univ μ →
    ∀ᵐ g ∂μ, InwardPatch g ∧ StripLengthLimit γ g (edgeLen γ univ g) := by
  intro γ hγ μ hμ
  have h1 : ∀ y : ℝ, ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ points (halfBallW y r) ⊆ points quantumStrip ∧
      DomMixed y r (μ.map (restrictField (halfBallW y r))) := fun y => by
    obtain ⟨ρ, hρ, h⟩ := S03S2.edge_pt hμ (mem_univ y)
    exact ⟨min ρ 1, lt_min hρ one_pos, min_le_right _ _, h _ (min_le_left _ _)⟩
  choose r hr hr1 hs hd using h1
  have hn : ∀ y : ℝ, iv y (r y / 2) ∈ 𝓝 y := fun y =>
    Ioo_mem_nhds (by linarith [hr y]) (by linarith [hr y])
  obtain ⟨S, hS, hSc⟩ := TopologicalSpace.countable_cover_nhds hn
  have hne : S.Nonempty := by
    by_contra h0
    rw [not_nonempty_iff_eq_empty.1 h0] at hSc
    simp only [biUnion_empty] at hSc
    exact empty_ne_univ hSc
  obtain ⟨x, hx⟩ := hS.exists_eq_range hne
  have hcov : univ ⊆ ⋃ i, iv (x i) (r (x i) / 2) := by
    rw [← hSc, hx, biUnion_range]
  have h2 : ∀ i, ∀ᵐ g ∂μ, GoodAt γ g (x i) (r (x i)) := fun i =>
    ae_of_ae_map (Lib.N2_3R.measurable_restrictField (hs (x i))).aemeasurable (dom_cell hγ (hr _) (hd (x i)))
  filter_upwards [ae_all_iff.2 h2, S03A2.edge_class hγ quantumStrip univ μ flatEdge_strip hμ] with g h3 h4
  have hP : InwardPatch g := patch_strip fun y => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov (mem_univ y))
    exact ⟨_, _, hr _, hr1 _, h3 i, hi⟩
  exact ⟨hP, len_strip (fun i => hr (x i)) (fun i => hr1 (x i)) hcov h3 hP h4.self⟩

end

end MoT.Weld.Edge
