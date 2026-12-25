import MoT.S08K4B
import MoT.S08BD
import MoT.S08E2
import MoT.S08EG
import MoT.S08K

/-!
# Piece 8k4: the areas of the components

Text: `paper/parts/11-geometry.tex`, lines 416 to 420 and 430 to 447. `component_areas` has word for word.

The images of the charts are disjoint. Up to the time `T`, or in a block, they lie in one bounded set, which has finite area. The images of
all components after `S₀`, the bounded domain at the time zero, the curve and `0` cover the plane, which has infinite area.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S08K4

open Anc6 Anc7 Anc8 Sk08

variable {γ w : ℝ} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- **8k4, chordal half**: the components cut off by any time have finite total area. -/
theorem chord_areas (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) {a : Ω → Stage} {ℓ : Ω → ℝ≥0 → ℝ≥0} {h : Ω → HField}
    (E : ChordPair γ w P a ℓ h) :
    ∀ᵐ ω ∂P, ∀ (c : ℝ) (T : ℝ≥0) (H : ArcGap (a ω) T → Fld quantumStrip),
      (∀ g, ∃ F x y, ArcChart g F x y ∧ H g = chg γ quantumStrip F (shift (h ω) c)) → ∑' g, qArea γ (H g) univ < ⊤ := by
  have hk0 : 0 < γ ^ 2 := pow_pos hγ.1 2
  have hk : γ ^ 2 < 4 := by nlinarith [hγ.1, hγ.2]
  have e1 : ∀ᵐ ω ∂P, S08A.Chord (a ω) := ae_of_ae_map E.meas.aemeasurable (E.law ▸ S08A.ae_chord hk0 hk hw)
  have hm : ContinuousOn (fun z : ℂ => -(w / γ) * Real.log ‖z‖) (points hWin) := by
    refine continuousOn_const.mul fun z hz => (continuous_norm.continuousAt.log (norm_ne_zero_iff.2 ?_)).continuousWithinAt
    rintro rfl
    exact lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from hz)
  have e2 := good_given hγ .half E.field (S03S2.loc_cont hm) le_rfl hm
  filter_upwards [e1, e2, (MoT.S08K.n8k2 hγ hw).1 hw' Ω P a ℓ h E] with ω h1 h2 h3 c T H hH
  obtain ⟨r, hr⟩ := inside_sub h1 T
  have key : ∀ g, qArea γ (H g) univ = qArea γ (shift (h ω) c) g.inside := fun g => by
    obtain ⟨F, x, y, hF, e⟩ := hH g
    rw [e, area_image hγ le_rfl (h2 c) hF.conf, rest_self]
    exact congrArg _ (S08B.chart_bij h1 g hF).image_eq
  simp only [key]
  have ho : ∀ g : ArcGap (a ω) T, IsOpen g.inside := fun g => (InteractingSLE.WangWu.JordanSides (S08A.jordan_loop h1 g)).1
  refine ((tsum_meas_le_meas_iUnion_of_disjoint _ (fun g => (ho g).measurableSet) fun g g' hg => inside_disj h1 hg).trans
    (measure_mono (iUnion_subset hr))).trans_lt ((h3 c).2 r)

/-- **8k4, radial half**: finite total area in each block, infinite total area. -/
theorem ray_areas (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) {a : Ω → PlaneRay} {h : Ω → PlaneField}
    (E : InwardPair γ w P a h) :
    ∀ᵐ ω ∂P, ∀ (c : ℝ) (H : RayGap (a ω) → Fld quantumStrip), (∀ g, RayGap.IsStrip γ (shift (h ω) c) g (H g)) →
      (∀ m : ℝ, (∑' g, if m ≤ g.1.1 then qArea γ (H g) univ else 0) < ⊤) ∧ ∑' g, qArea γ (H g) univ = ⊤ := by
  have hk0 : 0 < γ ^ 2 := pow_pos hγ.1 2
  have hk : γ ^ 2 < 4 := by nlinarith [hγ.1, hγ.2]
  have pull : ∀ {p : PlaneRay → Prop}, (∀ᵐ a ∂wpLaw (γ ^ 2) (w - 2) 0, p a) → ∀ᵐ ω ∂P, p (a ω) := fun hp =>
    ae_of_ae_map E.meas.aemeasurable (E.law ▸ hp)
  have hln := S08C.ae_ln (p := ⟨γ ^ 2, w - 2, 0⟩) ⟨hk0, by show -2 < w - 2; linarith⟩ hk
  rw [show Seed.rayLaw ⟨γ ^ 2, w - 2, 0⟩ = wpLaw (γ ^ 2) (w - 2) 0 by simp [Seed.rayLaw, Seed.μ]] at hln
  have hdel : points deletedPlane = ({0} : Set ℂ)ᶜ := isOpen_compl_singleton.interior_eq
  have hm : ContinuousOn (planeMean γ w) (points deletedPlane) := by
    refine continuousOn_const.mul fun z hz => (continuous_norm.continuousAt.log (norm_ne_zero_iff.2 ?_)).continuousWithinAt
    rw [hdel] at hz; exact hz
  have hl : LocallyIntegrableOn (planeMean γ w) (points (⊤ : Window)) :=
    (QuantumZipper.K3.locallyIntegrable_log_norm.smul (-(Q γ - w / (2 * γ)))).locallyIntegrableOn _
  filter_upwards [pull hln, pull (S08E2.components_of_charts hk0 hk hw), pull (MoT.S08K.n8k3 hk0 hk hw hw'),
    good_given hγ .plane E.field hl le_top hm, (MoT.S08K.n8k2 hγ hw).2.1 Ω P a h E] with ω h1 h2 h3 h4 h5 c H hH
  obtain ⟨hnull, hfin, htop⟩ := h5 c
  set μ := planeArea γ (shift (h ω) c) with hμ
  -- the images
  have ex : ∀ g : RayGap (a ω), ∃ R, IsImg (a ω) g.1.1 g.1.2 R ∧ qArea γ (H g) univ = μ R := fun g => by
    obtain ⟨l, k1, k2, k3, s₀, u₀, s₁, u₁, k4, k5, k6, Ψ, x₁, x₂, k7, k8⟩ := hH g
    refine ⟨_, ⟨l, k1, k2, k3, s₀, u₀, s₁, u₁, k4, k5, k6, Ψ, x₁, x₂, k7, rfl⟩, ?_⟩
    rw [k8, area_image hγ le_top (h4 c) (conf_exp k7)]; rfl
  choose R hR hA using ex
  simp only [hA]
  have hcomp : ∀ g, IsComp (S08G.slitPlane (a ω)) (R g) := fun g => by
    obtain ⟨l, k1, k2, k3, s₀, u₀, s₁, u₁, k4, -, -, Ψ, x₁, x₂, k7, k8⟩ := hR g
    rw [k8]; exact (h2.1 l k1 k2 k3 _ _ _ _ k4 _ _ _ k7).1
  have hopen : ∀ g, IsOpen (R g) := fun g => by
    obtain ⟨l, k1, k2, k3, s₀, u₀, s₁, u₁, k4, -, -, Ψ, x₁, x₂, k7, k8⟩ := hR g
    rw [k8]; exact image_open (conf_exp k7)
  have hdisj : Pairwise fun g g' => Disjoint (R g) (R g') := fun g g' hg => by
    obtain ⟨l, k1, k2, k3, s₀, u₀, s₁, u₁, k4, k5, k6, Ψ, x₁, x₂, k7, k8⟩ := hR g
    obtain ⟨l', j1, j2, j3, s₀', u₀', s₁', u₁', j4, j5, j6, Ψ', x₁', x₂', j7, j8⟩ := hR g'
    rw [k8, j8]
    refine ((h2.1 l k1 k2 k3 _ _ _ _ k4 _ _ _ k7).2 l' j1 j2 j3 _ _ _ _ j4 _ _ _ j7).2 fun e => hg ?_
    rw [j5, k5, j6, k6] at e
    exact Subtype.ext (Prod.ext e.1.symm e.2.symm)
  have bd : ∀ t : ℝ, μ (rayChart (a ω) t '' D) < ⊤ := fun t => by
    obtain ⟨r, hr⟩ := (h3 t).subset_ball 0
    exact (measure_mono hr).trans_lt (hfin r)
  refine ⟨fun m => ?_, ?_⟩
  · have e : ∀ g, (if m ≤ g.1.1 then μ (R g) else 0) = μ (if m ≤ g.1.1 then R g else ∅) := fun g => by
      split_ifs <;> simp
    simp only [e]
    refine ((tsum_meas_le_meas_iUnion_of_disjoint _ (fun g => ?_) fun g g' hg => ?_).trans
      (measure_mono (iUnion_subset fun g => ?_))).trans_lt (bd (-m))
    · split_ifs
      exacts [(hopen g).measurableSet, MeasurableSet.empty]
    · have sub : ∀ g, (if m ≤ g.1.1 then R g else ∅) ⊆ R g := fun g => by split_ifs <;> simp
      exact (hdisj hg).mono (sub g) (sub g')
    · split_ifs with hg
      exacts [(hR g).sub h1 (hg.trans_lt g.2.1), empty_subset _]
  · have hc : Countable (RayGap (a ω)) := hdisj.countable_of_isOpen_disjoint hopen fun g => by
      obtain ⟨z, hz, e⟩ := hcomp g
      rw [e]; exact ⟨z, mem_connectedComponentIn hz⟩
    have h0 : μ {0} = 0 := by
      have := (h4 c).lim.1
      rwa [hdel, compl_compl] at this
    have cover : (univ : Set ℂ) ⊆ (({0} ∪ inTrace (a ω)) ∪ rayChart (a ω) (-0) '' D) ∪ ⋃ g, R g := fun z _ => by
      by_cases hz0 : z = 0
      · exact Or.inl (Or.inl (Or.inl hz0))
      by_cases hz1 : z⁻¹ ∈ range (a ω).η
      · obtain ⟨t, ht⟩ := hz1
        exact Or.inl (Or.inl (Or.inr ⟨t, by show ((a ω).η t)⁻¹ = z; rw [ht, inv_inv]⟩))
      have hz : z ∈ S08G.slitPlane (a ω) := ⟨hz0, hz1⟩
      have hzU := mem_connectedComponentIn hz
      obtain ⟨l, k1, k2, k3, s₀, u₀, s₁, u₁, k4, Ψ, x₁, x₂, k7, k8⟩ := h2.2 hw' _ ⟨z, hz, rfl⟩
      have hI : IsImg (a ω) (max s₀ u₀) (max s₁ u₁) (connectedComponentIn (S08G.slitPlane (a ω)) z) :=
        ⟨l, k1, k2, k3, s₀, u₀, s₁, u₁, k4, rfl, rfl, Ψ, x₁, x₂, k7, k8⟩
      rcases le_or_gt (max s₁ u₁) 0 with hle | hgt
      · obtain ⟨q1, q2, q3, q4⟩ := hI.gap h1
        let g : RayGap (a ω) := ⟨(max s₀ u₀, max s₁ u₁), q1, q2, q3, q4, hle⟩
        refine Or.inr (mem_iUnion.2 ⟨g, ?_⟩)
        obtain ⟨l', j1, j2, j3, s₀', u₀', s₁', u₁', j4, j5, j6, Ψ', x₁', x₂', j7, j8⟩ := hR g
        by_contra hn
        obtain ⟨d, hd⟩ := ((h2.1 l' j1 j2 j3 _ _ _ _ j4 _ _ _ j7).2 l k1 k2 k3 _ _ _ _ k4 _ _ _ k7).1 ⟨j5.symm, j6.symm⟩
        rw [k8] at hzU
        obtain ⟨y, hy, hyz⟩ := hzU
        refine hn (j8 ▸ ⟨y + d, S08E.add_mem_S d hy, ?_⟩)
        exact (hd y hy).symm.trans hyz
      · exact Or.inl (Or.inr (hI.sub h1 hgt hzU))
    by_contra hne
    refine absurd htop (ne_of_lt ((measure_mono cover).trans_lt ?_))
    refine (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨?_, (measure_iUnion_le _).trans_lt (lt_top_iff_ne_top.2 hne)⟩)
    refine (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨?_, bd _⟩)
    refine (measure_union_le _ _).trans_lt ?_
    rw [h0, hnull, add_zero]; exact ENNReal.zero_lt_top

/-- **8k4, the areas of the components.** The components cut off by the chord by any time have finite total area; the components of the ray have
finite total area in each block, and infinite total area; for any additive constant. The area is that of the field in any strip chart. -/
theorem component_areas (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) :
    (∀ (a : Ω → Stage) (ℓ : Ω → ℝ≥0 → ℝ≥0) (h : Ω → HField), ChordPair γ w P a ℓ h →
      ∀ᵐ ω ∂P, ∀ (c : ℝ) (T : ℝ≥0) (H : ArcGap (a ω) T → Fld quantumStrip),
        (∀ g, ∃ F x y, ArcChart g F x y ∧ H g = chg γ quantumStrip F (shift (h ω) c)) → ∑' g, qArea γ (H g) univ < ⊤) ∧
    ∀ (a : Ω → PlaneRay) (h : Ω → PlaneField), InwardPair γ w P a h →
      ∀ᵐ ω ∂P, ∀ (c : ℝ) (H : RayGap (a ω) → Fld quantumStrip), (∀ g, RayGap.IsStrip γ (shift (h ω) c) g (H g)) →
        (∀ m : ℝ, (∑' g, if m ≤ g.1.1 then qArea γ (H g) univ else 0) < ⊤) ∧ ∑' g, qArea γ (H g) univ = ⊤ :=
  ⟨fun _ _ _ E => chord_areas hγ hw hw' E, fun _ _ E => ray_areas hγ hw hw' E⟩

end MoT.S08K4
