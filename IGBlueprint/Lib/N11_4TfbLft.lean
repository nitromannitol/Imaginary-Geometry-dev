import IGBlueprint.Lib.N11_4TfgDefs
import IGBlueprint.Lib.N8_1FinSb

/-! # Node 11.4, the middle comparison: the Borel lift of a gate

`liftStep`: **`LiftStep`**. On `R × half` the map `(z, u) ↦ (z, f z u)` is Borel and injective, so it has a Borel inverse (Lusin and Souslin); this gives the
lift in the open rectangle. A continuous map on the rectangle with its rails is a Borel function of its values on a dense sequence of the open rectangle (`exists_ext`),
since these maps are a Polish space. So the lift may be continuous for every parameter. -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

noncomputable section

namespace IGBlueprint.Lib.N11_4Tfb
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Tfg

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-! ### The rectangle -/

theorem rect_sub : rect ⊆ withRails := fun _ h => ⟨h.1, Ioo_subset_Icc_self h.2⟩

theorem loc_rails : IsLocallyClosed withRails :=
  ((isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).isLocallyClosed).inter
    (isClosed_Icc.preimage Complex.continuous_im).isLocallyClosed

theorem rails_closure : withRails ⊆ closure rect := by
  rintro z ⟨h1, h2⟩
  have h3 : Tendsto (fun n : ℕ => z + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * ((1/2 - z.im : ℝ) : ℂ) * Complex.I) atTop (𝓝 z) := by
    have h4 : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using ((h4.mul_const ((1/2 - z.im : ℝ) : ℂ)).mul_const Complex.I).const_add z
  refine mem_closure_of_tendsto h3 (Eventually.of_forall fun n => ?_)
  have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hn1 : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
  set e : ℝ := 1 / ((n : ℝ) + 1)
  have er : (z + (e : ℂ) * ((1/2 - z.im : ℝ) : ℂ) * Complex.I).re = z.re := by simp
  have ei : (z + (e : ℂ) * ((1/2 - z.im : ℝ) : ℂ) * Complex.I).im = z.im + e * (1/2 - z.im) := by simp
  refine ⟨by rw [er]; exact h1, ?_, ?_⟩
  · rw [ei]; nlinarith [h2.1, h2.2]
  · rw [ei]; nlinarith [h2.1, h2.2]

/-! ### Maps on the rectangle -/

/-- The continuous maps of the rectangle with its rails. -/
abbrev RM := C(withRails, Sph)

local instance : LocallyCompactSpace withRails := loc_rails.locallyCompactSpace
local instance : MeasurableSpace RM := borel _
local instance : BorelSpace RM := ⟨rfl⟩

theorem polish_rm : PolishSpace RM := inferInstance

/-- **Continuous maps are read off a dense sequence**: a Borel family of maps, some of which extend, has a Borel family of continuous maps which extends those. -/
theorem exists_ext {Z : Type} [MeasurableSpace Z] {φ : Z × ℂ → Sph} (hφ : Measurable φ) :
    ∃ γ : Z → Gate, Measurable (fun p : Z × ℂ => γ p.1 p.2) ∧ (∀ z, ContinuousOn (γ z) withRails) ∧
      ∀ z, ∀ g : Gate, ContinuousOn g withRails → (∀ w ∈ rect, φ (z, w) = g w) → EqOn (γ z) g withRails := by
  have := polish_rm
  have : Nonempty rect := ⟨⟨rCenter, by simp [rCenter, rect]; norm_num⟩⟩
  let d : ℕ → rect := denseSeq rect
  let i : rect → withRails := inclusion rect_sub
  have hd : DenseRange fun n => i (d n) := by
    refine DenseRange.comp (g := i) (f := d) ?_ (denseRange_denseSeq _) (continuous_inclusion rect_sub)
    intro x
    rw [closure_subtype]
    have e : Subtype.val '' range i = rect := by
      ext w
      constructor
      · rintro ⟨_, ⟨y, rfl⟩, rfl⟩; exact y.2
      · exact fun hw => ⟨i ⟨w, hw⟩, ⟨_, rfl⟩, rfl⟩
    rw [e]; exact rails_closure x.2
  let ev : RM → ℕ → Sph := fun F n => F (i (d n))
  have hev : MeasurableEmbedding ev := by
    have h1 : Continuous ev := continuous_pi fun n => continuous_eval_const _
    refine h1.measurable.measurableEmbedding fun F G h => ?_
    refine ContinuousMap.coe_injective (Continuous.ext_on hd F.continuous G.continuous ?_)
    rintro _ ⟨n, rfl⟩
    exact congrFun h n
  have : Nonempty RM := ⟨ContinuousMap.const _ pole⟩
  let Γ : Z → RM := fun z => hev.invFun fun n => φ (z, d n)
  have mΓ : Measurable Γ := hev.measurable_invFun.comp (Measurable.of_eval fun n => hφ.comp (measurable_id.prodMk measurable_const))
  classical
  have mW : MeasurableSet withRails := by
    obtain ⟨U, C, hU, hC, e⟩ := loc_rails
    rw [e]; exact hU.measurableSet.inter hC.measurableSet
  refine ⟨fun z w => if h : w ∈ withRails then Γ z ⟨w, h⟩ else pole, ?_, fun z => ?_, fun z g hg h w hw => ?_⟩
  · refine measurable_of_restrict_of_restrict_compl (measurable_snd mW) ?_ ?_
    · have e : (Prod.snd ⁻¹' withRails : Set (Z × ℂ)).domRestrict (fun p : Z × ℂ => if h : p.2 ∈ withRails then Γ p.1 ⟨p.2, h⟩ else pole) =
          fun p => Γ p.1.1 ⟨p.1.2, p.2⟩ := funext fun p => dite_eq_left p.2
      rw [e]
      exact (show Continuous fun x : RM × withRails => x.1 x.2 from continuous_eval).measurable.comp
        ((mΓ.comp measurable_subtype_coe.fst).prodMk measurable_subtype_coe.snd.subtype_mk)
    · have e : (Prod.snd ⁻¹' withRails : Set (Z × ℂ))ᶜ.domRestrict (fun p : Z × ℂ => if h : p.2 ∈ withRails then Γ p.1 ⟨p.2, h⟩ else pole) =
          fun _ => pole := funext fun p => dite_eq_right p.2
      rw [e]; exact measurable_const
  · rw [continuousOn_iff_continuous_domRestrict]
    have e : withRails.domRestrict (fun w => if h : w ∈ withRails then Γ z ⟨w, h⟩ else pole) = Γ z := funext fun w => dite_eq_left w.2
    rw [e]; exact (Γ z).continuous
  · let G : RM := ⟨withRails.domRestrict g, continuousOn_iff_continuous_domRestrict.1 hg⟩
    have e : Γ z = G := by
      have h1 : (fun n => φ (z, d n)) = ev G := funext fun n => h _ (d n).2
      show hev.invFun _ = G
      rw [h1]; exact hev.leftInverse_invFun G
    show (if h : w ∈ withRails then Γ z ⟨w, h⟩ else pole) = g w
    rw [dite_eq_left hw, e]
    rfl

/-- **`LiftStep`.** -/
theorem liftStep : LiftStep := by
  intro Z _ _ f q R mf mq mR hR
  let A : Set (Z × Sph) := {p | p.1 ∈ R ∧ p.2 ∈ half}
  have mA : MeasurableSet A := (measurable_fst mR).inter (measurable_snd N17_2Far.isOpen_half.measurableSet)
  have : StandardBorelSpace A := mA.standardBorel
  let F : A → Z × Sph := fun p => (p.1.1, f p.1.1 p.1.2)
  have mF : Measurable F := measurable_subtype_coe.fst.prodMk (mf.comp measurable_subtype_coe)
  have iF : Function.Injective F := by
    rintro ⟨⟨z, u⟩, hz, hu⟩ ⟨⟨z', u'⟩, hz', hu'⟩ e
    obtain rfl : z = z' := congrArg Prod.fst e
    exact Subtype.ext (Prod.ext rfl ((hR z hz).2 hu hu' (congrArg Prod.snd e)))
  have hF := mF.measurableEmbedding iF
  obtain ⟨G, mG, hG⟩ := hF.exists_measurable_extend (g := fun p : A => p.1.2) measurable_subtype_coe.snd fun _ => ⟨pole⟩
  obtain ⟨γ, mγ, cγ, hγ⟩ := exists_ext (φ := fun p : Z × ℂ => G (p.1, q p.1 p.2)) (mG.comp (measurable_fst.prodMk mq))
  refine ⟨γ, R, mγ, mR, Subset.rfl, fun z _ => cγ z, fun z hz => ?_⟩
  rintro ⟨g, hg⟩
  have h : EqOn (γ z) g withRails := hγ z g hg.cont fun w hw => by
    show G (z, q z w) = g w
    rw [← hg.eq (rect_sub hw)]
    exact congrFun hG ⟨(z, g w), hz, hg.maps hw⟩
  exact ⟨hz, cγ z, fun w hw => by rw [h (rect_sub hw)]; exact hg.maps hw, fun w hw => (congrArg (f z) (h hw)).trans (hg.eq hw)⟩

end IGBlueprint.Lib.N11_4Tfb
