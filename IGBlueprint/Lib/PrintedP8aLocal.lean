import IGBlueprint.Lib.PrintedP8aVersion
import IGBlueprint.Boundary
import IGBlueprint.Lib.N5_2
import IGBlueprint.Lib.N5_2T
import IGBlueprint.Lib.N5_2Y
import InteractingSLE.Spec.Sec6.CondMeanStop
import InteractingSLE.Spec.Sec6.CondMeanLocality
import InteractingSLE.Spec.Sec7.Lemma78MeanReal

/-!
# A whole boundary flow line as a set of the free field

Its trace in the upper half plane is a local set of the zero-boundary field, is almost surely a measurable function of
that field, and together with the lower half plane it is connected.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open InteractingSLE InteractingSLE.LocalSets
open LQGMetric (DistOn TestOn)
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

theorem line_local (P : Measure Ω) [IsProbabilityMeasure P]
    (k x θ : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (X : Ω → Curve) (hX : BoundaryLine k b x θ P h X)
    (F : ℂ → ℝ) (hF : InteractingSLE.IsBoundedHarmonicExtension b.value b.changes F)
    (h₀ : Ω → HField) (hh₀ : LQGMetric.IsZeroBoundaryGFF upperHalfPlaneOpens h₀ P)
    (hsplit : ∀ ω (ψ : HTest), h ω ψ = h₀ ω ψ + ∫ z, F z * ψ z)
    (AX : Ω → Set ℂ) (hAX : Measurable[mΩ, hittingSigma] AX)
    (hAXX : ∀ᵐ ω ∂P, AX ω = (X ω).finiteTrace ∩ QuantumZipper.H) :
    IsLocalSet AX h₀ P ∧
      (∀ a, MeasurableSet[MeasurableSpace.comap AX hittingSigma] a →
        ∃ a', MeasurableSet[MeasurableSpace.comap h₀ inferInstance] a' ∧ a =ᵐ[P] a') ∧
      (∀ᵐ ω ∂P, IsPreconnected (lowerUnion (AX ω))) ∧
      (∀ᵐ ω ∂P, closure (AX ω) ⊆ AX ω ∪ {z : ℂ | z.im = 0}) := by
  obtain ⟨-, η, ζ, hfl, hXe⟩ := hX
  obtain ⟨R, hRc, hR0, hRim, hRm, hRd, hRl, hRcl, hRη⟩ :=
    IGBlueprint.Lib.PrintedP8a.exists_line_version hk.1 hk.2 hb hh hfl hF
  have he : WholeField.centredField h F = h₀ := by
    funext ω
    ext φ
    rw [WholeField.centredField_apply h hF.1 ω φ, hsplit]
    ring
  rw [he] at hRd hRl
  have htr := IGBlueprint.Lib.N5_2.ae_transient hk.1 (IGBlueprint.Lib.N5_2.word_ordered b k x θ) hfl
  have hgen : ∀ᵐ ω ∂P, ContinuousOn (η ω) {t | (t : ℝ≥0∞) ≤ ζ ω} := by
    obtain ⟨h', 𝓕, W, VL, VR, B, -, -, hgen⟩ := hfl
    filter_upwards [hgen] with ω hgen
    have hsub : Continuous fun w : ℂ => w + (x : ℂ) := continuous_id.add continuous_const
    refine (hsub.comp_continuousOn hgen.2.1).congr fun t _ => ?_
    exact (sub_add_cancel (η ω t) (x : ℂ)).symm
  have hA : ∀ᵐ ω ∂P, AX ω = range (R ω) ∩ QuantumZipper.H := by
    filter_upwards [htr, hgen, hXe, hAXX, hRη] with ω htr hc hXe hAXX hRη
    have hr : IGBlueprint.Lib.N5_2.Regular (η ω) (ζ ω) := ⟨hc, htr⟩
    rw [hAXX, hXe, IGBlueprint.Lib.N5_2.finiteTrace_completed hr]
    congr 1
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, by rw [hRη t, min_eq_left (show (t : ℝ≥0∞) ≤ ζ ω from ht), ENNReal.toNNReal_coe]⟩
    · rintro ⟨t, rfl⟩
      rw [hRη t]
      refine ⟨_, ?_, rfl⟩
      show ((min (t : ℝ≥0∞) (ζ ω)).toNNReal : ℝ≥0∞) ≤ ζ ω
      rw [ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _))]
      exact min_le_right _ _
  have hclosed : ∀ ω, IsClosed (range (R ω)) := fun ω => by
    have h1 := hRcl ω ⊤
    have e : {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ⊤} = univ := eq_univ_of_forall fun t => show (t : ℝ≥0∞) ≤ ⊤ from le_top
    rwa [e, image_univ] at h1
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hex : Sec6.explored (fun _ : Fin 1 => R) (fun _ _ => ⊤) = fun ω => range (R ω) ∩ QuantumZipper.H := by
      funext ω
      have e : {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ⊤} = univ := eq_univ_of_forall fun t => show (t : ℝ≥0∞) ≤ ⊤ from le_top
      simp only [Sec6.explored, e, image_univ, iUnion_const]
    have hloc : IsLocalSet (Sec6.explored (fun _ : Fin 1 => R) (fun _ _ => ⊤)) h₀ P := by
      refine Sec6.isLocalSet_explored (x := fun _ => (x : ℂ)) (S := fun _ _ _ => ⊤) hh₀ (fun _ ω => hRc ω)
        (fun _ ω => hR0 ω) (fun _ t => hRm t) (fun _ t => hRd t) (fun _ => hRl) (fun _ => measurable_const)
        (fun _ _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ => measurable_const) (ae_of_all _ fun ω => ?_)
      rw [hex]
      have e : QuantumZipper.H \ (range (R ω) ∩ QuantumZipper.H) = QuantumZipper.H ∩ (range (R ω))ᶜ := by
        ext z
        simp only [Set.mem_sdiff, mem_inter_iff, mem_compl_iff, not_and]
        exact ⟨fun hz => ⟨hz.1, fun h1 => hz.2 h1 hz.1⟩, fun hz => ⟨hz.1, fun h1 => absurd h1 hz.2⟩⟩
      rw [e]
      exact (isOpen_lt continuous_const Complex.continuous_im).inter (hclosed ω).isOpen_compl
    rw [hex] at hloc
    exact InteractingSLE.Sec7.IsLocalSet.congr_ae hloc hA
  · intro a ha
    obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
    have := hDc.to_subtype
    choose f hfm hf using hRd
    let G : DistOn upperHalfPlaneOpens → Set ℂ := fun T =>
      closure (range fun q : D => f (q : ℝ≥0) T) ∩ QuantumZipper.H
    have hGm : Measurable[inferInstance, hittingSigma] G := by
      refine measurable_generateFrom ?_
      rintro _ ⟨U, hU, hUH, rfl⟩
      have e : G ⁻¹' {A | (A ∩ U).Nonempty} = ⋃ q : D, f (q : ℝ≥0) ⁻¹' U := by
        ext T
        rw [mem_iUnion]
        constructor
        · rintro ⟨z, ⟨hz, -⟩, hzU⟩
          obtain ⟨w, hwU, q, rfl⟩ := mem_closure_iff.1 hz U hU hzU
          exact ⟨q, hwU⟩
        · rintro ⟨q, hq⟩
          exact ⟨_, ⟨subset_closure ⟨q, rfl⟩, hUH hq⟩, hq⟩
      rw [e]
      exact MeasurableSet.iUnion fun q => hfm _ hU.measurableSet
    have hAG : AX =ᵐ[P] fun ω => G (h₀ ω) := by
      have hfa : ∀ᵐ ω ∂P, ∀ q : D, R ω q = f (q : ℝ≥0) (h₀ ω) := ae_all_iff.2 fun q => hf _
      filter_upwards [hA, hfa] with ω h1 h2
      have e : closure (range fun q : D => f (q : ℝ≥0) (h₀ ω)) = range (R ω) := by
        have e1 : (fun q : D => f (q : ℝ≥0) (h₀ ω)) = fun q : D => R ω q := funext fun q => (h2 q).symm
        rw [e1]
        refine Subset.antisymm (closure_minimal ?_ (hclosed ω)) ?_
        · rintro _ ⟨q, rfl⟩
          exact ⟨_, rfl⟩
        · rintro _ ⟨t, rfl⟩
          have h3 := image_closure_subset_closure_image (hRc ω) (s := D)
            ⟨t, by rw [hDd.closure_eq]; trivial, rfl⟩
          refine closure_mono ?_ h3
          rintro _ ⟨u, hu, rfl⟩
          exact ⟨⟨u, hu⟩, rfl⟩
      show AX ω = closure (range fun q : D => f (q : ℝ≥0) (h₀ ω)) ∩ QuantumZipper.H
      rw [e, h1]
    exact ae_measurableSet_comap_of_determined hGm hAG ha
  · filter_upwards [hA] with ω h1
    rw [h1]
    have hL : IsPreconnected {w : ℂ | w.im ≤ 0} := (convex_halfSpace_im_le 0).isPreconnected
    refine isPreconnected_of_forall 0 fun y hy => ?_
    by_cases h0 : y.im ≤ 0
    · exact ⟨{w | w.im ≤ 0}, subset_union_right, by simp, h0, hL⟩
    have hy' : y ∈ range (R ω) ∩ QuantumZipper.H :=
      (show y ∈ (range (R ω) ∩ QuantumZipper.H) ∪ {w : ℂ | w.im ≤ 0} from hy).resolve_right h0
    obtain ⟨t, rfl⟩ := hy'.1
    set S : Set ℝ≥0 := {u | u ≤ t ∧ (R ω u).im ≤ 0} with hS
    have hSne : S.Nonempty := ⟨0, zero_le, by rw [hR0 ω]; simp⟩
    have hSc : IsClosed S := (isClosed_le continuous_id continuous_const).inter
      (isClosed_le (Complex.continuous_im.comp (hRc ω)) continuous_const)
    have hSb : BddAbove S := ⟨t, fun u hu => hu.1⟩
    have hsS : sSup S ∈ S := hSc.csSup_mem hSne hSb
    refine ⟨{w | w.im ≤ 0} ∪ R ω '' Icc (sSup S) t, ?_, Or.inl (by simp),
      Or.inr ⟨t, ⟨hsS.1, le_rfl⟩, rfl⟩, ?_⟩
    · rintro w (hw | ⟨u, -, rfl⟩)
      · exact Or.inr hw
      by_cases h2 : (R ω u).im ≤ 0
      · exact Or.inr h2
      exact Or.inl ⟨⟨u, rfl⟩, not_le.1 h2⟩
    · exact hL.union (R ω (sSup S)) hsS.2 ⟨_, ⟨le_rfl, hsS.1⟩, rfl⟩
        (isPreconnected_Icc.image _ (hRc ω).continuousOn)
  · filter_upwards [hA] with ω h1 z hz
    rw [h1] at hz ⊢
    obtain ⟨t, rfl⟩ := closure_minimal inter_subset_left (hclosed ω) hz
    rcases (hRim ω t).eq_or_lt with h2 | h2
    · exact Or.inr h2.symm
    · exact Or.inl ⟨⟨t, rfl⟩, h2⟩

end IGBlueprint.PrintedIV
