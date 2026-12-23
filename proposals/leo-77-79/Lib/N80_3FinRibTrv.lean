import IGBlueprint.Lib.N80_3FinRibMov
import IGBlueprint.Lib.N79_1PosAll
import IGBlueprint.Lib.N17_2Comp
import IGBlueprint.Lib.N4_1ReferenceDilation
import IGBlueprint.Lib.N4_5ZT
import IGBlueprint.Lib.N3_2
import IGBlueprint.Lib.N11_1FinFinA

/-!
# Node 80.3, part `RibbonStep`: the landing probability is the same for all cuts

`chance_le`: the probability that the reference chord lands in its band is the same for the images of one unit tube in two cuts.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N80_3Fin

open IGBlueprint

/-- An inner point of the image of a curve is the image of an inner point. -/
theorem open_map {A : Curve} {f : Sph → Sph} (hf : Continuous f) : (A.map f).openTrace ⊆ f '' A.openTrace := by
  have hF : ContinuousOn (f ∘ A.run) (Icc (0 : ℝ) 1) := hf.comp_continuousOn (N1_2.continuousOn_run A)
  obtain ⟨φ, -, -, -, h0, h1, h2, h3⟩ := N11_1FinFin.clock_exists hF
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨s, hs, rfl⟩ := h2 t ⟨ht.1.le, ht.2.le⟩
  refine ⟨A.run s, ⟨s, ⟨lt_of_le_of_ne hs.1 ?_, lt_of_le_of_ne hs.2 ?_⟩, rfl⟩, (h3 s hs).symm⟩
  · rintro rfl; rw [h0] at ht; exact lt_irrefl _ ht.1
  · rintro rfl; rw [h1] at ht; exact lt_irrefl _ ht.2

theorem through_congr {c : Curve} {E E' : Set Sph} (h : ∀ x ∈ c.trace, x ∈ E ↔ x ∈ E') : c.through E = c.through E' := by
  have e : {t ∈ unitInterval | c.run t ∈ E} = {t ∈ unitInterval | c.run t ∈ E'} := by
    ext t; exact and_congr_right fun ht => h _ ⟨t, ht, rfl⟩
  unfold Curve.through Curve.firstTime
  rw [e]

/-- From the ribbon of one cut to the ribbon of another cut. -/
def go {I₀ I : AnnularCut} (h₀ : 0 < I₀.modulus) (h : 0 < I.modulus) (j : Bool) : ℂ ≃ₜ ℂ := (spotHomeo h₀ j).symm.trans (spotHomeo h j)

section
variable {I₀ I : AnnularCut} (h₀ : 0 < I₀.modulus) (h : 0 < I.modulus) (j : Bool)

theorem go_spot (z : ℂ) : go h₀ h j (spot I₀ j z) = spot I j z := by
  show spotHomeo h j ((spotHomeo h₀ j).symm (spotHomeo h₀ j z)) = _
  rw [Homeomorph.symm_apply_apply]; rfl

theorem go_comp : atInfinity (go h₀ h j) ∘ atInfinity (spot I₀ j) = atInfinity (spot I j) := by
  funext x
  rcases x with _ | z
  · rfl
  · exact congrArg pt (go_spot h₀ h j z)

theorem go_cont : Continuous (atInfinity (go h₀ h j)) := (go h₀ h j).onePointCongr.continuous

theorem go_inj : Function.Injective (atInfinity (go h₀ h j)) := (go h₀ h j).onePointCongr.injective

theorem go_surj : Function.Surjective (atInfinity (go h₀ h j)) := (go h₀ h j).onePointCongr.surjective

/-- A set of the first strip given in the unit coordinate goes to the same set of the second strip. -/
theorem go_mem {P Q : Set ℂ} (hPQ : ∀ z, spot I₀ j z ∈ P → spot I j z ∈ Q) {x : Sph} (hx : x ∈ pt '' P) :
    atInfinity (go h₀ h j) x ∈ pt '' Q := by
  obtain ⟨w, hw, rfl⟩ := hx
  obtain ⟨z, rfl⟩ := (spotHomeo h₀ j).surjective w
  exact ⟨spot I j z, hPQ z hw, (congrArg pt (go_spot h₀ h j z)).symm⟩

theorem spot_mouth {I : AnnularCut} (h : 0 < I.modulus) (m : Bool → ℝ) (j : Bool) (δ : ℝ) (z : ℂ) :
    spot I j z ∈ N79_1Pos.mouth I m j δ ↔ z.re ∈ Ico 0 1 ∧ |z.im - m j * z.re| < δ := by
  refine and_congr ?_ (spot_near h m j δ z)
  show (spot I j z).re ∈ Ico 0 I.modulus ↔ _
  rw [spot_re]
  exact ⟨fun a => ⟨nonneg_of_mul_nonneg_right a.1 h, by nlinarith [a.2]⟩, fun a => ⟨mul_nonneg h.le a.1, by nlinarith [a.2]⟩⟩

theorem spot_band_iff {I : AnnularCut} (h : 0 < I.modulus) (m : Bool → ℝ) (j : Bool) (δ : ℝ) (z : ℂ) :
    spot I j z ∈ N79_1Pos.band I m j δ ↔ z ∈ tube (m j) δ := by
  rw [← spot_band h m j δ]
  exact (spotHomeo h j).injective.mem_set_image

/-- Landing is carried over. -/
theorem lands_go {m : Bool → ℝ} {η : ℝ} {A : Curve} (hA : N79_1Pos.Lands I₀ m η j A) :
    N79_1Pos.Lands I m η j (A.map (atInfinity (go h₀ h j))) := by
  obtain ⟨a1, a2, y, a3, a4⟩ := hA
  obtain ⟨e1, e2⟩ := N59_2.map_endpoints (A := A) (go_cont h₀ h j).continuousOn
  refine ⟨?_, ?_, ?_⟩
  · rw [e1, a1, ← spot_start I₀ j, ← spot_start I j, ← go_comp h₀ h j]; rfl
  · refine (open_map (go_cont h₀ h j)).trans ?_
    rintro _ ⟨x, hx, rfl⟩
    have h1 := a2 hx
    cases j
    · refine go_mem h₀ h false (fun z hz => ?_) h1
      exact (spot_band_iff h m false η z).2 ((spot_band_iff h₀ m false η z).1 hz)
    · refine go_mem h₀ h true (fun z hz => ?_) h1
      exact (spot_mouth h m true η z).2 ((spot_mouth h₀ m true η z).1 hz)
  · set v := (y - foot I₀ j) / I₀.modulus with hv
    have hy : y = I₀.modulus * v + foot I₀ j := by rw [hv]; field_simp; ring
    refine ⟨I.modulus * v + foot I j, ?_, ?_⟩
    · have e3 : (I₀.modulus : ℂ) + y * Complex.I = spot I₀ j (1 + (v : ℂ) * Complex.I) := by
        rw [hy]; simp only [spot, foot]; push_cast; ring
      rw [e2, a3, e3]
      show pt (go h₀ h j (spot I₀ j _)) = _
      rw [go_spot]
      congr 1
      simp only [spot, foot]; push_cast; ring
    · have e4 : ∀ (J : AnnularCut), J.modulus * v + foot J j - N79_1Pos.goal J m j = J.modulus * (v - m j) := fun J => by
        simp only [N79_1Pos.goal, landing, foot]; ring
      rw [hy, e4, abs_mul, abs_of_pos h₀, mul_comm η] at a4
      rw [e4, abs_mul, abs_of_pos h, mul_comm η]
      exact mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left a4 h₀) h.le

/-- The closed set at which a path in the closed band leaves the narrow band. -/
def out (I : AnnularCut) (m : Bool → ℝ) (j : Bool) (η : ℝ) : Set Sph := (pt '' {w | w.re < I.modulus ∧ w ∈ N79_1Pos.near I m j η})ᶜ

theorem isClosed_out (I : AnnularCut) (m : Bool → ℝ) (j : Bool) (η : ℝ) : IsClosed (out I m j η) := by
  have h1 : IsOpen {w : ℂ | w.re < I.modulus ∧ w ∈ N79_1Pos.near I m j η} :=
    (isOpen_lt Complex.continuous_re continuous_const).inter
      (isOpen_lt (show Continuous fun w : ℂ => |w.im - (N79_1Pos.mark I j + m j * w.re)| by fun_prop) continuous_const)
  exact (OnePoint.isOpenEmbedding_coe.isOpenMap _ h1).isClosed_compl

theorem spot_out {I : AnnularCut} (h : 0 < I.modulus) (m : Bool → ℝ) (j : Bool) (η : ℝ) (z : ℂ) :
    spot I j z ∈ {w | w.re < I.modulus ∧ w ∈ N79_1Pos.near I m j η} ↔ z.re < 1 ∧ |z.im - m j * z.re| < η := by
  refine and_congr ?_ (spot_near h m j η z)
  show (spot I j z).re < _ ↔ _
  rw [spot_re]
  exact ⟨fun a => by nlinarith, fun a => by nlinarith⟩

theorem image_out (m : Bool → ℝ) (η : ℝ) : atInfinity (go h₀ h j) '' out I₀ m j η = out I m j η := by
  rw [out, image_compl_eq ⟨go_inj h₀ h j, go_surj h₀ h j⟩]
  congr 1
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact go_mem h₀ h j (fun z hz => (spot_out h m j η z).2 ((spot_out h₀ m j η z).1 hz)) hx
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨z, rfl⟩ := (spotHomeo h j).surjective w
    exact ⟨pt (spot I₀ j z), ⟨_, (spot_out h₀ m j η z).2 ((spot_out h m j η z).1 hw), rfl⟩, congrArg pt (go_spot h₀ h j z)⟩

include h in
/-- In the closed band the two exit sets agree. -/
theorem through_out {f : SphereMap} {x y : Sph} {m : Bool → ℝ} {w : ℝ} (hf : ChordChart f (pt '' tube (m j) w) x y) (η : ℝ) {c : Curve}
    (hc : c.trace ⊆ closure half) : (c.map (atInfinity (spot I j) ∘ f)).through (pt '' N79_1Pos.mouth I m j η)ᶜ =
      (c.map (atInfinity (spot I j) ∘ f)).through (out I m j η) := by
  have hcf : ContinuousOn (atInfinity (spot I j) ∘ f) (closure half) := (spot_cont h j).comp_continuousOn hf.1.2
  refine through_congr fun v hv => ?_
  have h1 : (c.map (atInfinity (spot I j) ∘ f)).trace ⊆ (atInfinity (spot I j) ∘ f) '' closure half :=
    N17_2Comp.trace_map_subset isClosed_closure.isCompact hc hcf (mapsTo_image _ _)
      (isClosed_closure.isCompact.image_of_continuousOn hcf).isClosed
  obtain ⟨u, hu, rfl⟩ := h1 hv
  have h2 : f u ∈ closure (pt '' tube (m j) w) := hf.1.1.2.2.1.mapsTo.closure_of_continuousOn hf.1.2 hu
  refine not_congr ?_
  constructor
  · rintro ⟨a, ha, e⟩; exact ⟨a, ⟨ha.1.2, ha.2⟩, e⟩
  · rintro ⟨a, ha, e⟩
    refine ⟨a, ⟨⟨?_, ha.1⟩, ha.2⟩, e⟩
    rcases hz : f u with _ | z
    · simp only [Function.comp_apply, hz] at e; exact absurd e (OnePoint.coe_ne_infty _)
    · simp only [Function.comp_apply, hz] at e
      have e1 : a = spot I j z := OnePoint.coe_injective e
      rw [hz] at h2
      have h3 : z ∈ closure (tube (m j) w) := by
        rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image]; exact h2
      rw [e1, spot_re]
      exact mul_nonneg h.le (closure_tube h3).1

/-- The path of the second cut is the image of the path of the first cut. -/
theorem path_go {T : N79_1Pos.Tube} {x y : Sph} {m : Bool → ℝ} {w : ℝ} (hf : ChordChart T.chart (pt '' tube (m j) w) x y) (η : ℝ) {c : Curve}
    (hc : c.trace ⊆ closure half) :
    (place I j T).path I m η j c = ((place I₀ j T).path I₀ m η j c).map (atInfinity (go h₀ h j)) := by
  show (c.map (atInfinity (spot I j) ∘ T.chart)).through (pt '' N79_1Pos.mouth I m j η)ᶜ =
    ((c.map (atInfinity (spot I₀ j) ∘ T.chart)).through (pt '' N79_1Pos.mouth I₀ m j η)ᶜ).map _
  rw [through_out (I := I) h j hf η hc, through_out (I := I₀) h₀ j hf η hc, ← N4_1.through_map_injective (go_cont h₀ h j) (go_inj h₀ h j) (isClosed_out I₀ m j η),
    image_out h₀ h j m η, N17_2Chart.map_map (L := univ) isClosed_closure.isCompact isCompact_univ hc
      ((spot_cont h₀ j).comp_continuousOn hf.1.2) (mapsTo_univ _ _) (go_cont h₀ h j).continuousOn, ← Function.comp_assoc, go_comp]

include h₀ h in
/-- **One probability for all cuts.** -/
theorem chance_le {p : PairParameters} (hp : p.good) {T : N79_1Pos.Tube} {x y : Sph} {m : Bool → ℝ} {w : ℝ}
    (hf : ChordChart T.chart (pt '' tube (m j) w) x y) (hw : T.word.ready) (η : ℝ) :
    N79_1Pos.chance p I₀ m η j (place I₀ j T) ≤ N79_1Pos.chance p I m η j (place I j T) := by
  have h1 : ∀ᵐ z ∂paired p.q T.word, z.1.trace ⊆ closure half := by
    have h2 := N3_2.ae_trace hp.1.1 hw.1
    rw [← N4_5ZT.paired_fst hp.1.1 hw.1] at h2
    exact ae_of_ae_map measurable_fst.aemeasurable h2
  refine measure_mono_ae ?_
  filter_upwards [h1] with z hz hL
  show N79_1Pos.Lands I m η j ((place I j T).path I m η j z.1)
  rw [path_go h₀ h j hf η hz]
  exact lands_go h₀ h j hL

end

end IGBlueprint.Lib.N80_3Fin
