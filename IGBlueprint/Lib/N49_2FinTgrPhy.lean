import IGBlueprint.Lib.N49_2FinTgrDet
import IGBlueprint.Lib.N36_2FinPhy
import IGBlueprint.Lib.N43_5FinWnd

/-!
# Node 49.2, step `PhysR`: the rooted filling of a bounded domain

As `N36_2Fin.physStep`, for a chart which may identify points of the boundary. `rec_inj`: an injective observation of a random point of a
standard Borel space determines the point (Lusin-Souslin). It replaces the inverse chart: the curve is determined by its image (`map_inj`), and
a curve is determined by its area clock.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N49_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N33_1Fin (Grows clockStep readStep)
open IGBlueprint.Lib.N33_1FinDet (mem_multiple image_null pole_notMem)
open IGBlueprint.Lib.N36_2Fin (bd_of)
open IGBlueprint.Lib.N30_4Fin (Recovers.trans)
open IGBlueprint.Lib.N49_1Fin (openH)
open SupercriticalConformalCovariance (IsConformalBijection)

local notation "I" => unitInterval

/-! ### An injective observation -/

/-- **An injective observation determines the point.** -/
theorem rec_inj {Ω α β : Type} [MeasurableSpace Ω] [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α] [MeasurableSpace β]
    [MeasurableSpace.CountablySeparated β] {P : Measure Ω} {X : Ω → α} {F : α → β} (hX : AEMeasurable X P) (hF : AEMeasurable F (P.map X))
    {S : Set α} (hS : ∀ᵐ a ∂P.map X, a ∈ S) (hi : InjOn F S) : ∃ g : β → α, Measurable g ∧ ∀ᵐ ω ∂P, g (F (X ω)) = X ω := by
  obtain ⟨F', hF', hFe⟩ := hF
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 (hS.and hFe))
  have h1 : ∀ a ∈ Nᶜ, a ∈ S ∧ F a = F' a := fun a ha => by by_contra h; exact ha (hN h)
  have := hNm.compl.standardBorel
  have h2 : MeasurableEmbedding fun a : (Nᶜ : Set α) => F' a := by
    refine (hF'.comp measurable_subtype_coe).measurableEmbedding fun a b h => Subtype.ext (hi (h1 a a.2).1 (h1 b b.2).1 ?_)
    rw [(h1 a a.2).2, (h1 b b.2).2]; exact h
  obtain ⟨g, hg, hge⟩ := h2.exists_measurable_extend (g := Subtype.val) measurable_subtype_coe fun _ => inferInstance
  refine ⟨g, hg, ?_⟩
  have h3 : ∀ᵐ a ∂P.map X, a ∈ Nᶜ := measure_eq_zero_iff_ae_notMem.1 hN0
  filter_upwards [ae_of_ae_map hX h3] with ω hω
  rw [(h1 _ hω).2]
  exact congrFun hge ⟨X ω, hω⟩

/-! ### The chart -/

section Chart

variable {U : Window} {f : SphereMap}

/-- The chart and its inverse, in the plane. -/
theorem chart_ext (hf : Extended f half (onSphere U)) :
    DifferentiableOn ℂ (localCoord f) H ∧ BijOn (localCoord f) H (points U) ∧
    DifferentiableOn ℂ (localCoord (InverseOn f half)) (points U) ∧
    BijOn (localCoord (InverseOn f half)) (points U) H ∧
    (∀ z ∈ H, localCoord (InverseOn f half) (localCoord f z) = z) ∧
    (∀ z ∈ H, f (pt z) = pt (localCoord f z)) := by
  have h1 : IsConformalBijection (localCoord f) H (points U) := N43_5Fin.conf_of_ext hf
  have h2 := InteractingSLE.isConformalBijection_invFunOn openH h1
  have h3 : ∀ z ∈ H, f (pt z) = pt (localCoord f z) := fun z hz => by
    obtain ⟨y, -, e⟩ := hf.1.2.2.1.mapsTo ⟨z, hz, rfl⟩
    show _ = pt (value (f (pt z)))
    rw [← e]; rfl
  have h4 : ∀ z ∈ H, localCoord (InverseOn f half) (localCoord f z) = z := fun z hz => by
    have h5 : InverseOn f half (f (pt z)) = pt z := by
      have h : ∃ y, y ∈ half ∧ f y = f (pt z) := ⟨pt z, ⟨z, hz, rfl⟩, rfl⟩
      exact hf.1.2.2.1.injOn (Classical.epsilon_spec h).1 ⟨z, hz, rfl⟩ (Classical.epsilon_spec h).2
    show value (InverseOn f half (pt (localCoord f z))) = z
    rw [← h3 z hz, h5]; rfl
  have h5 : EqOn (localCoord (InverseOn f half)) (Function.invFunOn (localCoord f) H) (points U) := by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := h1.2.surjOn hw
    rw [h4 z hz]
    exact (h1.2.injOn.leftInvOn_invFunOn hz).symm
  exact ⟨h1.1, h1.2, h2.1.congr h5, h2.2.congr h5.symm, h4, h3⟩

/-- **Fields are read back in the chart.** -/
theorem field_ext (hf : Extended f half (onSphere U)) (K : ℝ) {a : ℂ → ℝ} (ha : Lift (points U) (localCoord (InverseOn f half)) a) :
    Measurable (fieldIn U f a K) ∧ ∃ B : Fld U → HField, Measurable B ∧ ∀ h, B (fieldIn U f a K h) = h := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := chart_ext hf
  have h6 : ContinuousOn (fun z => -chi K * a z) (points U) := continuousOn_const.mul ha.1
  have h7 : ContinuousOn (fun z => chi K * a (localCoord f z)) (points hWin) :=
    continuousOn_const.mul (ha.1.comp h1.continuousOn h2.mapsTo)
  refine ⟨N27_1Q9.meas_pull h3 h4.injOn h4.mapsTo h6, pullAdd hWin (localCoord f) fun z => chi K * a (localCoord f z),
    N27_1Q9.meas_pull h1 h2.injOn h2.mapsTo h7, fun h => ?_⟩
  refine (N4_6FieldCompose.pullAdd_comp (U := hWin) h3 h4.injOn h4.mapsTo h6 h1 h2.injOn h2.mapsTo h7 h).trans
    (Eq.trans ?_ (N27_1Q9.pull_id h))
  exact N14_1.pullAdd_congrOn (V := hWin) (fun z hz => h5 z hz) (fun z _ => by ring) h

/-- **The growth of the area in the chart.** No interior point is the image of a boundary point (`bd_of`). -/
theorem grows_ext (hf : Extended f half (onSphere U)) {c : Curve} (hc : c.trace ⊆ closure half) (hg : Grows hWin c) : Grows U (c.map f) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := chart_ext hf
  have hfc : ContinuousOn (f ∘ c.run) I := hf.2.comp (N1_2.continuousOn_run c) fun t ht => hc ⟨t, ht, rfl⟩
  obtain ⟨φ, hφ⟩ := N17_3Fin.clocked_fun hfc
  change N17_3Fin.Clocked (c.map f) _ _ at hφ
  have only : ∀ x ∈ closure half, ∀ z ∈ H, f x = f (pt z) → x = pt z := fun x hx z hz e =>
    hf.1.2.2.1.injOn (bd_of hf (pole_notMem U) x hx (e ▸ hf.1.2.2.1.mapsTo ⟨z, hz, rfl⟩)) ⟨z, hz, rfl⟩ e
  constructor
  · refine measure_mono_null (t := localCoord f '' (points hWin ∩ pt ⁻¹' c.multiple)) ?_ (image_null h1 inter_subset_left hg.1)
    rintro w ⟨hw, hm⟩
    obtain ⟨a, ha, b, hb, hab, e1, e2⟩ := mem_multiple.1 hm
    obtain ⟨r, hr, rfl⟩ := hφ.surj ha
    obtain ⟨s, hs, rfl⟩ := hφ.surj hb
    obtain ⟨z, hz, rfl⟩ := h2.surjOn hw
    rw [hφ.run r hr, ← h6 z hz] at e1
    rw [hφ.run s hs, ← h6 z hz] at e2
    exact ⟨z, ⟨hz, mem_multiple.2 ⟨r, hr, s, hs, fun h => hab (h ▸ rfl), only _ (hc ⟨r, hr, rfl⟩) z hz e1,
      only _ (hc ⟨s, hs, rfl⟩) z hz e2⟩⟩, rfl⟩
  · intro a b ha hab hb
    obtain ⟨r, hr, rfl⟩ := hφ.surj ⟨ha, hab.le.trans hb⟩
    obtain ⟨s, hs, rfl⟩ := hφ.surj ⟨ha.trans hab.le, hb⟩
    have hrs : r < s := lt_of_not_ge fun h => absurd (hφ.mono hs hr h) (not_le.2 hab)
    have h7 := hg.2 r s hr.1 hrs hs.2
    set E := points hWin ∩ pt ⁻¹' (c.run '' Icc r s) with hE
    have hEH : E ⊆ H := inter_subset_left
    have h8 : localCoord f '' E ⊆ points U ∩ pt ⁻¹' ((c.map f).run '' Icc (φ r) (φ s)) := by
      rintro _ ⟨z, ⟨hz, t, ht, he⟩, rfl⟩
      refine ⟨h2.mapsTo hz, ?_⟩
      show pt (localCoord f z) ∈ (c.map f).run '' Icc (φ r) (φ s)
      rw [← h6 z hz, ← show c.run t = pt z from he]
      exact hφ.image' hr hs ⟨t, ht, rfl⟩
    refine lt_of_lt_of_le (pos_iff_ne_zero.2 fun h0 => h7.ne' ?_) (measure_mono h8)
    have h9 := image_null h3 (image_subset_iff.2 fun z hz => h2.mapsTo (hEH hz)) h0
    rwa [image_image, image_congr (g := id) fun z hz => h5 z (hEH hz), image_id] at h9

end Chart

/-! ### The area clock -/

/-- **A curve is determined by its area clock at a dense sequence of times.** -/
theorem area_inj {U : Window} (hb : Bornology.IsBounded (points U)) (hne : (points U).Nonempty) {e : ℕ → ℝ} (he : DenseRange e) :
    InjOn (fun (c : Curve) (n : ℕ) => areaPath U c (e n)) {c | onSphere U ⊆ c.trace ∧ Grows U c} := by
  intro c hc c' hc' h
  have h1 : areaClock U c (areaPath U c) := Classical.epsilon_spec (clockStep U hb hne c hc.1 hc.2).exists
  have h2 : areaClock U c' (areaPath U c') := Classical.epsilon_spec (clockStep U hb hne c' hc'.1 hc'.2).exists
  have h3 : areaPath U c = areaPath U c' := he.equalizer h1.1 h2.1 h
  exact h1.2.2.2.1.symm.trans ((by rw [h3] : _ = _).trans h2.2.2.2.1)

section Sep

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel

theorem sep_seq : MeasurableSpace.CountablySeparated (ℕ → Sph) := inferInstance

end Sep

end IGBlueprint.Lib.N49_2Fin
