import IGBlueprint.Lib.N48_4FinWpf
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N29_12FinLoc
import IGBlueprint.Lib.N30_4FinCap
import IGBlueprint.Lib.PlaneFieldChart
import IGBlueprint.Lib.N21_2PullRestrict
import IGBlueprint.Lib.N25_6FinThe
import IGBlueprint.Lib.N48_4FinLaw

/-!
# Node 48.4: the field from the inverted field

`exists_back`: the inversion of the field modulo `r` has a Borel left inverse. `version_of`: so a ray which is read from the field is read from
the inverted field, and `planeVersion` of the inverted seed is a version.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real

namespace IGBlueprint.Lib.N48_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin

theorem sob_neg {U : Window} {s : ℝ} {h : Fld U} (hh : NegSobolev s h) : NegSobolev s (-h) := fun K hK hc => by
  obtain ⟨C, hC, h1⟩ := hh K hK hc
  refine ⟨C, hC, fun φ hφ => ?_⟩
  show (-(h φ)) ^ 2 ≤ _
  rw [neg_sq]; exact h1 φ hφ

theorem sob_shift {U : Window} {s : ℝ} (hs : 0 ≤ s) {h : Fld U} (hh : NegSobolev s h) (c : ℝ) : NegSobolev s (shift h c) :=
  N9_5Fin.neg_add hh (N9_5Fin.neg_bdd measurable_const (fun _ => le_rfl) hs)

theorem slit_eq (h : PlaneField) : slitRecord {0} h = ⟨deletedPlane, restrictField deletedPlane h⟩ := by
  have hV : win (points (⊤ : Window) \ {0}) = deletedPlane := by
    unfold deletedPlane; rw [compl_eq_univ_sdiff]; rfl
  unfold slitRecord
  rw [hV]

theorem mem_del {z : ℂ} : z ∈ points deletedPlane ↔ z ≠ 0 := by
  have : points deletedPlane = ({0} : Set ℂ)ᶜ := isOpen_compl_singleton.interior_eq
  rw [this]; rfl

theorem inv_diff : DifferentiableOn ℂ (fun z : ℂ => z⁻¹) (points deletedPlane) := fun _ hz =>
  (differentiableAt_inv (mem_del.1 hz)).differentiableWithinAt

theorem inv_maps : MapsTo (fun z : ℂ => z⁻¹) (points deletedPlane) (points deletedPlane) := fun _ hz => mem_del.2 (inv_ne_zero (mem_del.1 hz))

theorem inv_inj : InjOn (fun z : ℂ => z⁻¹) (points deletedPlane) := fun _ _ _ _ h => inv_injective h

/-- Turned back, the inverted field is the negative of the field off the origin. -/
theorem back_restrict (c : ℝ) (h : PlaneField) :
    pullAdd deletedPlane (fun z => z⁻¹) (fun _ => -c) (pullAdd deletedPlane (fun z => z⁻¹) (fun _ => c) (-h)) = restrictField deletedPlane (-h) := by
  rw [N4_6FieldCompose.pullAdd_comp inv_diff inv_inj (fun _ _ => mem_univ _) continuousOn_const inv_diff inv_inj inv_maps continuousOn_const,
    ← N21_2.pullAdd_id_restrict le_top]
  congr 1
  · funext z; exact inv_inv z
  · funext z; simp

theorem exists_back (p : Seed) (hr : 0 < p.r) : ∃ B : WPField p.r → WPField p.r, Measurable B ∧
    ∀ h k : PlaneField, NegSobolev (1 / 8) h → inversionPair p h k → B (reduceField p.r k) = reduceField p.r h := by
  obtain ⟨R, hR, hRe⟩ := N4_7Inv.conj3 (1 / 8) ⊤ (by norm_num) (by norm_num)
  refine ⟨fun x => reduceField p.r (-(R ⟨deletedPlane, pullAdd deletedPlane (fun z => z⁻¹) (fun _ => -(p.σ * π))
    (restrictField deletedPlane x.rep)⟩)), ?_, fun h k hh hk => ?_⟩
  · have h1 : Measurable fun x : WPField p.r => R ⟨deletedPlane, pullAdd deletedPlane (fun z => z⁻¹) (fun _ => -(p.σ * π))
        (restrictField deletedPlane x.rep)⟩ :=
      hR.comp ((N30_4FinCap.measurable_mkPatch deletedPlane).comp ((N25_6Fin.measurable_pull inv_diff inv_inj inv_maps continuousOn_const).comp
        ((N25_2.measurable_restrictField le_top).comp (N21_2.measurable_rep hr))))
    refine (N21_2.measurable_reduce _).comp (N25_2.measurable_fld_iff.2 fun φ => ?_)
    exact ((LQGMetric.measurable_distOn_apply φ).comp h1).neg
  · obtain ⟨j, hj⟩ := N21_2.reduce_eq_iff.1 (N21_2.reduce_rep hr (reduceField p.r k)).symm
    show reduceField p.r (-(R ⟨_, pullAdd deletedPlane _ _ (restrictField deletedPlane (reduceField p.r k).rep)⟩)) = _
    have h1 := PlaneTurn.pullAdd_shift inv_diff inv_inj inv_maps (g := fun _ => -(p.σ * π)) (g' := fun _ => -(p.σ * π)) continuousOn_const
      (j * p.r) 0 (fun z _ => (sub_zero _).symm) (restrictField deletedPlane k)
    rw [hj, N29_12Fin.restrict_shift le_top, h1, hk.2, back_restrict, sub_zero, ← N29_12Fin.restrict_shift le_top, ← slit_eq,
      show R (slitRecord {0} _) = _ from hRe {0} (subset_univ _) ?_ ?_ _ (sob_shift (by norm_num) (sob_neg hh) _)]
    · refine N21_2.reduce_eq_iff.2 ⟨j, ?_⟩
      ext φ
      show h φ = _
      rw [N25_2Pin.shift_apply]
      show h φ = -(shift (-h) (j * p.r) φ) + _
      rw [N25_2Pin.shift_apply]
      show h φ = -(-(h φ) + _) + _
      ring
    · exact isOpen_univ.sdiff isClosed_singleton
    · rw [dimH_singleton]; norm_num

/-- A field which is inverted by a fixed junk field has probability zero. -/
theorem ae_pair {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (p : Seed) (hr : 0 < p.r) {F : Ω → WPField p.r}
    (hF : HasLawOn P (fun x => invertedField p (F x)) (wpField p.r)) :
    ∀ᵐ x ∂P, inversionPair p (F x).rep (Classical.epsilon (inversionPair p (F x).rep)) := by
  have h1 : ∀ᵐ x ∂P, invertedField p (F x) ≠ reduceField p.r (Classical.epsilon fun _ : PlaneField => False) := by
    have h2 : ∀ᵐ y ∂wpField p.r, y ≠ reduceField p.r (Classical.epsilon fun _ : PlaneField => False) :=
      measure_mono_null (fun y hy => not_not.1 hy) (wp_atom hr _)
    rw [← hF.2] at h2
    exact ae_of_ae_map hF.1 h2
  filter_upwards [h1] with x h2
  by_contra h3
  have h4 : inversionPair p (F x).rep = fun _ => False := by
    funext k
    refine eq_false fun hk => h3 (Classical.epsilon_spec ⟨k, hk⟩)
  exact h2 (by unfold invertedField; rw [h4])

/-- **A ray which is read from the field is read from the inverted field.** -/
theorem version_of {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : Seed} (hp : p.good) {F : Ω → WPField p.r} {X : Ω → PlaneRay}
    (hX : HasLawOn P (fun x => (X x, invertedField p (F x))) (entrance p)) (hF : HasLawOn P F (wpField p.r)) (hR : Recovers P F X) :
    PlaneVersion p (planeVersion p) := by
  have hr := N21_2.seed_r_pos hp
  obtain ⟨B, hB, hBe⟩ := exists_back p hr
  obtain ⟨-, f, hf, hfe⟩ := hR
  have h1 : HasLawOn P (fun x => invertedField p (F x)) (wpField p.r) := by
    refine ⟨measurable_snd.comp_aemeasurable hX.1, ?_⟩
    rw [← N24_5.Closed.map_snd_entrance hp, ← hX.2, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hX.1]; rfl
  have h2 : ∀ᵐ x ∂P, NegSobolev (1 / 8) (F x).rep := by
    have h3 : (Background.plane p.r).law = (wpField p.r).map ModField.rep := N28_3.plane_background_law hp
    have h4 : IsProbabilityMeasure (wpField p.r) := by rw [← hF.2]; exact (Measure.isProbabilityMeasure_map_iff hF.1).2 inferInstance
    have h5 : IsProbabilityMeasure (Background.plane p.r).law := by
      rw [h3]; exact (Measure.isProbabilityMeasure_map_iff (N21_2.measurable_rep hr).aemeasurable).2 inferInstance
    have h6 : ∀ᵐ h ∂(wpField p.r).map ModField.rep, NegSobolev (1 / 8) h := by
      rw [h3] at h5; exact plane_sob hr h3.symm
    have h7 := ae_of_ae_map (N21_2.measurable_rep hr).aemeasurable h6
    rw [← hF.2] at h7
    exact ae_of_ae_map hF.1 h7
  have h3 : ∀ᵐ x ∂P, (f ∘ B) (invertedField p (F x)) = X x := by
    filter_upwards [ae_pair p hr h1, h2, hfe] with x a1 a2 a3
    show f (B (reduceField p.r _)) = _
    rw [hBe _ _ a2 a1, N21_2.reduce_rep hr, a3]
  refine Classical.epsilon_spec (p := PlaneVersion p) ⟨N22_1Fin.rayDecode ∘ N22_1Fin.rayCode ∘ f ∘ B,
    N22_1Fin.measurable_rayDecode.comp (N22_1Fin.measurable_rayCode.comp (hf.comp hB)), ?_⟩
  have hgood : ∀ᵐ x ∂entrance p, x.1 ∈ N22_1Fin.Good :=
    (N24_1Fin.isEntrance_entrance hp hp.1).2.1.2.2.1.mono fun x hx =>
      have h := N21_3Fin.admissible_cont hx
      ⟨h.1.1, h.1.2, h.2⟩
  have hS : MeasurableSet {y : PlaneRay × WPField p.r | N22_1Fin.rayCode ((f ∘ B) y.2) = N22_1Fin.rayCode y.1} :=
    measurableSet_eq_fun (N22_1Fin.measurable_rayCode.comp ((hf.comp hB).comp measurable_snd)) (N22_1Fin.measurable_rayCode.comp measurable_fst)
  have h4 : ∀ᵐ y ∂entrance p, N22_1Fin.rayCode ((f ∘ B) y.2) = N22_1Fin.rayCode y.1 := by
    rw [← hX.2]
    exact (ae_map_iff hX.1 hS).2 (h3.mono fun x hx => congrArg _ hx)
  filter_upwards [hgood, h4] with y a1 a2
  show N22_1Fin.rayDecode (N22_1Fin.rayCode ((f ∘ B) y.2)) = y.1
  rw [a2, N22_1Fin.rayDecode_rayCode a1]

end IGBlueprint.Lib.N48_4Fin
