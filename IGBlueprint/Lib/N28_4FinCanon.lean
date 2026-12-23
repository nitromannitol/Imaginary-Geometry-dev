import IGBlueprint.Lib.N28_4FinAlign
import IGBlueprint.Lib.N28_2FinMove
import IGBlueprint.Lib.N28_3ReplicaFamily
import IGBlueprint.Lib.N29_2FieldSequence
import IGBlueprint.Lib.N24_4Marginal

/-!
# Node 28.4: whole-plane rays read from the field

The law of the plane field modulo its period is translation invariant (`law_nf`), and for every
seed and angle there is a measurable aligned sample which is a function of the field
(`exists_sample`); every sample over the same field agrees with it (`sample_eq`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N28_4Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin

theorem maps_top (z : ℂ) : ∀ w ∈ points (⊤ : Window), w + z ∈ points (⊤ : Window) :=
  fun _ _ => trivial

theorem planeCov_bk (z : ℂ) (φ : PlaneTest) :
    planeCov (bk z (maps_top z) φ) (bk z (maps_top z) φ) = planeCov φ φ := by
  unfold planeCov
  simp only [bk_apply]
  have h1 : ∀ u : ℂ, ∫ w, -Real.log ‖u - w‖ * φ (u - z) * φ (w - z) =
      ∫ w, -Real.log ‖(u - z) - w‖ * φ (u - z) * φ w := fun u => by
    rw [← integral_sub_right_eq_self (fun w => -Real.log ‖(u - z) - w‖ * φ (u - z) * φ w) z]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    show _ = -Real.log ‖u - z - (w - z)‖ * φ (u - z) * φ (w - z)
    rw [sub_sub_sub_cancel_right]
  simp only [h1]
  exact integral_sub_right_eq_self (fun u => ∫ w, -Real.log ‖u - w‖ * φ u * φ w) z

/-- The regular field seen from `z`, modulo the period. -/
def nf (r : ℝ) (z : ℂ) (c : ℝ) (h : PlaneField) : WPField r := reduceField r (moveField ⊤ z c h)

theorem measurable_nf (r : ℝ) (z : ℂ) (c : ℝ) : Measurable (nf r z c) :=
  (N21_2.measurable_reduce r).comp (measurable_moveField (maps_top z))

theorem isWPField_move {r : ℝ} (hr : 0 < r) (z : ℂ) (c : ℝ) :
    IsWPField ((wpField r).map fun y => nf r z c y.rep) := by
  have hW := N22_1Fin.isWPField_wpField hr
  have := hW.1
  have hm : Measurable fun y : WPField r => nf r z c y.rep :=
    (measurable_nf r z c).comp (N21_2.measurable_rep hr)
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 hW.1, fun φ hφ => ?_⟩
  have hp : resonant r (bk z (maps_top z) φ) := by simpa only [resonant, mass_bk] using hφ
  rw [integral_map hm.aemeasurable (N21_2.measurable_character hr hφ).aestronglyMeasurable]
  have h1 : ∀ y : WPField r, (nf r z c y.rep).character φ =
      y.character (bk z (maps_top z) φ) * cis (c * mass φ) := fun y => by
    rw [nf, N21_2.character_reduce hr hφ, moveField_apply (maps_top z), N21_2.cis_add]
    rfl
  simp_rw [h1]
  rw [integral_mul_const, hW.2 _ hp, mass_bk, planeCov_bk]
  split
  · rename_i h
    rw [h]; simp [cis]
  · exact zero_mul _

theorem map_nf {r : ℝ} (hr : 0 < r) (z : ℂ) (c : ℝ) :
    (wpField r).map (fun y => nf r z c y.rep) = wpField r :=
  N21_2.isWPField_unique hr (isWPField_move hr z c) (N22_1Fin.isWPField_wpField hr)

variable {p : Seed}

/-- The law of the plane field in its section. -/
abbrev plaw (p : Seed) : Measure PlaneField := (Background.plane p.r).law

theorem law_nf (hp : p.good) (z : ℂ) (c : ℝ) : (plaw p).map (nf p.r z c) = wpField p.r := by
  have hr := N21_2.seed_r_pos hp
  unfold plaw
  rw [N28_3.plane_background_law hp, Measure.map_map (measurable_nf _ _ _) (N21_2.measurable_rep hr)]
  exact map_nf hr z c

theorem isProb_plaw (hp : p.good) : IsProbabilityMeasure (plaw p) := by
  have hr := N21_2.seed_r_pos hp
  have := (N22_1Fin.isWPField_wpField hr).1
  unfold plaw
  rw [N28_3.plane_background_law hp]
  exact (Measure.isProbabilityMeasure_map_iff (N21_2.measurable_rep hr).aemeasurable).2 inferInstance

theorem graph_entrance (hp : p.good) {F : WPField p.r → PlaneRay} (hF : PlaneVersion p F) :
    (wpField p.r).map (fun y => (F y, y)) = entrance p := by
  have hm : Measurable fun y : WPField p.r => (F y, y) := hF.1.prodMk measurable_id
  rw [← N24_5.Closed.map_snd_entrance hp, Measure.map_map hm measurable_snd]
  conv_rhs => rw [← Measure.map_id (μ := entrance p)]
  refine Measure.map_congr ?_
  filter_upwards [hF.2] with x hx
  show (F x.2, x.2) = x
  rw [hx]

/-- A property of entrance pairs holds for the ray read from the field seen from `z`. -/
theorem ae_read (hp : p.good) {F : WPField p.r → PlaneRay} (hF : PlaneVersion p F) (z : ℂ) (c : ℝ)
    {Q : PlanePair p → Prop} (hQ : ∀ᵐ y ∂entrance p, Q y) :
    ∀ᵐ h ∂plaw p, Q (F (nf p.r z c h), nf p.r z c h) := by
  rw [← graph_entrance hp hF] at hQ
  have h1 := ae_of_ae_map (hF.1.prodMk measurable_id).aemeasurable hQ
  rw [← law_nf hp z c] at h1
  exact ae_of_ae_map (measurable_nf _ _ _).aemeasurable h1

theorem exists_sample (hp : p.good) {F : WPField p.r → PlaneRay} (hF : PlaneVersion p F)
    (z : ℂ) (θ : ℝ) :
    ∃ S : PlaneField → Ray, Measurable S ∧
      RaySample (.plane p.r) p (plaw p) z θ id S ∧
      ∀ᵐ h ∂plaw p, ∀ j : ℤ, ((F (nf p.r z (θ * p.σ) h)).addIndex j).aligned p
        (moveField ⊤ z (θ * p.σ) h) → S h = ((F (nf p.r z (θ * p.σ) h)).addIndex j).sequence := by
  set c := θ * p.σ with hc
  have hr := N21_2.seed_r_pos hp
  let H := fun h : PlaneField => moveField (⊤ : Window) z c h
  let E := fun h : PlaneField => F (nf p.r z c h)
  have hH : Measurable H := measurable_moveField (maps_top z)
  have hE : Measurable E := hF.1.comp (measurable_nf _ _ _)
  have hcan := (N24_5.Closed.isEntrance hp).2.2.1
  have hgen : ∀ᵐ h ∂plaw p, (E h).generated ∧ Continuous (E h).X ∧
      ∃ i : ℤ, ((E h).addIndex i).aligned p (nf p.r z c h).rep := by
    have h1 : ∀ᵐ y ∂entrance p, y.1.generated ∧ Continuous y.1.X ∧
        ∃ i : ℤ, (y.1.addIndex i).aligned p y.2.rep := by
      have h2 := (N24_5.planeLaw_rayLaw hp).2.1
      rw [← N24_5.Closed.map_fst_entrance hp] at h2
      filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h2, ae_entrance_aligned hp]
        with y h3 h4 using ⟨h3.1, h3.2.1, h4⟩
    exact ae_read hp hF z c h1
  obtain ⟨S, hS, hs⟩ := N29_2.exists_measurable_alignedSequence hp E H hE hH
    (hgen.mono fun _ h => ⟨h.1, h.2.1⟩)
  refine ⟨S, hS, ⟨trivial, hS.aemeasurable, ?_⟩, hs⟩
  refine (ite_eq_left (show (Background.plane p.r).U = ⊤ from rfl)).mpr ⟨E, ⟨?_, ?_⟩, ?_⟩
  · exact (hE.prodMk (measurable_nf _ _ _)).aemeasurable
  · have h1 : (plaw p).map (fun h => (E h, nf p.r z c h)) =
        ((plaw p).map (nf p.r z c)).map (fun y => (F y, y)) := by
      have hg : Measurable fun y : WPField p.r => (F y, y) := hF.1.prodMk measurable_id
      rw [Measure.map_map hg (measurable_nf _ _ _)]; rfl
    exact h1.trans (by rw [law_nf hp, graph_entrance hp hF])
  · filter_upwards [hgen, hs] with h hg hs'
    obtain ⟨i, hi⟩ := hg.2.2
    set m := ⌊H h (unitTest ⊤) / p.r⌋
    have hrep : shift (nf p.r z c h).rep ((m : ℝ) * p.r) = H h := by
      change shift (reduceField p.r (H h)).rep ((m : ℝ) * p.r) = H h
      rw [N21_2.rep_reduce hr, N21_2.canon, N25_2Pin.shift_shift]
      have hm : ((-m : ℤ) : ℝ) * p.r + (m : ℝ) * p.r = 0 := by push_cast; ring
      rw [hm, N25_2Pin.shift_zero]
    have hf := (N24_5Ray.atTip_of_generated hg.1 0).1
    have hal := N29_1.aligned_add_int hf hi m
    rw [hrep] at hal
    exact ⟨i + m, hal, hs' _ hal⟩

/-- Every sample over a plane field is read from the field. -/
theorem sample_eq {F : WPField p.r → PlaneRay} (hF : PlaneVersion p F) {z : ℂ} {θ : ℝ}
    {S : PlaneField → Ray} (hS : ∀ᵐ h ∂plaw p, ∀ j : ℤ,
      ((F (nf p.r z (θ * p.σ) h)).addIndex j).aligned p (moveField ⊤ z (θ * p.σ) h) →
        S h = ((F (nf p.r z (θ * p.σ) h)).addIndex j).sequence)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {γ : Ω → Ray}
    (hh : HasLawOn P h (plaw p)) (hs : RaySample (.plane p.r) p P z θ h γ) :
    ∀ᵐ x ∂P, γ x = S (h x) := by
  obtain ⟨-, -, hs⟩ := hs
  simp only [show (Background.plane p.r).U = ⊤ from rfl, ite_true] at hs
  obtain ⟨e, he, hal⟩ := hs
  have h1 : ∀ᵐ x ∂P, F (nf p.r z (θ * p.σ) (h x)) = e x := by
    refine ae_of_ae_map (p := fun y : PlanePair p => F y.2 = y.1) he.1 ?_
    rw [he.2]; exact hF.2
  have h2 : ∀ᵐ x ∂P, ∀ j : ℤ,
      ((F (nf p.r z (θ * p.σ) (h x))).addIndex j).aligned p (moveField ⊤ z (θ * p.σ) (h x)) →
        S (h x) = ((F (nf p.r z (θ * p.σ) (h x))).addIndex j).sequence := by
    have := hS
    rw [← hh.2] at this
    exact ae_of_ae_map hh.1 this
  filter_upwards [h1, h2, hal] with x x1 x2 ⟨i, x3, x4⟩
  rw [← x1] at x3 x4
  rw [x4, x2 i x3]

end IGBlueprint.Lib.N28_4Fin
