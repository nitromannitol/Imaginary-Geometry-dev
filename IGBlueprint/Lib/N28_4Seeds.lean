import IGBlueprint.Lib.N28_4Stationary
import IGBlueprint.Lib.N28_4Graph
import IGBlueprint.Lib.N29_2AlignedSequence
import IGBlueprint.Lib.N29_1AlignmentOrbit
import IGBlueprint.Lib.N25_1LocalExits

/-! On the canonical field space of a plane background, every seed point has its own ray,
read measurably from the field, and every sample of the ray is that reading of its field. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N28_4

/-- The absolute lift of the plane field drawn with the background law. -/
theorem plane_law_eq {r : ℝ} (hr : 0 < r) :
    Gauge.planeLaw (.turns r) (⊤ : Window) = (wpField r).map ModField.rep := by
  show (wpField r).map (fun h => Gauge.localize (.turns r) ⊤ h.rep) = _
  congr 1
  funext h
  show (reduceField r (restrictField ⊤ h.rep)).rep = h.rep
  rw [N21_2.restrictField_self, (N21_2.rep_spec hr h).1]

/-- Every seed point has a ray which is read measurably from the field. -/
theorem exists_seed_ray {k : ℝ} (hk : flowing k) (z : ℂ) (θ : ℝ) :
    ∃ S : Fld ⊤ → Ray, Measurable S ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → Fld ⊤),
        HasLawOn P h (Gauge.planeLaw (.turns (Seed.flow k 0 0).r) (⊤ : Window)) →
        ∃ e : Ω → PlaneRay,
          (HasLawOn P (fun x => (e x, reduceField (Seed.flow k 0 0).r
              (moveField ⊤ z (θ * (Seed.flow k 0 0).σ) (h x)))) (entrance (Seed.flow k 0 0)) ∧
            ∀ᵐ x ∂P, ∃ i : ℤ, ((e x).addIndex i).aligned (Seed.flow k 0 0)
                (moveField ⊤ z (θ * (Seed.flow k 0 0).σ) (h x)) ∧
              S (h x) = ((e x).addIndex i).sequence) ∧
          ∀ X : Ω → Ray,
            (∃ e' : Ω → PlaneRay,
              HasLawOn P (fun x => (e' x, reduceField (Seed.flow k 0 0).r
                (moveField ⊤ z (θ * (Seed.flow k 0 0).σ) (h x)))) (entrance (Seed.flow k 0 0)) ∧
              ∀ᵐ x ∂P, ∃ i : ℤ, ((e' x).addIndex i).aligned (Seed.flow k 0 0)
                  (moveField ⊤ z (θ * (Seed.flow k 0 0).σ) (h x)) ∧
                X x = ((e' x).addIndex i).sequence) →
            ∀ᵐ x ∂P, X x = S (h x) := by
  set p := Seed.flow k 0 0 with hpdef
  set c := θ * p.σ with hc
  obtain ⟨hp, -, hrec, -⟩ := flow_graph hk
  rw [← hpdef] at hp hrec
  have hr : 0 < p.r := N21_2.seed_r_pos hp
  obtain ⟨-, F, hF, hFae⟩ := hrec
  haveI := N24_5.isProb_entrance hp
  set H : Fld ⊤ → Fld ⊤ := fun f => moveField ⊤ z c f with hHdef
  set G : Fld ⊤ → WPField p.r := fun f => reduceField p.r (H f) with hGdef
  have hHm : Measurable H :=
    N25_1.measurable_moveField (U := ⊤) (V := ⊤) z c (fun _ _ => trivial)
  have hGm : Measurable G := (N21_2.measurable_reduce p.r).comp hHm
  set μ := Gauge.planeLaw (.turns p.r) (⊤ : Window) with hμ
  have hμrep : μ = (wpField p.r).map ModField.rep := plane_law_eq hr
  have hrep := N21_2.measurable_rep hr
  -- the field read by the ray has the whole plane law
  have hGlaw : μ.map G = wpField p.r := by
    rw [hμrep, Measure.map_map hGm hrep]
    exact (move_preserving z c hr).map_eq
  set ev : Fld ⊤ → PlanePair p := fun f => (F (G f), G f) with hev
  have hevm : Measurable ev := (hF.comp hGm).prodMk hGm
  have hpm : Measurable (fun y : WPField p.r => (F y, y)) := hF.prodMk measurable_id
  have hevlaw : μ.map ev = entrance p := by
    have h1 : μ.map ev = (wpField p.r).map (fun y => (F y, y)) := by
      rw [← hGlaw, Measure.map_map hpm hGm]
      rfl
    rw [h1, ← N24_5.map_snd_entrance hp,
      Measure.map_map hpm measurable_snd]
    have h2 : (fun y : WPField p.r => (F y, y)) ∘ Prod.snd =ᵐ[entrance p] id := by
      filter_upwards [hFae] with x hx
      exact Prod.ext hx rfl
    rw [Measure.map_congr h2, Measure.map_id]
  have hgood : ∀ᵐ q ∂entrance p, q.1.generated ∧ Continuous q.1.X := by
    have h1 : ∀ᵐ e ∂p.rayLaw, e.generated ∧ Continuous e.X :=
      (N24_5.planeLaw_rayLaw hp).2.1.mono fun _ h => ⟨h.1, h.2.1⟩
    rw [← N24_5.map_fst_entrance hp] at h1
    exact ae_of_ae_map measurable_fst.aemeasurable h1
  have hgood' : ∀ᵐ f ∂μ, (ev f).1.generated ∧ Continuous (ev f).1.X :=
    ae_of_ae_map hevm.aemeasurable (hevlaw.symm ▸ hgood)
  have hal : ∀ᵐ f ∂μ, ∃ j : ℤ, ((ev f).1.addIndex j).aligned p (ev f).2.rep :=
    ae_of_ae_map hevm.aemeasurable (hevlaw.symm ▸ N28_3.ae_entrance_aligned hp)
  obtain ⟨S, hS, hSae⟩ := N29_2.exists_measurable_alignedSequence (P := μ) hp
    (fun f => (ev f).1) H (measurable_fst.comp hevm) hHm hgood'
  have hex : ∀ᵐ f ∂μ, ∃ j : ℤ, ((ev f).1.addIndex j).aligned p (H f) := by
    filter_upwards [hal, hgood'] with f ⟨j, hj⟩ hg
    set m : ℤ := -⌊H f (unitTest ⊤) / p.r⌋ with hm
    have hrepG : (G f).rep = shift (H f) ((m : ℝ) * p.r) := N21_2.rep_reduce hr (H f)
    have hj' : ((ev f).1.addIndex j).aligned p (shift (H f) ((m : ℝ) * p.r)) := hrepG ▸ hj
    have hf0 := (N24_5Ray.atTip_of_generated hg.1 0).1
    have h := N29_1.aligned_add_int hf0 hj' (-m)
    rw [N21_2.shift_shift] at h
    have h0 : (m : ℝ) * p.r + (((-m : ℤ)) : ℝ) * p.r = 0 := by push_cast; ring
    rw [h0, N21_2.shift_zero] at h
    exact ⟨j + -m, h⟩
  refine ⟨S, hS, ?_⟩
  intro Ω _ P h hh
  have hpull : ∀ {Q : Fld ⊤ → Prop}, (∀ᵐ f ∂μ, Q f) → ∀ᵐ x ∂P, Q (h x) := by
    intro Q hQ
    exact ae_of_ae_map hh.1 (hh.2.symm ▸ hQ)
  refine ⟨fun x => (ev (h x)).1, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · exact hevm.comp_aemeasurable hh.1
  · show P.map (ev ∘ h) = entrance p
    rw [← AEMeasurable.map_map_of_aemeasurable hevm.aemeasurable hh.1, hh.2, hevlaw]
  · filter_upwards [hpull hex, hpull hSae] with x ⟨j, hj⟩ hs
    exact ⟨j, hj, hs j hj⟩
  · rintro X ⟨e', he', hXe⟩
    have hFx : ∀ᵐ x ∂P, F (G (h x)) = e' x := by
      have h1 : ∀ᵐ q ∂entrance p, F q.2 = q.1 := hFae
      rw [← he'.2] at h1
      exact ae_of_ae_map he'.1 h1
    filter_upwards [hFx, hXe, hpull hSae] with x hx ⟨i, hi, hXx⟩ hs
    have he : (ev (h x)).1 = e' x := hx
    rw [hXx, ← he]
    exact (hs i (he.symm ▸ hi)).symm

end IGBlueprint.Lib.N28_4
