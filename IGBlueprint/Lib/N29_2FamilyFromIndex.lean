import IGBlueprint.Lib.N29_2FieldSequence

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory Set

namespace IGBlueprint.Lib.N29_2

open IGBlueprint

/-- An aligned representative on the entrance law suffices to construct measurable samples at
all angles. The arbitrary-angle height-class law and continuity are stated explicitly. -/
theorem exists_plane_samples_of_entrance_index {p : Seed} (hp : p.good) {F : WPField p.r → PlaneRay}
    (hF : PlaneVersion p F) (μ : Measure PlaneField)
    (hmod : ∀ θ : ℝ, μ.map (fun H => reduceField p.r (shift H (θ * p.σ))) = (entrance p).map Prod.snd)
    (hentrance : ∀ᵐ y ∂entrance p,
      y.1.generated ∧ Continuous y.1.X ∧ ∃ i : ℤ, (y.1.addIndex i).aligned p y.2.rep) :
    ∃ S : ℝ → PlaneField → Ray, (∀ θ, Measurable (S θ)) ∧
      ∀ θ, RaySample (.plane p.r) p μ 0 θ id (S θ) := by
  have sample (θ : ℝ) : ∃ S : PlaneField → Ray, Measurable S ∧ RaySample (.plane p.r) p μ 0 θ id S := by
    let H := fun h : PlaneField => shift h (θ * p.σ)
    let Y := fun h : PlaneField => reduceField p.r (H h)
    let E := fun h : PlaneField => F (Y h)
    have hH : Measurable H := N25_2.measurable_add_fld _
    have hY : Measurable Y := (N21_2.measurable_reduce p.r).comp hH
    have hE : Measurable E := hF.1.comp hY
    have hg : Measurable (fun q : WPField p.r => (F q, q)) := hF.1.prodMk measurable_id
    have hgraph : ((entrance p).map Prod.snd).map (fun q => (F q, q)) = entrance p := by
      rw [N24_5.map_snd_entrance hp]
      exact (N29_1.entrance_eq_map hp hF).symm
    have hJoint : HasLawOn μ (fun h => (E h, Y h)) (entrance p) := by
      refine ⟨(hE.prodMk hY).aemeasurable, ?_⟩
      rw [← hgraph, ← hmod θ]
      change μ.map (fun h => (E h, Y h)) = (μ.map Y).map (fun q => (F q, q))
      rw [Measure.map_map hg hY]
      rfl
    have hgen : ∀ᵐ h ∂μ, (E h).generated ∧ Continuous (E h).X ∧
        ∃ i : ℤ, ((E h).addIndex i).aligned p (Y h).rep := by
      refine ae_of_ae_map (p := fun y : PlanePair p =>
        y.1.generated ∧ Continuous y.1.X ∧ ∃ i : ℤ, (y.1.addIndex i).aligned p y.2.rep) hJoint.1 ?_
      rwa [hJoint.2]
    obtain ⟨S, hS, hs⟩ := exists_measurable_alignedSequence hp E H hE hH
      (hgen.mono fun _ h => ⟨h.1, h.2.1⟩)
    refine ⟨S, hS, ?_⟩
    refine ⟨by simp [Background.plane, points], hS.aemeasurable, ?_⟩
    simp only [show (Background.plane p.r).U = ⊤ from rfl, ite_true, id_eq,
      N29_1.moveField_plane_zero]
    refine ⟨E, ?_, ?_⟩
    · change HasLawOn μ (fun x : PlaneField => (E x, reduceField p.r (moveField ⊤ 0 (θ * p.σ) x))) (entrance p)
      simp_rw [N29_1.moveField_plane_zero]
      exact hJoint
    filter_upwards [hgen, hs] with h hgen' hs'
    obtain ⟨i, hi⟩ := hgen'.2.2
    let m := ⌊H h (unitTest ⊤) / p.r⌋
    have hrep : shift (Y h).rep ((m : ℝ) * p.r) = H h := by
      change shift (reduceField p.r (H h)).rep ((m : ℝ) * p.r) = H h
      rw [N21_2.rep_reduce (N21_2.seed_r_pos hp), N21_2.canon, N25_2Pin.shift_shift]
      have hm : ((-m : ℤ) : ℝ) * p.r + (m : ℝ) * p.r = 0 := by push_cast; ring
      rw [hm, N25_2Pin.shift_zero]
    have hf := (N24_5Ray.atTip_of_generated hgen'.1 0).1
    have hal := N29_1.aligned_add_int hf hi m
    rw [hrep] at hal
    refine ⟨i + m, ?_, hs' _ hal⟩
    change ((E h).addIndex (i + m)).aligned p (moveField ⊤ 0 (θ * p.σ) h)
    rw [N29_1.moveField_plane_zero]
    exact hal
  choose S hm hs using sample
  exact ⟨S, hm, hs⟩

end IGBlueprint.Lib.N29_2
