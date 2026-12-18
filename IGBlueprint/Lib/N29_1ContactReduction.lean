import IGBlueprint.Lib.N29_1AllContacts
import IGBlueprint.Lib.N29_1RadialInterior
import IGBlueprint.Lib.N29_1ShareAssembly

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N29_1

open IGBlueprint

/-- The touching regime follows from the earlier return-contact rule, and in the
boundary-avoiding regime every projected visit is fresh. -/
theorem ae_localRule_all_contacts {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {p : Seed}
    {θ : Fin 2 → ℝ} {h : Ω → PlaneField} {γ : Ω → Fin 2 → Ray}
    (hp : p.good) (hq : p.q < 4) (hg : RayFamily (.plane p.r) p P (fun _ => 0) θ h γ) :
    ∀ᵐ x ∂P, ∀ i j : ℤ, ∀ s t : ℝ,
      (Passage.logLine ⊤ (γ x 0) p (θ 0) i).pos s = (Passage.logLine ⊤ (γ x 1) p (θ 1) j).pos t →
      ∃ (O : Window) (F : Fld O), LocalRule p.q (fun _ => univ) F
        ((Passage.logLine ⊤ (γ x 0) p (θ 0) i).project 0)
        ((Passage.logLine ⊤ (γ x 1) p (θ 1) j).project 0) s t := by
  by_cases hρ : p.ρ < avoid p.q
  · exact ae_localRule_of_return_node hp hq hρ hg
  · exact ae_localRule_of_injective_tips hp hq hg (ae_injective_rayLaw_of_avoid hp hq (le_of_not_gt hρ))

/-- Absence of any shared projected piece precludes running along either lift.
For the reverse direction the continuous inverse correspondence of log times
covers a nondegenerate interval of the first lift. -/
theorem no_runAlong_reverse_of_no_sharedAny {a b : Passage} {z : ℂ}
    (ha : ProperLine a.pos) (hb : ProperLine b.pos) (hIa : a.I = univ) (hIb : b.I = univ)
    (h : ¬ (a.project z).sharedAny (b.project z)) {s t : ℝ} (hst : s < t) :
    ¬ b.pos '' Icc s t ⊆ range a.pos := by
  intro hsub
  let R := Function.invFun a.pos ∘ b.pos
  have hR (u : ℝ) (hu : u ∈ Icc s t) : a.pos (R u) = b.pos u :=
    Function.invFun_eq (hsub (mem_image_of_mem _ hu))
  have hc : ContinuousOn R (Icc s t) :=
    (continuousOn_time ha).comp hb.cont.continuousOn (fun u hu => hsub (mem_image_of_mem _ hu))
  have hne : R s ≠ R t := by
    intro he
    exact hst.ne (hb.inj (by rw [← hR s ⟨le_rfl,hst.le⟩, ← hR t ⟨hst.le,le_rfl⟩, he]))
  have hcover : Icc (min (R s) (R t)) (max (R s) (R t)) ⊆ R '' Icc s t := by
    rcases le_total (R s) (R t) with h | h
    · simpa [min_eq_left h, max_eq_right h] using intermediate_value_Icc hst.le hc
    · simpa [min_eq_right h, max_eq_left h] using intermediate_value_Icc' hst.le hc
  apply h (sharedAny_of_closed_arc ha hb hIa hIb (min_lt_max.mpr hne) ?_)
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨v, hv, rfl⟩ := hcover hu
  exact ⟨v, (hR v hv).symm⟩

/-- The projected piece assertion is unchanged by choosing any two decks. -/
theorem sharedAny_project_decks {p : Seed} {θ φ : ℝ} {γ δ : Ray} (i j : ℤ) :
    ((Passage.logLine ⊤ γ p θ i).project 0).sharedAny ((Passage.logLine ⊤ δ p φ j).project 0) ↔
      ((Passage.logLine ⊤ γ p θ 0).project 0).sharedAny ((Passage.logLine ⊤ δ p φ 0).project 0) := by
  unfold Passage.sharedAny Passage.piece
  rw [project_logLine_pos ⊤ γ p θ i, project_logLine_pos ⊤ δ p φ j]
  rfl

/-- Under the field-determination and entrance-invariance inputs the actual
conic-angle samples share no pieces and never run along one another's lifts. -/
theorem ae_no_shared_and_no_runAlong {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {p : Seed}
    {θ : Fin 2 → ℝ} {h : Ω → PlaneField} {γ : Ω → Fin 2 → Ray}
    (hp : p.good) (hq : p.q < 4) (hg : RayFamily (.plane p.r) p P (fun _ => 0) θ h γ)
    {F : WPField p.r → PlaneRay} (hF : PlaneVersion p F)
    (hInv : HasLawOn (entrance p) (dyadicJoint p) (entrance p))
    (ha : 0 ≤ θ 0) (hb : θ 0 < θ 1) (hc : θ 1 < p.r/p.σ) :
    ∀ᵐ x ∂P,
      (¬ ((Passage.logLine ⊤ (γ x 0) p (θ 0) 0).project 0).sharedAny ((Passage.logLine ⊤ (γ x 1) p (θ 1) 0).project 0)) ∧
      ∀ i j : ℤ, ∀ s t : ℝ, s < t →
        ¬ (Passage.logLine ⊤ (γ x 1) p (θ 1) j).pos '' Icc s t ⊆
          range (Passage.logLine ⊤ (γ x 0) p (θ 0) i).pos := by
  have hσ : 0 < p.σ := by
    have hs := Real.sqrt_pos.2 hp.1
    have hsq := Real.sq_sqrt hp.1.le
    change 0 < 2 / Real.sqrt p.q - Real.sqrt p.q / 2
    rw [sub_pos]
    apply (lt_div_iff₀ hs).2
    nlinarith
  have hd : 0 < (θ 1 - θ 0)*p.σ := mul_pos (sub_pos.2 hb) hσ
  have hdr : (θ 1 - θ 0)*p.σ < p.r :=
    (lt_div_iff₀ hσ).1 ((sub_le_self _ ha).trans_lt hc)
  have hRule := ae_localRule_all_contacts hp hq hg
  filter_upwards [ae_no_sharedAny_of_all_contacts hp hq hg hF hInv hd hdr hRule,
    ae_isLine' hp hq hg] with x hno hline
  refine ⟨hno, fun i j s t hst => ?_⟩
  have hno' := fun h => hno ((sharedAny_project_decks i j).1 h)
  exact no_runAlong_reverse_of_no_sharedAny
    (properLine_of_isLine (hline 0 (θ 0) i)) (properLine_of_isLine (hline 1 (θ 1) j))
    (hline 0 (θ 0) i).1 (hline 1 (θ 1) j).1 hno' hst

end IGBlueprint.Lib.N29_1
