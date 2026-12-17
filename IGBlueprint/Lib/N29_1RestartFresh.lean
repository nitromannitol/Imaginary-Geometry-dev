import IGBlueprint.Lib.N29_1FirstVisit
import IGBlueprint.Lib.N29_1Fresh

set_option autoImplicit false
noncomputable section

open Filter Set Topology MeasureTheory
open scoped NNReal

namespace IGBlueprint.Lib.N29_1

open IGBlueprint

/-- Interior radial continuations from all rational cuts force the projected whole-plane
trace to be injective: a later return would lie in the past hull of an intermediate cut. -/
theorem injective_tip_of_interior_restarts {e : PlaneRay} (he : e.generated)
    (hinterior : ∀ q : ℚ, ∀ t : ℝ≥0, 0 < t → (e.inward (q : ℝ)).tip t ∈ D) : Function.Injective e.η := by
  have hsep : ∀ {s t : ℝ}, s < t → e.η s ≠ e.η t := by
    intro s t hst heq
    obtain ⟨q, hsq, hqt⟩ := exists_rat_btwn hst
    let τ : ℝ≥0 := ⟨t-q, sub_nonneg.2 hqt.le⟩
    have hτ : 0 < τ := sub_pos.2 hqt
    have ht : (q : ℝ) + (τ : ℝ) = t := by
      change (q : ℝ) + (t - (q : ℝ)) = t
      ring
    have hstep := ((he t).2.2.2 (q : ℝ) hqt.le).2.2.2 τ ht.le
    have hmem := N24_5Ray.mem_of_mem_D (N24_5Ray.atTip_of_generated he (q : ℝ)).1 (hinterior q τ hτ)
    have htip : e.inv (q : ℝ) (pt ((e.inward (q : ℝ)).tip τ)) = pt (e.η t) := by
      have h := hstep.2.1
      rwa [ht] at h
    rw [htip, ← heq] at hmem
    have htrace : e.η s ∈ e.trace (q : ℝ) := mem_insert_of_mem _ ⟨s, hsq.le, rfl⟩
    exact (connectedComponentIn_subset _ _ hmem) ⟨e.η s, htrace, rfl⟩
  intro s t heq
  rcases lt_trichotomy s t with h | h | h
  · exact (hsep h heq).elim
  · exact h
  · exact (hsep h heq.symm).elim

/-- In the injective-projection regime every sampled projected log passage has fresh visits,
so the fresh common-field rule applies throughout. -/
theorem ae_projected_fresh_of_injective_tips {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {p : Seed}
    {θ : Fin 2 → ℝ} {h : Ω → PlaneField} {γ : Ω → Fin 2 → Ray} (hp : p.good) (hk : p.q < 4)
    (hg : RayFamily (.plane p.r) p P (fun _ => 0) θ h γ)
    (hinj : ∀ᵐ e ∂p.rayLaw, Function.Injective e.η) :
    ∀ᵐ ω ∂P, ∀ (k : Fin 2) (i : ℤ) (s : ℝ),
      ((Passage.logLine ⊤ (γ ω k) p (θ k) i).project 0).fresh s := by
  have hQ : ∀ᵐ e ∂p.rayLaw, LogProps e ∧ Function.Injective e.η := (ae_logProps hp hk).and hinj
  filter_upwards [ae_sample_shift hp hg hQ, ae_isLine' hp hk hg] with ω hS hL
  intro k i s
  obtain ⟨e, ⟨he, hi⟩, j, hγ⟩ := hS k
  let a := Passage.logLine ⊤ (γ ω k) p (θ k) i
  have hLa : IsLine a := hL k (θ k) i
  have hpos : (a.project 0).pos = e.η := by
    funext t
    change Complex.exp (a.pos t) + 0 = e.η t
    rw [add_zero]
    change Complex.exp ((Passage.logLine ⊤ (γ ω k) p (θ k) i).pos t) = _
    rw [hγ, exp_logLine he j i p (θ k) t, atPoint_sequence he.toTipProps j t]
  have hI : (a.project 0).I = univ := hLa.1
  have hlocal : (a.project 0).localArc s :=
    project_localArc_of_logSecants hLa.1 (properLine_of_isLine hLa) rfl 0 s
  have hc : Continuous (a.project 0).pos := hpos.symm ▸ he.cont
  have hzero : Tendsto (a.project 0).pos atBot (𝓝 0) := hpos.symm ▸ he.zero
  have hne : (a.project 0).pos s ≠ 0 := by rw [hpos]; exact he.ne s
  apply (fresh_iff_first_visit hI hc hzero hne hlocal).2
  intro t ht
  rw [hpos]
  exact fun h => ht.ne (hi h)

/-- The all-contact common-field rule in the injective-projection regime follows from the
fresh rule and the preceding freshness lemma. -/
theorem ae_localRule_of_injective_tips {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {p : Seed}
    {θ : Fin 2 → ℝ} {h : Ω → PlaneField} {γ : Ω → Fin 2 → Ray} (hp : p.good) (hk : p.q < 4)
    (hg : RayFamily (.plane p.r) p P (fun _ => 0) θ h γ)
    (hinj : ∀ᵐ e ∂p.rayLaw, Function.Injective e.η) :
    ∀ᵐ x ∂P, ∀ i j : ℤ, ∀ s t : ℝ,
      (Passage.logLine ⊤ (γ x 0) p (θ 0) i).pos s = (Passage.logLine ⊤ (γ x 1) p (θ 1) j).pos t →
      ∃ (O : Window) (F : Fld O), LocalRule p.q (fun _ => univ) F
        ((Passage.logLine ⊤ (γ x 0) p (θ 0) i).project 0)
        ((Passage.logLine ⊤ (γ x 1) p (θ 1) j).project 0) s t := by
  filter_upwards [ae_projected_fresh_of_injective_tips hp hk hg hinj, ae_localRule hp hk hg] with x hf hr
  intro i j s t he
  exact hr i j s t he (hf 0 i s) (hf 1 j t)

end IGBlueprint.Lib.N29_1
