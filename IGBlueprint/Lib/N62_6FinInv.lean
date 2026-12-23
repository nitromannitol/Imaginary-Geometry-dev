import IGBlueprint.Lib.N62_6FinExt

/-!
# Node 62.6: the places of real points on the western bank

`exists_inv`: for a record `r` and a real number `y` left of the landing point, the place `T (r, y)` which the hydrodynamic map of the stem carries to `y`; it is
measurable in both.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N62_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Slit)
open IGBlueprint.Lib.N59_2Fin (hf ext)

variable {k θ : ℝ} {d : Steps} {z : ℂ} {G : Set HField} {ρ : HField → Rec} {p : Side → Rec → ℝ} {x : Rec → ℝ} {t : ℚ → Rec → ℝ} {Z : HField → HField}
  {Φ : Curve × ℂ → ℂ}

theorem exists_inv (hR : Read k θ d z G ρ p x t Z) (hΦm : Measurable Φ)
    (hΦ : ∀ (A : Curve) (z : ℂ) (x p : ℝ) (e : Side → ℝ), Slit A z x e p → ∀ w : ℂ, 0 ≤ w.im → Φ (A, w) = hf A w) :
    ∃ T : Rec × ℝ → ℝ, Measurable T ∧ ∀ h ∈ G, (∀ y < x (ρ h), T (ρ h, y) < p .left (ρ h) ∧ hf (ρ h).1 (T (ρ h, y)) = y) ∧
      ∀ u < p .left (ρ h), (hf (ρ h).1 u).re < x (ρ h) ∧ T (ρ h, (hf (ρ h).1 u).re) = u := by
  let A : ℚ → Set (Rec × ℝ) := fun s => {q | (s:ℝ) < p .left q.1 ∧ (Φ (q.1.1, ((s:ℝ):ℂ))).re < q.2}
  have hA : ∀ s, MeasurableSet (A s) := fun s => by
    refine (measurableSet_lt measurable_const ((hR.mp .left).comp measurable_fst)).inter (measurableSet_lt ?_ measurable_snd)
    exact Complex.measurable_re.comp (hΦm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_const))
  classical
  let T' : Rec × ℝ → EReal := fun q => ⨆ s : ℚ, if q ∈ A s then ((s:ℝ) : EReal) else ⊥
  have hT' : Measurable T' := Measurable.iSup fun s => Measurable.ite (hA s) measurable_const measurable_const
  have key : ∀ h ∈ G, ∀ u < p .left (ρ h), (hf (ρ h).1 u).re < x (ρ h) ∧ (T' (ρ h, (hf (ρ h).1 u).re)).toReal = u := fun h hh u hu => by
    set a : Arrival := ⟨k,θ,d,z,h⟩ with ha
    have S : Slit a.stem z a.x a.port a.seam := (hR.known h hh).slit
    have hst : a.stem = (ρ h).1 := congrArg Prod.fst (hR.record h hh)
    have hc : a.port .left = p .left (ρ h) := hR.port h hh .left
    rw [hst] at S
    have hm := (slit_mono S).1
    rw [hc] at hm
    refine ⟨?_, ?_⟩
    · rw [← hR.land h hh]
      exact S.re_out.1 (show u < a.port .left by rw [hc]; exact hu)
    have e : T' (ρ h, (hf (ρ h).1 u).re) = (u : EReal) := by
      have hiff : ∀ s : ℚ, (ρ h, (hf (ρ h).1 u).re) ∈ A s ↔ (s:ℝ) < u := fun s => by
        show (s:ℝ) < p .left (ρ h) ∧ (Φ ((ρ h).1, ((s:ℝ):ℂ))).re < _ ↔ _
        rw [hΦ _ _ _ _ _ S _ (Complex.ofReal_im _).ge]
        exact ⟨fun h1 => (hm.lt_iff_lt h1.1.le hu.le).1 h1.2, fun h1 => ⟨h1.trans hu, hm (h1.trans hu).le hu.le h1⟩⟩
      refine le_antisymm (iSup_le fun s => ?_) (le_of_forall_lt fun c hcu => ?_)
      · split_ifs with h1
        · exact EReal.coe_le_coe_iff.2 ((hiff s).1 h1).le
        · exact bot_le
      · obtain ⟨s, h1, h2⟩ := EReal.lt_iff_exists_rat_btwn.1 hcu
        have h3 : (s:ℝ) < u := EReal.coe_lt_coe_iff.1 h2
        refine lt_of_lt_of_le h1 (le_iSup_of_le s ?_)
        rw [ite_eq_left ((hiff s).2 h3)]
    rw [e, EReal.toReal_coe]
  refine ⟨fun q => (T' q).toReal, measurable_ereal_toReal.comp hT', fun h hh => ⟨fun y hy => ?_, key h hh⟩⟩
  set a : Arrival := ⟨k,θ,d,z,h⟩ with ha
  have S : Slit a.stem z a.x a.port a.seam := (hR.known h hh).slit
  have hst : a.stem = (ρ h).1 := congrArg Prod.fst (hR.record h hh)
  have hc : a.port .left = p .left (ρ h) := hR.port h hh .left
  rw [hst] at S
  obtain ⟨u, hu, hy'⟩ := S.outL.surjOn (show y < a.x by rw [hR.land h hh]; exact hy)
  have hu' : u < p .left (ρ h) := by rw [← hc]; exact hu
  have e1 : (ρ h).1.hydroChart (realPt u) = pt (hf (ρ h).1 u) := S.f_real u
  have e2 : (hf (ρ h).1 u).re = y := by
    have h1 : (value ((ρ h).1.hydroChart (realPt u))).re = y := hy'
    rwa [e1] at h1
  have e3 := (key h hh u hu').2
  rw [e2] at e3
  show (T' (ρ h, y)).toReal < _ ∧ hf (ρ h).1 ((T' (ρ h, y)).toReal : ℝ) = _
  rw [e3]
  refine ⟨hu', Complex.ext (by rw [e2, Complex.ofReal_re]) ?_⟩
  rw [Complex.ofReal_im]
  have h1 := congrArg Complex.im (S.out_real (v := u) fun h1 => absurd h1.1 (not_le.2 hu)).2
  rwa [Complex.ofReal_im] at h1

end IGBlueprint.Lib.N62_6Fin
