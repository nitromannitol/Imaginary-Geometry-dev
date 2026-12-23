import IGBlueprint.Lib.N62_6FinQEEvt

/-!
# Node 62.6, east: the map of the frame, for a record

The map `eastF` of the frame at the eastern corner: values, monotonicity, the places `eaXi` of the rational points behind the landing point, injectivity on closed
half-disks which contain the corner.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N62_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Slit dropped)
open IGBlueprint.Lib.N62_2Fin (Hyd)
open IGBlueprint.Lib.N59_2Fin (hf ext)

variable {k θ : ℝ} {d : Steps} {z : ℂ} {G : Set HField} {ρ : HField → Rec} {p : Side → Rec → ℝ} {x : Rec → ℝ} {t : ℚ → Rec → ℝ} {Z : HField → HField}
  {Φ : Curve × ℂ → ℂ} {h : HField}

/-- The slit of a record. -/
theorem rec_slit (hR : Read k θ d z G ρ p x t Z) (hh : h ∈ G) : ∃ e : Side → ℝ, e .right = p .right (ρ h) ∧ e .left = p .left (ρ h) ∧ Slit (ρ h).1 z (x (ρ h)) e (⟨k,θ,d,z,h⟩ : Arrival).seam := by
  have S : Slit (⟨k,θ,d,z,h⟩ : Arrival).stem z (⟨k,θ,d,z,h⟩ : Arrival).x (⟨k,θ,d,z,h⟩ : Arrival).port (⟨k,θ,d,z,h⟩ : Arrival).seam := (hR.known h hh).slit
  have hst : (⟨k,θ,d,z,h⟩ : Arrival).stem = (ρ h).1 := congrArg Prod.fst (hR.record h hh)
  rw [hst, hR.land h hh] at S
  exact ⟨_, hR.port h hh .right, hR.port h hh .left, S⟩

theorem place_pt (hR : Read k θ d z G ρ p x t Z) (hh : h ∈ G) {w : ℂ} (hw : 0 ≤ w.im) :
    (⟨k,θ,d,z,h⟩ : Arrival).place .right (pt w) = pt (eastF p (ρ h) w) := by
  have hH : Hyd (⟨k,θ,d,z,h⟩ : Arrival).z (⟨k,θ,d,z,h⟩ : Arrival).ray (⟨k,θ,d,z,h⟩ : Arrival).stem _ _ _ := hR.hyd h hh
  have hst : (⟨k,θ,d,z,h⟩ : Arrival).stem = (ρ h).1 := congrArg Prod.fst (hR.record h hh)
  have hc : (⟨k,θ,d,z,h⟩ : Arrival).port .right = p .right (ρ h) := hR.port h hh .right
  show (⟨k,θ,d,z,h⟩ : Arrival).stem.hydroChart (pt (w + ((⟨k,θ,d,z,h⟩ : Arrival).port .right : ℂ))) = _
  rw [N59_2Fin.hydroChart_pt hH.at1 (by rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hw), hst, hc]; rfl

theorem eastF_cont (hR : Read k θ d z G ρ p x t Z) (hh : h ∈ G) : ContinuousOn (eastF p (ρ h)) {w | 0 ≤ w.im} := by
  obtain ⟨e, -, -, S⟩ := rec_slit hR hh
  refine S.cont.comp (by fun_prop) fun w hw => ?_
  show 0 ≤ (w + (p .right (ρ h) : ℂ)).im
  rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hw

theorem eastF_real (p : Side → Rec → ℝ) (r : Rec) (y : ℝ) : eastF p r y = hf r.1 ((y + p .right r : ℝ) : ℂ) := by
  show hf r.1 ((y:ℂ) + (p .right r : ℂ)) = _
  push_cast; rfl

theorem eastF_mono (hR : Read k θ d z G ρ p x t Z) (hh : h ∈ G) : StrictMonoOn (fun y : ℝ => (eastF p (ρ h) y).re) (Ici 0) := by
  obtain ⟨e, he, -, S⟩ := rec_slit hR hh
  have hm := (slit_mono S).2
  rw [he] at hm
  intro y hy y' hy' hlt
  show (eastF p (ρ h) y).re < (eastF p (ρ h) y').re
  rw [eastF_real, eastF_real]
  have h1 : (0:ℝ) ≤ y := hy
  have h2 : (0:ℝ) ≤ y' := hy'
  exact hm (show p .right (ρ h) ≤ _ by linarith) (show p .right (ρ h) ≤ _ by linarith) (by linarith)

theorem eastF_zero (hR : Read k θ d z G ρ p x t Z) (hh : h ∈ G) : eastF p (ρ h) 0 = (x (ρ h) : ℂ) := by
  obtain ⟨e, he, -, S⟩ := rec_slit hR hh
  have h1 := (S.corner (p .right (ρ h))).2 (.inr he.symm)
  rw [S.f_real] at h1
  have h2 := eastF_real p (ρ h) 0
  rw [zero_add, Complex.ofReal_zero] at h2
  rw [h2]; exact OnePoint.coe_injective h1

theorem eastF_im (hR : Read k θ d z G ρ p x t Z) (hh : h ∈ G) {y : ℝ} (hy : 0 < y) : (eastF p (ρ h) y).im = 0 := by
  obtain ⟨e, he, -, S⟩ := rec_slit hR hh
  have h1 := congrArg Complex.im (S.out_real (v := y + p .right (ρ h)) fun h1 => absurd h1.2 (not_le.2 (by rw [he]; linarith))).2
  rw [Complex.ofReal_im] at h1
  rw [eastF_real]; exact h1

/-- **The place of a rational point.** -/
theorem eaXi_spec (hR : Read k θ d z G ρ p x t Z) (hh : h ∈ G) {v' : ℚ} (hv : x (ρ h) < v') :
    0 < eaXi p t v' (ρ h) ∧ (eastF p (ρ h) (eaXi p t v' (ρ h))).re = v' := by
  obtain ⟨e, he, he', S⟩ := rec_slit hR hh
  obtain ⟨u, hu, h1⟩ := S.outR.surjOn (show (v':ℝ) ∈ Ioi (x (ρ h)) from hv)
  have hu' : p .right (ρ h) < u := by rw [← he]; exact hu
  have h2 : (hf (ρ h).1 u).re = v' := by
    have h3 : (value ((ρ h).1.hydroChart (realPt u))).re = v' := h1
    rwa [S.f_real] at h3
  have h3 := hR.rat h hh v' u (fun h4 => absurd h4.2 (not_le.2 hu')) h2
  unfold eaXi
  rw [← h3]
  refine ⟨by linarith, ?_⟩
  rw [eastF_real, sub_add_cancel]; exact h2

theorem eaXi_mem (hR : Read k θ d z G ρ p x t Z) (hh : h ∈ G) {y : ℝ} (hy : 0 < y) {v' : ℚ} (hv : (v':ℝ) = (eastF p (ρ h) y).re) : y = eaXi p t v' (ρ h) := by
  have h1 := hR.rat h hh v' (y + p .right (ρ h)) (fun h4 => absurd h4.2 (not_le.2 (by linarith))) (by rw [← eastF_real]; exact hv.symm)
  unfold eaXi
  rw [← h1]; ring

theorem eaXi_small (hR : Read k θ d z G ρ p x t Z) (hh : h ∈ G) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ v' : ℚ, x (ρ h) < v' → (v':ℝ) < x (ρ h) + δ → eaXi p t v' (ρ h) < η := by
  have hm := eastF_mono hR hh
  have h1 : x (ρ h) < (eastF p (ρ h) η).re := by
    have := hm (Set.mem_Ici.2 (le_refl (0:ℝ))) hη.le hη
    simp only [Complex.ofReal_zero] at this
    rwa [eastF_zero hR hh, Complex.ofReal_re] at this
  refine ⟨_, sub_pos.2 h1, fun v' h2 h3 => ?_⟩
  obtain ⟨h4, h5⟩ := eaXi_spec hR hh h2
  refine (hm.lt_iff_lt h4.le hη.le).1 ?_
  show (eastF p (ρ h) (eaXi p t v' (ρ h))).re < _
  rw [h5]; linarith

/-- **The half-disk goes into the ball.** -/
theorem eaM_maps (hR : Read k θ d z G ρ p x t Z) (hh : h ∈ G) (hΦ : ∀ (A : Curve) (z : ℂ) (x p : ℝ) (e : Side → ℝ), Slit A z x e p → ∀ w : ℂ, 0 ≤ w.im → Φ (A, w) = hf A w)
    {R' m q : ℝ} (hM : ρ h ∈ eaM Φ p R' m q) : MapsTo (eastF p (ρ h)) ({w | 0 ≤ w.im} ∩ ball 0 R') (closedBall (m:ℂ) q) := by
  obtain ⟨e, -, -, S⟩ := rec_slit hR hh
  let D : Set ℂ := range fun a : ℚ × ℚ => (⟨a.1, a.2⟩ : ℂ)
  have hD : Dense D := by
    have h1 : DenseRange (Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)) := (Rat.denseRange_cast (𝕜 := ℝ)).prodMap (Rat.denseRange_cast (𝕜 := ℝ))
    exact Complex.equivRealProdCLM.symm.surjective.denseRange.comp h1 Complex.equivRealProdCLM.symm.continuous
  have hop : IsOpen (H ∩ ball (0:ℂ) R') := (isOpen_lt continuous_const Complex.continuous_im).inter isOpen_ball
  have h1 : MapsTo (eastF p (ρ h)) ((H ∩ ball (0:ℂ) R') ∩ D) (closedBall (m:ℂ) q) := by
    rintro _ ⟨⟨h2, h3⟩, ⟨a, b⟩, rfl⟩
    have h4 := hM a b h2 (mem_ball_zero_iff.1 h3)
    rwa [hΦ _ _ _ _ _ S _ (by rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact le_of_lt h2)] at h4
  intro w hw
  have hcl : w ∈ closure ((H ∩ ball (0:ℂ) R') ∩ D) := by
    refine closure_minimal (hD.open_subset_closure_inter hop) isClosed_closure ?_
    have h5 : w ∈ closure {w : ℂ | 0 < w.im} := by rw [Complex.closure_setOfPred_lt_im]; exact hw.1
    have h6 := isOpen_ball.inter_closure (s := ball (0:ℂ) R') (t := {w : ℂ | 0 < w.im}) ⟨hw.2, h5⟩
    rwa [inter_comm] at h6
  have hc : ContinuousWithinAt (eastF p (ρ h)) ((H ∩ ball (0:ℂ) R') ∩ D) w :=
    (eastF_cont hR hh w hw.1).mono fun y hy => le_of_lt (show 0 < y.im from hy.1.1)
  exact isClosed_closedBall.closure_subset (hc.mem_closure hcl h1)

/-- **The place map near the corner**, with the corner. -/
theorem place_disk (hR : Read k θ d z G ρ p x t Z) (hh : h ∈ G) {r : ℝ} (hr : r < p .right (ρ h) - (ρ h).2.2) :
    ContinuousOn ((⟨k,θ,d,z,h⟩ : Arrival).place .right) (pt '' hdat 0 r) ∧ InjOn ((⟨k,θ,d,z,h⟩ : Arrival).place .right) (pt '' hdat 0 r) ∧
      pole ∉ (⟨k,θ,d,z,h⟩ : Arrival).place .right '' (pt '' hdat 0 r) := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 : ContinuousOn (fun s => pt (eastF p (ρ h) (value s))) (pt '' hdat 0 r) := by
      refine OnePoint.continuous_coe.comp_continuousOn ((eastF_cont hR hh).comp ?_ ?_)
      · rintro _ ⟨w, hw, rfl⟩; exact (N4_5.continuousAt_value (OnePoint.coe_ne_infty _)).continuousWithinAt
      · rintro _ ⟨w, hw, rfl⟩; exact hw.1
    refine h1.congr ?_
    rintro _ ⟨w, hw, rfl⟩; exact place_pt hR hh hw.1
  · have S : Slit (⟨k,θ,d,z,h⟩ : Arrival).stem z (⟨k,θ,d,z,h⟩ : Arrival).x (⟨k,θ,d,z,h⟩ : Arrival).port (⟨k,θ,d,z,h⟩ : Arrival).seam := (hR.known h hh).slit
    have hse : (⟨k,θ,d,z,h⟩ : Arrival).seam = (ρ h).2.2 := congrArg (fun r : Rec => r.2.2) (hR.record h hh)
    have hc : (⟨k,θ,d,z,h⟩ : Arrival).port .right = p .right (ρ h) := hR.port h hh .right
    rw [← hse, ← hc] at hr
    have hi := (N62_7Fin.geomStep _ _ _ _ _ S).2.2 .left .left
    set c := (⟨k,θ,d,z,h⟩ : Arrival).port .right with hcd
    have key : ∀ w ∈ hdat 0 r, pt (w + (c:ℂ)) ∈ closure half \ realPt '' dropped (⟨k,θ,d,z,h⟩ : Arrival).seam ((⟨k,θ,d,z,h⟩ : Arrival).port .left) ((⟨k,θ,d,z,h⟩ : Arrival).port .left) := by
      intro w hw
      refine ⟨N10_8Fin.mem_closed.2 (by rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hw.1), ?_⟩
      rintro ⟨u, hu, h2⟩
      have h3 : (u:ℂ) = w + (c:ℂ) := OnePoint.coe_injective h2
      have h4 : u = w.re + c := by have := congrArg Complex.re h3; simpa using this
      have h5 : ‖w‖ ≤ r := by have := hw.2; rwa [Complex.ofReal_zero, sub_zero] at this
      have h6 := (abs_le.1 (w.abs_re_le_norm.trans h5)).1
      have h7 : (⟨k,θ,d,z,h⟩ : Arrival).seam < u := by linarith
      rcases hu with ⟨h8, -⟩ | h8
      · rw [uIcc_of_ge S.mid.1.le] at h8; exact absurd h8.2 (not_le.2 h7)
      · rw [show u = _ from h8] at h7; exact absurd h7 (not_lt.2 S.mid.1.le)
    rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩ e
    have h2 := hi (key w hw) (key w' hw') e
    exact congrArg pt (add_right_cancel (OnePoint.coe_injective h2))
  · rintro ⟨_, ⟨w, hw, rfl⟩, e⟩
    rw [place_pt hR hh hw.1] at e; exact OnePoint.coe_ne_infty _ e

end IGBlueprint.Lib.N62_6Fin
