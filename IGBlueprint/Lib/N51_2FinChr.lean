import IGBlueprint.Lib.N51_2FinChl
import IGBlueprint.Lib.N8_2FinCap
import IGBlueprint.Lib.N6_3Iso

/-!
# Node 51.2: the exit after the first visit of the right part of a gap

`chart_right` is the mirror image of `chart_left`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal ComplexConjugate

namespace IGBlueprint.Lib.N51_2Fin

open IGBlueprint IGBlueprint.Lib.N15_4Fin IGBlueprint.Lib.N1_1
open IGBlueprint.Lib.N16_1Fin (Mob)

local notation "I" => unitInterval

/-- The mirror image of a curve. -/
def mir : Curve → Curve := cmap iso_mirror

theorem mir_run (c : Curve) (t : ℝ) : (mir c).run t = mirror (c.run t) := N1_3.run_cmap iso_mirror c t

theorem mir_mir (c : Curve) : mir (mir c) = c := cmap_invol iso_mirror mirror_mirror c

theorem mir_ft (E : Set Sph) (c : Curve) : (mir c).firstTime (mirror ⁻¹' E) = c.firstTime E := by
  unfold Curve.firstTime
  simp only [mem_preimage, mir_run, mirror_mirror]

theorem mir_hits (E : Set Sph) (c : Curve) : mir c ∈ (setStop (mirror ⁻¹' E)).hits ↔ c ∈ (setStop E).hits := by
  have h : ∀ t : I, (mir c).rep t = mirror (c.rep t) := fun t => by
    rw [← N17_2Chart.run_coe, ← N17_2Chart.run_coe, mir_run]
  show (∃ t : I, (mir c).rep t ∈ mirror ⁻¹' E) ↔ ∃ t : I, c.rep t ∈ E
  simp only [mem_preimage, h, mirror_mirror]

theorem mir_cut (E : Set Sph) (c : Curve) : (setStop (mirror ⁻¹' E)).cut (mir c) = mir ((setStop E).cut c) := by
  show (mir c).part 0 ((mir c).firstTime (mirror ⁻¹' E)) = mir (c.part 0 (c.firstTime E))
  rw [mir_ft]
  unfold mir
  rw [N6_3.part_cmap iso_mirror c (ft_mem E c)]

theorem cont_mirror : Continuous mirror := iso_mirror.continuous

theorem mirror_half : MapsTo mirror half half := by
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨-star z, ?_, rfl⟩
  show 0 < (-star z).im
  have h : 0 < z.im := hz
  simpa using h

theorem mob_mirror {ψ : SphereMap} (h : Mob ψ) : Mob (mirror ∘ ψ ∘ mirror) := by
  have hb : Function.Bijective mirror := ⟨fun x y h => by rw [← mirror_mirror x, h, mirror_mirror], fun x => ⟨mirror x, mirror_mirror x⟩⟩
  have hh : BijOn mirror half half := ⟨mirror_half, hb.1.injOn, fun x hx => ⟨_, mirror_half hx, mirror_mirror x⟩⟩
  refine ⟨cont_mirror.comp (h.cont.comp cont_mirror), hb.comp (h.bij.comp hb), hh.comp (h.half.comp hh), fun z hz => ?_⟩
  have hz' : -conj z ∈ H := by
    show 0 < (-conj z).im
    have h : 0 < z.im := hz
    simpa using h
  have h1 : DifferentiableAt ℂ (localCoord ψ) (-conj z) := h.hol _ hz'
  have h2 : DifferentiableAt ℂ (fun w => localCoord ψ (-w)) (conj z) := h1.comp (conj z) differentiableAt_id.neg
  have h4 : DifferentiableAt ℂ (conj ∘ (fun w => localCoord ψ (-w)) ∘ conj) z := by
    rw [differentiableAt_conj_conj_iff]
    exact h2
  refine h4.neg.congr_of_eventuallyEq ?_
  filter_upwards [N1_1.isOpen_H.mem_nhds hz] with w hw
  have hw' : -conj w ∈ H := by
    show 0 < (-conj w).im
    have h : 0 < w.im := hw
    simpa using h
  show value (mirror (ψ (pt (-conj w)))) = -conj (localCoord ψ (-conj w))
  rw [(h.at hw').1]
  rfl

theorem gap_mirror {ψ : SphereMap} {d₁ d₂ r p : ℝ} (h : Gap ψ d₁ d₂ r p) : Gap (mirror ∘ ψ ∘ mirror) d₂ d₁ r (-p) := by
  refine ⟨mob_mirror h.mob, h.h2, h.h1, ⟨by linarith [h.hp.2], by linarith [h.hp.1]⟩, ?_, fun s hs => ?_, fun s hs => ?_⟩
  · show mirror (ψ (mirror pole)) = _
    rw [mirror_pole, h.pole, N5_4.mirror_realPt]
  · obtain ⟨y, h1, h2, h3⟩ := h.right (-s) (by linarith)
    refine ⟨-y, by linarith, by linarith, ?_⟩
    show mirror (ψ (mirror (realPt s))) = _
    rw [N5_4.mirror_realPt, h3, N5_4.mirror_realPt]
  · obtain ⟨y, h1, h2, h3⟩ := h.left (-s) (by linarith)
    refine ⟨-y, by linarith, by linarith, ?_⟩
    show mirror (ψ (mirror (realPt s))) = _
    rw [N5_4.mirror_realPt, h3, N5_4.mirror_realPt]

theorem mirror_ball (q : Sph) (R : ℝ) : mirror q ∈ pt '' Metric.ball (0 : ℂ) R ↔ q ∈ pt '' Metric.ball (0 : ℂ) R := by
  have key : ∀ q, q ∈ pt '' Metric.ball (0 : ℂ) R → mirror q ∈ pt '' Metric.ball (0 : ℂ) R := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨-star z, by simpa using hz, rfl⟩
  exact ⟨fun h => by simpa only [mirror_mirror] using key _ h, key q⟩

theorem exit_mirror (ψ : SphereMap) (R : ℝ) (q : Sph) : mirror q ∈ exitSet (mirror ∘ ψ ∘ mirror) R ↔ q ∈ exitSet ψ R := by
  show mirror (ψ (mirror (mirror q))) ∉ _ ↔ ψ q ∉ _
  rw [mirror_mirror, mirror_ball]

theorem mirror_image (S : Set ℝ) : mirror ⁻¹' (realPt '' S) = realPt '' (Neg.neg ⁻¹' S) := by
  ext q
  constructor
  · rintro ⟨x, hx, h⟩
    refine ⟨-x, by simpa using hx, ?_⟩
    rw [← N5_4.mirror_realPt, h, mirror_mirror]
  · rintro ⟨x, hx, rfl⟩
    exact ⟨-x, hx, (N5_4.mirror_realPt x).symm⟩

theorem swap_left (v : Word) (i : Fin v.swap.left.length) : ∃ j, v.swap.xL i = -v.xR j := by
  have hi : i.1 < v.right.length := by simpa [Word.swap] using i.2
  refine ⟨⟨i.1, hi⟩, ?_⟩
  show (v.swap.left.get i).1 = -(v.right.get ⟨i.1, hi⟩).1
  have e : v.swap.left.get i = (fun p : ℝ × ℝ => (-p.1, p.2)) (v.right.get ⟨i.1, hi⟩) := List.getElem_map _
  rw [e]

theorem swap_right (v : Word) (i : Fin v.swap.right.length) : ∃ j, v.swap.xR i = -v.xL j := by
  have hi : i.1 < v.left.length := by simpa [Word.swap] using i.2
  refine ⟨⟨i.1, hi⟩, ?_⟩
  show (v.swap.right.get i).1 = -(v.left.get ⟨i.1, hi⟩).1
  have e : v.swap.right.get i = (fun p : ℝ × ℝ => (-p.1, p.2)) (v.left.get ⟨i.1, hi⟩) := List.getElem_map _
  rw [e]

theorem chart_right (h35 : Open35_3) {K : ℝ} (hK : narrow K) : ∃ M : ℝ, 1 < M ∧ ∀ (v : Word) (ψ : SphereMap) (d₁ d₂ r p : ℝ) (E : Set Sph)
    (A : Set Curve), v.legal → v.total .left + v.total .right = K - 6 → -2 < v.total .left → -2 < v.total .right → 0 < r →
    Gap ψ d₁ d₂ r p → (∀ i, -d₁ ≤ v.xL i) → (∀ j, v.xR j ≤ d₂) → IsClosed E → E ⊆ realPt '' Ici d₂ → pt 0 ∉ E →
    MeasurableSet A → (∀ q ∈ A, ∃ y, y ≤ -d₁ ∧ realPt y ∈ q.trace) →
    chordal K v (exitIn E A (exitSet ψ (M * r))) ≤ ENNReal.ofReal (1 / 4) * chordal K v (cutIn E A) := by
  obtain ⟨M, hM1, hM⟩ := chart_left h35 hK
  have hK0 : 0 < K := by linarith [hK.1]
  refine ⟨M, hM1, ?_⟩
  intro v ψ d₁ d₂ r p E A hv hsum hL2 hR2 hr hG hvL hvR hE hEd h0 hA hAy
  have hE' : IsClosed (mirror ⁻¹' E) := hE.preimage cont_mirror
  have hmm : Measurable mir := measurable_cmap iso_mirror
  have hA' : MeasurableSet (mir ⁻¹' A) := hmm hA
  have h1 := hM v.swap (mirror ∘ ψ ∘ mirror) d₂ d₁ r (-p) (mirror ⁻¹' E) (mir ⁻¹' A) (N35_3.legal_swap hv)
    (by rw [(N8_2Fin.total_swap v).1, (N8_2Fin.total_swap v).2]; linarith) (by rw [(N8_2Fin.total_swap v).2]; exact hR2)
    (by rw [(N8_2Fin.total_swap v).1]; exact hL2) hr (gap_mirror hG)
    (fun i => by
      obtain ⟨j, h3⟩ := swap_left v i
      rw [h3]; linarith [hvR j])
    (fun j => by
      obtain ⟨i, h3⟩ := swap_right v j
      rw [h3]; linarith [hvL i])
    hE' (by
      refine (preimage_mono hEd).trans ?_
      rw [mirror_image]
      refine image_mono fun x hx => ?_
      have hx : d₂ ≤ -x := hx
      show x ≤ -d₂
      linarith)
    (fun h => h0 (by rw [mem_preimage, N5_4.mirror_pt_zero] at h; exact h)) hA'
    (fun q hq => by
      obtain ⟨y, hy, t, ht, h2⟩ := hAy _ hq
      refine ⟨-y, by linarith, t, ht, ?_⟩
      rw [mir_run] at h2
      rw [← N5_4.mirror_realPt, ← h2, mirror_mirror])
  have hmap : chordal K v.swap = (chordal K v).map mir := N15_3.chordal_swap hK0 hv.1
  rw [hmap] at h1
  have hcut : mir ⁻¹' (cutIn (mirror ⁻¹' E) (mir ⁻¹' A)) = cutIn E A := by
    ext c
    show mir c ∈ (setStop _).hits ∧ mir ((setStop _).cut (mir c)) ∈ A ↔ _
    rw [mir_hits, mir_cut, mir_mir]
    rfl
  have hS := setStop_valid hE'
  have hcm : MeasurableSet (cutIn (mirror ⁻¹' E) (mir ⁻¹' A)) := hS.1.inter (hS.2.1 hA')
  rw [Measure.map_apply hmm hcm, hcut] at h1
  refine le_trans ?_ h1
  refine le_trans (measure_mono ?_) (Measure.le_map_apply hmm.aemeasurable _)
  rintro c ⟨h2, t, ht, h3⟩
  refine ⟨?_, t, by rw [mir_ft]; exact ht, ?_⟩
  · have : c ∈ mir ⁻¹' (cutIn (mirror ⁻¹' E) (mir ⁻¹' A)) := by rw [hcut]; exact h2
    exact this
  · rw [mir_run]
    exact (exit_mirror ψ _ _).2 h3

end IGBlueprint.Lib.N51_2Fin
