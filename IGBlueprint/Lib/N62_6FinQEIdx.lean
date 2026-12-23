import IGBlueprint.Lib.N62_6FinQECon
import IGBlueprint.Lib.N62_6FinAsm

/-!
# Node 62.6, east: held stages, and the choice of the index

`held_mark`: the held stages are marked samples. `exists_index`: the index for one regular landing and one probe.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N62_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Slit)
open IGBlueprint.Lib.N59_2Fin (hf ext)
open IGBlueprint.Lib.N62_8Fin (CoreSet)

variable {k θ : ℝ} {d : Steps} {z : ℂ} {G : Set HField} {ρ : HField → Rec} {p : Side → Rec → ℝ} {x : Rec → ℝ} {t : ℚ → Rec → ℝ} {Z : HField → HField}
  {Φ : Curve × ℂ → ℂ} {U : Set (Word × (Curve × HField))} {h : HField}

/-- **Held stages are samples of every carrier.** -/
theorem held_mark (hk : flowing k) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → HeldStage} (hy : heldLaw k P Y)
    (hU : N62_8Fin.Carrier k U) : ∀ᵐ x ∂P, ((Y x).w, ((Y x).X.path, (Y x).h)) ∈ U := by
  have hpm : Measurable fun p : Word × (Stage × HField) => (p.1, p.2.1) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  set E : Set (Word × (Stage × HField)) :=
    {p | (p.1, p.2.1) ∈ CoreSet ∧ (p.1, (Curve.ofRaw (PathMeasurable.raw p.2.1), p.2.2)) ∈ U}
  have hE : MeasurableSet E := (hpm N62_8Fin.measurableSet_coreSet).inter
    ((measurable_fst.prodMk ((PathMeasurable.measurable_path'.comp (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd))) hU.1)
  have h1 : ∀ w : Word, w.ready → ∀ᵐ p ∂coupled k w, (w, p) ∈ E := fun w hw => by
    have h2 : ∀ᵐ p ∂coupled k w, (w, p.1) ∈ CoreSet :=
      ae_of_ae_map (f := Prod.fst) (p := fun a => (w, a) ∈ CoreSet) measurable_fst.aemeasurable
        ((N15_6.coupled_fst hk.1 hw.1).symm ▸ N62_8Fin.ae_coreSet hk hw)
    filter_upwards [h2, ae_of_ae_map (N4_1.aemeasurable_pathPair hk.1 hw.1) (hU.2.2 w hw)] with p h2 h3
    refine ⟨h2, ?_⟩
    rwa [PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated (N62_8Fin.core_facts h2).2.1.gen)] at h3
  have : Nonempty (Stage × HField) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h' : IsEmpty Ω := ⟨fun x => h.false ((Y x).X, (Y x).h)⟩
    have := measure_univ (μ := P)
    rw [Set.eq_empty_of_isEmpty (univ : Set Ω), measure_empty] at this
    exact zero_ne_one this
  have h3 : MeasurableSet {p : (Word × (ℕ → ℝ)) × (Stage × HField) | (p.1.1, p.2) ∈ E} :=
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd) hE
  filter_upwards [N1_1.ae_of_conditional hy h3 fun b J hJ => hJ.2.ae_le (h1 b.1 hJ.1)] with x hx
  have h4 : (Y x).X.path = Curve.ofRaw (PathMeasurable.raw (Y x).X) :=
    PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated (N62_8Fin.core_facts hx.1).2.1.gen)
  rw [h4]
  exact hx.2

/-- **The index.** -/
theorem exists_index (hR : Read k θ d z G ρ p x t Z) (hΦ : ∀ (A : Curve) (z : ℂ) (x p : ℝ) (e : Side → ℝ), Slit A z x e p → ∀ w : ℂ, 0 ≤ w.im → Φ (A, w) = hf A w)
    (hh : h ∈ G) {R : ℝ} (hR0 : 0 < R) (hdis : Disjoint (closedBall (x (ρ h)) R) (d.changes : Set ℝ)) :
    ∃ (i : Idx) (q : ℚ), Loc d Φ p x .right i (ρ h) ∧ (q:ℝ) < i.2.2.1 ∧ ρ h ∈ eaM Φ p (i.2.2.2/2) i.2.1 q ∧
      closedBall (x (ρ h)) R ⊆ ball (i.2.1 : ℝ) i.2.2.1 ∧ closedBall ((x (ρ h) : ℝ) : ℂ) R ⊆ ball ((i.2.1 : ℝ) : ℂ) q := by
  set y := x (ρ h) with hy
  obtain ⟨η, hη, hdis'⟩ : ∃ η > 0, Disjoint (ball y (R + η)) (d.changes : Set ℝ) := by
    obtain ⟨δ, hδ, h1⟩ := hdis.exists_thickenings (isCompact_closedBall _ _) d.changes.finite_toSet.isClosed
    refine ⟨δ, hδ, h1.mono ?_ (self_subset_thickening hδ _)⟩
    rw [thickening_closedBall hδ hR0.le, add_comm]
  obtain ⟨m, hm1, hm2⟩ := exists_rat_btwn (show y - η/4 < y by linarith)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show R + η/4 < R + η/2 by linarith)
  obtain ⟨s, hs1, hs2⟩ := exists_rat_btwn (show R + η/2 < R + 3*η/4 by linarith)
  have hmy : |y - m| < η/4 := by rw [abs_of_pos (by linarith)]; linarith
  have hyq : ((y:ℝ):ℂ) ∈ ball ((m:ℝ):ℂ) (q:ℝ) := by
    rw [mem_ball_iff_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; linarith
  -- a small half-disk
  have hc := eastF_cont hR hh 0 (by simp)
  have h1 : eastF p (ρ h) ⁻¹' ball ((m:ℝ):ℂ) (q:ℝ) ∈ 𝓝[{w : ℂ | 0 ≤ w.im}] 0 := hc (isOpen_ball.mem_nhds (by rw [eastF_zero hR hh]; exact hyq))
  obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
  obtain ⟨e, he, he', S⟩ := rec_slit hR hh
  have hw : 0 < p .right (ρ h) - (ρ h).2.2 := by
    have h3 : (⟨k,θ,d,z,h⟩ : Arrival).seam = (ρ h).2.2 := congrArg (fun r : Rec => r.2.2) (hR.record h hh)
    have h4 := S.mid.2
    rw [he, h3] at h4; linarith
  obtain ⟨r, hr0, hr1⟩ := exists_rat_btwn (lt_min hδ hw)
  have hr2 := hr1.trans_le (min_le_left _ _)
  have hr3 := hr1.trans_le (min_le_right _ _)
  have key : ∀ w : ℂ, 0 ≤ w.im → ‖w‖ < δ → Φ ((ρ h).1, w + (p .right (ρ h) : ℂ)) ∈ ball ((m:ℝ):ℂ) (q:ℝ) := fun w h3 h4 => by
    rw [hΦ _ _ _ _ _ S _ (by rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact h3)]
    exact h2 ⟨mem_ball_zero_iff.2 h4, h3⟩
  refine ⟨((ρ h).2.1, m, s, r), q, ⟨rfl, ?_, ?_, hr0, ?_, ?_⟩, by show (q:ℝ) < s; linarith, ?_, ?_, ?_⟩
  · refine hdis'.mono_left fun u hu => ?_
    rw [mem_ball, Real.dist_eq] at hu ⊢
    have h3 := abs_sub_le u m y
    rw [abs_sub_comm (m:ℝ) y] at h3
    have h4 : |u - m| < s := hu
    linarith
  · show y ∈ ball (m:ℝ) s
    rw [mem_ball, Real.dist_eq]; linarith
  · show (Φ ((ρ h).1, ((p .right (ρ h) + (1:ℝ) * (r:ℝ) : ℝ) : ℂ))).re ∈ ball (m:ℝ) s
    have h3 := key ((r:ℝ):ℂ) (Complex.ofReal_im _).ge (by rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]; exact hr2)
    rw [show ((p .right (ρ h) + (1:ℝ) * (r:ℝ) : ℝ) : ℂ) = ((r:ℝ):ℂ) + (p .right (ρ h) : ℂ) by push_cast; ring]
    rw [mem_ball_iff_norm] at h3
    have h4 := (Φ ((ρ h).1, ((r:ℝ):ℂ) + (p .right (ρ h) : ℂ)) - ((m:ℝ):ℂ)).abs_re_le_norm
    rw [Complex.sub_re, Complex.ofReal_re] at h4
    rw [mem_ball, Real.dist_eq]; linarith
  · show (r:ℝ) < (1:ℝ) * _
    linarith
  · intro a b hb hn
    exact ball_subset_closedBall (key _ (show (0:ℝ) ≤ b from hb.le) (hn.trans (by show (r:ℝ)/2 < δ; linarith)))
  · intro u hu
    rw [mem_closedBall, Real.dist_eq] at hu
    show u ∈ ball (m:ℝ) s
    rw [mem_ball, Real.dist_eq]
    have h3 := abs_sub_le u y m
    linarith
  · intro u hu
    rw [mem_closedBall_iff_norm] at hu
    rw [mem_ball_iff_norm]
    have h3 := norm_sub_le_norm_sub_add_norm_sub u ((y:ℝ):ℂ) ((m:ℝ):ℂ)
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h3
    linarith

end IGBlueprint.Lib.N62_6Fin
