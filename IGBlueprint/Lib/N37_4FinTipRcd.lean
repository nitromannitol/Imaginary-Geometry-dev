import IGBlueprint.Lib.N37_4FinTipExt
import IGBlueprint.Lib.N37_4FinTipOwJ
import IGBlueprint.Lib.N37_4FinTipFub
import IGBlueprint.Lib.N37_4FinGeqFit
import IGBlueprint.Lib.N37_4FinTipMat

/-!
# Node 37.4: the chart, the field and the part of the ray as functions of the record at a rational time

`Rc U n s y` is the ray `y.1` up to the time `s` in its level `n`. `exists_read`: the field in the chart of the index `i` is a Borel function of the record
at the time of `i` and of the field. `exists_chart`: a chart of the sphere, continuous for all records, which is the chart of `i` on the closed inner
cap. `exists_past_part`: the part of the ray up to `s` is a function of the record.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N37_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N25_6Fin IGBlueprint.Lib.N62_7Fin
open IGBlueprint.Lib.N27_1Fin (kcap)
open IGBlueprint.Lib.N28_2Fin (Fine low_alive decR encR measurable_decR decR_encR)

variable {p : Seed} {U C : Window} {n : ℕ} {i : Chx} {y y' : MaxPair U}

/-! ### Records -/

/-- **The record determines the past.** -/
theorem rc_past (h : TGd U y.1) (h' : TGd U y'.1) {s : ℝ} (hs : s < Ray.endTime U y.1 n) (he : Rc U n s y' = Rc U n s y) :
    (RayCut.cut s).sample y.1 = (RayCut.cut s).sample y'.1 ∧ s < Ray.endTime U y'.1 n := by
  have k1 : Tl U n s y.1 = s := min_eq_left hs.le
  have k2 : Tl U n s y'.1 = s := (congrArg Prod.fst he).trans k1
  have e2 := congrArg Prod.snd he
  change encR ((RayCut.cut (Tl U n s y'.1)).sample y'.1) = encR ((RayCut.cut (Tl U n s y.1)).sample y.1) at e2
  rw [k1, k2] at e2
  have h3 := h.code h' e2.symm
  exact ⟨h3, exit_lt h.fine h'.fine h3 hs⟩

/-- The records at which `i` fits. -/
def Dr (p : Seed) (U : Window) (n : ℕ) (i : Chx) : Set (ℝ × N28_2Fin.RayStd) :=
  {r | (r.1, decR r.2 n) ∈ FitR p.ρ (points (exhauster U n)) i}

theorem rec_eq (h : TGd U y.1) {s : ℝ} (hs : s < Ray.endTime U y.1 n) :
    (Rc U n s y).1 = s ∧ decR (Rc U n s y).2 n = (y.1 n).absolute s := by
  have k1 : Tl U n s y.1 = s := min_eq_left hs.le
  refine ⟨k1, ?_⟩
  have h1 : decR (encR ((RayCut.cut s).sample y.1)) = (RayCut.cut s).sample y.1 := decR_encR fun m => N22_1Fin.good_absolute (h.good m) s
  show decR (encR ((RayCut.cut (Tl U n s y.1)).sample y.1)) n = _
  rw [k1, h1]
  rfl

theorem rec_mem (h : TGd U y.1) (hs : (i.s : ℝ) < Ray.endTime U y.1 n) (hf : Fit p.ρ (y.1 n) (points (exhauster U n)) i) :
    Rc U n i.s y ∈ Dr p U n i ∧ i.χ p.ρ (decR (Rc U n i.s y).2 n) = i.χ p.ρ (y.1 n) := by
  obtain ⟨h1, h2⟩ := rec_eq (n := n) h hs
  have habs := absolute_abs (y.1 n) i.s
  refine ⟨?_, by rw [h2]; exact Chx.χ_past habs⟩
  show ((Rc U n i.s y).1, decR (Rc U n i.s y).2 n) ∈ FitR p.ρ (points (exhauster U n)) i
  rw [h1, h2]
  exact ⟨N22_1Fin.good_absolute (h.good n) _, N30_1PastGeometry.geometricTo_absolute (h.fine.walks.geo n) hs.le, rfl, hf.past habs.symm⟩

/-- The fitting record of a record. -/
def cRec (r : Dr p U n i) : FitR p.ρ (points (exhauster U n)) i := ⟨(r.1.1, decR r.1.2 n), r.2⟩

theorem measurable_cRec : Measurable (cRec : Dr p U n i → FitR p.ρ (points (exhauster U n)) i) :=
  Measurable.subtype_mk ((measurable_fst.comp measurable_subtype_coe).prodMk
    ((measurable_pi_apply n).comp (measurable_decR.comp (measurable_snd.comp measurable_subtype_coe))))

theorem ext_read {X S F Y : Type} [MeasurableSpace X] [MeasurableSpace S] [MeasurableSpace F] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {D : Set X} {c : D → S} (hc : Measurable c) {η : S × F → Y} (hη : Measurable η) :
    ∃ g : X × F → Y, Measurable g ∧ ∀ (d : D) k, g (d, k) = η (c d, k) :=
  exists_meas_ext (f := fun q : D × F => η (c q.1, q.2)) (hη.comp ((hc.comp measurable_fst).prodMk measurable_snd))

/-- **The field in the chart as a function of the record and the field.** -/
theorem exists_read (hi : i.Ok) (hVU : points (exhauster U n) ⊆ points U) : ∃ 𝒳 : (ℝ × N28_2Fin.RayStd) × Fld U → Fld i.N₀.middle.inside,
    Measurable 𝒳 ∧ ∀ y : MaxPair U, TGd U y.1 → (i.s : ℝ) < Ray.endTime U y.1 n → Fit p.ρ (y.1 n) (points (exhauster U n)) i →
      ∃ Λ α, Brs (i.χ p.ρ (y.1 n)) Λ α ∧ ∀ k, 𝒳 (Rc U n i.s y, k) = fldIn p i.N₀ (i.χ p.ρ (y.1 n)) Λ α k := by
  have i1 : StandardBorelSpace (Fld i.N₀.middle.inside) := LQGMetric.standardBorelSpace_distOn _
  have i2 : Nonempty (Fld i.N₀.middle.inside) := ⟨0⟩
  obtain ⟨Λ, α, hB, hη⟩ := exists_fldIn (p := p) hVU hi
  obtain ⟨g, hg, hge⟩ := ext_read (measurable_cRec (p := p) (U := U) (n := n) (i := i)) hη
  refine ⟨g, hg, fun y h hs hf => ?_⟩
  obtain ⟨h1, h2⟩ := rec_mem h hs hf
  have h3 := hB (cRec ⟨_, h1⟩)
  have h4 := hge ⟨_, h1⟩
  have h5 : i.χ p.ρ (cRec ⟨_, h1⟩).1.2 = i.χ p.ρ (y.1 n) := h2
  exact ⟨Λ (cRec ⟨_, h1⟩), α (cRec ⟨_, h1⟩), h5 ▸ h3, fun k => (h4 k).trans (congrArg (fun χ => fldIn p i.N₀ χ _ _ k) h5)⟩

/-- The value of the chart at the origin is the tip. -/
theorem chi_origin {ρ : ℝ} {e : PlaneRay} (hi : i.Ok) {T : ℝ} (hg : e.geometricTo T) (hs : (i.s : ℝ) ≤ T) : i.χ ρ e 0 = e.η i.s := by
  unfold Chx.χ Chx.g
  rw [hi.chart.hat_zero]
  show N24_3Fin.F (e.trace i.s) ((i.o ρ e).f 0) = _
  rw [N24_1Fin.f_zero Fit.z_pos]
  exact N24_3Fin.F_driver hg hs

/-- **The chart on the sphere, for all records.** -/
theorem exists_chart (hi : i.Ok) : ∃ Φ : ℝ × N28_2Fin.RayStd → SphereMap,
    (∀ r, ContinuousOn (Φ r) (closure half)) ∧ (∀ w, Measurable fun r => Φ r w) ∧ ∀ y : MaxPair U, TGd U y.1 → (i.s : ℝ) < Ray.endTime U y.1 n →
      Fit p.ρ (y.1 n) (points (exhauster U n)) i → ∀ z ∈ closure (kcap i.h i.a₂), Φ (Rc U n i.s y) (pt z) = pt (i.χ p.ρ (y.1 n) z) := by
  have h2 : 0 < (i.a₂ : ℝ) := hi.h₁.trans hi.h₂
  have hKH : closure (kcap i.h i.a₂) ⊆ Hi := cap_hi hi.hh h2 ((hi.h₃.trans hi.h₄).trans hi.h₅)
  obtain ⟨R, hR, hRK, hRe⟩ := exists_retr_cap hi.hh h2
  let c : Dr p U n i → FitR p.ρ (points (exhauster U n)) i := cRec
  have hc : Measurable c := measurable_cRec
  have hcont : ∀ d : Dr p U n i, ContinuousOn (i.χ p.ρ (c d).1.2) Hi := fun d =>
    chi_cont hi (c d).2.2.1 (c d).2.2.2.1.ge (c d).2.2.2.2.pole
  obtain ⟨f, hf, hfe, -⟩ := N28_2P3.exists_phys (ρ := p.ρ) hi.pole i.E isOpen_univ (T := FitR p.ρ (points (exhauster U n)) i) fun y hy => ⟨hy.1, hy.2.1⟩
  have hmH : ∀ z ∈ H, Measurable fun d : Dr p U n i => i.χ p.ρ (c d).1.2 z := fun z hz => by
    have h3 : Measurable fun d : Dr p U n i => f (c d, i.g z) := hf.comp (hc.prodMk measurable_const)
    have e : (fun d : Dr p U n i => f (c d, i.g z)) = fun d => i.χ p.ρ (c d).1.2 z := funext fun d => by
      have ht := (c d).2
      have h4 : i.g z ∈ N27_3Fin.Hp (N28_2P3.opn p.ρ i.r i.E (c d).1.2 (c d).1.1) := by rw [ht.2.2.1]; exact ht.2.2.2.g_hp hi hz
      rw [hfe (c d) _ h4, ht.2.2.1]; rfl
    exact e ▸ h3
  have hm : ∀ z ∈ closure (kcap i.h i.a₂), Measurable fun d : Dr p U n i => i.χ p.ρ (c d).1.2 z := fun z hz => by
    have hz' := hKH hz
    have him : 0 ≤ z.im := by rcases hz' with h | h; exacts [h.le, h.1.ge]
    have hu : ∀ m : ℕ, z + (1 / ((m : ℝ) + 1) : ℝ) * Complex.I ∈ H := fun m => by
      show 0 < (z + (1 / ((m : ℝ) + 1) : ℝ) * Complex.I).im
      have h3 : 0 < 1 / ((m : ℝ) + 1) := by positivity
      rw [Complex.add_im, Complex.im_ofReal_mul, Complex.I_im, mul_one]
      exact add_pos_of_nonneg_of_pos him h3
    refine measurable_of_tendsto_metrizable (f := fun (m : ℕ) (d : Dr p U n i) => i.χ p.ρ (c d).1.2 (z + (1 / ((m : ℝ) + 1) : ℝ) * Complex.I))
      (fun m => hmH _ (hu m)) (tendsto_pi_nhds.2 fun d => ?_)
    have h3 : Tendsto (fun m : ℕ => z + (1 / ((m : ℝ) + 1) : ℝ) * Complex.I) atTop (𝓝 z) := by
      have h4 : Tendsto (fun m : ℕ => ((1 / ((m : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
      have h5 := (h4.mul_const Complex.I).const_add z
      rwa [Complex.ofReal_zero, zero_mul, add_zero] at h5
    exact (hcont d z hz').tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h3, Eventually.of_forall fun m => Or.inl (hu m)⟩)
  obtain ⟨Ψ, k1, k2, k3⟩ := exists_cont_ext (N27_3Fin.isCompact_kcap hi.hh h2) (χ := fun d : Dr p U n i => i.χ p.ρ (c d).1.2)
    (fun d => (hcont d).mono hKH) hm
  refine ⟨fun r w => pt (Ψ r (R w)), fun r => ?_, fun w => OnePoint.continuous_coe.measurable.comp (k2 _ (hRK w)), fun y h hs hf z hz => ?_⟩
  · exact (OnePoint.continuous_coe.comp ((k1 r).comp_continuous hR hRK)).continuousOn
  · obtain ⟨h3, h4⟩ := rec_mem h hs hf
    show pt (Ψ (Rc U n i.s y) (R (pt z))) = _
    rw [hRe z hz, k3 ⟨_, h3⟩ hz]
    show pt (i.χ p.ρ (decR (Rc U n i.s y).2 n) z) = _
    rw [h4]

end IGBlueprint.Lib.N37_4Fin
