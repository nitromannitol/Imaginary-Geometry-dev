import IGBlueprint.Lib.N40_4FinGrs

/-!
Node 40.4: a ray is measurable as soon as its pasts at the natural times are measurable as codes.
-/

noncomputable section
open MeasureTheory Set

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib.N22_1Fin

theorem default_good : (default : PlaneRay) ∈ N22_1Fin.Good :=
  ⟨continuous_const, continuous_const, continuous_const⟩

theorem absolute_nat {e : PlaneRay} (t : ℝ) :
    (e.absolute (⌈t⌉₊ : ℕ)).U t = e.U t ∧ (e.absolute (⌈t⌉₊ : ℕ)).X t = e.X t ∧
      (e.absolute (⌈t⌉₊ : ℕ)).η t = e.η t := by
  have h : min ((⌈t⌉₊ : ℕ) : ℝ) t = t := min_eq_right (Nat.le_ceil t)
  refine ⟨?_, ?_, ?_⟩ <;> simp only [PlaneRay.absolute, Function.comp_apply, h]

/-- A random ray with measurable pasts is measurable. -/
theorem aem_ray {Ω : Type} [MeasurableSpace Ω] {κ : Measure Ω} {e : Ω → PlaneRay}
    (hc : ∀ m : ℕ, AEMeasurable (fun x => rayCode ((e x).absolute m)) κ)
    (hg : ∀ᵐ x ∂κ, e x ∈ N22_1Fin.Good) : AEMeasurable e κ := by
  classical
  have h1 : ∀ᵐ x ∂κ, e x ∈ N22_1Fin.Good ∧
      ∀ m : ℕ, rayCode ((e x).absolute m) = (hc m).mk _ x :=
    hg.and (ae_all_iff.2 fun m => (hc m).ae_eq_mk)
  obtain ⟨M, hM, hMm, hMc⟩ := h1.exists_measurable_mem
  have hv : ∀ x ∈ M, ∀ t : ℝ,
      (e x).U t = (rayDecode ((hc ⌈t⌉₊).mk _ x)).U t ∧
      (e x).X t = (rayDecode ((hc ⌈t⌉₊).mk _ x)).X t ∧
      (e x).η t = (rayDecode ((hc ⌈t⌉₊).mk _ x)).η t := by
    intro x hx t
    obtain ⟨h2, h3⟩ := hMc x hx
    rw [← h3, rayDecode_rayCode (good_absolute h2 _)]
    obtain ⟨a, b, c⟩ := absolute_nat (e := e x) t
    exact ⟨a.symm, b.symm, c.symm⟩
  let g : Ω → PlaneRay := fun x => if x ∈ M then e x else default
  have hgg : ∀ x, g x ∈ N22_1Fin.Good := by
    intro x
    by_cases hx : x ∈ M
    · simpa [g, hx] using (hMc x hx).1
    · simpa [g, hx] using default_good
  have hd : ∀ t : ℝ, Measurable fun x => rayDecode ((hc ⌈t⌉₊).mk _ x) := fun t =>
    measurable_rayDecode.comp (hc _).measurable_mk
  refine ⟨g, measurable_planeRay_of (fun t => ?_) (fun t => ?_) (fun t => ?_) ?_ ?_, ?_⟩
  · have : (fun x => (g x).U t) = fun x => if x ∈ M then
        (rayDecode ((hc ⌈t⌉₊).mk _ x)).U t else (default : PlaneRay).U t := by
      funext x
      by_cases hx : x ∈ M
      · simp only [g, if_pos hx, (hv x hx t).1]
      · simp only [g, if_neg hx]
    rw [this]
    exact Measurable.ite hMm ((measurable_rayU t).comp (hd t)) measurable_const
  · have : (fun x => (g x).X t) = fun x => if x ∈ M then
        (rayDecode ((hc ⌈t⌉₊).mk _ x)).X t else (default : PlaneRay).X t := by
      funext x
      by_cases hx : x ∈ M
      · simp only [g, if_pos hx, (hv x hx t).2.1]
      · simp only [g, if_neg hx]
    rw [this]
    exact Measurable.ite hMm ((measurable_rayX t).comp (hd t)) measurable_const
  · have : (fun x => (g x).η t) = fun x => if x ∈ M then
        (rayDecode ((hc ⌈t⌉₊).mk _ x)).η t else (default : PlaneRay).η t := by
      funext x
      by_cases hx : x ∈ M
      · simp only [g, if_pos hx, (hv x hx t).2.2]
      · simp only [g, if_neg hx]
    rw [this]
    exact Measurable.ite hMm ((measurable_rayη t).comp (hd t)) measurable_const
  · have : (fun x => decide (Continuous (g x).U ∧ Continuous (g x).η)) = fun _ => true :=
      funext fun x => decide_eq_true ⟨(hgg x).1, (hgg x).2.1⟩
    rw [this]; exact measurable_const
  · have : (fun x => decide (Continuous (g x).X)) = fun _ => true :=
      funext fun x => decide_eq_true (hgg x).2.2
    rw [this]; exact measurable_const
  · filter_upwards [hM] with x hx
    simp [g, hx]

end IGBlueprint.Lib.N40_4Fin
