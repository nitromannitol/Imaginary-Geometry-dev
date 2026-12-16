import IGBlueprint.Lib.N1_1Step1D

/-!
# Node 1.1, step 1C-c: fills increase strictly (IG.tex 199-206)

At left-dense cut times `r` the remaining path lifts continuously through `invExt (fillH …)`
with null real trace (`NullLiftFrom`, the form in which step 1C-b delivers the lifts).
A lifted subarc in the real line would be connected and null, hence constant, so the path visits
the complement of every earlier fill within any time interval (`exists_visit_of_lift`), and the
fills increase strictly (`strictMonoOn_fill_of_lifts`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open QuantumZipper (H Hbar)

namespace IGBlueprint.Lib.N1_1

open InteractingSLE InteractingSLE.YuanCharacterisation InteractingSLE.Sec7.Lemma71C
  InteractingSLE.Sec7.PocketTraversal

/-- A continuous own future after `r` whose real trace is null. -/
def NullLiftFrom (γ : ℝ → ℂ) (r : ℝ) : Prop :=
  ∃ β : ℝ → ℂ, ContinuousOn β (Ici r) ∧ MapsTo β (Ici r) Hbar ∧
    (∀ u ∈ Ici r, invExt (fillH (γ '' Icc 0 r)) (β u) = γ u) ∧
    volume {x : ℝ | (x : ℂ) ∈ β '' Ici r} = 0

theorem NullLiftFrom.ownFuture {γ : ℝ → ℂ} {r : ℝ} (h : NullLiftFrom γ r) : OwnFutureFrom γ r := by
  obtain ⟨β, hc, hH, hβ, -⟩ := h
  exact ⟨β, hc, hH, hβ⟩

/-- Strict growth of fills from visits of the complement. -/
theorem strictMonoOn_fill_of_visits {γ : ℝ → ℂ} {S : ℝ}
    (hvis : ∀ s t, 0 ≤ s → s < t → ∃ u ∈ Ioc s t, γ u ∈ H ∧ γ u ∉ fillH (γ '' Icc 0 s)) :
    StrictMonoOn (fun t => fillH (γ '' Icc 0 t)) (Icc 0 S) := by
  intro s hs t _ hst
  have hsub : fillH (γ '' Icc 0 s) ⊆ fillH (γ '' Icc 0 t) :=
    InteractingSLE.fillH_mono (image_mono (Icc_subset_Icc_right hst.le))
  obtain ⟨u, hu, huH, hu'⟩ := hvis s t hs.1 hst
  refine HasSubset.Subset.ssubset_of_not_subset hsub fun h => hu' (h ?_)
  exact ⟨huH, Or.inl (subset_closure ⟨u, ⟨le_trans hs.1 hu.1.le, hu.2⟩, rfl⟩)⟩

/-- `invExt` of the fill of a path sends `H` to the complement of the fill. -/
theorem invExt_mem {γ : ℝ → ℂ} {r : ℝ} (hr : 0 ≤ r) (hc : ContinuousOn γ (Icc 0 r))
    (hH : MapsTo γ (Icc 0 r) Hbar) (h0 : γ 0 = 0) {w : ℂ} (hw : w ∈ H) :
    invExt (fillH (γ '' Icc 0 r)) w ∈ H \ fillH (γ '' Icc 0 r) := by
  obtain ⟨F, hF, -, heq⟩ := exists_isBdryExt_invExt hr hc hH h0
  rw [heq (le_of_lt (show (0 : ℝ) < w.im from hw))]
  exact (hF.mem w hw).1

/-- A connected null subset of `ℝ` has at most one point. -/
theorem subsingleton_of_null {I : Set ℝ} (hI : IsPreconnected I) (h0 : volume I = 0) :
    I.Subsingleton := by
  intro a ha b hb
  by_contra hab
  rcases lt_or_gt_of_ne hab with h | h
  · have hsub : Icc a b ⊆ I := hI.Icc_subset ha hb
    have := measure_mono (μ := volume) hsub
    rw [h0, Real.volume_Icc] at this
    have : b - a ≤ 0 := by simpa using this
    linarith
  · have hsub : Icc b a ⊆ I := hI.Icc_subset hb ha
    have := measure_mono (μ := volume) hsub
    rw [h0, Real.volume_Icc] at this
    have : a - b ≤ 0 := by simpa using this
    linarith

/-- **A nonconstant lift with null real trace enters `H`.** -/
theorem exists_H_of_lift {β : ℝ → ℂ} {r t : ℝ} (hrt : r < t) (hc : ContinuousOn β (Icc r t))
    (hH : MapsTo β (Icc r t) Hbar) (hnull : volume {x : ℝ | (x : ℂ) ∈ β '' Icc r t} = 0)
    (hnc : ∃ u ∈ Icc r t, β u ≠ β r) : ∃ u ∈ Ioc r t, β u ∈ H := by
  by_contra hno
  push_neg at hno
  have him0 : EqOn (fun u => (β u).im) (fun _ => (0 : ℝ)) (Ioc r t) := fun u hu => by
    have h1 : (0 : ℝ) ≤ (β u).im := hH ⟨hu.1.le, hu.2⟩
    have h2 : ¬ (0 < (β u).im) := hno u hu
    show (β u).im = 0
    linarith [not_lt.1 h2]
  have hcl : Icc r t ⊆ closure (Ioc r t) := by rw [closure_Ioc hrt.ne]
  have him : EqOn (fun u => (β u).im) (fun _ => (0 : ℝ)) (Icc r t) :=
    him0.of_subset_closure (Complex.continuous_im.comp_continuousOn hc) continuousOn_const
      Ioc_subset_Icc_self hcl
  have hreal : ∀ u ∈ Icc r t, β u = (((β u).re : ℝ) : ℂ) := fun u hu =>
    Complex.ext (by simp) (by simpa using him hu)
  set I := (fun u => (β u).re) '' Icc r t with hIdef
  have hIpre : IsPreconnected I :=
    isPreconnected_Icc.image _ (Complex.continuous_re.comp_continuousOn hc)
  have hIsub : I ⊆ {x : ℝ | (x : ℂ) ∈ β '' Icc r t} := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨u, hu, hreal u hu⟩
  have hIs := subsingleton_of_null hIpre (measure_mono_null hIsub hnull)
  obtain ⟨u, hu, hne⟩ := hnc
  have hr : r ∈ Icc r t := ⟨le_rfl, hrt.le⟩
  apply hne
  have h1 : (β u).re = (β r).re := hIs ⟨u, hu, rfl⟩ ⟨r, hr, rfl⟩
  rw [hreal u hu, hreal r hr, h1]

/-- **Visits of the complement of a fill, from a lift.** -/
theorem exists_visit_of_lift {γ : ℝ → ℂ} (hc : ContinuousOn γ (Ici 0)) (h0 : γ 0 = 0)
    (hHγ : MapsTo γ (Ici 0) Hbar) {r t : ℝ} (hr : 0 ≤ r) (hrt : r < t)
    (hL : NullLiftFrom γ r) (hnc : ∃ u ∈ Icc r t, γ u ≠ γ r) :
    ∃ u ∈ Ioc r t, γ u ∈ H ∧ γ u ∉ fillH (γ '' Icc 0 r) := by
  obtain ⟨β, hβc, hβH, hβ, hnull⟩ := hL
  have hsub : Icc r t ⊆ Ici r := Icc_subset_Ici_self
  have hnull' : volume {x : ℝ | (x : ℂ) ∈ β '' Icc r t} = 0 :=
    measure_mono_null (show {x : ℝ | (x : ℂ) ∈ β '' Icc r t} ⊆ {x : ℝ | (x : ℂ) ∈ β '' Ici r}
      from fun x hx => image_mono hsub hx) hnull
  have hncβ : ∃ u ∈ Icc r t, β u ≠ β r := by
    obtain ⟨u, hu, hne⟩ := hnc
    refine ⟨u, hu, fun h => hne ?_⟩
    rw [← hβ u (hsub hu), ← hβ r (hsub ⟨le_rfl, hrt.le⟩), h]
  obtain ⟨u, hu, huH⟩ := exists_H_of_lift hrt (hβc.mono hsub) (hβH.mono_left hsub) hnull' hncβ
  have hmem := invExt_mem hr (hc.mono Icc_subset_Ici_self) (hHγ.mono_left Icc_subset_Ici_self)
    h0 huH
  rw [hβ u (hsub ⟨hu.1.le, hu.2⟩)] at hmem
  exact ⟨u, hu, hmem.1, hmem.2⟩

/-- **Step 1C-c: fills increase strictly**, from null lifts at left-dense cut times and a path
that is constant on no interval. -/
theorem strictMonoOn_fill_of_lifts {γ : ℝ → ℂ} (hc : ContinuousOn γ (Ici 0)) (h0 : γ 0 = 0)
    (hH : MapsTo γ (Ici 0) Hbar)
    (hD : ∀ s : ℝ, 0 ≤ s → ∀ δ > 0, ∃ r, 0 ≤ r ∧ r ≤ s ∧ s - r ≤ δ ∧ NullLiftFrom γ r)
    (hnc : ∀ r t, 0 ≤ r → r < t → ∃ u ∈ Icc r t, γ u ≠ γ r) (S : ℝ) :
    StrictMonoOn (fun t => fillH (γ '' Icc 0 t)) (Icc 0 S) := by
  refine strictMonoOn_fill_of_visits fun s t hs hst => ?_
  obtain ⟨r, hr0, hrm, hmr, hL⟩ := hD ((s + t) / 2) (by linarith) ((t - s) / 2) (by linarith)
  have hsr : s ≤ r := by linarith
  have hrt : r < t := by linarith
  obtain ⟨u, hu, huH, hu'⟩ := exists_visit_of_lift hc h0 hH hr0 hrt hL (hnc r t hr0 hrt)
  refine ⟨u, ⟨lt_of_le_of_lt hsr hu.1, hu.2⟩, huH, fun h => hu' ?_⟩
  exact InteractingSLE.fillH_mono (image_mono (Icc_subset_Icc_right hsr)) h

/-- **Step 1 from null lifts**: the inputs of `isDrivenCurve_of_dense`. -/
theorem isDrivenCurve_of_nullLifts {γ : ℝ → ℂ} (hc : ContinuousOn γ (Ici 0)) (h0 : γ 0 = 0)
    (hH : MapsTo γ (Ici 0) Hbar)
    (hD : ∀ s : ℝ, 0 ≤ s → ∀ δ > 0, ∃ r, 0 ≤ r ∧ r ≤ s ∧ s - r ≤ δ ∧ NullLiftFrom γ r)
    (hnc : ∀ r t, 0 ≤ r → r < t → ∃ u ∈ Icc r t, γ u ≠ γ r) :
    IsDrivenCurve γ :=
  isDrivenCurve_of_dense hc h0 hH (fun S _ => strictMonoOn_fill_of_lifts hc h0 hH hD hnc S)
    (fun s hs δ hδ => by
      obtain ⟨r, h1, h2, h3, hL⟩ := hD s hs δ hδ
      exact ⟨r, h1, h2, h3, hL.ownFuture⟩)

end IGBlueprint.Lib.N1_1
