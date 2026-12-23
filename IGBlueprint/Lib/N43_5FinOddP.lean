import IGBlueprint.Lib.N43_5FinBnk

/-!
# Node 43.5: `OddStep`

`oddStep`: the difference of two conditional means is odd at every bank which the finer record misses, for all charts at once.
The components of the first open set are uniformized measurably; 25.5 is used for each of countably many half disks.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Function
open scoped Classical
open SupercriticalConformalCovariance (IsConformalBijection)

namespace IGBlueprint.Lib.N43_5Fin

open IGBlueprint IGBlueprint.Lib.N30_2Fin
open InteractingSLE (ratDiscCenter ratDiscRadius exists_ratDisc)

/-! ### The open set left by a record -/

/-- The window left open. -/
def wdw (S : Set ℂ) : Window := win (H \ S)

theorem points_wdw {S : Set ℂ} (h : IsOpen (H \ S)) : points (wdw S) = H \ S := h.interior_eq

theorem wdw_sub (S : Set ℂ) : points (wdw S) ⊆ H := interior_subset.trans sdiff_subset

theorem wdw_mono {S S' : Set ℂ} (h : S ⊆ S') : wdw S' ≤ wdw S := interior_mono (sdiff_subset_sdiff_right h)

theorem measurable_wdw {Y : Type} [MeasurableSpace Y] {S : Y → Set ℂ}
    (hS : ∀ O : Set ℂ, IsOpen O → O ⊆ H → MeasurableSet {y | Disjoint (S y) O}) : Measurable fun y => wdw (S y) := by
  refine measurable_generateFrom ?_
  rintro _ ⟨U, hU, rfl⟩
  have e : (fun y => wdw (S y)) ⁻¹' {V : Window | (U \ points V).Nonempty} = {y | U ⊆ points (wdw (S y))}ᶜ := by
    ext y
    simp only [mem_preimage, mem_ofPred_eq, mem_compl_iff, sdiff_nonempty]
  rw [e]
  refine MeasurableSet.compl ?_
  by_cases hUH : U ⊆ H
  · convert hS U hU hUH using 1
    ext y
    simp only [mem_ofPred_eq]
    constructor
    · intro h
      exact Set.disjoint_left.2 fun z hz hzU => (interior_subset (h hzU)).2 hz
    · intro h
      exact interior_maximal (fun z hz => ⟨hUH hz, fun hzS => Set.disjoint_left.1 h hzS hz⟩) hU
  · convert MeasurableSet.empty
    ext y
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    exact fun h => hUH (h.trans (wdw_sub _))

variable {P : Measure HField} {Y : Type} [MeasurableSpace Y] {F : HField → Y} {S : Y → Set ℂ} {T : HField → HField}

/-- The window as a map which is measurable for the completed record. -/
def Kern.dom (k : Kern P F S T) (h : HField) : Window := wdw (S (k.meas.mk F h))

theorem Kern.measurable_dom (k : Kern P F S T) : Measurable[readSigma P F] k.dom :=
  (measurable_wdw k.sets).comp (N30_2Ker.measurable_mk_readSigma k.meas)

theorem Kern.points_dom (k : Kern P F S T) : ∀ᵐ h ∂P, points (k.dom h) = H \ S (F h) := by
  filter_upwards [k.isOpen, k.meas.ae_eq_mk] with h h1 h2
  show points (wdw (S (k.meas.mk F h))) = _
  rw [← h2]
  exact points_wdw h1

theorem Kern.recorded (k : Kern P F S T) : Recorded P (readSigma P F) k.dom :=
  ⟨(k.measurable_dom.mono (N30_2Ker.readSigma_le F) le_rfl).aemeasurable,
    fun _ hB => ⟨_, k.measurable_dom hB, ae_of_all _ fun _ => Iff.rfl⟩⟩

theorem Kern.split [IsProbabilityMeasure P] (k : Kern P F S T) (m : ℂ → ℝ) :
    SplitMean (.proper hWin m) P (readSigma P F) id k.dom T := by
  refine N27_3K1.split_of_green (N30_2Ker.readSigma_le F) aemeasurable_id k.recorded ?_ ?_
  · filter_upwards [k.harm, k.points_dom] with h h1 h2
    rw [h2]; exact h1
  · exact N26_1Fin.greenGiven_congr k.green (ae_of_all _ fun _ => rfl) (k.points_dom.mono fun h hh => hh.symm)

/-- Almost sure properties hold on an event of the completed record. -/
theorem exists_event {p : HField → Prop} (h : ∀ᵐ x ∂P, p x) :
    ∃ E : Set HField, MeasurableSet[readSigma P F] E ∧ (∀ᵐ x ∂P, x ∈ E) ∧ ∀ x ∈ E, p x := by
  obtain ⟨N, h1, h2, h3⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  refine ⟨Nᶜ, (N42_1Fin.readSigma_null N h2 h3).compl, measure_eq_zero_iff_ae_notMem.1 h3, fun x hx => ?_⟩
  by_contra hcon
  exact hx (h1 hcon)

theorem measurable_cayInv : Measurable cayInv := by
  unfold cayInv
  exact ((measurable_const.mul (measurable_const.sub measurable_id)).div (measurable_const.add measurable_id))

/-- **`OddStep`.** -/
theorem oddStep : OddStep := by
  intro P m Y₁ Y _ _ F₁ F S₁ S T M hm hfd k₁ k hle hS
  have hP : IsProbabilityMeasure P := hfd.1
  -- the event on which the first open set is good
  obtain ⟨Ω₁, hΩm, hΩ1, hΩ⟩ := exists_event (P := P) (F := F₁)
    (p := fun h => points (k₁.dom h) = H \ S₁ (F₁ h) ∧ IsConnected (pt '' points (k₁.dom h))ᶜ) (by
      filter_upwards [k₁.points_dom, hS] with h h1 h2
      exact ⟨h1, by rw [h1]; exact h2.2⟩)
  let K : HField → Set ℂ := fun h => if h ∈ Ω₁ then Cod (points (k₁.dom h)) else univ
  have hKin : ∀ h ∈ Ω₁, K h = Cod (points (k₁.dom h)) := fun h hh => ite_eq_left hh
  have hKout : ∀ h ∉ Ω₁, K h = univ := fun h hh => ite_eq_right hh
  have hKcl : ∀ h, IsClosed (K h) := fun h => by
    by_cases hh : h ∈ Ω₁
    · rw [hKin h hh]; exact (isOpen_dsk (k₁.dom h).isOpen).isClosed_compl
    · rw [hKout h hh]; exact isClosed_univ
  have hKc : ∀ h, IsPreconnected (K h) := fun h => by
    by_cases hh : h ∈ Ω₁
    · rw [hKin h hh]; exact conn_cod (k₁.dom h).isOpen (wdw_sub _) (hΩ h hh).2
    · rw [hKout h hh]; exact isPreconnected_univ
  have hKm : ∀ (a : ℂ) (t : ℝ), MeasurableSet[(readSigma P F₁)] {h | Disjoint (closedBall a t) (K h)} := fun a t => by
    have e : {h | Disjoint (closedBall a t) (K h)} =
        (Ω₁ ∩ {h | closedBall a t ⊆ ball 0 1 ∧ cayInv '' closedBall a t ⊆ points (k₁.dom h)}) ∪
          (Ω₁ᶜ ∩ {_h | closedBall a t = ∅}) := by
      ext h
      by_cases hh : h ∈ Ω₁
      · simp only [mem_ofPred_eq, hKin h hh, disjoint_cod, mem_union, mem_inter_iff, hh, true_and, mem_compl_iff,
          not_true_eq_false, false_and, or_false]
      · simp only [mem_ofPred_eq, hKout h hh, disjoint_univ, mem_union, mem_inter_iff, hh, false_and, mem_compl_iff,
          not_false_eq_true, true_and, false_or]
    rw [e]
    refine (hΩm.inter ?_).union (hΩm.compl.inter (@MeasurableSet.const _ (readSigma P F₁) _))
    by_cases hb : closedBall a t ⊆ ball 0 1
    · have hc : IsCompact (cayInv '' closedBall a t) :=
        (isCompact_closedBall a t).image_of_continuousOn (continuousOn_cayInv.mono hb)
      have : MeasurableSet[readSigma P F₁] {h | cayInv '' closedBall a t ⊆ points (k₁.dom h)} :=
        k₁.measurable_dom (N4_7Inv.measurableSet_compact_sub hc)
      simpa only [hb, true_and] using this
    · simpa only [hb, false_and] using (@MeasurableSet.const _ (readSigma P F₁) False)
  -- the uniformizations
  have hex : ∀ n : ℕ, ∃ G : HField → ℂ → ℂ, (∀ z ∈ ball (0 : ℂ) 1, Measurable[(readSigma P F₁)] fun h => G h z) ∧
      ∀ h ∈ cellOK 0 1 (ratDiscCenter n) K,
        IsConformalBijection (G h) (ball 0 1) (cell 0 1 (ratDiscCenter n) (K h)) := by
    intro n
    obtain ⟨G, h1, h2⟩ := @exists_cell_map HField (readSigma P F₁) K hKcl hKc hKm 0 1 (ratDiscCenter n)
    exact ⟨G, h1, fun x hx => (h2 x hx).1⟩
  choose Gs hGm hGb using hex
  have hOKm : ∀ n, MeasurableSet[(readSigma P F₁)] (cellOK 0 1 (ratDiscCenter n) K) := fun n =>
    @measurableSet_cellOK HField (readSigma P F₁) K hKcl hKm 0 1 (ratDiscCenter n)
  have hout : ∀ h, ¬ K h ⊆ closedBall 0 1 := fun h hsub => by
    have h2 : (2 : ℂ) ∈ K h := by
      by_cases hh : h ∈ Ω₁
      · rw [hKin h hh]
        intro h3
        have := mem_ball_zero_iff.1 h3.1
        norm_num at this
      · rw [hKout h hh]; trivial
    have := mem_closedBall_zero_iff.1 (hsub h2)
    norm_num at this
  have hdisk : ∀ h ∈ Ω₁, ∀ n, h ∈ cellOK 0 1 (ratDiscCenter n) K → Disk (H \ S₁ (F₁ h)) (cayInv ∘ Gs n h) := by
    intro h hh n hn
    have h1 := hGb n h hn
    rw [hKin h hh] at h1
    rw [← (hΩ h hh).1]
    exact disk_of_cell (k₁.dom h).isOpen (wdw_sub _) h1
  -- one chart
  let ch : ℕ → ℚ → ℚ → HField → ℂ → ℂ := fun n a ρ h => (halfDisk ρ).indicator (cayInv ∘ Gs n h ∘ discChart a)
  have hche : ∀ n a ρ h, EqOn (ch n a ρ h) ((cayInv ∘ Gs n h) ∘ discChart a) (halfDisk ρ) := fun n a ρ h w hw =>
    indicator_of_mem hw _
  have hone : ∀ (n : ℕ) (a ρ : ℚ), 0 < ρ → ∀ᵐ h ∂P, h ∈ Ω₁ ∩ cellOK 0 1 (ratDiscCenter n) K →
      MapsTo (ch n a ρ h) (halfDisk ρ) (points (k.dom h)) →
        ∀ u ∈ Ioo 0 (ρ : ℝ), oddAcross u (hvalue (M h - T h) ∘ ch n a ρ h) := by
    intro n a ρ hρ
    refine one_chart (fun G₁ G _ P b h M₁ M A B f r => N25_5Fin.n25_5_of G₁ G P b h M₁ M A B f r) hle
      (N30_2Ker.readSigma_le F) (b := .proper hWin m) aemeasurable_id (B := k.dom) ?_ (k₁.split m) (k.split m) ?_
      (hΩm.inter (hOKm n)) ?_
    · filter_upwards [k₁.points_dom, k.points_dom, hS] with h h1 h2 h3
      refine ⟨?_, wdw_sub _⟩
      show points (k.dom h) ⊆ points (k₁.dom h)
      rw [h1, h2]
      exact sdiff_subset_sdiff_right h3.1
    · intro w
      by_cases hw : w ∈ halfDisk ρ
      · simp only [ch, indicator_of_mem hw]
        exact measurable_cayInv.comp (hGm n _ (mapsTo_discChart _ hw.1))
      · simp only [ch, indicator_of_notMem hw]
        exact measurable_const
    · refine ae_of_all _ fun h hh => ?_
      have h0 := (hdisk h hh.1 n hh.2).bank a (ρ := ρ) (by exact_mod_cast hρ)
      rw [← (hΩ h hh.1).1] at h0
      obtain ⟨h1, h2, h3, h4, h5⟩ := h0
      have hfeq := hche n a ρ h
      refine ⟨h1, h2.congr hfeq, h3.congr hfeq.symm, h4.congr hfeq.symm, fun t ht L hL hLc => ?_⟩
      filter_upwards [h5 t ht L hL hLc, self_mem_nhdsWithin] with w hw hwr
      rwa [hfeq hwr]
  have hall : ∀ᵐ h ∂P, ∀ (n : ℕ) (a ρ : ℚ), 0 < ρ → h ∈ Ω₁ ∩ cellOK 0 1 (ratDiscCenter n) K →
      MapsTo (ch n a ρ h) (halfDisk ρ) (points (k.dom h)) →
        ∀ u ∈ Ioo 0 (ρ : ℝ), oddAcross u (hvalue (M h - T h) ∘ ch n a ρ h) := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun a => ae_all_iff.2 fun ρ => ?_
    by_cases hρ : 0 < ρ
    · exact (hone n a ρ hρ).mono fun h hh _ => hh
    · exact ae_of_all _ fun h hh => absurd hh hρ
  filter_upwards [hall, hΩ1, hS, k.points_dom, k.isOpen, k.harm, k₁.harm] with h a1 a2 a3 a4 a5 a6 a7 r f hf hB s hs
  obtain ⟨g₁, b1, b2⟩ := a7
  obtain ⟨g₂, c1, c2⟩ := a6
  have hsub : H \ S (F h) ⊆ H \ S₁ (F₁ h) := sdiff_subset_sdiff_right a3.1
  have b1' : Harmonic (H \ S (F h)) g₁ := fun w hw => b1 w (hsub hw)
  have b2' : Represents (T h) (H \ S (F h)) g₁ := fun φ hφ => b2 φ (hφ.trans hsub)
  have hharm : Harmonic (H \ S (F h)) (hvalue (M h - T h)) := fun w hw => by
    refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2 ((c1 w hw).sub (b1' w hw))
    filter_upwards [a5.mem_nhds hw] with v hv
    exact N27_3K1.hvalue_sub a5 sdiff_subset c1 b1' c2 b2' hv
  refine odd_all (Ψ := fun n => cayInv ∘ Gs n h) (N := {n | h ∈ cellOK 0 1 (ratDiscCenter n) K})
    (fun n hn => hdisk h a2 n hn) ?_ a5 hharm ?_ hf hB hs
  · intro J hJ hJc hJo hJn
    rw [← (hΩ h a2).1] at hJ
    obtain ⟨n, hn, h1⟩ := cover_cells (wdw_sub _) (Gs := fun n => Gs n h) (fun n hn => by
      have := hGb n h ⟨by rw [hKin h a2]; exact hn, hout h⟩
      rwa [hKin h a2] at this) hJ hJc hJo hJn
    exact ⟨n, ⟨by rw [hKin h a2]; exact hn, hout h⟩, h1⟩
  · intro n hn a ρ hρ hmaps u hu
    have hρ' : MapsTo (ch n a ρ h) (halfDisk ρ) (points (k.dom h)) := by
      rw [a4]; exact hmaps.congr (hche n a ρ h).symm
    refine oddAcross_congr (fun w hw => ?_) (a1 n a ρ hρ ⟨a2, hn⟩ hρ' u hu)
    show hvalue _ (ch n a ρ h w) = hvalue _ _
    rw [hche n a ρ h (halfDisk_mono hu.2.le hw)]

end IGBlueprint.Lib.N43_5Fin
