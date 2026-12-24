import IGBlueprint.Lib.N43_5FinOddP

/-!
# Node 78.1, `LineStep`, 1: 25.5 for two records, on an event of the first one

`odd_on`: `N43_5Fin.oddStep` with the condition "the removed set of the first record is attached to the outside" only on an event of this record. The proof is that of
`N43_5Fin.oddStep`; on the other fields no component is used.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Function
open scoped Classical
open SupercriticalConformalCovariance (IsConformalBijection)

namespace IGBlueprint.Lib.N78_Mzg

open IGBlueprint IGBlueprint.Lib.N30_2Fin IGBlueprint.Lib.N43_5Fin
open InteractingSLE (ratDiscCenter ratDiscRadius exists_ratDisc)

/-- **`N43_5Fin.OddStep` on an event** `A` of the coarser record: only there its removed set has to be attached. -/
theorem odd_on (P : Measure HField) (m : ℂ → ℝ) {Y₁ Y : Type} [MeasurableSpace Y₁] [MeasurableSpace Y] (F₁ : HField → Y₁) (F : HField → Y)
    (S₁ : Y₁ → Set ℂ) (S : Y → Set ℂ) (T M : HField → HField) (hfd : GFF P id m) (k₁ : Kern P F₁ S₁ T) (k : Kern P F S M)
    (hle : readSigma P F₁ ≤ readSigma P F) (hS : ∀ᵐ h ∂P, S₁ (F₁ h) ⊆ S (F h)) {A : Set HField} (hAm : MeasurableSet[readSigma P F₁] A)
    (hA : ∀ᵐ h ∂P, h ∈ A → IsConnected ((pt '' (H \ S₁ (F₁ h)))ᶜ)) :
    ∀ᵐ h ∂P, h ∈ A → inheritsOn (H \ S₁ (F₁ h)) (H \ S (F h)) (T h) (M h) := by
  have hP : IsProbabilityMeasure P := hfd.1
  -- the event on which the first open set is good
  obtain ⟨Ω₀, hΩm₀, hΩ1₀, hΩ₀⟩ := exists_event (P := P) (F := F₁)
    (p := fun h => points (k₁.dom h) = H \ S₁ (F₁ h) ∧ (h ∈ A → IsConnected (pt '' points (k₁.dom h))ᶜ)) (by
      filter_upwards [k₁.points_dom, hA] with h h1 h2
      exact ⟨h1, by rw [h1]; exact h2⟩)
  obtain ⟨Ω₁, hΩd⟩ : ∃ Ω₁, Ω₁ = Ω₀ ∩ A := ⟨_, rfl⟩
  have hΩm : MeasurableSet[readSigma P F₁] Ω₁ := hΩd ▸ hΩm₀.inter hAm
  have hΩ1 : ∀ᵐ h ∂P, h ∈ A → h ∈ Ω₁ := hΩ1₀.mono fun h a b => hΩd ▸ ⟨a, b⟩
  have hΩ : ∀ h ∈ Ω₁, points (k₁.dom h) = H \ S₁ (F₁ h) ∧ IsConnected (pt '' points (k₁.dom h))ᶜ := fun h hh => by
    rw [hΩd] at hh; exact ⟨(hΩ₀ h hh.1).1, (hΩ₀ h hh.1).2 hh.2⟩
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
      exact sdiff_subset_sdiff_right h3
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
  filter_upwards [hall, hΩ1, hS, k.points_dom, k.isOpen, k.harm, k₁.harm] with h a1 a2' a3 a4 a5 a6 a7 hhA r f hf hB s hs
  have a2 := a2' hhA
  obtain ⟨g₁, b1, b2⟩ := a7
  obtain ⟨g₂, c1, c2⟩ := a6
  have hsub : H \ S (F h) ⊆ H \ S₁ (F₁ h) := sdiff_subset_sdiff_right a3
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

end IGBlueprint.Lib.N78_Mzg
