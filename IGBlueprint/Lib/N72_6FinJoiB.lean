import IGBlueprint.Lib.N72_6FinJoiA

/-!
# Node 72.6, `JoinStep`: the banks which the finer record misses

`oddO` is `N43_5Fin.oddStep` for a field on any standard Borel probability space.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Function TopologicalSpace
open scoped Classical
open SupercriticalConformalCovariance (IsConformalBijection)

namespace IGBlueprint.Lib.N72_6Fin.Gra

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_5Fin
open IGBlueprint.Lib.N30_2Fin
open InteractingSLE (ratDiscCenter ratDiscRadius exists_ratDisc)

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField}

/-- **The missed banks, as `N43_5Fin.oddStep`.** -/
theorem oddO {m : ℂ → ℝ} {Y₁ Y : Type} [MeasurableSpace Y₁] [MeasurableSpace Y] {F₁ : Ω → Y₁} {F : Ω → Y} {S₁ : Y₁ → Set ℂ} {S : Y → Set ℂ} {T M : Ω → HField}
    (hfd : GFF P h m) (k₁ : KernO P h F₁ S₁ T) (k : KernO P h F S M) (hle : readSigma P F₁ ≤ readSigma P F)
    (hS : ∀ᵐ ω ∂P, S₁ (F₁ ω) ⊆ S (F ω) ∧ IsConnected ((pt '' (H \ S₁ (F₁ ω)))ᶜ)) :
    ∀ᵐ ω ∂P, inheritsOn (H \ S₁ (F₁ ω)) (H \ S (F ω)) (T ω) (M ω) := by
  have hP : IsProbabilityMeasure P := hfd.1
  have hhm : Measurable h := hfd.2.1
  -- the event on which the first open set is good
  obtain ⟨Ω₁, hΩm, hΩ1, hΩ⟩ := exists_event (P := P) (F := F₁)
    (p := fun ω => points (k₁.dom ω) = H \ S₁ (F₁ ω) ∧ IsConnected (pt '' points (k₁.dom ω))ᶜ) (by
      filter_upwards [k₁.points_dom, hS] with ω h1 h2
      exact ⟨h1, by rw [h1]; exact h2.2⟩)
  let K : Ω → Set ℂ := fun ω => if ω ∈ Ω₁ then Cod (points (k₁.dom ω)) else univ
  have hKin : ∀ ω ∈ Ω₁, K ω = Cod (points (k₁.dom ω)) := fun ω hh => ite_eq_left hh
  have hKout : ∀ ω ∉ Ω₁, K ω = univ := fun ω hh => ite_eq_right hh
  have hKcl : ∀ ω, IsClosed (K ω) := fun ω => by
    by_cases hh : ω ∈ Ω₁
    · rw [hKin ω hh]; exact (isOpen_dsk (k₁.dom ω).isOpen).isClosed_compl
    · rw [hKout ω hh]; exact isClosed_univ
  have hKc : ∀ ω, IsPreconnected (K ω) := fun ω => by
    by_cases hh : ω ∈ Ω₁
    · rw [hKin ω hh]; exact conn_cod (k₁.dom ω).isOpen (wdw_sub _) (hΩ ω hh).2
    · rw [hKout ω hh]; exact isPreconnected_univ
  have hKm : ∀ (a : ℂ) (t : ℝ), MeasurableSet[(readSigma P F₁)] {ω | Disjoint (closedBall a t) (K ω)} := fun a t => by
    have e : {ω | Disjoint (closedBall a t) (K ω)} =
        (Ω₁ ∩ {ω | closedBall a t ⊆ ball 0 1 ∧ cayInv '' closedBall a t ⊆ points (k₁.dom ω)}) ∪
          (Ω₁ᶜ ∩ {_h | closedBall a t = ∅}) := by
      ext ω
      by_cases hh : ω ∈ Ω₁
      · simp only [mem_ofPred_eq, hKin ω hh, disjoint_cod, mem_union, mem_inter_iff, hh, true_and, mem_compl_iff,
          not_true_eq_false, false_and, or_false]
      · simp only [mem_ofPred_eq, hKout ω hh, disjoint_univ, mem_union, mem_inter_iff, hh, false_and, mem_compl_iff,
          not_false_eq_true, true_and, false_or]
    rw [e]
    refine (hΩm.inter ?_).union (hΩm.compl.inter (@MeasurableSet.const _ (readSigma P F₁) _))
    by_cases hb : closedBall a t ⊆ ball 0 1
    · have hc : IsCompact (cayInv '' closedBall a t) :=
        (isCompact_closedBall a t).image_of_continuousOn (continuousOn_cayInv.mono hb)
      have : MeasurableSet[readSigma P F₁] {ω | cayInv '' closedBall a t ⊆ points (k₁.dom ω)} :=
        k₁.measurable_dom (N4_7Inv.measurableSet_compact_sub hc)
      simpa only [hb, true_and] using this
    · simpa only [hb, false_and] using (@MeasurableSet.const _ (readSigma P F₁) False)
  -- the uniformizations
  have hex : ∀ n : ℕ, ∃ G : Ω → ℂ → ℂ, (∀ z ∈ ball (0 : ℂ) 1, Measurable[(readSigma P F₁)] fun ω => G ω z) ∧
      ∀ ω ∈ cellOK 0 1 (ratDiscCenter n) K,
        IsConformalBijection (G ω) (ball 0 1) (cell 0 1 (ratDiscCenter n) (K ω)) := by
    intro n
    obtain ⟨G, h1, h2⟩ := @exists_cell_map Ω (readSigma P F₁) K hKcl hKc hKm 0 1 (ratDiscCenter n)
    exact ⟨G, h1, fun x hx => (h2 x hx).1⟩
  choose Gs hGm hGb using hex
  have hOKm : ∀ n, MeasurableSet[(readSigma P F₁)] (cellOK 0 1 (ratDiscCenter n) K) := fun n =>
    @measurableSet_cellOK Ω (readSigma P F₁) K hKcl hKm 0 1 (ratDiscCenter n)
  have hout : ∀ ω, ¬ K ω ⊆ closedBall 0 1 := fun ω hsub => by
    have h2 : (2 : ℂ) ∈ K ω := by
      by_cases hh : ω ∈ Ω₁
      · rw [hKin ω hh]
        intro h3
        have := mem_ball_zero_iff.1 h3.1
        norm_num at this
      · rw [hKout ω hh]; trivial
    have := mem_closedBall_zero_iff.1 (hsub h2)
    norm_num at this
  have hdisk : ∀ ω ∈ Ω₁, ∀ n, ω ∈ cellOK 0 1 (ratDiscCenter n) K → Disk (H \ S₁ (F₁ ω)) (cayInv ∘ Gs n ω) := by
    intro ω hh n hn
    have h1 := hGb n ω hn
    rw [hKin ω hh] at h1
    rw [← (hΩ ω hh).1]
    exact disk_of_cell (k₁.dom ω).isOpen (wdw_sub _) h1
  -- one chart
  let ch : ℕ → ℚ → ℚ → Ω → ℂ → ℂ := fun n a ρ ω => (halfDisk ρ).indicator (cayInv ∘ Gs n ω ∘ discChart a)
  have hche : ∀ n a ρ ω, EqOn (ch n a ρ ω) ((cayInv ∘ Gs n ω) ∘ discChart a) (halfDisk ρ) := fun n a ρ ω w hw =>
    indicator_of_mem hw _
  have hone : ∀ (n : ℕ) (a ρ : ℚ), 0 < ρ → ∀ᵐ ω ∂P, ω ∈ Ω₁ ∩ cellOK 0 1 (ratDiscCenter n) K →
      MapsTo (ch n a ρ ω) (halfDisk ρ) (points (k.dom ω)) →
        ∀ u ∈ Ioo 0 (ρ : ℝ), oddAcross u (hvalue (M ω - T ω) ∘ ch n a ρ ω) := by
    intro n a ρ hρ
    refine one_chart (fun G₁ G _ P b ω M₁ M A B f r => N25_5Fin.n25_5_of G₁ G P b ω M₁ M A B f r) hle
      (N30_2Ker.readSigma_le F) (b := .proper hWin m) hhm.aemeasurable (B := k.dom) ?_ (k₁.split hhm m) (k.split hhm m) ?_
      (hΩm.inter (hOKm n)) ?_
    · filter_upwards [k₁.points_dom, k.points_dom, hS] with ω h1 h2 h3
      refine ⟨?_, wdw_sub _⟩
      show points (k.dom ω) ⊆ points (k₁.dom ω)
      rw [h1, h2]
      exact sdiff_subset_sdiff_right h3.1
    · intro w
      by_cases hw : w ∈ halfDisk ρ
      · simp only [ch, indicator_of_mem hw]
        exact measurable_cayInv.comp (hGm n _ (mapsTo_discChart _ hw.1))
      · simp only [ch, indicator_of_notMem hw]
        exact measurable_const
    · refine ae_of_all _ fun ω hh => ?_
      have h0 := (hdisk ω hh.1 n hh.2).bank a (ρ := ρ) (by exact_mod_cast hρ)
      rw [← (hΩ ω hh.1).1] at h0
      obtain ⟨h1, h2, h3, h4, h5⟩ := h0
      have hfeq := hche n a ρ ω
      refine ⟨h1, h2.congr hfeq, h3.congr hfeq.symm, h4.congr hfeq.symm, fun t ht L hL hLc => ?_⟩
      filter_upwards [h5 t ht L hL hLc, self_mem_nhdsWithin] with w hw hwr
      rwa [hfeq hwr]
  have hall : ∀ᵐ ω ∂P, ∀ (n : ℕ) (a ρ : ℚ), 0 < ρ → ω ∈ Ω₁ ∩ cellOK 0 1 (ratDiscCenter n) K →
      MapsTo (ch n a ρ ω) (halfDisk ρ) (points (k.dom ω)) →
        ∀ u ∈ Ioo 0 (ρ : ℝ), oddAcross u (hvalue (M ω - T ω) ∘ ch n a ρ ω) := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun a => ae_all_iff.2 fun ρ => ?_
    by_cases hρ : 0 < ρ
    · exact (hone n a ρ hρ).mono fun ω hh _ => hh
    · exact ae_of_all _ fun ω hh => absurd hh hρ
  filter_upwards [hall, hΩ1, hS, k.points_dom, k.isOpen, k.harm, k₁.harm] with ω a1 a2 a3 a4 a5 a6 a7 r f hf hB s hs
  obtain ⟨g₁, b1, b2⟩ := a7
  obtain ⟨g₂, c1, c2⟩ := a6
  have hsub : H \ S (F ω) ⊆ H \ S₁ (F₁ ω) := sdiff_subset_sdiff_right a3.1
  have b1' : Harmonic (H \ S (F ω)) g₁ := fun w hw => b1 w (hsub hw)
  have b2' : Represents (T ω) (H \ S (F ω)) g₁ := fun φ hφ => b2 φ (hφ.trans hsub)
  have hharm : Harmonic (H \ S (F ω)) (hvalue (M ω - T ω)) := fun w hw => by
    refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2 ((c1 w hw).sub (b1' w hw))
    filter_upwards [a5.mem_nhds hw] with v hv
    exact N27_3K1.hvalue_sub a5 sdiff_subset c1 b1' c2 b2' hv
  refine odd_all (Ψ := fun n => cayInv ∘ Gs n ω) (N := {n | ω ∈ cellOK 0 1 (ratDiscCenter n) K})
    (fun n hn => hdisk ω a2 n hn) ?_ a5 hharm ?_ hf hB hs
  · intro J hJ hJc hJo hJn
    rw [← (hΩ ω a2).1] at hJ
    obtain ⟨n, hn, h1⟩ := cover_cells (wdw_sub _) (Gs := fun n => Gs n ω) (fun n hn => by
      have := hGb n ω ⟨by rw [hKin ω a2]; exact hn, hout ω⟩
      rwa [hKin ω a2] at this) hJ hJc hJo hJn
    exact ⟨n, ⟨by rw [hKin ω a2]; exact hn, hout ω⟩, h1⟩
  · intro n hn a ρ hρ hmaps u hu
    have hρ' : MapsTo (ch n a ρ ω) (halfDisk ρ) (points (k.dom ω)) := by
      rw [a4]; exact hmaps.congr (hche n a ρ ω).symm
    refine oddAcross_congr (fun w hw => ?_) (a1 n a ρ hρ ⟨a2, hn⟩ hρ' u hu)
    show hvalue _ (ch n a ρ ω w) = hvalue _ _
    rw [hche n a ρ ω (halfDisk_mono hu.2.le hw)]

end IGBlueprint.Lib.N72_6Fin.Gra
