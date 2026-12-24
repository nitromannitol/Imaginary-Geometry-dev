import IGBlueprint.Lib.N35_1Growth
import IGBlueprint.Lib.P6bDefs

/-!
The growth ray of one view in the inverted domain (`GrowthStmt`): the stopped rays are consistent
and admissible, they form one path, each stopped path lies in a compact part of the domain, and the
path leaves every compact part. This is `N35_1Growth` for a general domain.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.P6b
open IGBlueprint IGBlueprint.Lib.N35_1

section Path

variable {W : Window} {X : Ray}

private theorem exhauster_mono (hex : Exhausts W (exhauster W)) {n m : ℕ} (h : n ≤ m) :
    points (exhauster W n) ⊆ points (exhauster W m) := by
  have hstep : ∀ i, points (exhauster W i) ⊆ points (exhauster W (i+1)) := fun i =>
    subset_closure.trans (hex.1 i).2.2
  exact monotone_nat_of_le_succ (f := fun i => points (exhauster W i)) hstep h

variable (hex : Exhausts W (exhauster W)) (hc : Ray.consistent (exhauster W) X)
  (ha : ∀ n, (X n).admissibleTo ((X n).exitTime (exhauster W n)))

include hex ha in
private theorem eventually_inside (n m : ℕ) :
    ∃ b : ℝ, ∀ s ≤ b, (X m).η s ∈ points (exhauster W n) := by
  have h : Tendsto (X m).η atBot (𝓝 0) := (ha m).1.1
  have hn : points (exhauster W n) ∈ 𝓝 (0 : ℂ) :=
    (exhauster W n).isOpen.mem_nhds (hex.1 n).1.1
  exact eventually_atBot.1 (h hn)

include hex hc ha in
/-- A stopped ray is the next one, stopped at the exit of the smaller window. -/
private theorem endTime_step (n : ℕ) :
    Ray.endTime W X n ≤ Ray.endTime W X (n+1) ∧
      ∀ s ≤ Ray.endTime W X n, (X n).η s = (X (n+1)).η s := by
  set τ := (X n).exitTime (exhauster W n) with hτ
  set τ' := (X (n+1)).exitTime (exhauster W (n+1)) with hτ'
  set σ := (X (n+1)).exitTime (exhauster W n) with hσ
  have heq : ∀ s, (X n).η s = (X (n+1)).η (min σ s) := by
    intro s
    rw [← (hc n).2]
    rfl
  have hout : (X n).η τ ∉ points (exhauster W n) := (hc n).1.1
  have hin : ∀ s < τ, (X n).η s ∈ points (exhauster W n) := (hc n).1.2.1
  have hout' : (X (n+1)).η τ' ∉ points (exhauster W n) := fun h =>
    (hc (n+1)).1.1 (exhauster_mono hex (Nat.le_succ n) h)
  obtain ⟨b, hb⟩ := eventually_inside hex ha n (n+1)
  set E := {s : ℝ | (X (n+1)).η s ∉ points (exhauster W n)} with hE
  have hbdd : BddBelow E := ⟨b, fun s hs => (lt_of_not_ge fun h => hs (hb s h)).le⟩
  have hτ'E : τ' ∈ E := hout'
  have hσle : σ ≤ τ' := csInf_le hbdd hτ'E
  have hclosed : IsClosed (Iic τ' ∩ (X (n+1)).η ⁻¹' (points (exhauster W n))ᶜ) :=
    ((ha (n+1)).1.2.2.1).preimage_isClosed_of_isClosed isClosed_Iic
      (exhauster W n).isOpen.isClosed_compl
  have hσmem : σ ∈ E := by
    have h1 : sInf (Iic τ' ∩ E) ∈ Iic τ' ∩ E :=
      hclosed.csInf_mem ⟨τ', self_mem_Iic, hτ'E⟩ (hbdd.mono inter_subset_right)
    have h2 : σ ≤ sInf (Iic τ' ∩ E) := csInf_le hbdd h1.2
    have h3 : sInf (Iic τ' ∩ E) ≤ σ := by
      refine le_csInf ⟨τ', hτ'E⟩ fun s hs => ?_
      rcases le_total s τ' with h | h
      · exact csInf_le (hbdd.mono inter_subset_right) ⟨h, hs⟩
      · exact h1.1.trans h
    rw [le_antisymm h2 h3]
    exact h1.2
  have hτσ : τ = σ := by
    rcases lt_trichotomy τ σ with h | h | h
    · have hτE : τ ∈ E := by
        have hv := heq τ
        rw [min_eq_right h.le] at hv
        change (X (n+1)).η τ ∉ points (exhauster W n)
        rw [← hv]
        exact hout
      exact absurd (csInf_le hbdd hτE) (not_le.2 h)
    · exact h
    · have hv := heq σ
      rw [min_self] at hv
      exact absurd (hv ▸ hin σ h) hσmem
  refine ⟨?_, fun s hs => ?_⟩
  · change τ ≤ τ'
    rw [hτσ]
    exact hσle
  · have hs' : s ≤ σ := hτσ ▸ (show s ≤ τ from hs)
    rw [heq s, min_eq_right hs']

include hex hc ha in
private theorem endTime_le {n m : ℕ} (h : n ≤ m) :
    Ray.endTime W X n ≤ Ray.endTime W X m ∧
      ∀ s ≤ Ray.endTime W X n, (X n).η s = (X m).η s := by
  induction h with
  | refl => exact ⟨le_rfl, fun _ _ => rfl⟩
  | @step m _ ih =>
    have hs := endTime_step hex hc ha m
    exact ⟨ih.1.trans hs.1, fun s h => (ih.2 s h).trans (hs.2 s (h.trans ih.1))⟩

include hex hc ha in
/-- Up to the exit of level `n` the path of the ray is the path of its `n`-th stopped ray. -/
private theorem atPoint_eq {n : ℕ} {s : ℝ} (hs : s ≤ Ray.endTime W X n) :
    Ray.atPoint W 0 X s = (X n).η s := by
  have h0 : around W 0 = W := by
    unfold around
    split_ifs with h
    · exact h.symm
    · refine TopologicalSpace.Opens.ext ?_
      change interior {w : ℂ | w + 0 ∈ points W} = points W
      simp only [add_zero, ofPred_mem_eq]
      exact (show IsOpen (points W) from W.isOpen).interior_eq
  set m := sInf {m | s ≤ Ray.endTime W X m} with hm
  have hmn : m ≤ n := Nat.sInf_le hs
  have hsm : s ≤ Ray.endTime W X m := Nat.sInf_mem (s := {m | s ≤ Ray.endTime W X m}) ⟨n, hs⟩
  have h1 : Ray.atPoint W 0 X s = (X m).η s := by
    unfold Ray.atPoint Ray.atClock
    rw [h0, add_zero, ← hm]
    change (X m).η (min s s) = (X m).η s
    rw [min_self]
  rw [h1]
  exact (endTime_le hex hc ha hmn).2 s hsm

include hex hc ha in
/-- Up to the exit of a level the path stays in the closure of that level. -/
private theorem atPoint_mem (n : ℕ) :
    ∀ s ≤ Ray.endTime W X n, Ray.atPoint W 0 X s ∈ closure (points (exhauster W n)) := by
  intro s hs
  rw [atPoint_eq hex hc ha hs]
  have hcont : ContinuousOn (X n).η (Iic (Ray.endTime W X n)) := (ha n).1.2.2.1
  rcases lt_or_eq_of_le hs with h | h
  · exact subset_closure ((hc n).1.2.1 s h)
  · have hw : ContinuousWithinAt (X n).η (Iio s) s :=
      (hcont s hs).mono fun u hu => (le_of_lt hu).trans hs
    have h1 : (X n).η s ∈ closure ((X n).η '' Iio s) :=
      hw.mem_closure_image (by rw [closure_Iio]; exact self_mem_Iic)
    refine closure_mono ?_ h1
    rintro _ ⟨u, hu, rfl⟩
    exact (hc n).1.2.1 u (lt_of_lt_of_le hu h.le)

include hex hc ha in
/-- The path leaves every compact part of the domain, and stays outside for some time. -/
private theorem atPoint_leaves {K : Set ℂ} (hK : IsCompact K) (hKW : K ⊆ points W) :
    ∃ n u₀, u₀ < Ray.endTime W X n ∧
      ∀ u, u₀ < u → u ≤ Ray.endTime W X n → Ray.atPoint W 0 X u ∉ K := by
  have hsub : K ⊆ ⋃ n, points (exhauster W n) := by
    rw [hex.2]
    exact hKW
  obtain ⟨n, hn⟩ := hK.elim_directed_cover (fun n => points (exhauster W n))
    (fun n => (exhauster W n).isOpen) hsub
    (Monotone.directed_le fun _ _ h => exhauster_mono hex h)
  have hfar : (X n).η (Ray.endTime W X n) ∈ Kᶜ := fun h => (hc n).1.1 (hn h)
  have hcont : ContinuousWithinAt (X n).η (Iic (Ray.endTime W X n)) (Ray.endTime W X n) :=
    (ha n).1.2.2.1 _ self_mem_Iic
  have hev : ∀ᶠ u in 𝓝[≤] (Ray.endTime W X n), (X n).η u ∈ Kᶜ :=
    hcont.eventually (hK.isClosed.isOpen_compl.mem_nhds hfar)
  obtain ⟨u₀, hu₀, h⟩ := mem_nhdsLE_iff_exists_Ioc_subset.1 hev
  refine ⟨n, u₀, hu₀, fun u h1 h2 => ?_⟩
  rw [atPoint_eq hex hc ha h2]
  exact h ⟨h1, h2⟩

end Path

/-- **The growth ray of a view in the inverted domain.** -/
theorem growthStmt (h1 : DomainStmt) : GrowthStmt := by
  intro U a m hD
  obtain ⟨hop, hprop, -⟩ := h1 U a m hD
  have hDt : points (Dt U a) = dt U a := hop.interior_eq
  have hex : Exhausts (Dt U a) (exhauster (Dt U a)) :=
    Classical.epsilon_spec
      ((n22_1 (ordinaryInversion 2) (Dt U a) (nu a m 0) good_inversion (hprop 0)).2.1)
  refine ⟨hex, ?_, ?_⟩
  · intro c Ω _ P X H hlaw
    have hn := n22_1 (ordinaryInversion 2) (Dt U a) (nu a m c) good_inversion (hprop c)
    have hmax : Maximal (ordinaryInversion 2) (Dt U a) (nu a m c) (exhauster (Dt U a))
        (maximal (ordinaryInversion 2) (Dt U a) (nu a m c)) :=
      Classical.epsilon_spec (hn.2.2.1 _ hex).exists
    obtain ⟨-, hcons, hlevel⟩ := hmax
    have hstop : ∀ n, ∀ᵐ y ∂maximal (ordinaryInversion 2) (Dt U a) (nu a m c),
        (y.1 n).admissibleTo ((y.1 n).exitTime (exhauster (Dt U a) n)) := by
      intro n
      have hpres : ExitPrescription (ordinaryInversion 2) (nu a m c) (exhauster (Dt U a) n)
          (exitJoint (ordinaryInversion 2) (nu a m c) (exhauster (Dt U a) n) (Dt U a)) :=
        Classical.epsilon_spec (hn.1 _ (hex.1 n).1).1.exists
      have h := hpres.2.1
      rw [← (hlevel n).2] at h
      exact (ae_of_ae_map (hlevel n).1 h).mono fun y hy => hy.2.1
    have hall : ∀ᵐ y ∂maximal (ordinaryInversion 2) (Dt U a) (nu a m c),
        Ray.consistent (exhauster (Dt U a)) y.1 ∧
          ∀ n, (y.1 n).admissibleTo ((y.1 n).exitTime (exhauster (Dt U a) n)) :=
      hcons.and (ae_all_iff.2 hstop)
    rw [← hlaw.2] at hall
    exact ae_of_ae_map hlaw.1 hall
  · intro X hc ha
    refine ⟨fun n k h => endTime_le hex hc ha h, fun n s hs => atPoint_eq hex hc ha hs,
      fun n => ?_, fun K hK hKW => atPoint_leaves hex hc ha hK (by rwa [hDt])⟩
    exact ⟨closure (points (exhauster (Dt U a) n)), (hex.1 n).1.2.2.1,
      hDt ▸ (hex.1 n).1.2.2.2, atPoint_mem hex hc ha n⟩

end IGBlueprint.Lib.P6b
