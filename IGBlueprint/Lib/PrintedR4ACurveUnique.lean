import InteractingSLE.Frozen.Spec.IsFilling
import QuantumZipper.Proofs.RS.HullBasics

/-!
# The hulls fix the curve

Two continuous paths whose fillings are, at every time, the hulls of one continuous driving function
are equal. At a time where the first path reaches a new boundary point of the hull, the second is at
the same point, and such times are dense.
-/

set_option autoImplicit false

open Set Filter Topology
open QuantumZipper (H fwdHull)
open InteractingSLE
open scoped NNReal

namespace IGBlueprint.PrintedIV.R4A

/-- A point of the upper half plane in the closure of a component of the complement of a compact
set, and not in that component, lies in the set. -/
theorem mem_of_mem_closure_component {A : Set ℂ} (hA : IsClosed A) {z p : ℂ} (hp : p ∈ H)
    (hcl : p ∈ closure (connectedComponentIn (H \ A) z))
    (hnot : p ∉ connectedComponentIn (H \ A) z) : p ∈ A := by
  by_contra hpA
  have hH : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  have hO : IsOpen (H \ A) := hH.sdiff hA
  have hpm : p ∈ H \ A := ⟨hp, hpA⟩
  obtain ⟨q, hq1, hq2⟩ := mem_closure_iff.1 hcl (connectedComponentIn (H \ A) p)
    hO.connectedComponentIn (mem_connectedComponentIn hpm)
  apply hnot
  rw [connectedComponentIn_eq hq2, ← connectedComponentIn_eq hq1]
  exact mem_connectedComponentIn hpm

theorem curve_eq_of_fillings {w : ℝ → ℝ} (hw : Continuous w) (hw0 : w 0 = 0) {T : ℝ}
    {g₁ g₂ : ℝ → ℂ} (hg₁ : ContinuousOn g₁ (Ico 0 T)) (hg₂ : ContinuousOn g₂ (Ico 0 T))
    (h₁ : ∀ t ∈ Ico 0 T, IsFilling (fwdHull w t) (g₁ '' Icc 0 t))
    (h₂ : ∀ t ∈ Ico 0 T, IsFilling (fwdHull w t) (g₂ '' Icc 0 t)) :
    EqOn g₁ g₂ (Ico 0 T) := by
  have hmono : ∀ {s t : ℝ}, s ≤ t → fwdHull w s ⊆ fwdHull w t := fun h =>
    (QuantumZipper.fwdHull_mono (W := w)).1 h
  have hcpt : ∀ {g : ℝ → ℂ}, ContinuousOn g (Ico 0 T) → ∀ t ∈ Ico 0 T,
      IsClosed (g '' Icc 0 t) := fun hg t ht =>
    (isCompact_Icc.image_of_continuousOn (hg.mono (Icc_subset_Ico_right ht.2))).isClosed
  -- a point of the upper half plane on the path lies in the hull
  have hin : ∀ {g : ℝ → ℂ} {t : ℝ}, IsFilling (fwdHull w t) (g '' Icc 0 t) → ∀ p ∈ H,
      p ∈ g '' Icc 0 t → p ∈ fwdHull w t := by
    intro g t h p hp hpA
    obtain ⟨⟨z, -, e⟩, -⟩ := h
    by_contra hpK
    have h1 : p ∈ H \ fwdHull w t := ⟨hp, hpK⟩
    rw [← e] at h1
    exact (connectedComponentIn_subset _ _ h1).2 hpA
  -- a boundary point of the hull lies on the path
  have hbd : ∀ {g : ℝ → ℂ}, ContinuousOn g (Ico 0 T) → ∀ t ∈ Ico 0 T,
      IsFilling (fwdHull w t) (g '' Icc 0 t) → ∀ p ∈ H, p ∈ fwdHull w t →
      p ∈ closure (H \ fwdHull w t) → p ∈ g '' Icc 0 t := by
    intro g hg t ht h p hp hpK hcl
    obtain ⟨⟨z, -, e⟩, -⟩ := h
    refine mem_of_mem_closure_component (z := z) (hcpt hg t ht) hp ?_ ?_
    · rwa [e]
    · rw [e]; exact fun h => h.2 hpK
  set D : Set ℝ := {t | t ∈ Ico 0 T ∧ g₁ t = g₂ t} with hD
  have hdense : ∀ a b : ℝ, 0 ≤ a → a < b → b < T → ∃ t ∈ D, a < t ∧ t ≤ b := by
    intro a b ha hab hbT
    have haI : a ∈ Ico 0 T := ⟨ha, hab.trans hbT⟩
    have hbI : b ∈ Ico 0 T := ⟨ha.trans hab.le, hbT⟩
    obtain ⟨p, hp, hpcl, hpb, hpa⟩ : ∃ p ∈ H, p ∈ closure (H \ fwdHull w b) ∧
        p ∈ fwdHull w b ∧ p ∉ fwdHull w a := by
      obtain ⟨q, hqb, hqa⟩ := Set.exists_of_ssubset
        (QuantumZipper.RS.fwdHull_ssubset hw hw0 ha hab)
      have hqH : q ∈ H := (QuantumZipper.fwdHull_mono (W := w)).2 b hqb
      obtain ⟨⟨za, -, ea⟩, -⟩ := h₁ a haI
      obtain ⟨⟨zb, hzb, -⟩, -⟩ := h₁ b hbI
      have hconn : IsPreconnected (H \ fwdHull w a) := by
        rw [← ea]; exact isPreconnected_connectedComponentIn
      have hsub : H \ fwdHull w b ⊆ H \ fwdHull w a :=
        sdiff_subset_sdiff_right (hmono hab.le)
      have hopen : IsOpen (H \ fwdHull w b) := by
        obtain ⟨⟨z, -, e⟩, -⟩ := h₁ b hbI
        have hH : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
        rw [← e]; exact (hH.sdiff (hcpt hg₁ b hbI)).connectedComponentIn
      by_contra hne
      have hcl : closure (H \ fwdHull w b) ∩ (H \ fwdHull w a) ⊆ H \ fwdHull w b := by
        rintro p ⟨hpcl, hpH, hpa⟩
        refine ⟨hpH, fun hpb => hne ⟨p, hpH, hpcl, hpb, hpa⟩⟩
      have hall := hconn.subset_of_closure_inter_subset hopen ⟨zb, hsub hzb, hzb⟩ hcl
      exact (hall ⟨hqH, hqa⟩).2 hqb
    have hpim := hbd hg₁ b hbI (h₁ b hbI) p hp hpb hpcl
    set S : Set ℝ := Icc 0 b ∩ g₁ ⁻¹' {p} with hS
    have hSc : IsClosed S :=
      (hg₁.mono (Icc_subset_Ico_right hbT)).preimage_isClosed_of_isClosed isClosed_Icc
        isClosed_singleton
    have hSne : S.Nonempty := by
      obtain ⟨s, hs, e⟩ := hpim
      exact ⟨s, hs, e⟩
    have hSbd : BddBelow S := ⟨0, fun s hs => hs.1.1⟩
    set t := sInf S with htdef
    have htS : t ∈ S := hSc.csInf_mem hSne hSbd
    have htb : t ≤ b := htS.1.2
    have htI : t ∈ Ico 0 T := ⟨htS.1.1, htb.trans_lt hbT⟩
    have htp : g₁ t = p := htS.2
    have hpt : p ∈ fwdHull w t := hin (h₁ t htI) p hp ⟨t, ⟨htI.1, le_rfl⟩, htp⟩
    have hat : a < t := by
      by_contra h
      exact hpa (hmono (not_lt.1 h) hpt)
    have hclt : ∀ s ≤ b, p ∈ closure (H \ fwdHull w s) := fun s hs =>
      closure_mono (sdiff_subset_sdiff_right (hmono hs)) hpcl
    have hp2 := hbd hg₂ t htI (h₂ t htI) p hp hpt (hclt t htb)
    obtain ⟨r, hr, e⟩ := hp2
    have hrI : r ∈ Ico 0 T := ⟨hr.1, hr.2.trans_lt htI.2⟩
    have hpr : p ∈ fwdHull w r := hin (h₂ r hrI) p hp ⟨r, ⟨hr.1, le_rfl⟩, e⟩
    have htr : t ≤ r := by
      have h3 := hbd hg₁ r hrI (h₁ r hrI) p hp hpr (hclt r (hr.2.trans htb))
      obtain ⟨s, hs, e'⟩ := h3
      exact (csInf_le hSbd (show s ∈ S from ⟨⟨hs.1, hs.2.trans (hr.2.trans htb)⟩, e'⟩)).trans hs.2
    have hrt : r = t := le_antisymm hr.2 htr
    refine ⟨t, ⟨htI, ?_⟩, hat, htb⟩
    rw [htp, ← hrt, e]
  intro x hx
  have hxcl : x ∈ closure D := by
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    set b := min (x + ε / 2) ((x + T) / 2) with hb
    have hxb : x < b := lt_min (by linarith) (by linarith [hx.2])
    have hbT : b < T := (min_le_right _ _).trans_lt (by linarith [hx.2])
    obtain ⟨t, ht, hat, htb⟩ := hdense x b hx.1 hxb hbT
    refine ⟨t, ht, ?_⟩
    have h1 : t ≤ x + ε / 2 := htb.trans (min_le_left _ _)
    rw [Real.dist_eq, abs_of_nonpos (by linarith)]
    linarith
  have hsub : D ⊆ Ico 0 T := fun t ht => ht.1
  have h1 : ContinuousWithinAt g₁ D x := (hg₁ x hx).mono hsub
  have h2 : ContinuousWithinAt g₂ D x := (hg₂ x hx).mono hsub
  haveI : (𝓝[D] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hxcl
  exact tendsto_nhds_unique_of_eventuallyEq h1 h2
    (eventually_nhdsWithin_of_forall fun t ht => ht.2)

end IGBlueprint.PrintedIV.R4A
