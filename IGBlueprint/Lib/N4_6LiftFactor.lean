import IGBlueprint.Lib.N1_1Lift
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N6_3Cut

/-! Uniqueness of a continuous lifted curve when each chart fibre is totally
disconnected, and the uniquely lifted values are dense on the image curve's clock.
The clock removes any constant pieces in the two parametrizations. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N4_6LiftFactor

open IGBlueprint IGBlueprint.Lib.N1_1 IGBlueprint.Lib.N4_3Rep
local notation "I" => unitInterval

/-- The original path factors continuously through the clock of its image, because
an interval on which the image is constant runs in a connected chart fibre. -/
theorem exists_factor_of_fibres {f : SphereMap} {K : Set Sph} {p : RawCurve}
    (hK : IsCompact K) (hf : ContinuousOn f K) (hp : ∀ u, p u ∈ K)
    (hfib : ∀ y : Sph, IsTotallyDisconnected (K ∩ f ⁻¹' {y}))
    (hL : 0 < Curve.clock (N17_2Chart.comp f p hf hp) 1) :
    ∃ G : RawCurve, (∀ t : I, G (Phi (N17_2Chart.comp f p hf hp) t) = p t) ∧
      Curve.ofRaw G = Curve.ofRaw p ∧ ∀ u : I, G u ∈ K ∧
        f (G u) = ((Curve.ofRaw p).map f).rep u := by
  let q := N17_2Chart.comp f p hf hp
  have hconst (a b : I) (hab : a ≤ b) (h : Phi q a = Phi q b) : p a = p b := by
    have hpre : IsPreconnected (p '' Icc a b) := isPreconnected_Icc.image p p.continuous.continuousOn
    have hsub : p '' Icc a b ⊆ K ∩ f ⁻¹' {f (p a)} := by
      rintro _ ⟨t,ht,rfl⟩
      exact ⟨hp t,const_of_Phi_eq hL hab h ht⟩
    exact hfib _ _ hsub hpre ⟨a,⟨le_rfl,hab⟩,rfl⟩ ⟨b,⟨hab,le_rfl⟩,rfl⟩
  have hconst' (a b : I) (h : Phi q a = Phi q b) : p a = p b := by
    rcases le_total a b with hab | hab
    · exact hconst a b hab h
    · exact (hconst b a hab h.symm).symm
  obtain ⟨G,hGc,hG⟩ := exists_lift_Phi hL p.continuous hconst'
  let G' : RawCurve := ⟨G,hGc⟩
  refine ⟨G',hG,?_,?_⟩
  · symm
    exact N6_3.ofRaw_comp_mono (Phi_continuous q) (Phi_mono q) (Phi_zero q hL) (Phi_one q hL)
      fun t => (hG t).symm
  · intro u
    obtain ⟨t,rfl⟩ := Phi_surj q hL u
    rw [show G' (Phi q t) = p t from hG t,N17_2Chart.map_ofRaw hK hp hf,rep_ofRaw_Phi hL]
    exact ⟨hp t,rfl⟩

/-- Equality of the image curves and uniqueness on a dense set of their canonical
parameters imply equality of the lifted curves. -/
theorem lift_eq_of_dense_unique {f : SphereMap} {K : Set Sph} {c d : Curve}
    (hK : IsCompact K) (hf : ContinuousOn f K) (hc : c.trace ⊆ K) (hd : d.trace ⊆ K)
    (hfib : ∀ y : Sph, IsTotallyDisconnected (K ∩ f ⁻¹' {y}))
    (hLc : 0 < Curve.clock (N17_2Chart.comp f c.rep hf (fun u => hc (N17_2Chart.rep_mem_trace c u))) 1)
    (hLd : 0 < Curve.clock (N17_2Chart.comp f d.rep hf (fun u => hd (N17_2Chart.rep_mem_trace d u))) 1)
    (he : c.map f = d.map f)
    (hden : Dense {u : I | ∀ x ∈ K, ∀ y ∈ K, f x = (d.map f).rep u → f y = (d.map f).rep u → x = y}) : c = d := by
  obtain ⟨C,_,hCc,hCf⟩ := exists_factor_of_fibres hK hf (fun u => hc (N17_2Chart.rep_mem_trace c u)) hfib hLc
  obtain ⟨D,_,hDd,hDf⟩ := exists_factor_of_fibres hK hf (fun u => hd (N17_2Chart.rep_mem_trace d u)) hfib hLd
  have hEq : EqOn C D {u : I | ∀ x ∈ K, ∀ y ∈ K, f x = (d.map f).rep u → f y = (d.map f).rep u → x = y} := by
    intro t ht
    have hCeq := (hCf t).2
    have hDeq := (hDf t).2
    rw [N1_2.ofRaw_rep (N4_3Rep.hasRep c),he] at hCeq
    rw [N1_2.ofRaw_rep (N4_3Rep.hasRep d)] at hDeq
    exact ht (C t) (hCf t).1 (D t) (hDf t).1 hCeq hDeq
  have hcl := hEq.closure C.continuous D.continuous
  rw [hden.closure_eq] at hcl
  have hCD : C = D := ContinuousMap.ext fun u => hcl (mem_univ u)
  rw [← N1_2.ofRaw_rep (N4_3Rep.hasRep c),← hCc,hCD,hDd,N1_2.ofRaw_rep (N4_3Rep.hasRep d)]

end IGBlueprint.Lib.N4_6LiftFactor
