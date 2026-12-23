import IGBlueprint.S73ChangesData
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.Lib.N14_1RecordLimit
import IGBlueprint.Lib.N11_1FinFinA
import IGBlueprint.Lib.N62_7FinCrv
import IGBlueprint.Lib.N1_1Mirror
import IGBlueprint.Lib.N3_2

/-!
# 77.5: reversing and inverting a curve

Facts used for the two stubs of a path: the second stub is the inverted reverse of a prefix of the inverted
reverse of the path.
-/

set_option autoImplicit false

noncomputable section

open Set

namespace IGBlueprint.Lib.N77_5Stubs

open IGBlueprint IGBlueprint.Lib

/-- A continuous map respects prefixes. -/
theorem prefix_map {c d : Curve} (h : c.Prefix d) {f : Sph → Sph} (hf : Continuous f) :
    (c.map f).Prefix (d.map f) := by
  have hc := N1_2.continuousOn_run d
  rw [← N62_7Fin.ofFun_run d] at h
  obtain ⟨s, hs, rfl⟩ := (N11_1FinFin.prefix_iff hc).1 h
  rw [N11_1FinFin.map_upTo hs.1 (hc.mono (Icc_subset_Icc_right hs.2)) hf.continuousOn]
  exact (N11_1FinFin.prefix_iff (hf.comp_continuousOn hc)).2 ⟨s, hs, rfl⟩

/-- Inverting and reversing twice changes nothing. -/
theorem invertedReverse_invol (A : Curve) : invertedReverse (invertedReverse A) = A := by
  have hi := SphereTopology.continuous_invert
  unfold invertedReverse
  rw [N3_2.rev_map (c := A.rev) isCompact_univ (subset_univ _) hi.continuousOn, N14_1.rev_rev_curve,
    N73_1Fin.map_map_univ A hi hi,
    show (invert ∘ invert : SphereMap) = id from funext SphereTopology.invert_invert]
  exact N1_1.map_id A

theorem rev_eq (A : Curve) : A.rev = (invertedReverse A).map invert := by
  have hi := SphereTopology.continuous_invert
  unfold invertedReverse
  rw [N73_1Fin.map_map_univ A.rev hi hi,
    show (invert ∘ invert : SphereMap) = id from funext SphereTopology.invert_invert]
  exact (N1_1.map_id A.rev).symm

/-- A prefix of the inverted reverse is, turned back, a final piece. -/
theorem invertedReverse_prefix {C A : Curve} (h : C.Prefix (invertedReverse A)) :
    (invertedReverse C).rev.Prefix A.rev := by
  have hi := SphereTopology.continuous_invert
  have h1 : (invertedReverse C).rev = C.map invert := by
    unfold invertedReverse
    rw [N3_2.rev_map (c := C.rev) isCompact_univ (subset_univ _) hi.continuousOn, N14_1.rev_rev_curve]
  rw [h1, rev_eq A]
  exact prefix_map h hi

/-- A point visited once stays visited once after reversing and inverting. -/
theorem visits_invertedReverse (B : Curve) (q : Sph) (c : ℝ) (h : B.times q = {c}) :
    (invertedReverse B).visits (invert q) = 1 := by
  have hi := SphereTopology.continuous_invert
  have hB := N1_2.continuousOn_run B
  have hF : ContinuousOn (fun s => B.run (1 + (0 - 1) * s)) unitInterval :=
    hB.comp (by fun_prop) fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hrev : B.rev = Curve.ofFun (fun s => B.run (1 + (0 - 1) * s)) := rfl
  obtain ⟨φ, -, -, hφI, -, -, hsur, hφ⟩ := N11_1FinFin.clock_exists hF
  rw [← hrev] at hφ
  have hG : ContinuousOn (invert ∘ B.rev.run) unitInterval :=
    hi.comp_continuousOn (N1_2.continuousOn_run B.rev)
  have hA : invertedReverse B = Curve.ofFun (invert ∘ B.rev.run) := rfl
  obtain ⟨ψ, -, -, hψI, -, -, hψs, hψ⟩ := N11_1FinFin.clock_exists hG
  rw [← hA] at hψ
  have hc : c ∈ B.times q := by rw [h]; rfl
  have h1c : 1 - c ∈ unitInterval := ⟨by linarith [hc.1.2], by linarith [hc.1.1]⟩
  have hval : ∀ s : ℝ, 1 + (0 - 1) * s = 1 - s := fun s => by ring
  have htimes : (invertedReverse B).times (invert q) = {ψ (φ (1 - c))} := by
    ext t
    constructor
    · rintro ⟨ht, htp⟩
      obtain ⟨u, hu, rfl⟩ := hψs t ht
      rw [hψ u hu] at htp
      obtain ⟨s, hs, rfl⟩ := hsur u hu
      have h2 : invert (B.run (1 - s)) = invert q := by
        have h3 : invert (B.rev.run (φ s)) = invert q := htp
        rwa [hφ s hs, hval] at h3
      have h4 : B.run (1 - s) = q := by
        have := congrArg invert h2
        rwa [SphereTopology.invert_invert, SphereTopology.invert_invert] at this
      have h5 : 1 - s ∈ B.times q := ⟨⟨by linarith [hs.2], by linarith [hs.1]⟩, h4⟩
      rw [h] at h5
      have h6 : s = 1 - c := by
        have : 1 - s = c := h5
        linarith
      subst h6
      rfl
    · rintro rfl
      have hu := hφI h1c
      refine ⟨hψI hu, ?_⟩
      rw [hψ _ hu]
      show invert (B.rev.run (φ (1 - c))) = invert q
      rw [hφ _ h1c, hval, sub_sub_cancel, hc.2]
  unfold Curve.visits
  rw [htimes, encard_singleton]

end IGBlueprint.Lib.N77_5Stubs
