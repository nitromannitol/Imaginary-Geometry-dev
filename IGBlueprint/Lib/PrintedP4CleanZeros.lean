import IGBlueprint.Lib.PrintedP11BounceMeet
import IGBlueprint.Lib.PrintedP4CleanCone
import IGBlueprint.Lib.PrintedP4CleanPair
import IGBlueprint.Lib.PrintedP4NoRetrace
import IGBlueprint.S28Graph

/-!
Theorem 1.9 of Imaginary Geometry IV for two lines which both start at the conical singularity,
at any two angles and coupled in any way: they stay together for as long as both go on, and neither
runs back along itself.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.PrintedIV.Domain

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- A line from the singularity does not leave another one once it runs on it. -/
theorem cone_zeros_noLeaving (b : Background) (p : Seed) (hp : p.good) (hk : p.q < 4)
    (hb : b.fits p) [IsProbabilityMeasure P] (h : Ω → Fld b.U) (hl : HasLawOn P h b.law)
    (θ₁ θ₂ : ℝ) (γ₁ γ₂ : Ω → Ray)
    (hr₁ : RaySample b p P 0 θ₁ h γ₁) (hr₂ : RaySample b p P 0 θ₂ h γ₂) :
    ∀ᵐ x ∂P, NoLeaving univ (Passage.fromRay b.U 0 (γ₁ x) p θ₁)
      (Passage.fromRay b.U 0 (γ₂ x) p θ₂) := by
  have fine₁ := ae_fine IGBlueprint.Lib.N22_1Fin.n22_1_of IGBlueprint.Lib.N23_1Fin.n23_1 hp hk hb hr₁
  have fine₂ := ae_fine IGBlueprint.Lib.N22_1Fin.n22_1_of IGBlueprint.Lib.N23_1Fin.n23_1 hp hk hb hr₂
  filter_upwards [fine₁, fine₂,
    IGBlueprint.Lib.P11Bounce.two_lines_rule_log hp hk hb hl θ₁ θ₂ γ₁ γ₂ hr₁ hr₂] with x f g rule
  have R := rule f g
  set A := Passage.fromRay b.U 0 (γ₁ x) p θ₁ with hA
  set B := Passage.fromRay b.U 0 (γ₂ x) p θ₂ with hB
  set L : ℝ → ℂ := Ray.logPath (around b.U 0) (γ₁ x) with hL
  set M : ℝ → ℂ := Ray.logPath (around b.U 0) (γ₂ x) with hM
  have pA : ∀ m : ℤ, IsPath (Passage.fromRay b.U 0 (γ₁ x) p θ₁ m) := fun m => f.isPath
  have pB : IsPath B := g.isPath
  have hLc : ContinuousOn L A.I := (f.logArc 0).cont.congr fun r _ => by
    show L r = deck 0 (L r)
    simp [deck]
  have hMc : ContinuousOn M B.I := (g.logArc 0).cont.congr fun r _ => by
    show M r = deck 0 (M r)
    simp [deck]
  have same : ∀ m : ℤ, (Passage.fromRay b.U 0 (γ₁ x) p θ₁ m).pos = A.pos := fun m => by
    funext s
    show Complex.exp (deck m _) + 0 = Complex.exp (deck 0 _) + 0
    rw [IGBlueprint.Lib.N29_1.exp_deck, IGBlueprint.Lib.N29_1.exp_deck]
  have posA : ∀ s, A.pos s = Complex.exp (L s) := fun s => by
    show Complex.exp (deck 0 _) + 0 = _
    rw [add_zero, IGBlueprint.Lib.N29_1.exp_deck]
  have posB : ∀ t, B.pos t = Complex.exp (M t) := fun t => by
    show Complex.exp (deck 0 _) + 0 = _
    rw [add_zero, IGBlueprint.Lib.N29_1.exp_deck]
  intro s hs t ht he hrun S hS hsS hGS T hT htT
  -- the turn of the first line which matches the common point
  obtain ⟨m, hm⟩ : ∃ m : ℤ, deck m (L s) = M t := by
    have h1 : Complex.exp (M t) = Complex.exp (L s) := by
      rw [← posA, ← posB]; exact he.symm
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
    refine ⟨m, ?_⟩
    rw [hm, deck]
    congr 1
    simp [fullTurn]
    ring
  have hpiece : (Passage.fromRay b.U 0 (γ₁ x) p θ₁ m).piece = A.piece := by
    funext a c
    simp only [Passage.piece, same m]
  have hrun' : RunsOn (Passage.fromRay b.U 0 (γ₁ x) p θ₁ m) B s t := by
    intro d hd
    rw [same m]
    exact hrun d hd
  have key := noLeavingAt p.q univ (Passage.fromRay b.U 0 (γ₁ x) p θ₁ m) B isOpen_univ (pA m).ord
    pB.ord (pA m).arc pB.arc s hs t ht (fun y hy z hz hyz _ hlink => by
      obtain ⟨p', q, f₁, g₁, hpq, hf, hg, hfp, hgp, hfq, hgq, hfm, hgm, heq⟩ := hlink
      -- the turn stays the same along a common stretch
      have hm' : deck m (L y) = M z := by
        rw [← hfq, ← hgq]
        refine eq_of_exp_eq_along (f := fun r => deck m (L (f₁ r))) (g := fun r => M (g₁ r)) hpq
          ((hLc.comp hf hfm).add continuousOn_const) (hMc.comp hg hgm) (fun r hr => ?_)
          (by show deck m (L (f₁ p')) = M (g₁ p'); rw [hfp, hgp]; exact hm)
        rw [IGBlueprint.Lib.N29_1.exp_deck, ← posA, ← posB, ← same m]
        exact heq r hr
      have e0 : deck 0 (M z) = M z := by simp [deck]
      exact (R m 0 y z ((pA m).arc y hy) (pB.arc z hz) (hm'.trans e0.symm)).1)
    (by rw [same m]; exact he) hrun' S hS hsS (fun _ _ => mem_univ _) T hT htT
  rw [hpiece] at key
  exact key

/-- **Theorem 1.9, shared stretches, both lines from the singularity.** -/
theorem theorem_1_9_cone_stretches_zeros (k α β : ℝ) (hk : flowing k) (hα : -chi k < α)
    (b : Background) (hb : b.fits (Seed.flow k α β)) [IsProbabilityMeasure P]
    (h : Ω → Fld b.U) (θ₁ : ℝ) (γ₁ : Ω → Ray) (hh : HasLawOn P h b.law)
    (hγ : RaySample b (Seed.flow k α β) P 0 θ₁ h γ₁)
    (θ₂ : ℝ) (γ₂ : Ω → Ray) (hγ₂ : RaySample b (Seed.flow k α β) P 0 θ₂ h γ₂) :
    ∀ᵐ x ∂P, CleanPair (Passage.fromRay b.U 0 (γ₁ x) (Seed.flow k α β) θ₁)
      (Passage.fromRay b.U 0 (γ₂ x) (Seed.flow k α β) θ₂) := by
  obtain ⟨hp, -⟩ := IGBlueprint.n28_3 k α β hk hα
  have hq : (Seed.flow k α β).q < 4 := hk.2
  filter_upwards [cone_zeros_noLeaving b _ hp hq hb h hh θ₁ θ₂ γ₁ γ₂ hγ hγ₂,
    cone_zeros_noLeaving b _ hp hq hb h hh θ₂ θ₁ γ₂ γ₁ hγ₂ hγ,
    noRetrace_ray hp hq hb P 0 θ₁ 0 h γ₁ hγ, noRetrace_ray hp hq hb P 0 θ₂ 0 h γ₂ hγ₂]
    with x l₁ l₂ r₁ r₂
  exact ⟨l₁, l₂, r₁, r₂⟩

end IGBlueprint.PrintedIV

#print axioms IGBlueprint.PrintedIV.theorem_1_9_cone_stretches_zeros
