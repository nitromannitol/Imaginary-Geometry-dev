import IGBlueprint.Lib.PrintedP8dEvery
import IGBlueprint.Lib.PrintedP4SharedAt
import IGBlueprint.Lib.N29_12FinOne

/-!
# Theorem 1.9, shared stretches: the line from the singularity and a line off it

The line from the singularity and a line started at another point do not separate once one of them
runs on the other. The rule at every contact is the one for this pair; both lines are paths.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV

open IGBlueprint IGBlueprint.Lib.N28_2Fin

/-- The line started away from the singularity: its logarithm is continuous and it has an arc at
every positive time. -/
theorem ae_offGraph_line (b : Background) (p : Seed) (u : ℂ) (v : ℝ) (hp : p.good) (hk : p.q < 4)
    (hb : b.fits p) (hu : Complex.exp u ∈ points b.U) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (h : Ω → Fld b.U) (hl : HasLawOn P h b.law) :
    ∀ᵐ x ∂P, Continuous (offGraph b p u v (h x)).u ∧ Arcs (offGraph b p u v (h x)).passage := by
  have hsp := IGBlueprint.Lib.N29_12Fin.part_one IGBlueprint.Lib.N29_12Fin.frozen27_3
    IGBlueprint.Lib.N29_12Fin.frozen27_5 IGBlueprint.n28_2 hp hk hb v hu
  have key : ∀ᵐ f ∂b.law, Continuous (offGraph b p u v f).u ∧ Arcs (offGraph b p u v f).passage :=
    hsp.2.mono fun f hf => ⟨hf.1.1.1, fun s hs => hf.1.1.2.2.2.1 s hs⟩
  rw [← hl.2] at key
  exact ae_of_ae_map hl.1 key

/-- A continuous difference of two logarithms of one point, which vanishes once, vanishes. -/
theorem eq_of_exp_eq_along {p q : ℝ} {f g : ℝ → ℂ} (hpq : p ≤ q) (hf : ContinuousOn f (Icc p q))
    (hg : ContinuousOn g (Icc p q)) (he : ∀ r ∈ Icc p q, Complex.exp (f r) = Complex.exp (g r))
    (h0 : f p = g p) : f q = g q := by
  by_contra hne
  have hgap : ∀ r ∈ Icc p q, f r ≠ g r → 2 * π ≤ ‖f r - g r‖ := by
    intro r hr hr0
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (he r hr)
    have hn0 : n ≠ 0 := fun e => hr0 (by simp [hn, e])
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
    have h2 : ‖f r - g r‖ = |(n : ℝ)| * (2 * π) := by
      rw [hn, add_sub_cancel_left, norm_mul, Complex.norm_intCast]
      simp [abs_of_pos Real.pi_pos]
    rw [h2]
    exact le_mul_of_one_le_left (by positivity) h1
  have hπ : π ∈ Icc (‖f p - g p‖) (‖f q - g q‖) := by
    refine ⟨by rw [h0, sub_self, norm_zero]; exact Real.pi_pos.le, ?_⟩
    have := hgap q (right_mem_Icc.2 hpq) hne
    linarith [Real.pi_pos]
  obtain ⟨r, hr, hrπ⟩ := intermediate_value_Icc hpq (hf.sub hg).norm hπ
  have hrπ' : ‖f r - g r‖ = π := hrπ
  by_cases h : f r = g r
  · rw [h, sub_self, norm_zero] at hrπ'
    exact Real.pi_pos.ne' hrπ'.symm
  · have := hgap r hr h
    linarith [Real.pi_pos]

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- The line from the singularity and a line off it do not separate once they run together. -/
theorem cone_off_noLeaving (b : Background) (p : Seed) (u : ℂ) (v : ℝ) (hp : p.good) (hk : p.q < 4)
    (hb : b.fits p) (h₀ : 0 ∈ points b.U) (hu : Complex.exp u ∈ points b.U)
    [IsProbabilityMeasure P] (h : Ω → Fld b.U) (θ : ℝ) (γ : Ω → Ray)
    (hl : HasLawOn P h b.law) (hr : RaySample b p P 0 θ h γ) :
    ∀ᵐ x ∂P,
      let A := Passage.fromRay b.U 0 (γ x) p θ
      let B := (offGraph b p u v (h x)).passage
      NoLeaving univ A B ∧ NoLeaving univ B A := by
  have hfine := ae_fine IGBlueprint.Lib.N22_1Fin.n22_1_of IGBlueprint.Lib.N23_1Fin.n23_1 hp hk hb hr
  filter_upwards [hfine, P8d.conic_zero_off_rule_every b p u v hp hk hb h₀ hu P h θ γ hl hr,
    ae_offGraph_line b p u v hp hk hb hu h hl] with x f hrule hB
  intro A B
  obtain ⟨j, hj⟩ := hrule
  obtain ⟨hBu, hBa⟩ := hB
  set F := offGraph b p u v (h x) with hF
  set B' : Passage := { F.passage with offset := -v + j * period p.q } with hB'
  set L : ℝ → ℂ := Ray.logPath (around b.U 0) (γ x) with hL
  have pA : ∀ m : ℤ, IsPath (Passage.fromRay b.U 0 (γ x) p θ m) := fun m => f.isPath
  have pB : B'.I.OrdConnected := ordConnected_Ioi
  have aB : Arcs B' := fun s hs => hBa s hs
  have hLc : ContinuousOn L A.I := (f.logArc 0).cont.congr fun r _ => by
    show L r = deck 0 (L r)
    simp [deck]
  have same : ∀ m : ℤ, (Passage.fromRay b.U 0 (γ x) p θ m).pos = A.pos := fun m => by
    funext s
    show Complex.exp (deck m _) + 0 = Complex.exp (deck 0 _) + 0
    rw [IGBlueprint.Lib.N29_1.exp_deck, IGBlueprint.Lib.N29_1.exp_deck]
  have posA : ∀ s, A.pos s = Complex.exp (L s) := fun s => by
    show Complex.exp (deck 0 _) + 0 = _
    rw [add_zero, IGBlueprint.Lib.N29_1.exp_deck]
  -- the turn of the line from `0` which matches a common point
  have turn : ∀ s t, A.pos s = B.pos t → ∃ m : ℤ, deck m (L s) = F.u t := by
    intro s t he
    have h1 : Complex.exp (F.u t) = Complex.exp (L s) := by
      rw [← posA]; exact he.symm
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
    refine ⟨m, ?_⟩
    rw [hm, deck]
    congr 1
    simp [fullTurn]
    ring
  -- the turn stays the same along a common stretch
  have along : ∀ (m : ℤ) (p' q : ℝ) (f₁ g₁ : ℝ → ℝ), p' ≤ q → ContinuousOn f₁ (Icc p' q) →
      ContinuousOn g₁ (Icc p' q) → MapsTo f₁ (Icc p' q) A.I →
      (∀ r ∈ Icc p' q, A.pos (f₁ r) = B.pos (g₁ r)) → deck m (L (f₁ p')) = F.u (g₁ p') →
      deck m (L (f₁ q)) = F.u (g₁ q) := by
    intro m p' q f₁ g₁ hpq hf hg hmaps he h0
    refine eq_of_exp_eq_along (f := fun r => deck m (L (f₁ r))) (g := fun r => F.u (g₁ r)) hpq
      ?_ (hBu.comp_continuousOn hg) (fun r hr => ?_) h0
    · exact (hLc.comp hf hmaps).add continuousOn_const
    · rw [IGBlueprint.Lib.N29_1.exp_deck, ← posA]
      exact he r hr
  constructor
  · intro s hs t ht he hrun S hS hsS hGS T hT htT
    obtain ⟨m, hm⟩ := turn s t he
    have hpos := same m
    have hpiece : (Passage.fromRay b.U 0 (γ x) p θ m).piece = A.piece := by
      funext a c
      simp only [Passage.piece, hpos]
    have hrun' : RunsOn (Passage.fromRay b.U 0 (γ x) p θ m) B' s t := by
      intro d hd
      rw [hpos]
      exact hrun d hd
    have key := noLeavingAt p.q univ (Passage.fromRay b.U 0 (γ x) p θ m) B' isOpen_univ (pA m).ord
      pB (pA m).arc aB s hs t ht (fun y hy z hz hyz _ hlink => by
        obtain ⟨p', q, f₁, g₁, hpq, hf, hg, hfp, hgp, hfq, hgq, hfm, -, heq⟩ := hlink
        have hm' : deck m (L y) = F.u z := by
          rw [← hfq, ← hgq]
          refine along m p' q f₁ g₁ hpq hf hg hfm (fun r hr => ?_) (by rw [hfp, hgp]; exact hm)
          rw [← hpos]
          exact heq r hr
        exact (hj m).1 y z ⟨(pA m).arc y hy, aB z hz, hyz⟩ hm')
      (by rw [hpos]; exact he) hrun' S hS hsS (fun _ _ => mem_univ _) T hT htT
    rw [hpiece] at key
    exact key
  · intro t ht s hs he hrun T hT htT hGT S hS hsS
    obtain ⟨m, hm⟩ := turn s t he.symm
    have hpos := same m
    have hpiece : (Passage.fromRay b.U 0 (γ x) p θ m).piece = A.piece := by
      funext a c
      simp only [Passage.piece, hpos]
    have hrun' : RunsOn B' (Passage.fromRay b.U 0 (γ x) p θ m) t s := by
      intro d hd
      rw [hpos]
      exact hrun d hd
    have key := noLeavingAt p.q univ B' (Passage.fromRay b.U 0 (γ x) p θ m) isOpen_univ pB
      (pA m).ord aB (pA m).arc t ht s hs (fun z hz y hy hzy _ hlink => by
        obtain ⟨p', q, f₁, g₁, hpq, hf, hg, hfp, hgp, hfq, hgq, -, hgm, heq⟩ := hlink
        have hm' : deck m (L y) = F.u z := by
          rw [← hfq, ← hgq]
          refine along m p' q g₁ f₁ hpq hg hf hgm (fun r hr => ?_) (by rw [hfp, hgp]; exact hm)
          rw [← hpos]
          exact (heq r hr).symm
        exact (hj m).2 z y ⟨aB z hz, (pA m).arc y hy, hzy⟩ hm'.symm)
      (by rw [hpos]; exact he) hrun' T hT htT (fun _ _ => mem_univ _) S hS hsS
    rw [hpiece] at key
    exact key

end IGBlueprint.PrintedIV

#print axioms IGBlueprint.PrintedIV.cone_off_noLeaving
