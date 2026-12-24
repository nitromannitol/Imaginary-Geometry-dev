import IGBlueprint.S29Off
import IGBlueprint.S27Common
import IGBlueprint.Lib.PrintedP8dInteger

/-!
# The contact rule for the line from the singularity and a line started away from it

`conic_zero_off_rule`, in both orders. The line from `exp u` has around every positive time the
germ of a seed flow of a disc, with one integer for its heights (`off_integer`). The line from `0`
keeps the contact rule with the seed flows (`diskSeeds_rule_line`), and the two clauses pass
through germs (`meet_near`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV.P8d

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N29_12Fin IGBlueprint.PrintedP8d

/-- A line from `0` (angle `θ`) and a line from `exp u ≠ 0` (height `v`) of one field. A contact is
two times at which the two logarithms agree after `m` turns of the line from `0`. One integer `j`
fixes the chosen arguments of the second line. -/
theorem conic_zero_off_rule (b : Background) (p : Seed) (u : ℂ) (v : ℝ)
    (hp : p.good) (hk : p.q < 4) (hb : b.fits p) (h₀ : 0 ∈ points b.U)
    (hu : Complex.exp u ∈ points b.U)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → Fld b.U) (θ : ℝ) (γ : Ω → Ray)
    (hl : HasLawOn P h b.law) (hr : RaySample b p P 0 θ h γ) :
    ∀ᵐ x ∂P, ∃ j : ℤ, ∀ m : ℤ,
      let A := Passage.fromRay b.U 0 (γ x) p θ m
      let F := offGraph b p u v (h x)
      let B : Passage := { F.passage with offset := -v + j * period p.q }
      let z := fun s => deck m (Ray.logPath (around b.U 0) (γ x) s)
      (∀ s t, A.freshAt B s t → z s = F.u t →
        (A.sameIn B s t → A.matchedIn B p.q s t ∧ A.matchedOut B p.q s t) ∧
        (¬ A.sameIn B s t → A.rule B p.q s t)) ∧
      (∀ s t, B.freshAt A s t → F.u s = z t →
        (B.sameIn A s t → B.matchedIn A p.q s t ∧ B.matchedOut A p.q s t) ∧
        (¬ B.sameIn A s t → B.rule A p.q s t)) := by
  classical
  have hk' : flowing p.q := ⟨hp.1, hk⟩
  have hχ : chi p.q ≠ 0 := by
    have h2 : p.σ ≠ 0 := σ_ne hp hk
    exact fun e => h2 (by simp [Seed.σ, e])
  obtain ⟨V, z0, Λ, J, hfst, hback, H⟩ := exists_diskSeeds b p hp hk hb (v / (sd p.q).σ) P h hl
  have := H.prob
  have hr' : RaySample b p J 0 θ (fun e => h e.1) (fun e => γ e.1) :=
    raySample_comp measurable_fst hfst hr
  have key : ∀ᵐ e ∂J, ∃ j : ℤ, ∀ m : ℤ,
      let A := Passage.fromRay b.U 0 (γ e.1) p θ m
      let F := offGraph b p u v (h e.1)
      let B : Passage := { F.passage with offset := -v + j * period p.q }
      let z := fun s => deck m (Ray.logPath (around b.U 0) (γ e.1) s)
      (∀ s t, A.freshAt B s t → z s = F.u t →
        (A.sameIn B s t → A.matchedIn B p.q s t ∧ A.matchedOut B p.q s t) ∧
        (¬ A.sameIn B s t → A.rule B p.q s t)) ∧
      (∀ s t, B.freshAt A s t → F.u s = z t →
        (B.sameIn A s t → B.matchedIn A p.q s t ∧ B.matchedOut A p.q s t) ∧
        (¬ B.sameIn A s t → B.rule A p.q s t)) := by
    have hfine := ae_fine IGBlueprint.Lib.N22_1Fin.n22_1_of IGBlueprint.Lib.N23_1Fin.n23_1 hp hk hb hr'
    filter_upwards [hfine, off_integer u v hp hk hb h₀ hu H,
      diskSeeds_rule_line hp hk hb H θ (fun e => γ e.1) hr',
      diskSeeds_isPath hp hk H] with e hf hint hrule hpath
    obtain ⟨j, hB, hcov⟩ := hint
    refine ⟨j, fun m => ?_⟩
    intro A F B zz
    have hA : IsPath A := hf.isPath
    -- the mark of the disc on the line from `0`
    have mark : ∀ (L : Lab) (s : ℝ), s ∈ A.I →
        L.sh.log (Complex.exp (zz s)) = zz s → L.sh.marked b.U (γ e.1) s m := by
      intro L s hs hlog
      have h1 : Ray.atPoint b.U 0 (γ e.1) s = Complex.exp (Ray.logPath (around b.U 0) (γ e.1) s) := by
        rw [hf.atPoint_eq (p := p) (θ := θ) (j := 0) hs]
        show Complex.exp (deck 0 (Ray.logPath (around b.U 0) (γ e.1) s)) + 0 = _
        simp [deck]
      have h2 : Complex.exp (zz s) = Complex.exp (Ray.logPath (around b.U 0) (γ e.1) s) := by
        show Complex.exp (deck m _) = _
        rw [deck, Complex.exp_add]
        have : Complex.exp (fullTurn * m * Complex.I) = 1 := by
          rw [show (fullTurn * m * Complex.I : ℂ) = m * (2 * π * Complex.I) by
            simp [fullTurn]; ring]
          exact Complex.exp_int_mul_two_pi_mul_I m
        rw [this, mul_one]
      show L.sh.log (Ray.atPoint b.U 0 (γ e.1) s) = zz s
      rw [h1, ← h2]
      exact hlog
    have posA : ∀ s, A.pos s = Complex.exp (zz s) := fun s => by
      show Complex.exp (deck m (Ray.logPath (around b.U 0) (γ e.1) s)) + 0 = _
      rw [add_zero]
    have posB : ∀ t, B.pos t = Complex.exp (F.u t) := fun _ => rfl
    refine ⟨fun s t hfr hz => ?_, fun s t hfr hz => ?_⟩
    · have hsA : s ∈ A.I := hfr.1.2.1.1
      have htB : t ∈ B.I := hfr.2.1.2.1.1
      obtain ⟨L, hL, hwin, hlog, i, t', hc, hnear⟩ := hcov t htB
      set c := seedLine p.q (v / (sd p.q).σ) (z0 L i) (e.2 L) i 0 with hcd
      have hct : c.pos t' = Complex.exp (F.u t) := hc.germ.pos
      have hpos : A.pos s = c.pos t' := by rw [posA, hz, hct]
      have hfr' : A.freshAt c s t' := ⟨hfr.1, hc.fresh, hpos⟩
      have hm := ((hrule L hL i m 0 s t') (by rw [posA, hz]; exact hwin)
        (mark L s hsA (by rw [hz]; exact hlog))).1 hfr'
      exact Arg.meet_near hχ hA hA (hpath L hL i 0) hB hsA hsA hc.time htB
        (Arg.near_refl hA hsA _) hnear hm
    · have hsB : s ∈ B.I := hfr.1.2.1.1
      have htA : t ∈ A.I := hfr.2.1.2.1.1
      obtain ⟨L, hL, hwin, hlog, i, s', hc, hnear⟩ := hcov s hsB
      set c := seedLine p.q (v / (sd p.q).σ) (z0 L i) (e.2 L) i 0 with hcd
      have hcs : c.pos s' = Complex.exp (F.u s) := hc.germ.pos
      have hpos : c.pos s' = A.pos t := by rw [posA, ← hz, hcs]
      have hfr' : c.freshAt A s' t := ⟨hc.fresh, hfr.2.1, hpos⟩
      have hm := ((hrule L hL i m 0 t s') (by rw [posA, ← hz]; exact hwin)
        (mark L t htA (by rw [← hz]; exact hlog))).2 hfr'
      exact Arg.meet_near hχ (hpath L hL i 0) hB hA hA hc.time hsB htA htA
        hnear (Arg.near_refl hA htA _) hm
  exact (hback _ key).mono fun x ⟨_, hx⟩ => hx

end IGBlueprint.PrintedIV.P8d
