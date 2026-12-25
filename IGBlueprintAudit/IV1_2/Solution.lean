import IGBlueprint.S28Graph
import IGBlueprint.S20
import IGBlueprint.S21Entrance
import IGBlueprint.Lib.N20_0EntranceLaw
import IGBlueprint.Lib.N21_1PairCanonicalLaw
import IGBlueprint.Lib.N21_1PairGlobalRadial
import IGBlueprint.Lib.N21_1DiskKilled
import IGBlueprint.Lib.N25_2GffLaw
import IGBlueprint.Lib.N22_1Fin
import IGBlueprint.Lib.N27_5FinKer

/-! Proof of the statement of `Challenge.lean` from the library. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

open IGBlueprint

/-! ## Statement definitions -/

namespace IGBlueprintAudit.IV1_2

/-- The chosen laws and the entrance coupling, for which no domain is needed, exist and are unique.
The last but one line says that the whole-plane path ends at infinity. -/
def LawsExist (p : Seed) : Prop :=
  (∃! ν : Measure (WPField p.r), IsWPField ν) ∧
  (∀ (μ : ℝ) (a : CircleWord), a.ordered → ∃! ν, RadialLaw p.q μ a ν) ∧
  (∀ a : CircleWord, a.ordered → ∃! ν : Measure (Fld dWin), GFF ν id (a.harmonic p.q p.C)) ∧
  (∃! ν, PlaneLaw p.q p.ρ p.μ ν) ∧
  (∀ᵐ e ∂p.rayLaw, Tendsto (pt ∘ e.η) atTop (𝓝 pole)) ∧
  (∃! J, IsEntrance p J)

/-- The same for the objects of a proper domain: the couplings up to the exits, the exhaustion and the coupling
of the whole path. -/
def DomainExist (p : Seed) (U : Window) (m : ℂ → ℝ) : Prop :=
  (∀ V, exitWindow V U → ∃! J : Measure (ExitPair U), ExitPrescription p m V J) ∧
  Exhausts U (exhauster U) ∧
  ∃! J : Measure (MaxPair U), Maximal p U m (exhauster U) J

end IGBlueprintAudit.IV1_2

/-! ## Lemmas for the proofs -/

open IGBlueprintAudit.IV1_2

theorem IGBlueprintAudit.IV1_2.gff_unique {U : Window} (hU : LQGMetric.ZBAdmissible U) {m : ℂ → ℝ}
    (hm : LocallyIntegrableOn m (points U)) : ∃! ν : Measure (Fld U), GFF ν id m := by
  have hE := IGBlueprint.Lib.N25_2.gff_gffLaw hU hm
  refine ⟨_, hE, fun Q hQ => ?_⟩
  obtain ⟨-, -, hZ⟩ := (IGBlueprint.Lib.N25_2.gff_iff hm).1 hQ
  obtain ⟨-, -, hZ'⟩ := (IGBlueprint.Lib.N25_2.gff_iff hm).1 hE
  have e1 := IGBlueprint.Lib.N25_2.map_eq_gffLaw_zero hU hZ
  have e2 := IGBlueprint.Lib.N25_2.map_eq_gffLaw_zero hU hZ'
  have hs := IGBlueprint.Lib.N25_2.measurable_sub_fld (W := U) (regular U m)
  have ha := IGBlueprint.Lib.N25_2.measurable_add_fld (W := U) (regular U m)
  have key : ∀ R : Measure (Fld U),
      (R.map (fun T => id T - regular U m)).map (fun T => T + regular U m) = R := by
    intro R
    rw [Measure.map_map (f := fun T => id T - regular U m) ha (hs.comp measurable_id)]
    have : ((fun T : Fld U => T + regular U m) ∘ fun T => id T - regular U m) = id := by
      funext T
      simp
    rw [this, Measure.map_id]
  calc Q = (Q.map (fun T => id T - regular U m)).map (fun T => T + regular U m) := (key Q).symm
    _ = ((IGBlueprint.gffLaw U m).map (fun T => id T - regular U m)).map (fun T => T + regular U m) := by
        rw [e1, e2]
    _ = IGBlueprint.gffLaw U m := key _

theorem IGBlueprintAudit.IV1_2.lawsExist (p : Seed) (hp : p.good) : LawsExist p := by
  have hq : 0 < p.q := hp.1
  have hρ : -2 < p.ρ := hp.2
  refine ⟨IGBlueprint.Lib.N21_2.existsUnique_isWPField_seed hp, fun μ a ha => ?_, fun a _ => ?_,
    IGBlueprint.Lib.N20_0.existsUnique_planeLaw hq hρ, (IGBlueprint.n20_1 p.q p.ρ p.μ hq hρ).2, ?_⟩
  · obtain ⟨ν, hν⟩ := IGBlueprint.Lib.N21_1Pair.exists_radialLaw_all (μ := μ) hq ha
    exact ⟨ν, hν, fun ν' hν' => IGBlueprint.Lib.N21_1Pair.radialLaw_unique hq hν' hν⟩
  · exact IGBlueprintAudit.IV1_2.gff_unique IGBlueprint.Lib.N21_1Pair.diskWin_admissible
      (IGBlueprint.Lib.N21_1Pair.locallyIntegrable_diskHarmonic a p.q p.C)
  · obtain ⟨J, hJ⟩ := (IGBlueprint.n21_2 p hp).2
    have h1 : ∀ J', IsEntrance p J' → J' = entrance p := fun J' hJ' =>
      (IGBlueprint.n21_3 p hp J' hJ'.2.1).2.1 (Or.inr hJ'.2.2.1)
    exact ⟨J, hJ, fun J' hJ' => (h1 J' hJ').trans (h1 J hJ).symm⟩

theorem IGBlueprintAudit.IV1_2.domainExist (p : Seed) (hp : p.good) (U : Window) (m : ℂ → ℝ)
    (hU : properData U m) : DomainExist p U m := by
  have hE : ∀ V, exitWindow V U → ∃ J : Measure (ExitPair U), ExitPrescription p m V J :=
    fun V hV => ⟨_, IGBlueprint.Lib.N27_5Fin.joint_pres hp hU hV⟩
  have hQ := fun V hV => IGBlueprint.Lib.N22_1Fin.uniqueExit p hp U m hU V hV
  have hX : Exhausts U (exhauster U) :=
    Classical.epsilon_spec (IGBlueprint.Lib.N22_1Fin.exists_exhausts_of_proper hU)
  refine ⟨fun V hV => ?_, hX, IGBlueprint.Lib.N22_1Fin.maximal_spec hU hE hQ hX⟩
  obtain ⟨J, hJ⟩ := hE V hV
  exact ⟨J, hJ, fun J' hJ' => hQ V hV J' J hJ' hJ⟩

/-! ## Theorems -/

theorem IGBlueprintAudit.iv_1_2 (k α β : ℝ) (hk : flowing k) (ha : -chi k < α) :
    let p := Seed.flow k α β
    p.good ∧ p.r = fullTurn*(chi k+α) ∧ IGBlueprintAudit.IV1_2.LawsExist p ∧
    PlaneGraph p ∧ (∃ F, PlaneVersion p F) ∧
    ∀ U m, properData U m → IGBlueprintAudit.IV1_2.DomainExist p U m ∧ ProperGraph p U m ∧
      ∀ V O, exitWindow V U → exitWindow O U → insideCompactly V O → ExitGraph p m V O U := by
  have h := IGBlueprint.n28_3 k α β hk ha
  intro p
  obtain ⟨hp, hr, hG, hV, hD⟩ := h
  exact ⟨hp, hr, IGBlueprintAudit.IV1_2.lawsExist p hp, hG, hV, fun U m hU =>
    ⟨IGBlueprintAudit.IV1_2.domainExist p hp U m hU, hD U m hU⟩⟩
