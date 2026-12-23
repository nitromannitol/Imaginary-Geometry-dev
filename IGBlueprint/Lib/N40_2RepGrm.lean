import IGBlueprint.Lib.N40_2RepGrmRay
import IGBlueprint.Lib.N40_2RepDefs
import IGBlueprint.Lib.N25_1FinAsm
import IGBlueprint.Lib.N30_3FinSh

/-!
# Node 40.2, repaired form: the strict germ from the local reading of each path

The plane field is the sample itself, so every event is an event of the field and paths which are read from the field
satisfy the product rule for conditional probabilities (`prod_rule_field`). `exists_local`: one σ-algebra, local for `O`,
from which all paths of a finite family are read up to the exits of windows in `O`. `survey_field`: the conclusion of
node 25.1 for such a family. `germPart'`: the strict germ of a set of plans.

`germPart'` is `GermPart` (`N40_2RepParts.lean`) with one more hypothesis on each plan: the drivers of its path are
nice (`RayNice`). The other hypotheses do not control the gap of the path at random times.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_2RepGrm
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin

variable {r : ℝ} {p : Seed} {n l : ℕ}

/-- Every event is an event of the field. -/
theorem ambient_le (hr : 0 < r) :
    (inferInstance : MeasurableSpace (WPField r)) ≤ observed (ModField.rep : WPField r → PlaneField) := by
  intro A hA
  refine ⟨reduceField r ⁻¹' A, N21_2.measurable_reduce r hA, ?_⟩
  ext x
  show reduceField r x.rep ∈ A ↔ x ∈ A
  rw [(N25_2Pin.rep_spec (V := ⊤) ⟨0, trivial⟩ hr x).1]

/-- **The product rule for events of the field.** -/
theorem prod_rule_field (hr : 0 < r) {P : Measure (WPField r)} [IsProbabilityMeasure P] (D : Fin n → Set (WPField r))
    (hD : ∀ i, MeasurableSet (D i)) :
    cp (observed (ModField.rep : WPField r → PlaneField)) P (⋂ i, D i) =ᵐ[P]
      fun x => ∏ i, cp (observed (ModField.rep : WPField r → PlaneField)) P (D i) x := by
  have hle : observed (ModField.rep : WPField r → PlaneField) ≤ (inferInstance : MeasurableSpace (WPField r)) :=
    (N21_2.measurable_rep hr).comap_le
  have h1 : ∀ B : Set (WPField r), MeasurableSet B →
      cp (observed (ModField.rep : WPField r → PlaneField)) P B = B.indicator fun _ => (1 : ℝ) := fun B hB =>
    condExp_of_stronglyMeasurable hle (stronglyMeasurable_const.indicator (ambient_le hr _ hB)) (ind_int hB)
  refine ae_of_all _ fun x => ?_
  rw [h1 _ (MeasurableSet.iInter hD)]
  simp only [fun i => h1 _ (hD i)]
  classical
  by_cases hx : ∀ i, x ∈ D i
  · rw [indicator_of_mem (mem_iInter.2 hx)]
    exact (Finset.prod_eq_one fun i _ => indicator_of_mem (hx i) _).symm
  · obtain ⟨i, hi⟩ := not_forall.1 hx
    rw [indicator_of_notMem fun h => hi (mem_iInter.1 h i)]
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm

/-- The local reading of a path of the plane field. -/
def Local (γ : WPField r → Ray) : Prop := ∀ (O : Window) (W : ℕ → Window) (N : WPField r → ℤ),
  (0:ℂ) ∈ points O → Wins O 0 W →
  (∀ x : WPField r, (Background.plane r).gauge.localize O x.rep = shift (restrictField O x.rep) (N x * r)) →
  RayLoc (Background.plane r) (wpField r) ModField.rep ⊤ γ N O W

/-- The union of local σ-algebras of a finite family with the product rule is local. -/
theorem locS_all {Ω : Type} {H O : MeasurableSpace Ω} {S : Fin n → ℕ → MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hO : O ≤ H) (hH : H ≤ mΩ) (hL : Monotone fun k => (⨆ i, S i k) ⊔ O)
    (h : ∀ i k, LocS (mΩ := mΩ) H O (S i k) P)
    (hp : ∀ D : Fin n → Set Ω, (∀ i, MeasurableSet[mΩ] (D i)) →
      cp (mΩ := mΩ) H P (⋂ i, D i) =ᵐ[P] fun x => ∏ i, cp (mΩ := mΩ) H P (D i) x) :
    LocS (mΩ := mΩ) H O (⨆ k, (⨆ i, S i k) ⊔ O) P :=
  LocS.iSup_mono (mΩ := mΩ) hO hH hL fun k => LocS.sup (mΩ := mΩ) hO hH
    (locS_family (mΩ := mΩ) hO hH (fun i => h i k) fun D hD => hp D fun i => (h i k).1 _ (hD i))

/-- **One local σ-algebra for a finite family.** -/
theorem exists_local (hr : 0 < r) [IsProbabilityMeasure (wpField r)] {γ : WPField r → Fin n → Ray}
    (hγ : ∀ i, Local fun x => γ x i) (O : Window) :
    ∃ (N : WPField r → ℤ) (L : MeasurableSpace (WPField r)) (W : ℕ → Window),
      LocS (mΩ := ModField.instMeasurableSpace) (observed (ModField.rep : WPField r → PlaneField))
        (sees (Background.plane r) ModField.rep O) L (wpField r) ∧
      ((0:ℂ) ∈ points O → Wins O 0 W ∧ ∀ i k,
        Measurable[Com (mΩ := ModField.instMeasurableSpace) L (wpField r)] fun x =>
        (Ray.stop ⊤ (W k) (γ x i)).addIndex (N x)) := by
  have hh : Measurable (ModField.rep : WPField r → PlaneField) := N21_2.measurable_rep hr
  have hle : sees (Background.plane r) ModField.rep O ≤ observed (ModField.rep : WPField r → PlaneField) :=
    (fdPlane hr hh (N30_3FinSh.plane_law hr).symm).le O le_top
  by_cases h0 : (0:ℂ) ∈ points O
  swap
  · exact ⟨fun _ => 0, ⊥, fun _ => default, locS_bot (hle.trans hh.comap_le) hh.comap_le, fun h => absurd h h0⟩
  choose N hN using fun x : WPField r => exists_turn_loc hr ⟨0, h0⟩ x.rep
  obtain ⟨W, hW⟩ := exists_wins h0
  choose S hS1 hS2 _ hS4 using fun i => hγ i O W N h0 hW hN
  let L : ℕ → MeasurableSpace (WPField r) := fun k => (⨆ i, S i k) ⊔ sees (Background.plane r) ModField.rep O
  have hL : Monotone L := fun k l hkl => sup_le_sup_right (iSup_mono fun i => hS1 i hkl) _
  refine ⟨N, ⨆ k, L k, W, locS_all hle hh.comap_le hL hS2 fun D hD => prod_rule_field hr D hD,
    fun _ => ⟨hW, fun i k => ?_⟩⟩
  · refine (hS4 i k).mono (com_mono ?_) le_rfl
    exact (sup_le_sup_right (le_iSup (fun j => S j k) i) _).trans (le_iSup L k)

/-- **Node 25.1 for paths which are read locally from the field.** -/
theorem survey_field (hr : 0 < r) {γ : WPField r → Fin n → Ray} {s : WPField r → Schedule n l}
    (hrg : ∀ᵐ x ∂wpField r, ∀ i, Rg p ⊤ (γ x i)) (hnt : ∀ᵐ x ∂wpField r, ∀ i m t, ∃ w ∈ (γ x i m).trace t, w ≠ 0)
    (hγ : ∀ i, Local fun x => γ x i) (ha : Schedule.adapted ⊤ (fun _ => 0) (wpField r) γ s .all) (d : Disclosure) :
    SurveyKernel (Background.plane r) (wpField r) ModField.rep (fun _ => 0) γ s d := by
  have hprob : IsProbabilityMeasure (wpField r) := (isWPField_wpField hr).1
  set b := Background.plane r with hb
  set P := wpField r with hP
  have hh : Measurable (ModField.rep : WPField r → PlaneField) := N21_2.measurable_rep hr
  have hl : P.map ModField.rep = b.law := (N30_3FinSh.plane_law hr).symm
  have hat : around b.U 0 = ⊤ := around_top rfl 0
  have hrg' : ∀ᵐ x ∂P, ∀ i, Rg p (around b.U ((fun _ => 0 : Fin n → ℂ) i)) (γ x i) := by
    simp only [hat]; exact hrg
  have hz : ∀ i, (fun _ => 0 : Fin n → ℂ) i ∈ points b.U := fun _ => trivial
  have hR := recovers_record hrg' ha d
  refine ⟨hR.1, hR, ?_⟩
  show (∃ M, GermMean b (P.restrict {x | Schedule.positive (s x)}) ModField.rep _ _ M) ∧
    TrivialAt (P.restrict {x | ¬ Schedule.positive (s x)})
      (germ b (P.restrict {x | ¬ Schedule.positive (s x)}) ModField.rep _ _) ∧
    (P.restrict {x | ¬ Schedule.positive (s x)}).map ModField.rep =
      (P.restrict {x | ¬ Schedule.positive (s x)}) univ • b.law
  rcases seeds_or_positive ha with ⟨s₀, hs, hx⟩ | hpos
  · have hn : ∀ᵐ x ∂P, ¬ Schedule.positive (s x) := hx.mono fun x h1 ⟨i, hi⟩ => by
      rw [h1] at hi; exact hi (hs i)
    have e1 : P.restrict {x | Schedule.positive (s x)} = 0 :=
      Measure.restrict_eq_zero.2 (measure_mono_null
        (t := {x | ¬ ¬ Schedule.positive (s x)}) (fun x h1 h2 => h2 h1) (ae_iff.1 hn))
    have e0 : P.restrict {x | ¬ Schedule.positive (s x)} = P := Measure.restrict_eq_self_of_ae_mem hn
    rw [e1, e0]
    refine ⟨⟨_, germMean_zero _ _ _⟩, ?_, by rw [measure_univ, one_smul, hl]⟩
    exact trivial_seeds hz hs hx d fun hK _ hS => seed_plane hr hh hl hK hS
  · have e1 : P.restrict {x | Schedule.positive (s x)} = P := Measure.restrict_eq_self_of_ae_mem hpos
    have e0 : P.restrict {x | ¬ Schedule.positive (s x)} = 0 := Measure.restrict_eq_zero.2 (ae_iff.1 hpos)
    rw [e1, e0]
    have sv : Srv b P ModField.rep (fun x => Schedule.record b.U (fun _ => 0) (γ x) (s x) .all)
        fun x => Schedule.outside b.U (fun _ => 0) (γ x) (s x) := by
      refine ⟨recovers_record hrg' ha .all, fun O _ => ?_⟩
      obtain ⟨N, L, W, hL, hW⟩ := exists_local hr hγ O
      refine ⟨L, hL, fun B hB => known_wall (mΩ := ModField.instMeasurableSpace) (L := L)
        (z := fun _ => 0) (W := fun _ => W) (N := N) hrg' hz
        (fun h => absurd rfl h) (fun _ h0 => (hW h0).1) (fun _ h0 k => ?_) (fun i h0 k => ?_) ha hB⟩
      · rw [hat]; exact ⟨(hW h0).1.cpt k, subset_univ _⟩
      · simp only [hat]; exact (hW h0).2 i k
    have hreg : Reg b P fun x => Schedule.outside b.U (fun _ => 0) (γ x) (s x) := by
      refine ⟨ae_of_all _ fun x => outside_le _ _ _ _, ?_⟩
      filter_upwards [hpos, hnt, hrg'] with x ⟨i, hi⟩ h4 h5
      obtain ⟨K, a1, a2, a3, a4, a5⟩ := seen_continuum (h5 (s x i).label) (h4 _) hi
      refine N25_3Fin.adm_of_anch ((anch_compl_at a1 a2 a3 a4).mono fun w hw hwK => ?_)
      have h6 : w ∈ points (Schedule.outside b.U (fun _ => 0) (γ x) (s x)) := hw
      rw [points_outside] at h6
      exact h6.2 (subset_closure (mem_iUnion.2 ⟨i, a5 hwK⟩))
    obtain ⟨M, hM⟩ := exists_germMean (fdPlane hr hh hl) (Or.inr ⟨rfl, hr, ⟨0, trivial⟩⟩) sv hreg
    exact ⟨⟨M, hM _ hR (record_disc hrg' ha d)⟩, fun B _ => Or.inl rfl, by
      rw [Measure.map_zero, Measure.coe_zero, Pi.zero_apply, zero_smul]
      exact rfl⟩

/-- **The strict germ from the local reading of each path.** This is `N40_2Rep.GermPart` with the hypothesis `RayNice`. -/
theorem germPart' : ∀ (K : ℝ) (p : Seed) (C : Set StrictPlan), p.sector K → C.Countable → (∀ u ∈ C, u.valid) →
    (∀ u ∈ C, AEMeasurable (fun h : WPField p.r => (N40_2Rep.run u p h.rep).e) (wpField p.r) ∧
      (∀ᵐ h ∂wpField p.r, (N40_2Rep.run u p h.rep).proper p u.first) ∧
      (∀ᵐ h ∂wpField p.r, N40_2Cor.RayNice (N40_2Rep.run u p h.rep).e) ∧
      ∀ (O : Window) (W : ℕ → Window) (N : WPField p.r → ℤ), (0:ℂ) ∈ points O → N25_1Fin.Wins O 0 W →
        (∀ x : WPField p.r, (Background.plane p.r).gauge.localize O x.rep =
          shift (restrictField O x.rep) (N x * p.r)) →
        N25_1Fin.RayLoc (Background.plane p.r) (wpField p.r) ModField.rep ⊤
          (fun h => (N40_2Rep.run u p h.rep).e.sequence) N O W) →
    IGBlueprint.strictGerm p C := by
  intro K p C hp _ _ h n m v hv γ s ha d
  have hr : 0 < p.r := N21_3Fin.r_pos hp.2.2.1
  have hfl : ∀ᵐ x ∂wpField p.r, ∀ i, Fl (N40_2Rep.run (v i) p x.rep).e := ae_all_iff.2 fun i => by
    filter_upwards [(h _ (hv i)).2.1, (h _ (hv i)).2.2.1] with x h1 h2 using fl_of_proper h1 h2
  exact survey_field (p := p) hr (hfl.mono fun x hx i => (hx i).rg) (hfl.mono fun x hx i => (hx i).nontrivial)
    (fun i => (h _ (hv i)).2.2.2) ha d

end IGBlueprint.Lib.N40_2RepGrm
