import IGBlueprint.Lib.N25_6FinInt
import IGBlueprint.Lib.N25_6FinFix
import IGBlueprint.Lib.N27_1FinKer
import IGBlueprint.Lib.N27_3FinOwn

/-!
# Node 25.6, landing: the conditional law of the ray and the field given its past at a fixed time

`exists_fibre`: for the maximal ray of a flow line from an interior point of the half-plane and a time `s`, the
regular conditional law given the ray up to the time `s` satisfies `RLaw` for almost every past which is still inside
the window `n₀`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N25_6Land

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N27_3Fin
open IGBlueprint.Lib.N22_1Fin (StdAe Good Adm Leaves)
open IGBlueprint.Lib.N24_3Fin (hull_trace)

/-- The conditional law `κ` of the exit rays and the field given the ray `e` up to the time `s`. -/
structure RLaw (k : ℝ) (d : Steps) (z : ℂ) (κ : Measure (MaxPair (around hWin z))) (n₀ : ℕ) (s : ℝ)
    (e : PlaneRay) : Prop where
  prob : IsProbabilityMeasure κ
  geo : ∃ T, s ≤ T ∧ e.geometricTo T
  sub : e.trace s ⊆ points (around hWin z)
  X : e.X s ∈ Ioo 0 (2 * π)
  fine : ∀ᵐ x ∂κ, Fine (around hWin z) x.1 ∧ (x.1 n₀).absolute s = e.absolute s ∧
    s < Ray.endTime (around hWin z) x.1 n₀
  tests : ∀ i ≥ n₀, ∀ (o : Opening) (N : Nest), o.a = e.lifted (Seed.flow k 0 0).ρ s → o.usable N →
    o.word.ready → o.unforced → MapsTo (localCoord (e.inv s) ∘ o.f) (closure (points N.outer.inside))
      (points (exhauster (around hWin z) i)) →
    o.tested N k (κ.map fun x => o.fromExit N (Seed.flow k 0 0) s (x.1 i, x.2))
  field : ∃ M : Fld (around hWin z), e.grounded (Seed.flow k 0 0) (fun u => d.mean (u + z)) s M ∧
    ∀ (W : Window) (g : ℂ → ℝ), points W = points (around hWin z) \ e.trace s →
      LocallyIntegrableOn g (points W) →
      (∀ φ : Test (around hWin z), tsupport φ ⊆ points W → M φ = ∫ z, g z * φ z) →
      κ.map (fun x' => restrictField W x'.2) = gffLaw W g

/-- The first exit from a window is read from the ray before it. -/
theorem exit_of_absolute {O : Window} {e e' : PlaneRay} (h : Leaves O e) (h' : Leaves O e')
    (ha : e.absolute (e.exitTime O) = e'.absolute (e.exitTime O)) : e'.exitTime O = e.exitTime O := by
  have hp : ∀ u ≤ e.exitTime O, e'.η u = e.η u := fun u hu => by
    have := congrArg (fun a : PlaneRay => a.η u) ha
    change e.η (min _ u) = e'.η (min _ u) at this
    rwa [min_eq_right hu, eq_comm] at this
  refine le_antisymm ?_ ?_
  · by_contra! hlt
    exact h.1 (hp _ le_rfl ▸ h'.2 _ hlt)
  · by_contra! hlt
    exact h'.1 (hp _ hlt.le ▸ h.2 _ hlt)

/-- The capped time of a smaller window is a stop. -/
theorem stop_sub {U V O : Window} {p : Seed} {J : Measure (ExitPair U)} [IsFiniteMeasure J]
    (hJ : ∀ᵐ x ∂J, Adm p V x.1) (h0 : (0 : ℂ) ∈ points O) (hOV : points O ⊆ points V) (t : ℝ) :
    exitStop V J (capT O t) := by
  have hg := N24_3Fin.ae_good hJ
  refine ⟨⟨?_, fun s => N22_1Fin.known_iff.2 ?_⟩, hJ.mono fun x hx => (min_le_right _ _).trans (hx.le_exit h0 hOV)⟩
  · refine ⟨fun e => min t (N22_1Fin.onGood (fun e => e.exitTime O) e),
      measurable_const.min (N22_1Fin.measurable_onGood (N22_1Fin.measurable_exitTime O)), ?_⟩
    refine N22_1Fin.ae_map_fst hg (p := fun e => capT O t e = min t (N22_1Fin.onGood (fun e => e.exitTime O) e)) ?_
    filter_upwards [hg] with x hx
    rw [N22_1Fin.onGood_eq hx]; rfl
  · by_cases hts : t ≤ s
    · exact ⟨univ, MeasurableSet.univ, Eventually.of_forall fun e =>
        ⟨fun _ => mem_univ _, fun _ => (min_le_left _ _).trans hts⟩⟩
    · refine ⟨N24_3Fin.leftSet O, N24_3Fin.leftSet_meas O, N22_1Fin.ae_map_fst hg
        (p := fun e => e ∈ {e : PlaneRay | capT O t e ≤ s} ↔ e.absolute s ∈ N24_3Fin.leftSet O) ?_⟩
      filter_upwards [hJ] with x hx
      show min t (x.1.exitTime O) ≤ s ↔ _
      rw [min_le_iff]
      simp only [hts, false_or]
      rw [N24_3Fin.left_known (hx.leaves_sub h0 hOV) s]
      exact ⟨fun h => ⟨N22_1Fin.good_absolute hx.good _, h⟩, fun h => h.2⟩

section Law

variable {k : ℝ}

/-- What is used of the exit law at one level. -/
theorem level_law (hk : flowing k) {U V O : Window} {m : ℂ → ℝ} (hU : properData U m) (hV : exitWindow V U)
    (h0 : (0 : ℂ) ∈ points O) (hOV : points O ⊆ points V) (s : ℝ) :
    let J := exitJoint (Seed.flow k 0 0) m V U
    (∀ᵐ x ∂J, Adm (Seed.flow k 0 0) V x.1 ∧ (s ≤ x.1.exitTime V → x.1.X s ∈ Ioo 0 (2 * π))) ∧
    ∃ K, Given J (recT O s) id K ∧
      (∀ᵐ x ∂J, ∀ (o : Opening) (N : Nest), o.a = (recT O s x).2.lifted (Seed.flow k 0 0).ρ (recT O s x).1 →
          o.usable N → o.unforced →
          MapsTo (localCoord ((recT O s x).2.inv (recT O s x).1) ∘ o.f) (closure (points N.outer.inside)) (points V) →
          o.tested N k ((K (recT O s x)).map (o.fromExit N (Seed.flow k 0 0) (recT O s x).1))) ∧
      ∀ᵐ x ∂J, ∃ M : Fld U, x.1.grounded (Seed.flow k 0 0) m (capT O s x.1) M ∧
        ∀ (W : Window) (g : ℂ → ℝ), points W = points U \ x.1.trace (capT O s x.1) →
          LocallyIntegrableOn g (points W) →
          (∀ φ : Test U, tsupport φ ⊆ points W → M φ = ∫ z, g z * φ z) →
          (K (recT O s x)).map (fun x' => restrictField W x'.2) = gffLaw W g := by
  intro J
  have hp := good_flow hk
  have hQ := N22_1Fin.uniqueExit _ hp _ _ hU V hV
  obtain ⟨hprob, hJ, -, hadm, -⟩ := own_law hk hU hV s
  have hstop : exitStop V J (capT O s) := stop_sub (hadm.mono fun x h => h.1) h0 hOV s
  obtain ⟨K, hK, hR⟩ := (N25_6Fin.interiorTests N22_1Fin.n22_1_of hk.1).2 U V _ hU hV _ hp rfl _ hstop
  refine ⟨hadm, K, hK, ?_, ?_⟩
  · have hm : AEMeasurable (recT (U := U) O s) J :=
      N22_1Fin.aemeasurable_record (N22_1Fin.ae_good hJ) hstop.1.1
    exact ae_of_ae_map hm hR
  · obtain ⟨M, hM, hG⟩ := hJ.2.2 _ hstop
    have hne : Nonempty (ExitPair U) := nonempty_of_isProbabilityMeasure J
    have h1 := N27_1Fin.cond_law hU.1.2 hK (h := Prod.snd) (M := M) measurable_snd
      (A := fun x => points U \ x.1.trace (capT O s x.1))
      (by
        filter_upwards [hadm, hstop.2] with x hx hx2
        exact ⟨U.isOpen.sdiff (hull_trace hx.1.2.1.1 hx2).comp.isClosed, sdiff_subset⟩) hG
    filter_upwards [h1, hM] with x a1 a2
    exact ⟨M x, a2, fun W g hW hg hMg => a1 W g hW hg hMg⟩

end Law

end IGBlueprint.Lib.N25_6Land
