import IGBlueprint.Lib.P1ExhaustionStmt
import IGBlueprint.Lib.PrintedP1Exhaust
import IGBlueprint.Lib.PrintedP16Exhaust

/-!
# The whole path does not depend on the exhaustion

A coupling for the exhaustion `W'` is read along the windows of `W`: the window `W i` lies
compactly inside some `W' j`, and the path stopped at the exit of `W i` is read from the path of
`W' j`.  Its law is compared with the coupling for `W` window by window, through the law of the
exit of one window, which does not change when a larger window is stopped at the exit of a smaller
one.
-/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
noncomputable section

namespace IGBlueprint.PrintedIV.Exhaust
open IGBlueprint IGBlueprint.PrintedIV IGBlueprint.Lib.N22_1 IGBlueprint.Lib.N22_1Fin
open IGBlueprint.PrintedIV.CounterExhaust

variable {U : Window}

/-- A window of one exhaustion lies compactly inside a window of another. -/
theorem exhaust_cover {W W' : ℕ → Window} (hW : Exhausts U W) (hW' : Exhausts U W') (i : ℕ) :
    ∃ j, insideCompactly (W i) (W' j) := by
  have h := (hW.1 i).1.2.2
  have hcov : closure (points (W i)) ⊆ ⋃ j, points (W' j) := by
    rw [hW'.2]; exact h.2
  obtain ⟨t, ht⟩ := h.1.elim_finite_subcover (fun j => points (W' j)) (fun j => (W' j).isOpen) hcov
  refine ⟨t.sup id, h.1, ht.trans (iUnion₂_subset fun j hj => ?_)⟩
  exact exhausts_mono hW' (Finset.le_sup (f := id) hj)

/-- Two sequences of paths, admissible and consistent along the windows of `W`, whose normalised
paths stopped at each single window have the same law with the field, have the same law. -/
theorem whole_of_pieces {p : Seed} {W : ℕ → Window} (hW : Exhausts U W) {Ω Ω' : Type}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {e : Ω → Ray} {h : Ω → Fld U} {f : Ω' → Ray} {k : Ω' → Fld U}
    (hμ : ∀ᵐ x ∂μ, (∀ i, Adm p (W i) (e x i)) ∧ Ray.consistent W (e x))
    (hν : ∀ᵐ y ∂ν, (∀ i, Adm p (W i) (f y i)) ∧ Ray.consistent W (f y))
    (hmarg : ∀ i,
      AEMeasurable (fun x => (((e x i).noLift ((e x i).exitTime (W i)), h x) : ExitPair U)) μ ∧
      AEMeasurable (fun y => (((f y i).noLift ((f y i).exitTime (W i)), k y) : ExitPair U)) ν ∧
      μ.map (fun x => (((e x i).noLift ((e x i).exitTime (W i)), h x) : ExitPair U)) =
        ν.map (fun y => ((f y i).noLift ((f y i).exitTime (W i)), k y))) :
    let q := fun x => ((fun i => (e x i).noLift ((e x i).exitTime (W i))), h x)
    let q' := fun y => ((fun i => (f y i).noLift ((f y i).exitTime (W i))), k y)
    AEMeasurable q μ ∧ AEMeasurable q' ν ∧ μ.map q = ν.map q' := by
  intro q q'
  let a : ℕ → Ω → PlaneRay := fun i x => (e x i).noLift ((e x i).exitTime (W i))
  let b : ℕ → Ω' → PlaneRay := fun i y => (f y i).noLift ((f y i).exitTime (W i))
  have hfin : ∀ I : Finset ℕ, μ.map (fun x (i : I) => ((a i x, h x) : ExitPair U)) =
      ν.map (fun y (i : I) => (b i y, k y)) := by
    intro I
    let n := I.sup id
    let Q : Ω → PairCode U := fun x => pairCode (a n x, h x)
    let Q' : Ω' → PairCode U := fun y => pairCode (b n y, k y)
    have hQ : AEMeasurable Q μ := measurable_pairCode.comp_aemeasurable (hmarg n).1
    have hQ' : AEMeasurable Q' ν := measurable_pairCode.comp_aemeasurable (hmarg n).2.1
    let lam := μ.map Q
    have hlam : ν.map Q' = lam := by
      show ν.map (pairCode ∘ fun y => ((b n y, k y) : ExitPair U)) =
        μ.map (pairCode ∘ fun x => (a n x, h x))
      rw [← AEMeasurable.map_map_of_aemeasurable measurable_pairCode.aemeasurable (hmarg n).2.1,
        ← AEMeasurable.map_map_of_aemeasurable measurable_pairCode.aemeasurable (hmarg n).1,
        (hmarg n).2.2]
    let R : PairCode U → PlaneRay := fun s => rayDecode s.1
    have hR : Measurable R := measurable_rayDecode.comp measurable_fst
    have hRc : ∀ᵐ s ∂lam, R s ∈ IGBlueprint.Lib.N20_0.planeCont := Eventually.of_forall fun s =>
      ⟨⟨(rayDecode_good s.1).1, (rayDecode_good s.1).2.1⟩, (rayDecode_good s.1).2.2⟩
    have hg : ∀ i, AEMeasurable (fun s => (R s).noLift ((R s).exitTime (W i))) lam := fun i =>
      IGBlueprint.Lib.N22_1.aemeasurable_noLift hR hRc
        (IGBlueprint.Lib.N22_1.aemeasurable_exitTime hR hRc (W i))
    let Φ : PairCode U → (I → ExitPair U) := fun s i => ((hg i).mk _ s, s.2)
    have hΦ : Measurable Φ := measurable_pi_iff.2 fun i =>
      ((hg i).measurable_mk).prodMk measurable_snd
    have key : ∀ {Ξ : Type} [MeasurableSpace Ξ] (K : Measure Ξ) (c : Ξ → Ray) (g : Ξ → Fld U),
        (∀ᵐ x ∂K, (∀ i, Adm p (W i) (c x i)) ∧ Ray.consistent W (c x)) →
        AEMeasurable (fun x => pairCode
          (((c x n).noLift ((c x n).exitTime (W n)), g x) : ExitPair U)) K →
        K.map (fun x => pairCode
          (((c x n).noLift ((c x n).exitTime (W n)), g x) : ExitPair U)) = lam →
        K.map (fun x (i : I) => (((c x i).noLift ((c x i).exitTime (W i)), g x) : ExitPair U)) =
          lam.map Φ := by
      intro Ξ _ K c g hK hQK hmapK
      rw [← hmapK, AEMeasurable.map_map_of_aemeasurable (hΦ.aemeasurable) hQK]
      refine Measure.map_congr ?_
      have hae : ∀ᵐ x ∂K, ∀ i : I,
          (R (pairCode (((c x n).noLift ((c x n).exitTime (W n)), g x) : ExitPair U))).noLift
              ((R (pairCode (((c x n).noLift ((c x n).exitTime (W n)), g x) :
                ExitPair U))).exitTime (W i)) =
            (hg i).mk _ (pairCode
              (((c x n).noLift ((c x n).exitTime (W n)), g x) : ExitPair U)) := by
        refine ae_all_iff.2 fun i => ?_
        exact ae_of_ae_map (p := fun s => (R s).noLift ((R s).exitTime (W i)) = (hg i).mk _ s) hQK
          (by rw [hmapK]; exact (hg i).ae_eq_mk)
      filter_upwards [hK, hae] with x hx hx'
      funext i
      have hin : (i : ℕ) ≤ n := Finset.le_sup (f := id) i.2
      refine Prod.ext ?_ rfl
      show (c x i).noLift ((c x i).exitTime (W i)) = (hg i).mk _ _
      rw [← hx' i]
      have hR' : R (pairCode (((c x n).noLift ((c x n).exitTime (W n)), g x) : ExitPair U)) =
          (c x n).noLift ((c x n).exitTime (W n)) :=
        rayDecode_rayCode (good_noLift (hx.1 n).good _)
      rw [hR']
      exact (read_normalised hW hx.2 hx.1 hin).symm
    exact (key μ e h hμ hQ rfl).trans (key ν f k hν hQ' hlam).symm
  let Y : Ω → ℕ → ExitPair U := fun x i => (a i x, h x)
  let Y' : Ω' → ℕ → ExitPair U := fun y i => (b i y, k y)
  have hY : AEMeasurable Y μ := AEMeasurable.of_eval fun i => (hmarg i).1
  have hY' : AEMeasurable Y' ν := AEMeasurable.of_eval fun i => (hmarg i).2.1
  have hYm : μ.map Y = ν.map Y' := by
    refine IsProjectiveLimit.unique
      (P := fun I : Finset ℕ => μ.map (fun x (i : I) => Y x i)) ?_ ?_
    · exact isProjectiveLimit_map hY
    · intro I
      rw [isProjectiveLimit_map hY' I]
      exact (hfin I).symm
  have hq : q = gather ∘ Y := rfl
  have hq' : q' = gather ∘ Y' := rfl
  refine ⟨measurable_gather.comp_aemeasurable hY, measurable_gather.comp_aemeasurable hY', ?_⟩
  rw [hq, hq', ← AEMeasurable.map_map_of_aemeasurable measurable_gather.aemeasurable hY,
    ← AEMeasurable.map_map_of_aemeasurable measurable_gather.aemeasurable hY', hYm]

/-- **The path and the field do not depend on the exhaustion.** -/
theorem printed_exhaustion : PrintedExhaustionStmt := by
  intro p hp U m hU W W' hW hW'
  refine ⟨exhaust_cover hW hW', fun J J' hJ hJ' => ?_⟩
  intro q q'
  haveI := hJ.1
  haveI := hJ'.1
  -- the window of `W'` from which the window `i` of `W` is read
  let j : ℕ → ℕ := fun i => sInf {n | insideCompactly (W i) (W' n)}
  have hj : ∀ i, insideCompactly (W i) (W' (j i)) := fun i =>
    Nat.sInf_mem (exhaust_cover hW hW' i)
  have hjm : ∀ i, j i ≤ j (i + 1) := by
    intro i
    refine Nat.sInf_le ⟨(hW.1 i).1.2.2.1, fun z hz => ?_⟩
    exact (hj (i + 1)).2 (subset_closure ((hW.1 i).2.2 hz))
  have hsub : ∀ i, points (W i) ⊆ points (W' (j i)) := fun i => subset_closure.trans (hj i).2
  have h0 : ∀ i, (0 : ℂ) ∈ points (W i) := fun i => (hW.1 i).1.1
  let f : MaxPair U → Ray := fun x i => readAlong W' (W i) x.1
  have hf : ∀ x i, f x i = (x.1 (j i)).exitRay (W i) := fun _ _ => rfl
  have hadm := maximal_adm hJ
  have hadm' := maximal_adm hJ'
  have hμ : ∀ᵐ x ∂J, (∀ i, Adm p (W i) (x.1 i)) ∧ Ray.consistent W x.1 := by
    filter_upwards [hadm, hJ.2.1] with x h1 h2 using ⟨h1, h2⟩
  have hν : ∀ᵐ x ∂J', (∀ i, Adm p (W i) (f x i)) ∧ Ray.consistent W (f x) := by
    filter_upwards [hadm', hJ'.2.1] with x h1 h2
    have ha : ∀ i, Adm p (W i) (f x i) := fun i => (h1 (j i)).restrict (h0 i) (hsub i)
    refine ⟨ha, fun i => ⟨(ha i).1, ?_⟩⟩
    have hW'i : (0 : ℂ) ∈ points (W' (j i)) := (hW'.1 (j i)).1.1
    have hcons := consistent_read hW' h2 h1 (hjm i)
    have hW1 : points (W i) ⊆ points (W (i + 1)) := exhausts_mono hW (Nat.le_succ i)
    have hbig : points (W i) ⊆ points (W' (j (i + 1))) := hW1.trans (hsub (i + 1))
    have hstep : points (W' (j i)) ⊆ points (W' (j (i + 1))) := exhausts_mono hW' (hjm i)
    have e1 : (f x (i + 1)).exitRay (W i) = (x.1 (j (i + 1))).exitRay (W i) := by
      have := exitRestrict_exitRestrict (U := U) (V := W i) (O := W (i + 1)) (x := (x.1 (j (i + 1)), x.2))
        (h0 i) hW1 (h1 (j (i + 1))) (hsub (i + 1)) (h0 (i + 1))
      exact congrArg Prod.fst this
    have e2 : (x.1 (j (i + 1))).exitRay (W i) = f x i := by
      have := exitRestrict_exitRestrict (U := U) (V := W i) (O := W' (j i)) (x := (x.1 (j (i + 1)), x.2))
        (h0 i) (hsub i) (h1 (j (i + 1))) hstep hW'i
      have h3 := congrArg Prod.fst this
      change ((x.1 (j (i + 1))).exitRay (W' (j i))).exitRay (W i) =
        (x.1 (j (i + 1))).exitRay (W i) at h3
      rw [hcons] at h3
      exact h3.symm
    exact e1.trans e2
  refine whole_of_pieces hW (e := fun x : MaxPair U => x.1) (h := Prod.snd) (f := f) (k := Prod.snd)
    hμ hν fun i => ?_
  -- one window
  set V := W i with hVdef
  set O := W' (j i) with hOdef
  have hV : exitWindow V U := (hW.1 i).1
  have hO : exitWindow O U := (hW'.1 (j i)).1
  let norm : Window → ExitPair U → ExitPair U := fun Z y => (y.1.noLift (y.1.exitTime Z), y.2)
  set E := exitJoint p m V U with hE
  set F := exitJoint p m O U with hF
  have hEp : PrintedExitPrescription p m V E := printed_domain.1 p hp U m hU V hV
  have hFp : PrintedExitPrescription p m O F := printed_domain.1 p hp U m hU O hO
  obtain ⟨hA, hA', hAm⟩ := printed_domain.2 p hp U m hU V hV _ _ (hJ.2.2 i) hEp
  obtain ⟨hB, hB', hBm⟩ := printed_domain.2 p hp U m hU O hO _ _ (hJ'.2.2 (j i)) hFp
  have hlaw : HasLawOn F (exitRestrict V) E :=
    (((IGBlueprint.n22_1 p U m hp hU).1 V hV).2.2 O hO (hj i)).1
  have hFadm : ∀ᵐ y ∂F, Adm p O y.1 := hFp.2.1
  haveI : IsProbabilityMeasure F := hFp.1.1
  set P' := J'.map (fun x => ((x.1 (j i), x.2) : ExitPair U)) with hP'
  have hPadm : ∀ᵐ y ∂P', Adm p O y.1 := (hJ'.2.2 (j i)).2.1
  -- stopping the normalised path of the large window at the exit of the small one
  set lam := P'.map (norm O) with hlam
  have hlamF : F.map (norm O) = lam := hBm.symm
  have hcont : ∀ᵐ s ∂lam, s.1 ∈ IGBlueprint.Lib.N20_0.planeCont := by
    refine (ae_map_iff hB (IGBlueprint.Lib.N20_0.measurableSet_planeCont.preimage
      measurable_fst)).2 (hPadm.mono fun y hy => ?_)
    have hg := good_noLift hy.good (y.1.exitTime O)
    exact ⟨⟨hg.1, hg.2.1⟩, hg.2.2⟩
  have hψ : AEMeasurable (norm V) lam :=
    (IGBlueprint.Lib.N22_1.aemeasurable_noLift measurable_fst hcont
      (IGBlueprint.Lib.N22_1.aemeasurable_exitTime measurable_fst hcont V)).prodMk
      measurable_snd.aemeasurable
  have hread : ∀ y : ExitPair U, Adm p O y.1 → norm V (norm O y) = norm V y := by
    intro y hy
    have hl := hy.leaves_sub (h0 i) (hsub i)
    have hle : y.1.exitTime V ≤ y.1.exitTime O := hy.le_exit (h0 i) (hsub i)
    have hT : (y.1.noLift (y.1.exitTime O)).exitTime V = y.1.exitTime V := by
      have h1 : (y.1.absolute (y.1.exitTime O)).exitTime V = y.1.exitTime V :=
        exitTime_congr (SamePast.absolute y.1 _) hl hle
      exact h1
    refine Prod.ext ?_ rfl
    show (y.1.noLift (y.1.exitTime O)).noLift ((y.1.noLift (y.1.exitTime O)).exitTime V) =
      y.1.noLift (y.1.exitTime V)
    rw [hT]
    exact IGBlueprint.PrintedIV.Same.noLift_noLift_le _ hle
  have hsmall : ∀ y : ExitPair U, Adm p O y.1 → norm V (exitRestrict V y) = norm V y := by
    intro y hy
    have hT : (y.1.exitRay V).exitTime V = y.1.exitTime V := hy.exitTime_restrict (h0 i) (hsub i)
    refine Prod.ext ?_ rfl
    show (y.1.exitRay V).noLift ((y.1.exitRay V).exitTime V) = y.1.noLift (y.1.exitTime V)
    rw [hT]
    exact noLift_absolute y.1 le_rfl
  have hpm : AEMeasurable (fun x : MaxPair U => ((x.1 (j i), x.2) : ExitPair U)) J' :=
    (measurable_piece (j i)).aemeasurable
  have hBpm : AEMeasurable (fun x : MaxPair U => norm O (x.1 (j i), x.2)) J' :=
    hB.comp_measurable (measurable_piece (j i))
  have hmapO : J'.map (fun x => norm O (x.1 (j i), x.2)) = lam :=
    (AEMeasurable.map_map_of_aemeasurable hB hpm).symm
  have hcomp : (fun x : MaxPair U => (((f x i).noLift ((f x i).exitTime V), x.2) : ExitPair U))
      =ᵐ[J'] fun x => norm V (norm O (x.1 (j i), x.2)) := by
    filter_upwards [hadm'] with x hx
    rw [hread _ (hx (j i))]
    exact hsmall (x.1 (j i), x.2) (hx (j i))
  have hψ' : AEMeasurable (norm V) (J'.map (fun x => norm O (x.1 (j i), x.2))) := by
    rw [hmapO]; exact hψ
  have hν1 : AEMeasurable
      (fun x : MaxPair U => (((f x i).noLift ((f x i).exitTime V), x.2) : ExitPair U)) J' :=
    (hψ'.comp_aemeasurable hBpm).congr hcomp.symm
  have hνlaw : J'.map (fun x => (((f x i).noLift ((f x i).exitTime V), x.2) : ExitPair U)) =
      lam.map (norm V) := by
    rw [Measure.map_congr hcomp, ← hmapO]
    exact (AEMeasurable.map_map_of_aemeasurable hψ' hBpm).symm
  have hμ1 : AEMeasurable
      (fun x : MaxPair U => (((x.1 i).noLift ((x.1 i).exitTime V), x.2) : ExitPair U)) J :=
    hA.comp_measurable (measurable_piece i)
  have hμlaw : J.map (fun x => (((x.1 i).noLift ((x.1 i).exitTime V), x.2) : ExitPair U)) =
      E.map (norm V) := by
    have h1 : J.map (fun x => (((x.1 i).noLift ((x.1 i).exitTime V), x.2) : ExitPair U)) =
        (J.map (fun x => ((x.1 i, x.2) : ExitPair U))).map (norm V) :=
      (AEMeasurable.map_map_of_aemeasurable hA (measurable_piece i).aemeasurable).symm
    exact h1.trans hAm
  have hlamE : lam.map (norm V) = E.map (norm V) := by
    have hF1 : AEMeasurable (norm V) (F.map (norm O)) := by rw [hlamF]; exact hψ
    have hE1 : AEMeasurable (norm V) (F.map (exitRestrict V)) := by rw [hlaw.2]; exact hA'
    rw [← hlamF, AEMeasurable.map_map_of_aemeasurable hF1 hB', ← hlaw.2,
      AEMeasurable.map_map_of_aemeasurable hE1 hlaw.1]
    refine Measure.map_congr (hFadm.mono fun y hy => ?_)
    show norm V (norm O y) = norm V (exitRestrict V y)
    rw [hread y hy, hsmall y hy]
  exact ⟨hμ1, hν1, by rw [hμlaw, hνlaw, hlamE]⟩

/-- **The same for the counterflow line from a point.** -/
theorem counter_exhaustion : CounterExhaustionStmt := by
  intro K α β hK ha U m z hG hU hc hm hz W W' hW hW'
  set D := around U z with hDdef
  set m' := fun w => -m (w + z) with hm'def
  have hp : (Seed.counter K α β).good := counter_good hK ha
  have hD : properData D m' := properData_seen hG hU hc hm hz
  obtain ⟨hcov, hsame⟩ := printed_exhaustion _ hp D m' hD W W' hW hW'
  refine ⟨hcov, fun J J' hJ hJ' => ?_⟩
  have h := hsame _ _ hJ.2.2 hJ'.2.2
  dsimp only at h ⊢
  rw [counterSeen_eq, counterSeen_eq] at h
  obtain ⟨hq, hq', heq⟩ := h
  set e := seenEquiv U z with he
  set q0 := fun x : MaxPair (around U z) =>
    ((fun i => (x.1 i).noLift ((x.1 i).exitTime (W i))), x.2) with hq0
  set q1 := fun x : MaxPair (around U z) =>
    ((fun i => (readAlong W' (W i) x.1).noLift ((readAlong W' (W i) x.1).exitTime (W i))), x.2)
    with hq1
  set T := fun a : Ray × Fld (around U z) => (a.1, fieldFrom U z (-a.2)) with hT
  have hTm : Measurable T := measurable_fst.prodMk
    ((fieldFrom U z).measurable.comp ((measurable_neg_field _).comp measurable_snd))
  have hfield : ∀ x : Ray × Fld U, x.2 = fieldFrom U z (-(e x).2) := by
    intro x
    rw [← seenEquiv_field U z x]
    exact ((fieldFrom U z).apply_symm_apply x.2).symm
  have hfun : (fun x : Ray × Fld U => ((fun i => (x.1 i).noLift ((x.1 i).exitTime (W i))), x.2))
      = T ∘ (q0 ∘ e) := by
    funext x
    exact Prod.ext rfl (hfield x)
  have hfun' : (fun x : Ray × Fld U =>
      ((fun i => (readAlong W' (W i) x.1).noLift ((readAlong W' (W i) x.1).exitTime (W i))), x.2))
      = T ∘ (q1 ∘ e) := by
    funext x
    exact Prod.ext rfl (hfield x)
  have key : ∀ (q2 : MaxPair (around U z) → Ray × Fld (around U z)) (Q : Measure (Ray × Fld U)),
      AEMeasurable q2 (Q.map e) →
      AEMeasurable (T ∘ (q2 ∘ e)) Q ∧ Q.map (T ∘ (q2 ∘ e)) = ((Q.map e).map q2).map T := by
    intro q2 Q hQ
    have h1 : AEMeasurable (q2 ∘ e) Q := hQ.comp_measurable e.measurable
    refine ⟨hTm.comp_aemeasurable h1, ?_⟩
    rw [hQ.map_map_of_aemeasurable e.measurable.aemeasurable,
      hTm.aemeasurable.map_map_of_aemeasurable h1]
  rw [hfun, hfun']
  refine ⟨(key q0 J hq).1, (key q1 J' hq').1, ?_⟩
  rw [(key q0 J hq).2, (key q1 J' hq').2, heq]

end IGBlueprint.PrintedIV.Exhaust
