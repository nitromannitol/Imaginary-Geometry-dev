import IGBlueprint.Lib.PrintedP4UMFStd
import IGBlueprint.Lib.PrintedP4R1DAny
import IGBlueprint.Lib.PrintedP4UnionMeanFullDef

/-!
# The mean is known to the record with whole interior lines, on every probability space

`UnionMeanFull` follows from the same statement on a standard Borel space. The record of the stops
is a function of the field (`full_records_read` with the empty open set). On the space of fields
with its law, the lines, the rays and the stops have copies, and the statement applies to them and
to the mean which `unionLawFull_holds` gives there. The Green law given the record alone then comes
back to the first space, and two means with the same Green law agree.
-/

set_option autoImplicit false
-- the hypotheses keep the names they have in the theorems
set_option linter.unusedVariables false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal Real
open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N62_8Fin

namespace IGBlueprint.PrintedIV

open InteractingSLE InteractingSLE.Restart

/-- **The step to every probability space.** -/
theorem union_mean_full_of_std (H : UnionMeanFullStd) : UnionMeanFull := by
  intro Ω _ p q N P _ k hk b hb h hh hlaw x φ z θ η ζ γ hη hγ ξ σ ρ w hσ hρ hσζ hb1 hb2 M hM hharm
    hgreen hnarrow χ
  have hu := IGBlueprint.Lib.N42_1WordField.steps_mean_spec hb
  set rec : Ω → StopRecord N := fun ω j => fullRec η ζ z γ k θ ξ σ ρ w j ω with hrec
  set X : HField → HField := InteractingSLE.WholeField.centredField id b.mean with hX
  have hXm : Measurable X := LQGMetric.measurable_distOn_iff.2 fun ψ => by
    simp only [hX, InteractingSLE.WholeField.centredField]
    exact (LQGMetric.measurable_distOn_apply ψ).sub measurable_const
  have hbot : ((⊥ : TopologicalSpace.Opens ℂ) : Set ℂ) ⊆ QuantumZipper.H := by simp
  have hbot' : closure ((⊥ : TopologicalSpace.Opens ℂ) : Set ℂ) = ∅ := by simp
  obtain ⟨G, hGm, hGd⟩ := InteractingSLE.GFF.exists_markovMap_upperHalfPlane hbot
  have hXG : Measurable fun f => InteractingSLE.LocalSets.markovCompl G (X f) :=
    (InteractingSLE.LocalSets.measurable_markovCompl hGm).comp hXm
  -- the record is a function of the field
  obtain ⟨F, hF, hrecF⟩ : ∃ F : HField → StopRecord N, Measurable F ∧
      ∀ᵐ ω ∂P, rec ω = F (h ω) := by
    have hz : LQGMetric.IsZeroBoundaryGFF InteractingSLE.upperHalfPlaneOpens
        (InteractingSLE.WholeField.centredField h b.mean) P :=
      InteractingSLE.Restart.isZeroBoundaryGFF_centredField_of_isGFFWithBoundaryData hh hu
    have hcont : ∀ i, ∀ᵐ ω ∂P, ContinuousOn (η i ω) {t | (t : ℝ≥0∞) ≤ ζ i ω} := by
      intro i
      obtain ⟨_, _, W, _, _, _, _, _, htr⟩ := hη i
      filter_upwards [htr] with ω hω
      have h1 := hω.2.1.add (continuousOn_const (c := (x i : ℂ)))
      exact h1.congr fun t _ => by simp
    have hray : ∀ i, ∀ᵐ ω ∂P, RayFacts (around hWin (z i)) (z i) (γ i ω) := fun i =>
      ae_rayFacts P k (θ i) hk b hb h (z i) (γ i) (hγ i)
    obtain ⟨Φ, B, hΦ, -, Hr⟩ := full_records_read P k hk b hb h hh hlaw x φ z θ η ζ γ hη hγ ξ σ ρ
      hσζ w hb1 hb2 hcont hray ⊥ (by rw [hbot']; exact isCompact_empty)
      (by rw [hbot']; exact empty_subset _) G hGm (hGd hz) N le_rfl
    refine ⟨fun f => Φ (InteractingSLE.LocalSets.markovCompl G (X f)), hΦ.comp hXG, ?_⟩
    filter_upwards [Hr] with ω hω
    have hB := hω.1.1 fun j _ => by rw [hbot']; exact disjoint_empty _
    funext j
    exact (hω.2 hB j j.isLt).symm
  -- the space of fields with the law of the field
  set ν : Measure HField := b.law with hν
  have : IsProbabilityMeasure ν := by
    rw [← hlaw.2]
    exact ⟨by rw [Measure.map_apply_of_aemeasurable hlaw.1 MeasurableSet.univ, preimage_univ,
      measure_univ]⟩
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hid : InteractingSLE.IsGFFWithBoundaryData ν id b.value b.changes :=
    IGBlueprint.Lib.N42_1WordField.gffLaw_boundary b.changes.finite_toSet hu
  have hidlaw : HasLawOn ν id b.law := ⟨aemeasurable_id, Measure.map_id⟩
  have pullν : ∀ {Q : HField → Prop}, (∀ᵐ f ∂ν, Q f) → ∀ᵐ ω ∂P, Q (h ω) := fun hQ =>
    ae_of_ae_map hlaw.1 (by rw [hlaw.2]; exact hQ)
  have pushν : ∀ {Q : HField → Prop}, MeasurableSet {f | Q f} → (∀ᵐ ω ∂P, Q (h ω)) →
      ∀ᵐ f ∂ν, Q f := fun hQ hω => by
    rw [← hlaw.2]
    exact (ae_map_iff hlaw.1 hQ).2 hω
  -- the lines
  choose η' ζ' hη' using fun i => InteractingSLE.exists_isFlowLine hk.1 hk.2 b.value b.changes hb
    (x i) (φ i) hid
  choose Φl hΦlm hΦl using fun i => InteractingSLE.AuditFix.ContactInputs.lemma75.{0} k hk.1 hk.2
    b.value b.changes hb (x i) (φ i)
  have hlines : ∀ᵐ ω ∂P, ∀ i, ζ' i (h ω) = ζ i ω ∧
      ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ i ω → η' i (h ω) t = η i ω t := by
    refine ae_all_iff.2 fun i => ?_
    filter_upwards [pullν (hΦl i ν id hid _ _ (hη' i)), hΦl i P h hh _ _ (hη i)] with ω h1 h2
    have e : ζ' i (h ω) = ζ i ω := h1.1.symm.trans h2.1
    refine ⟨e, fun t ht => ?_⟩
    exact (h1.2 t (e ▸ ht)).symm.trans (h2.2 t ht)
  have hpast : ∀ᵐ ω ∂P, ∀ i s, linePast (η' i) (ζ' i) s (h ω) = linePast (η i) (ζ i) s ω := by
    filter_upwards [hlines] with ω hω i s
    obtain ⟨e, he⟩ := hω i
    unfold linePast
    rw [e]
    congr 1
    funext r
    exact he _ ((ENNReal.coe_toNNReal_le_self).trans (min_le_right _ _))
  -- the rays
  have rays : ∀ i, ∃ γ' : HField → Ray,
      RaySample (.proper hWin b.mean) (.flow k 0 0) ν (z i) (θ i) id γ' ∧
      ∀ᵐ ω ∂P, γ' (h ω) = γ i ω := by
    intro i
    obtain ⟨-, htop, hconn, -⟩ := IGBlueprint.Lib.N43_1Fin.half_greenian
    have hfits : (Background.proper hWin b.mean).fits (.flow k 0 0) := IGBlueprint.Lib.N43_1Fin.half_fits hb
    have hzH : z i ∈ points hWin := (hγ i).1
    set V : Window := around hWin (z i) with hV
    set c : ℝ := θ i * (Seed.flow k 0 0).σ with hc
    have hprop : properData V (fun w => b.mean (w + z i) + c) :=
      IGBlueprint.Lib.N25_1.properData_around (b := .proper hWin b.mean) hfits.1 hconn htop hzH c
    obtain ⟨-, -, hs⟩ := id (hγ i)
    have hs' : HasLawOn P (fun ω => (γ i ω, moveField V (z i) c (h ω)))
        (maximal (.flow k 0 0) V fun w => b.mean (w + z i) + c) := by
      exact (ite_eq_right htop ▸ hs : HasLawOn P _ _)
    obtain ⟨Fr, hFr, -, hFx⟩ := IGBlueprint.Lib.N78_Mri.exists_ray hk hprop
    have hFγ : ∀ᵐ ω ∂P, Fr (moveField V (z i) c (h ω)) = γ i ω := by
      rw [← hs'.2] at hFx
      exact ae_of_ae_map hs'.1 hFx
    have hmove : Measurable (moveField (U := hWin) V (z i) c) :=
      IGBlueprint.Lib.N25_1.measurable_moveField (z i) c fun w hw => by
        rw [hV, IGBlueprint.Lib.N25_6Fin.points_around htop] at hw
        exact hw
    set pr : HField → Ray × Fld V := fun f => (Fr (moveField V (z i) c f), moveField V (z i) c f)
      with hpr
    have hprm : Measurable pr := (hFr.comp hmove).prodMk hmove
    refine ⟨fun f => Fr (moveField V (z i) c f), ⟨hzH, (hFr.comp hmove).aemeasurable, ?_⟩, hFγ⟩
    have key : HasLawOn ν pr (maximal (.flow k 0 0) V fun w => b.mean (w + z i) + c) := by
      refine ⟨hprm.aemeasurable, ?_⟩
      rw [← hlaw.2, AEMeasurable.map_map_of_aemeasurable hprm.aemeasurable hlaw.1, ← hs'.2]
      refine Measure.map_congr (hFγ.mono fun ω e => ?_)
      exact Prod.ext e rfl
    dsimp only
    rw [ite_eq_right (show (Background.proper hWin b.mean).U ≠ ⊤ from htop)]
    exact key
  choose γ' hγ' hrays using rays
  -- on the fields the pieces are measurable in field and time
  have hzν : LQGMetric.IsZeroBoundaryGFF InteractingSLE.upperHalfPlaneOpens
      (InteractingSLE.WholeField.centredField id b.mean) ν :=
    InteractingSLE.Restart.isZeroBoundaryGFF_centredField_of_isGFFWithBoundaryData hid hu
  have lineL : ∀ i, ∃ L : HField × ℝ≥0∞ → ℝ≥0∞ × (ℚ≥0 → ℂ), Measurable L ∧
      ∀ᵐ f ∂ν, ∀ s, linePast (η' i) (ζ' i) s f = L (f, s) := by
    intro i
    obtain ⟨T, R, -, hR, Hl⟩ := line_read ν k (x i) (φ i) hk b hb id hid (η' i) (ζ' i) (hη' i)
      b.mean hu ⊥ hbot G hGm (hGd hzν)
    refine ⟨fun a => R (InteractingSLE.LocalSets.markovCompl G (X a.1), a.2),
      hR.comp ((hXG.comp measurable_fst).prodMk measurable_snd), ?_⟩
    filter_upwards [Hl] with f hf s
    refine (hf.2 s ?_).symm
    refine le_of_le_of_eq le_top (hf.1.trans ?_).symm
    simp [InteractingSLE.Sec6.firstEntrance]
  have rayQ : ∀ i, ∃ Q : HField × ℝ → (ℚ → ℂ), Measurable Q ∧
      ∀ᵐ f ∂ν, ∀ t, rayPast (z i) (γ' i) k (θ i) t f = Q (f, t) := by
    intro i
    obtain ⟨T, R, -, hR, Hl⟩ := ray_past_read ν k (θ i) hk b hb id hidlaw b.mean (z i) (γ' i)
      (hγ' i) ⊥ (hγ i).1 (by rw [hbot']; exact notMem_empty _) G (hGd hzν)
    refine ⟨fun a => R (InteractingSLE.LocalSets.markovCompl G (X a.1), a.2),
      hR.comp ((hXG.comp measurable_fst).prodMk measurable_snd), ?_⟩
    filter_upwards [Hl] with f hf t
    exact (hf t fun s _ _ => by rw [hbot']; exact notMem_empty _).1.symm
  choose L hLm hL using lineL
  choose Q hQm hQ using rayQ
  -- the whole interior lines, read off the field by the same reader with one whole stop
  have wholeW : ∀ i, ∃ W : HField → (ℚ → ℂ), Measurable W ∧
      ∀ᵐ f ∂ν, rayWhole (z i) (γ' i) k (θ i) f = W f := by
    intro i
    have hcont : ∀ i, ∀ᵐ f ∂ν, ContinuousOn (η' i f) {t | (t : ℝ≥0∞) ≤ ζ' i f} := by
      intro i
      obtain ⟨_, _, W, _, _, _, _, _, htr⟩ := hη' i
      filter_upwards [htr] with f hf
      have h1 := hf.2.1.add (continuousOn_const (c := (x i : ℂ)))
      exact h1.congr fun t _ => by simp
    have hray : ∀ i, ∀ᵐ f ∂ν, RayFacts (around hWin (z i)) (z i) (γ' i f) := fun i =>
      ae_rayFacts ν k (θ i) hk b hb id (z i) (γ' i) (hγ' i)
    obtain ⟨Φ, B, hΦ, -, Hr⟩ := full_records_read (N := 1) ν k hk b hb id hid hidlaw x φ z θ η' ζ'
      γ' hη' hγ' (fun _ => .inr i) (fun _ _ => 0) (fun _ _ => 0)
      (fun _ _ => nofun) (fun _ => true) (fun _ _ => nofun) (fun _ _ _ => nofun) hcont hray ⊥ (by rw [hbot']; exact isCompact_empty)
      (by rw [hbot']; exact empty_subset _) G hGm (hGd hzν) 1 le_rfl
    refine ⟨fun f => Sum.elim (fun _ _ => 0) Prod.snd
        (Φ (InteractingSLE.LocalSets.markovCompl G (X f)) 0),
      (measurable_const.sumElim measurable_snd).comp
        ((measurable_pi_apply 0).comp (hΦ.comp hXG)), ?_⟩
    filter_upwards [Hr] with f hf
    have hB := hf.1.1 fun j _ => by rw [hbot']; exact disjoint_empty _
    have e := hf.2 hB 0 Nat.one_pos
    have e' : Φ (InteractingSLE.LocalSets.markovCompl G (X f)) 0
        = .inr (0, rayWhole (z i) (γ' i) k (θ i) f) := e.trans (by simp [fullRec])
    simp only [e', Sum.elim_inr]
  choose W hWm hW using wholeW
  have hraypast : ∀ᵐ ω ∂P, (∀ i t, rayPast (z i) (γ' i) k (θ i) t (h ω)
        = rayPast (z i) (γ i) k (θ i) t ω) ∧
      (∀ i, rayWhole (z i) (γ' i) k (θ i) (h ω) = rayWhole (z i) (γ i) k (θ i) ω) ∧
      fullRest η' z γ' k θ ξ (fun j f => Sum.elim Prod.fst (fun _ => 0) (F f j))
          (fun j f => Sum.elim (fun _ => 0) Prod.fst (F f j)) w (h ω)
        = fullRest η z γ k θ ξ σ ρ w ω := by
    have hle : ∀ᵐ ω ∂P, ∀ j i, ξ j = .inl i → σ j ω ≤ ζ i ω :=
      ae_all_iff.2 fun j => ae_all_iff.2 fun i => eventually_imp_distrib_left.2 (hσζ j i)
    filter_upwards [ae_all_iff.2 hrays, hlines, hrecF, hle] with ω hr hl hR hle
    refine ⟨fun i t => by unfold rayPast; rw [hr i], fun i => by unfold rayWhole; rw [hr i], ?_⟩
    unfold fullRest
    congr 1
    refine iUnion_congr fun j => ?_
    have e := congrFun hR j
    simp only [hrec, fullRec] at e
    unfold fullSeen
    rcases hξ : ξ j with i | i
    · simp only [hξ, Sum.elim_inl] at e ⊢
      unfold lineSeen
      dsimp only
      rw [← e]
      simp only [Sum.elim_inl]
      exact congrArg closure (image_congr fun t ht => (hl i).2 t (le_trans ht (hle j i hξ)))
    · simp only [hξ, Sum.elim_inr] at e ⊢
      cases hwj : w j
      · simp only [hwj, Bool.false_eq_true, if_false] at e ⊢
        unfold raySeen
        dsimp only
        rw [← e]
        simp only [Sum.elim_inr]
        rw [hr i]
      · simp only [if_true]
        unfold rayAll
        rw [hr i]
  set σ' : Fin N → HField → ℝ≥0∞ := fun j f => Sum.elim Prod.fst (fun _ => 0) (F f j) with hσ'
  set ρ' : Fin N → HField → ℝ := fun j f => Sum.elim (fun _ => 0) Prod.fst (F f j) with hρ'
  have hσ'm : ∀ j, Measurable (σ' j) := fun j =>
    (measurable_fst.sumElim measurable_const).comp ((measurable_pi_apply j).comp hF)
  have hρ'm : ∀ j, Measurable (ρ' j) := fun j =>
    (measurable_const.sumElim measurable_fst).comp ((measurable_pi_apply j).comp hF)
  have hstop : ∀ᵐ ω ∂P, (∀ j i, ξ j = .inl i → σ' j (h ω) = σ j ω) ∧
      ∀ j i, ξ j = .inr i → w j = false → ρ' j (h ω) = ρ j ω := by
    filter_upwards [hrecF] with ω hR
    refine ⟨fun j i hj => ?_, fun j i hj hwj => ?_⟩
    · have e := congrFun hR j
      simp only [hrec, fullRec, hj, Sum.elim_inl] at e
      simp only [hσ', ← e, Sum.elim_inl]
    · have e := congrFun hR j
      simp only [hrec, fullRec, hj, hwj, Sum.elim_inr, Bool.false_eq_true, if_false] at e
      simp only [hρ', ← e, Sum.elim_inr]
  set Vr : Fin N → HField → StopValue := fun j f =>
    Sum.elim (fun i => .inl (σ' j f, L i (f, σ' j f)))
      (fun i => .inr (if w j then (0, W i f) else (ρ' j f, Q i (f, ρ' j f)))) (ξ j) with hVr
  have hVrm : ∀ j, Measurable (Vr j) := fun j => by
    simp only [hVr]
    rcases ξ j with i | i
    · exact measurable_inl.comp ((hσ'm j).prodMk ((hLm i).comp (measurable_id.prodMk (hσ'm j))))
    · refine measurable_inr.comp ?_
      cases w j
      · simp only [Bool.false_eq_true, if_false]
        exact (hρ'm j).prodMk ((hQm i).comp (measurable_id.prodMk (hρ'm j)))
      · simp only [if_true]
        exact measurable_const.prodMk (hWm i)
  have hVF : ∀ᵐ f ∂ν, ∀ j, Vr j f = F f j := by
    refine ae_all_iff.2 fun j => pushν (measurableSet_eq_sum _ _ (hVrm j)
      ((measurable_pi_apply j).comp hF)) ?_
    filter_upwards [hrecF, hstop, hpast, hraypast, pullν (ae_all_iff.2 hL),
      pullν (ae_all_iff.2 hQ), pullν (ae_all_iff.2 hW)] with ω hR hs hp hr hLω hQω hWω
    rw [← congrFun hR j]
    simp only [hVr, hrec, fullRec]
    rcases hξ : ξ j with i | i
    · simp only [Sum.elim_inl]
      rw [← hLω i, hp i, hs.1 j i hξ]
    · simp only [Sum.elim_inr]
      cases hwj : w j
      · simp only [Bool.false_eq_true, if_false]
        rw [← hQω i, hr.1 i, hs.2 j i hξ hwj]
      · simp only [if_true]
        rw [← hWω i, hr.2.1 i]
  have hrec' : ∀ᵐ f ∂ν, (fun j => fullRec η' ζ' z γ' k θ ξ σ' ρ' w j f) = F f := by
    filter_upwards [hVF, ae_all_iff.2 hL, ae_all_iff.2 hQ, ae_all_iff.2 hW] with f hf hLf hQf hWf
    funext j
    rw [← hf j]
    simp only [hVr, fullRec]
    rcases ξ j with i | i
    · simp only [Sum.elim_inl]
      rw [hLf i]
    · simp only [Sum.elim_inr]
      rw [hQf i, hWf i]
  have hσζ' : ∀ j i, ξ j = .inl i → ∀ᵐ f ∂ν, σ' j f ≤ ζ' i f := by
    intro j i hj
    have h1 : ∀ᵐ f ∂ν, σ' j f ≤ (Φl i f).1 := by
      refine pushν (measurableSet_le (hσ'm j) (measurable_fst.comp (hΦlm i))) ?_
      filter_upwards [hstop, hΦl i P h hh _ _ (hη i), hσζ j i hj] with ω hs hΦ hle
      rw [hs.1 j i hj, hΦ.1]
      exact hle
    filter_upwards [h1, hΦl i ν id hid _ _ (hη' i)] with f h1 h2
    exact h1.trans_eq h2.1
  have hb1' : ∀ j i, ξ j = .inl i → ∀ t : ℝ≥0∞, Known ν
      (observed (fun f => ((fun l : {l : Fin N // l < j} => fullRec η' ζ' z γ' k θ ξ σ' ρ' w l.1 f),
        linePast (η' i) (ζ' i) t f))) {f | σ' j f ≤ t} := by
    intro j i hj t
    · obtain ⟨B, ⟨C, hC, rfl⟩, hAB⟩ := hb1 j i hj t
      set V' := fun f : HField => ((fun l : {l : Fin N // l < j} => fullRec η' ζ' z γ' k θ ξ σ' ρ' w l.1 f),
        linePast (η' i) (ζ' i) t f) with hV'
      set V₀ := fun f : HField => ((fun l : {l : Fin N // l < j} => F f l.1), L i (f, t)) with hV₀
      have hV₀m : Measurable V₀ :=
        (measurable_pi_iff.2 fun l : {l : Fin N // l < j} => (measurable_pi_apply l.1).comp hF).prodMk
          ((hLm i).comp measurable_prodMk_right)
      refine ⟨V' ⁻¹' C, ⟨C, hC, rfl⟩, ?_⟩
      have h1 : ∀ᵐ f ∂ν, (σ' j f ≤ t ↔ V₀ f ∈ C) := by
        refine pushν (Q := fun f => σ' j f ≤ t ↔ V₀ f ∈ C) ?_ ?_
        · exact ((measurableSet_le (hσ'm j) measurable_const).mem.iff (hV₀m hC).mem).setOf
        filter_upwards [hAB, hstop, hrecF, hpast, pullν (hL i)] with ω hA hs hR hp hLω
        have e : V₀ (h ω) = ((fun l : {l : Fin N // l < j} => fullRec η ζ z γ k θ ξ σ ρ w l.1 ω),
            linePast (η i) (ζ i) t ω) := by
          refine Prod.ext (funext fun l => (congrFun hR l.1).symm) ?_
          exact (hLω t).symm.trans (hp i t)
        rw [hs.1 j i hj, e]
        exact hA
      filter_upwards [h1, hrec', hL i] with f h1 hr hLf
      have e : V' f = V₀ f := Prod.ext (funext fun l => congrFun hr l.1) (hLf t)
      show σ' j f ≤ t ↔ V' f ∈ C
      rw [e]
      exact h1
  have hb2' : ∀ j i, ξ j = .inr i → w j = false → ∀ t : ℝ, Known ν
      (observed (fun f => ((fun l : {l : Fin N // l < j} => fullRec η' ζ' z γ' k θ ξ σ' ρ' w l.1 f),
        rayPast (z i) (γ' i) k (θ i) t f))) {f | ρ' j f ≤ t} := by
    intro j i hj hwj t
    · obtain ⟨B, ⟨C, hC, rfl⟩, hAB⟩ := hb2 j i hj hwj t
      set V' := fun f : HField => ((fun l : {l : Fin N // l < j} => fullRec η' ζ' z γ' k θ ξ σ' ρ' w l.1 f),
        rayPast (z i) (γ' i) k (θ i) t f) with hV'
      set V₀ := fun f : HField => ((fun l : {l : Fin N // l < j} => F f l.1), Q i (f, t)) with hV₀
      have hV₀m : Measurable V₀ :=
        (measurable_pi_iff.2 fun l : {l : Fin N // l < j} => (measurable_pi_apply l.1).comp hF).prodMk
          ((hQm i).comp measurable_prodMk_right)
      refine ⟨V' ⁻¹' C, ⟨C, hC, rfl⟩, ?_⟩
      have h1 : ∀ᵐ f ∂ν, (ρ' j f ≤ t ↔ V₀ f ∈ C) := by
        refine pushν (Q := fun f => ρ' j f ≤ t ↔ V₀ f ∈ C) ?_ ?_
        · exact ((measurableSet_le (hρ'm j) measurable_const).mem.iff (hV₀m hC).mem).setOf
        filter_upwards [hAB, hstop, hrecF, hraypast, pullν (hQ i)] with ω hA hs hR hp hQω
        have e : V₀ (h ω) = ((fun l : {l : Fin N // l < j} => fullRec η ζ z γ k θ ξ σ ρ w l.1 ω),
            rayPast (z i) (γ i) k (θ i) t ω) := by
          refine Prod.ext (funext fun l => (congrFun hR l.1).symm) ?_
          exact (hQω t).symm.trans (hp.1 i t)
        rw [hs.2 j i hj hwj, e]
        exact hA
      filter_upwards [h1, hrec', hQ i] with f h1 hr hQf
      have e : V' f = V₀ f := Prod.ext (funext fun l => congrFun hr l.1) (hQf t)
      show ρ' j f ≤ t ↔ V' f ∈ C
      rw [e]
      exact h1
  obtain ⟨-, M', hM'm, hharm', hgreen'⟩ := unionLawFull_holds ν k hk b hb id hid hidlaw x φ z θ η'
    ζ' γ' hη' hγ' ξ σ' ρ' w (fun j => (hσ'm j).aemeasurable) (fun j => (hρ'm j).aemeasurable) hσζ'
    hb1' hb2'
  have known := H (Ω := HField) ν k hk b hb id hid hidlaw x φ z θ η' ζ' γ' hη' hγ' ξ σ' ρ'
    w (fun j => (hσ'm j).aemeasurable) (fun j => (hρ'm j).aemeasurable) hσζ' hb1' hb2' M' hM'm
    hharm' hgreen' hnarrow
  have eσ := readSigma_record_pair ν (fun f j => fullRec η' ζ' z γ' k θ ξ σ' ρ' w j f) M' known
  -- the record on the first space
  set R : Ω → StopRecord N := fun ω => F (hlaw.1.mk h ω) with hRdef
  have hR : Measurable R := hF.comp hlaw.1.measurable_mk
  have hRF : ∀ᵐ ω ∂P, R ω = F (h ω) := hlaw.1.ae_eq_mk.mono fun ω e => by
    show F (hlaw.1.mk h ω) = F (h ω)
    rw [← e]
  have hrecR : rec =ᵐ[P] R := by
    filter_upwards [hrecF, hRF] with ω e1 e2
    rw [e1, e2]
  have hG2le : readSigma P (fun ω => (rec ω, M ω)) ≤ ‹MeasurableSpace Ω› :=
    MeasurableSpace.generateFrom_le fun A hA => hA.1
  have h12 : MeasurableSpace.comap R inferInstance ≤ readSigma P (fun ω => (rec ω, M ω)) := by
    rintro A ⟨S, hS, rfl⟩
    refine MeasurableSpace.measurableSet_generateFrom
      ⟨hR hS, (fun ω => (rec ω, M ω)) ⁻¹' (S ×ˢ univ),
        ⟨S ×ˢ univ, hS.prod MeasurableSet.univ, rfl⟩, ?_⟩
    filter_upwards [hrecR] with ω e
    simp [e]
  -- for each test the two means agree modulo `2π`
  have agree : ∀ ψ : HTest, ∃ Fψ : StopRecord N → ℝ, Measurable Fψ ∧
      (∀ᵐ ω ∂P, M' (h ω) ψ = Fψ (rec ω)) ∧
      ∀ᵐ ω ∂P, ∃ n : ℤ, (n : ℝ) * (2 * π) = M ω ψ - Fψ (R ω) := by
    intro ψ
    obtain ⟨Fψ, hFψ, hK⟩ := known ψ
    have hKF : ∀ᵐ f ∂ν, M' f ψ = Fψ (F f) := by
      filter_upwards [hK, hrec'] with f h1 h2
      rw [h1, h2]
    have hMF : ∀ᵐ ω ∂P, M' (h ω) ψ = Fψ (rec ω) := by
      filter_upwards [pullν hKF, hrecF] with ω h1 h2
      rw [h1, h2]
    refine ⟨Fψ, hFψ, hMF, ?_⟩
    have hcis : Continuous cis := by unfold cis; fun_prop
    have ncis : ∀ y, ‖cis y‖ = 1 := fun y => Complex.norm_exp_ofReal_mul_I y
    have hi : Integrable (fun f : HField => cis (f ψ)) ν :=
      (integrable_const (1 : ℝ)).mono'
        (hcis.measurable.comp (LQGMetric.measurable_distOn_apply ψ)).aestronglyMeasurable
        (ae_of_all _ fun _ => (ncis _).le)
    obtain ⟨κ, hκ, eκ⟩ := (stronglyMeasurable_condExp (μ := ν) (f := fun f : HField => cis (f ψ))
      (m := MeasurableSpace.comap F inferInstance)).measurable.exists_eq_measurable_comp
    have hhψ : AEMeasurable (fun ω => h ω ψ) P :=
      (LQGMetric.measurable_distOn_apply ψ).comp_aemeasurable hlaw.1
    have H1 := condExp_pull P ν h hlaw.1 hlaw.2 F hF R hR hRF _ hi (fun ω => cis (h ω ψ))
      (ae_of_all _ fun _ => rfl) κ hκ (EventuallyEq.of_eq eκ)
    -- the value of `κ` is the Gaussian one
    have g1 := hgreen'.2.2 ψ
    rw [eσ] at g1
    have g2 := g1.symm.trans (condExp_readSigma ν _ F hrec' hF _ hi)
    have g3 : ∀ᵐ f ∂ν, κ (F f) = charGaussian (M' f ψ)
        (greenCov (fullRest η' z γ' k θ ξ σ' ρ' w f) ψ ψ) := by
      filter_upwards [g2] with f e
      exact (congrFun eκ f).symm.trans e.symm
    have H1' : P[fun ω => cis (h ω ψ) | MeasurableSpace.comap R inferInstance]
        =ᵐ[P] fun ω => charGaussian (Fψ (R ω))
          (greenCov (fullRest η z γ k θ ξ σ ρ w ω) ψ ψ) := by
      filter_upwards [H1, pullν g3, hRF, hraypast, hMF, hrecR] with ω h1 h2 h3 h4 h5 h6
      rw [h1, h3, h2, h4.2.2, h5, h6, h3]
    have haψ : AEMeasurable (fun ω => M ω ψ) P :=
      (LQGMetric.measurable_distOn_apply ψ).comp_aemeasurable hM
    exact mean_agree P h12 hG2le _ (fun ω => M ω ψ) (fun ω => Fψ (R ω)) _ haψ
      (hFψ.comp (comap_measurable R)) H1' (hgreen.2.2 ψ)
  -- two tests with incommensurable scales
  obtain ⟨F1, hF1, hMF1, h1⟩ := agree χ
  obtain ⟨F2, hF2, hMF2, h2⟩ := agree (Real.sqrt 2 • χ)
  refine ⟨F1, hF1, ?_⟩
  filter_upwards [h1, h2, hMF1, hMF2, hrecR] with ω ⟨n, hn⟩ ⟨m, hm⟩ e1 e2 e3
  have l1 : M ω (Real.sqrt 2 • χ) = Real.sqrt 2 * M ω χ := by rw [map_smul, smul_eq_mul]
  have l2 : M' (h ω) (Real.sqrt 2 • χ) = Real.sqrt 2 * M' (h ω) χ := by rw [map_smul, smul_eq_mul]
  rw [← e3, ← e2, l1, l2] at hm
  rw [← e3, ← e1] at hn
  have hmn : (m : ℝ) = Real.sqrt 2 * n := by
    have : (m : ℝ) * (2 * π) = (Real.sqrt 2 * n) * (2 * π) := by
      rw [hm, ← mul_sub, ← hn, mul_assoc]
    exact mul_right_cancel₀ (by positivity) this
  have hn0 : n = 0 := by
    by_contra hn0
    exact (irrational_sqrt_two.mul_intCast hn0).ne_int m hmn.symm
  show M ω χ = F1 (rec ω)
  rw [hn0, Int.cast_zero, zero_mul] at hn
  rw [← e1]
  exact sub_eq_zero.1 hn.symm

/-- **The mean is known to the record**, stopped and whole flow lines. -/
theorem union_mean_full_of (hCol : OneSidedEndsFull) : UnionMeanFull :=
  union_mean_full_of_std (union_mean_full_std_of hCol)

end IGBlueprint.PrintedIV
