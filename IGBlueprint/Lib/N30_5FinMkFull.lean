import IGBlueprint.Lib.N30_5FinMkEv
import IGBlueprint.Lib.N30_5FinMkMesh

/-!
# Node 30.5, `MarkedOn`: a complete ray

`norAll_full`: the run whose request `j` is the complete ray `i` has the property `NorAll` if the runs with this ray cut at
`min k (e k)` have it; `nor_full`: the event that the request `j` of a run is the complete ray `i`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_5FinMk

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_2Rec
  IGBlueprint.Lib.N30_2Meas IGBlueprint.Lib.N30_3FinAdv IGBlueprint.Lib.N30_2FinG IGBlueprint.Lib.N30_5FinHel
  IGBlueprint.Lib.N30_5Fin

variable {n m : ℕ} {d : Survey n} {Ω : Type} {m₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {r : SurveyRun d m Ω}

omit mΩ in
theorem tr_chg (j : Fin m) (i : Fin n) (c : Ω → RayCut) (l : ℕ) (t : ℝ) : tr (chg r j i c) j i l t = tr r j i l t := by
  unfold tr chg
  congr 1
  funext x
  exact upd_upd (r.s x) j i i _ _

theorem aemeasurable_chg (ha : AEMeasurable r.s P) (j : Fin m) (i : Fin n) (c : RayCut) :
    AEMeasurable (chg r j i fun _ => c).s P := by
  have h : Measurable fun s : Schedule n m => Function.update s j (⟨i, c, true⟩ : Request n) := measurable_update_left
  exact h.comp_aemeasurable ha

theorem evt_pi {ι : Type} {X : ι → Type} [∀ i, MeasurableSpace (X i)] {f : Ω → ∀ i, X i}
    (h : ∀ i, EventuallyMeasurable m₀ (ae P) fun x => f x i) : EventuallyMeasurable m₀ (ae P) f :=
  (@measurable_pi_iff _ _ _ (eventuallyMeasurableSpace m₀ (ae P)) _ _).2 h

omit mΩ in
theorem big_ex {i : Fin n} (x : Ω) (l : ℕ) (hx : ∀ i, Rg d.p (around d.b.U (d.z i)) (r.γ x i)) : ∃ N : ℕ, ∀ k ≥ N,
    et d.b.U d.z (r.γ x) i l ≤ min (k : ℝ) (et d.b.U d.z (r.γ x) i k) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (et d.b.U d.z (r.γ x) i l)
  refine ⟨max N l, fun k hk => le_min (hN.trans ?_) (et_mono hx ((le_max_right _ _).trans hk))⟩
  exact_mod_cast (le_max_left _ _).trans hk

variable [NeZero n] {j : Fin m} {i : Fin n}

/-- The records of the cuts at `min k (e k)` increase. -/
theorem cuts_mono (hrg : ∀ᵐ x ∂P, ∀ i, Rg d.p (around d.b.U (d.z i)) (r.γ x i)) :
    Monotone fun k : ℕ => readSigma P (tr r j i k k).R := by
  refine monotone_nat_of_le_succ fun k => ?_
  refine N30_2Ker.readSigma_mono (f := fun L => recut d.b.U d.z j (exT d.b.U d.z j k (min k (cutT j L), L), L))
    ((measurable_recut j).comp (((measurable_exT _ _ _ _).comp ((measurable_const.min (measurable_cutT j)).prodMk
      measurable_id)).prodMk measurable_id)) (hrg.mono fun x hx => ?_)
  have h1 : cutT j ((tr r j i (k + 1) ((k + 1 : ℕ) : ℝ)).R x) = min ((k + 1 : ℕ) : ℝ) (et d.b.U d.z (r.γ x) i (k + 1)) := cutT_R (by rw [tr_s])
  have h2 := exT_eq (r := r) (j := j) (i := i) (x := x) hx k
    (κ := fun x => .cut (min ((k + 1 : ℕ) : ℝ) (et d.b.U d.z (r.γ x) i (k + 1))))
    (a := min k (min ((k + 1 : ℕ) : ℝ) (et d.b.U d.z (r.γ x) i (k + 1)))) (Or.inl ⟨_, rfl, min_le_right _ _⟩)
  have h3 : min (et d.b.U d.z (r.γ x) i k) (min (k : ℝ) (min ((k + 1 : ℕ) : ℝ) (et d.b.U d.z (r.γ x) i (k + 1)))) =
      min (k : ℝ) (et d.b.U d.z (r.γ x) i k) := by
    have m1 : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast k.le_succ
    rw [← min_assoc (k : ℝ), min_eq_left m1, min_left_comm, min_eq_left (et_mono hx k.le_succ)]
  show recut d.b.U d.z j (exT d.b.U d.z j k (min k (cutT j ((tr r j i (k + 1) ((k + 1 : ℕ) : ℝ)).R x)), (tr r j i (k + 1) ((k + 1 : ℕ) : ℝ)).R x), (tr r j i (k + 1) ((k + 1 : ℕ) : ℝ)).R x) = _
  rw [h1]
  erw [h2]
  rw [h3]
  refine (recut_upd hx (Or.inl ⟨_, rfl, ?_⟩)).1
  exact min_le_min (by exact_mod_cast k.le_succ) (et_mono hx k.le_succ)

theorem evt_full (hrg : ∀ᵐ x ∂P, ∀ i, Rg d.p (around d.b.U (d.z i)) (r.γ x i))
    (hTe : ∀ k : ℕ, EventuallyMeasurable m₀ (ae P) (tr r j i k k).R) :
    EventuallyMeasurable m₀ (ae P) (chg r j i fun _ => .full).R := by
  have hent : ∀ k' : Fin m, EventuallyMeasurable m₀ (ae P)
      fun x => entry ((chg r j i fun _ => .full).R x) k' := by
    intro k'
    by_cases hk : k' = j
    · subst hk
      have h1 : EventuallyMeasurable m₀ (ae P) fun x => (entry ((chg r k' i fun _ => .full).R x) k').2.2.2 := by
        refine evt_pi fun l => ?_
        refine evt_limit (g := fun (k : ℕ) x => (entry ((tr r k' i k k).R x) k').2.2.2 l) (fun k => ?_)
          (hrg.mono fun x hx => ?_)
        · have h2 : Measurable fun L : Reports n => (entry L k').2.2.2 l := (measurable_pi_apply l).comp
            (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_entry _))))
          exact h2.comp_eventuallyMeasurable (hTe k)
        · obtain ⟨N, hN⟩ := big_ex (i := i) x l hx
          exact ⟨N, fun k hk => stage_big hx (hN k hk)⟩
      have h2 : (fun x => entry ((chg r k' i fun _ => .full).R x) k') =
          (fun g : Ray => ((i, RayCut.full, true, g) : Entry n)) ∘
            fun x => (entry ((chg r k' i fun _ => .full).R x) k').2.2.2 := funext fun x => by
        obtain ⟨a1, a2, a3⟩ := entry_full (r := r) (j := k') (i := i) (x := x)
        exact Prod.ext a1 (Prod.ext a2 (Prod.ext a3 rfl))
      rw [h2]
      have h3 : Measurable fun g : Ray => ((i, RayCut.full, true, g) : Entry n) :=
        measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_id))
      exact h3.comp_eventuallyMeasurable h1
    · refine evt_limit (g := fun (k : ℕ) x => entry ((tr r j i k k).R x) k')
        (fun k => (measurable_entry _).comp_eventuallyMeasurable (hTe k)) (hrg.mono fun x hx => ?_)
      obtain ⟨N, hN⟩ := big_ex (i := i) x 0 hx
      exact ⟨N, fun k hk' => entry_big (hN k hk') hk⟩
  have h3 : (chg r j i fun _ => .full).R = (fun F : Fin m → Entry n => List.ofFn F) ∘
      fun x (k' : Fin m) => entry ((chg r j i fun _ => .full).R x) k' := by
    funext x
    show (chg r j i fun _ => .full).R x = List.ofFn fun k' : Fin m => entry ((chg r j i fun _ => .full).R x) k'
    unfold SurveyRun.R SurveyRun.record
    simp only [entry_record]
    exact record_eq _ _ _ _ _
  rw [h3]
  have h4 : Measurable fun F : Fin m → Entry n => List.ofFn F := measurable_ofFn fun k => measurable_pi_apply k
  exact h4.comp_eventuallyMeasurable (evt_pi hent)

/-- **The record of the complete ray is the limit of the records of its cuts.** -/
theorem sigma_full (hrg : ∀ᵐ x ∂P, ∀ i, Rg d.p (around d.b.U (d.z i)) (r.γ x i))
    (hRT : ∀ k : ℕ, AEMeasurable (tr r j i k k).R P) :
    EventuallyMeasurable (⨆ k : ℕ, readSigma P (tr r j i k k).R) (ae P) (chg r j i fun _ => .full).R ∧
      readSigma P (chg r j i fun _ => .full).R = ⨆ k : ℕ, readSigma P (tr r j i k k).R := by
  have hTe : ∀ k : ℕ, EventuallyMeasurable (⨆ k : ℕ, readSigma P (tr r j i k k).R) (ae P) (tr r j i k k).R := fun k =>
    Measurable.eventuallyMeasurable_of_eventuallyEq
      ((N30_2Ker.measurable_mk_readSigma (hRT k)).mono (le_iSup (fun k : ℕ => readSigma P (tr r j i k k).R) k) le_rfl)
      (hRT k).ae_eq_mk
  have h1 := evt_full hrg hTe
  refine ⟨h1, le_antisymm (readSigma_le_of_evt (le_iSup (fun k : ℕ => readSigma P (tr r j i k k).R) 0)
    (iSup_le fun k => N30_2Ker.readSigma_le _) h1) ?_⟩
  refine iSup_le fun k => N30_2Ker.readSigma_mono
    (f := fun L => recut d.b.U d.z j (exT d.b.U d.z j k ((k : ℝ), L), L))
    ((measurable_recut j).comp (((measurable_exT _ _ _ _).comp (measurable_const.prodMk measurable_id)).prodMk
      measurable_id)) (hrg.mono fun x hx => ?_)
  have h2 := exT_eq (r := r) (j := j) (i := i) (x := x) hx k (κ := fun _ => .full) (a := k) (Or.inr rfl)
  show recut d.b.U d.z j (exT d.b.U d.z j k ((k : ℝ), (chg r j i fun _ => .full).R x), (chg r j i fun _ => .full).R x) = _
  rw [h2, min_comm]
  exact (recut_upd hx (Or.inr rfl)).1

omit [NeZero n] in
/-- The covariance of the complete ray is the limit of those of the cuts. -/
theorem cov_limit (hV : CutCov d) (hs : d.samples P r.h r.γ) (ha : ∀ᵐ x ∂P, d.cutsFit (r.γ x) (r.s x)) (φ : Test d.b.U) :
    ∀ᵐ x ∂P, x ∈ esc (chg r j i fun _ => .full) → Tendsto (fun k : ℕ => Vs (tr r j i k k) φ x) atTop
      (𝓝 (Vs (chg r j i fun _ => .full) φ x)) := by
  filter_upwards [hV P r.h r.γ hs, ha] with x hx hfit hesc
  have e1 : (chg r j i fun _ => .full).s x j = ⟨i, .full, true⟩ := Function.update_self _ _ _
  have hfit' : d.cutsFit (r.γ x) ((chg r j i fun _ => .full).s x) := by
    intro k
    by_cases hkj : k = j
    · subst hkj; rw [e1]; trivial
    · have e : (chg r j i fun _ => .full).s x k = r.s x k := Function.update_of_ne hkj _ _
      rw [e]; exact hfit k
  have h1 := (hx m ((chg r j i fun _ => .full).s x) j hfit' hesc φ).2.2 (by rw [e1])
  rw [e1] at h1
  have e2 : ∀ k : ℕ, Vs (tr r j i k k) φ x = greenCov (points (Schedule.outside d.b.U d.z (r.γ x)
      (Function.update ((chg r j i fun _ => .full).s x) j
        ⟨i, .cut (min (k : ℝ) (Ray.endTime (around d.b.U (d.z i)) (r.γ x i) k)), true⟩))) φ φ := fun k => by
    unfold Vs SurveyRun.complement
    congr 3
    exact (upd_upd (r.s x) j i i _ _).symm
  simp only [e2]
  exact h1

omit [NeZero n] in
/-- **A complete ray is the limit of its cuts.** -/
theorem norAll_full (hV : CutCov d) (hs : d.samples P r.h r.γ) (ha : Schedule.adapted d.b.U d.z P r.γ r.s .all)
    (hf : Fixed d.b.U d.z r.γ r.s (j.val + 1)) (hS : Stage P d m r.h r.γ j.val) (i : Fin n) :
    NorAll P (chg r j i fun _ => .full) := by
  intro φ
  have hP : IsProbabilityMeasure P := hs.2.2.2.2.1
  have : NeZero n := ⟨fun h => by subst h; exact i.elim0⟩
  obtain ⟨hγ, hrg⟩ := N30_2FinG.ae_rays hs
  set rf : SurveyRun d m Ω := chg r j i fun _ => .full with hrf
  set T : ℕ → SurveyRun d m Ω := fun k => tr r j i k k with hTdef
  have hT : ∀ k, Schedule.adapted d.b.U d.z P r.γ (T k).s .all ∧ Fixed d.b.U d.z r.γ (T k).s j.val := fun k =>
    adapted_chg hs ha hf (Or.inr ⟨k, k, fun _ => rfl⟩)
  have hNT : ∀ k, NorAll P (T k) := fun k => hS _ (hT k).1 (hT k).2
  have hRT : ∀ k, AEMeasurable (T k).R P := fun k => N30_2Rec.aemeasurable_record_all (hT k).1
  have hsf : AEMeasurable rf.s P := aemeasurable_chg ha.1 j i _
  set H : ℕ → MeasurableSpace Ω := fun k => readSigma P (T k).R with hH
  have hHle : ∀ k, H k ≤ _ := fun k => N30_2Ker.readSigma_le _
  have hsup : (⨆ k, H k) ≤ _ := iSup_le hHle
  have hmono : Monotone H := cuts_mono hrg
  obtain ⟨hRf, hG⟩ := sigma_full (r := r) (j := j) (i := i) hrg hRT
  -- the events
  obtain ⟨S, hSm, hSe⟩ := hRf (measurableSet_escR (U := d.b.U) (z := d.z) (m := m))
  have hSe' : ∀ᵐ x ∂P, x ∈ S ↔ x ∈ esc rf := by
    filter_upwards [hSe, hrg] with x h1 h2
    exact (iff_of_eq h1).symm.trans (mem_escR h2 _)
  let A : ℕ → Set Ω := fun K => (hRT K).mk _ ⁻¹' seesExit d.b.U d.z j 0
  have hA : ∀ K, MeasurableSet[H K] (A K) := fun K =>
    N30_2Ker.measurable_mk_readSigma (hRT K) (measurableSet_seesExit _ _)
  have hAe : ∀ᵐ x ∂P, ∀ K, x ∈ A K ↔ et d.b.U d.z (r.γ x) i 0 ≤ K := by
    refine ae_all_iff.2 fun K => ?_
    filter_upwards [hrg, (hRT K).ae_eq_mk] with x h1 h2
    show (hRT K).mk _ x ∈ seesExit d.b.U d.z j 0 ↔ _
    rw [← h2]
    refine (sees_run (r := T K) h1 (by rw [tr_s]) (by rw [tr_s])).trans ?_
    exact ⟨fun h => h.trans (min_le_left _ _), fun h => le_min h (et_mono h1 K.zero_le)⟩
  have hlim := cov_limit (r := r) (j := j) (i := i) hV hs (ae_all_iff.2 fun k => (ha.2 k).1) φ
  have hN : ∀ K, Nor P (⨆ k, H k) (A K ∩ good rf) (Ys rf φ) (Vs rf φ) := by
    intro K
    have h1 : Nor P (⨆ k, H (k + K)) (A K ∩ S) (Ys rf φ) (Vs rf φ) := by
      refine limNor P (fun k => H (k + K)) (A K ∩ S) (Ys rf φ) (Vs rf φ) (fun k => Vs (T (k + K)) φ)
        (fun a b hab => hmono (Nat.add_le_add_right hab K)) (fun k => hHle _)
        ((hHle K _ (hA K)).inter (hsup _ hSm)) (aemeasurable_Ys (r := rf) hs hsf φ) (fun k => ?_) ?_
      · have h2 : Nor P (H (k + K)) (A K ∩ good (T (k + K))) (Ys (T (k + K)) φ) (Vs (T (k + K)) φ) :=
          nor_mono (hNT (k + K) φ) (ae_of_all _ fun x hx => ⟨hx.2, rfl⟩)
        have h3 := nor_local (hHle _) (hHle _) (hmono (Nat.le_add_left K k) _ (hA K)) (fun _ => Iff.rfl)
          (aemeasurable_Ys (r := T (k + K)) hs (hT _).1.1 φ) (aemeasurable_Ys (r := rf) hs hsf φ) (?_) h2
          (ae_of_all _ fun x hx => hx.1)
        · refine nor_mono h3 ?_
          filter_upwards [hSe'] with x h4 h5
          have h6 : x ∈ esc (T (k + K)) := by
            have := esc_run (r := rf) (j := j) (i := i) (l := k + K) ((k + K : ℕ) : ℝ) x (h4.1 h5.2)
            rwa [hrf, tr_chg] at this
          exact ⟨⟨h5.1, good_tr _ x h6⟩, rfl⟩
        · filter_upwards [hAe, hrg] with x h4 h5 h6
          have h7 : et d.b.U d.z (r.γ x) i 0 ≤ min ((k + K : ℕ) : ℝ) (et d.b.U d.z (r.γ x) i (k + K)) :=
            le_min (((h4 K).1 h6).trans (by exact_mod_cast Nat.le_add_left K k)) (et_mono h5 (Nat.zero_le _))
          rw [Ys_eq, Ys_eq, origin_big h7]
          rfl
      · filter_upwards [hlim, hSe'] with x h4 h5 h6
        exact (tendsto_add_atTop_iff_nat (f := fun k => Vs (T k) φ x) K).2 (h4 (h5.1 h6.2))
    rw [hmono.iSup_nat_add K] at h1
    refine nor_mono h1 ?_
    filter_upwards [hSe'] with x h4 h5
    exact ⟨⟨h5.1, h4.2 h5.2.2⟩, rfl⟩
  rw [hG]
  refine nor_glue (A := A) (fun K => le_iSup H K _ (hA K)) hN ?_
  filter_upwards [hAe] with x h1 _
  obtain ⟨K, hK⟩ := exists_nat_ge (et d.b.U d.z (r.γ x) i 0)
  exact ⟨K, (h1 K).2 hK⟩

/-- The event that the request `j` is the complete ray `i`, in the record with this ray complete. -/
def FulR (U : Window) (z : Fin n → ℂ) (j : Fin m) (i : Fin n) (f : Reports n → Fin n × Bool)
    (C : ℚ → Set (Reports n)) : Set (Reports n) :=
  {L | f (L.take j) = (i, false)} ∩ ⋂ l : ℕ, ⋂ K : ℕ,
    {L | tim U z j C (exT U z j l ((K : ℝ), L), L) = exT U z j l ((K : ℝ), L)}

omit mΩ in
theorem mem_FulR {f : Reports n → Fin n × Bool} {C : ℚ → Set (Reports n)} {x : Ω}
    (h : At d.b.U d.z d.p j f C (r.γ x) (r.s x)) :
    (chg r j i fun _ => .full).R x ∈ FulR d.b.U d.z j i f C ↔ r.R x ∈ Lab j i {c | c = .full} := by
  have h2 : f (((chg r j i fun _ => .full).R x).take j) = ((r.s x j).label, decide ((r.s x j).atCut = .seed)) := by
    show f ((Schedule.record d.b.U d.z (r.γ x) (upd (r.s x) j i .full) .all).take j) = _
    rw [old_eq]; exact h.lab
  have h3 : ∀ l K : ℕ, exT d.b.U d.z j l ((K : ℝ), (chg r j i fun _ => .full).R x) =
      min (et d.b.U d.z (r.γ x) i l) K := fun l K => exT_eq h.rg l (Or.inr rfl)
  unfold FulR
  rw [mem_Lab]
  simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq, h2, h3, Prod.mk.injEq, decide_eq_false_iff_not]
  have h4 : ∀ l K : ℕ, (r.s x j).label = i → (r.s x j).atCut ≠ .seed →
      tim d.b.U d.z j C (min (et d.b.U d.z (r.γ x) i l) K, (chg r j i fun _ => .full).R x) =
        (match (r.s x j).atCut with
          | .cut t => min t (min (et d.b.U d.z (r.γ x) i l) K)
          | _ => min (et d.b.U d.z (r.γ x) i l) K) := fun l K hl h0 => by
    subst hl
    exact tim_eq h (Or.inr rfl) (fun u hu => ⟨l, hu.le.trans (min_le_left _ _)⟩) h0
  constructor
  · rintro ⟨⟨hl, h0⟩, h5⟩
    refine ⟨hl, ?_⟩
    cases hc : (r.s x j).atCut with
    | seed => exact absurd hc h0
    | full => rfl
    | cut σ =>
      exfalso
      have h6 := h.val j
      rw [hc] at h6
      obtain ⟨l, h7⟩ := h6
      rw [hl] at h7
      have h8 : σ < et d.b.U d.z (r.γ x) i (l + 1) := lt_of_le_of_lt h7 ((N28_2Fin.walks_of_rg (h.rg i)).strict l)
      obtain ⟨K, hK⟩ := exists_nat_gt σ
      have h9 := h5 (l + 1) K
      rw [h4 _ _ hl h0, hc] at h9
      exact absurd (min_eq_right_iff.1 h9) (not_le.2 (lt_min h8 hK))
  · rintro ⟨hl, hc⟩
    have hc' : (r.s x j).atCut = .full := hc
    have h0 : (r.s x j).atCut ≠ .seed := by rw [hc']; simp
    refine ⟨⟨hl, h0⟩, fun l K => ?_⟩
    rw [h4 _ _ hl h0, hc']

/-- **The event that the request `j` is the complete ray `i`.** -/
theorem nor_full (hV : CutCov d) (hs : d.samples P r.h r.γ) (ha : Schedule.adapted d.b.U d.z P r.γ r.s .all)
    (hf : Fixed d.b.U d.z r.γ r.s (j.val + 1)) (hS : Stage P d m r.h r.γ j.val) (i : Fin n)
    {A : Set Ω} (hA : MeasurableSet A) (h1 : ∀ᵐ x ∂P, x ∈ A ↔ r.R x ∈ Lab j i {c | c = .full}) (φ : Test d.b.U) :
    Nor P (readSigma P r.R) (A ∩ good r) (Ys r φ) (Vs r φ) := by
  obtain ⟨hγ, hrg⟩ := N30_2FinG.ae_rays hs
  obtain ⟨f, C, hf', hC, hat⟩ := exists_at hrg ha j
  have hB : MeasurableSet (FulR d.b.U d.z j i f C) := by
    refine ((hf'.comp (measurable_take _)) (measurableSet_singleton _)).inter
      (MeasurableSet.iInter fun l => MeasurableSet.iInter fun K => ?_)
    have h2 : Measurable fun L : Reports n => exT d.b.U d.z j l ((K : ℝ), L) :=
      (measurable_exT _ _ _ _).comp (measurable_const.prodMk measurable_id)
    exact measurableSet_eq_fun ((measurable_tim hC).comp (h2.prodMk measurable_id)) h2
  refine nor_transfer (r' := chg r j i fun _ => .full) hs rfl rfl ha.1 (aemeasurable_chg ha.1 j i _)
    (norAll_full hV hs ha hf hS i) hA (measurableSet_Lab j i measurableSet_fullCut) hB h1 ?_ ?_ φ
  · filter_upwards [h1, hat] with x h2 h3
    rw [h2, mem_FulR h3]
  · filter_upwards [h1] with x h2 hx
    have h3 := (mem_Lab r x j i _).1 (h2.1 hx)
    exact agr_chg h3.1 h3.2

end IGBlueprint.Lib.N30_5FinMk
