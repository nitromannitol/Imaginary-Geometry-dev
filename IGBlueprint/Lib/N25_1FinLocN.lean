import IGBlueprint.Lib.N25_1FinSeq

/-!
# Node 25.1: plane rays are local

`rayLoc_plane`: the records of the unlifted ray at the exits generate the local σ-algebras. The
integer of the ray, turned by the integer of the locally pinned field, is read from the record and
the field near the seed (`read_lift`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped Real ENNReal

namespace IGBlueprint.Lib.N25_1Fin

open N22_1Fin LQGMetric LQGMetric.MarkovZB

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- `locS_given` with a name for the moved window. -/
theorem locS_given' {b : Background} {h : Ω → Fld b.U} {r : ℝ} (F : Fd b P h r)
    {Y : Type} {Gν : MeasurableSpace Y} [mY : MeasurableSpace Y] {ν : Measure Y} {Φ : Ω → Y}
    (hΦ : AEMeasurable Φ P) (hν : P.map Φ = ν) {z : ℂ} {c : ℝ} (hG : Gν ≤ mY) {V : Window}
    (hV : V = around b.U z) {M : Y → Fld V} (hM : AEMeasurable M ν) {A : Y → Set ℂ}
    {k : Test V → Y → ℂ} (hk : ∀ φ, resonant r φ → Integrable (k φ) ν)
    (hg : ∀ φ, resonant r φ → ν[k φ | Gν] =ᵐ[ν] fun y => charGaussian (M y φ) (greenCov (A y) φ φ))
    (hkh : ∀ φ, resonant r φ → ∀ᵐ x ∂P, k φ (Φ x) = cis (moveField V z c (h x) φ))
    {T : Set ℂ} (hTc : IsCompact T) (hTi : b.U = ⊤ → (interior T).Nonempty)
    (hadm : ZBAdmissible (off b.U T hTc.isClosed))
    (hA : ∀ᵐ y ∂ν, ∃ A' : Opens ℂ, (A' : Set ℂ) = A y ∧ ZBAdmissible A' ∧
      ∀ w, w + z ∈ (off b.U T hTc.isClosed : Set ℂ) → w ∈ A y)
    {O : Window} (hO : O ≤ b.U) (hTO : T ⊆ points O) :
    LocS (observed h) (sees b h O) (cmp (MeasurableSpace.comap Φ Gν) P) P := by
  subst hV
  exact locS_given F hΦ hν hG hM hk hg hkh hTc hTi hadm hA hO hTO

omit [IsProbabilityMeasure P] in
theorem comap_le_com {Y : Type} {G : MeasurableSpace Y} [mY : MeasurableSpace Y] {Φ : Ω → Y}
    (hΦ : AEMeasurable Φ P) (hG : G ≤ mY) :
    MeasurableSpace.comap Φ G ≤ Com (cmp (MeasurableSpace.comap Φ G) P) P := by
  rintro _ ⟨C, hC, rfl⟩
  have h1 : ∀ᵐ x ∂P, x ∈ Φ ⁻¹' C ↔ x ∈ hΦ.mk Φ ⁻¹' C := hΦ.ae_eq_mk.mono fun x hx => by
    show Φ x ∈ C ↔ hΦ.mk Φ x ∈ C
    rw [hx]
  exact ⟨hΦ.mk Φ ⁻¹' C, ⟨hΦ.measurable_mk (hG _ hC), Φ ⁻¹' C, ⟨C, hC, rfl⟩,
    h1.mono fun x hx => hx.symm⟩, h1⟩

theorem record_stop (e : PlaneRay) (j : ℤ) (ρ T : ℝ) :
    ((e.addIndex j).absolute T).record ρ T = e.record ρ T := by
  have h1 : ∀ x : ℝ, cis (x + j * fullTurn) = cis x := fun x => N26_1Fin.cis_add_turns x j
  have h2 : (e.addIndex j).w T = e.w T := N26_1Fin.w_addIndex e j T
  have h3 : ((e.addIndex j).absolute T).w T = e.w T := by
    rw [← h2]; unfold PlaneRay.w PlaneRay.absolute
    simp only [Function.comp_apply, min_self]
  have h4 : ((e.addIndex j).absolute T).v T = e.v T := by
    unfold PlaneRay.v
    rw [h3]
    show e.w T - e.X (min T T) = _
    rw [min_self]
  refine Prod.ext rfl (Prod.ext (funext fun s => ?_) ?_)
  · show (cis (e.U (min T (min s T)) + j * fullTurn), e.X (min T (min s T)), e.η (min T (min s T))) =
      (cis (e.U (min s T)), e.X (min s T), e.η (min s T))
    rw [h1, min_eq_right (min_le_right s T)]
  · unfold PlaneRay.record PlaneRay.initial
    rw [h3, h4]

variable {p : Seed} {ν : Measure (PlanePair p)} {z : ℂ} {c : ℝ} {γ : Ω → Ray}
  {h : Ω → PlaneField} {e : Ω → PlaneRay}

/-- **The plane.** -/
theorem rayLoc_plane (hp : p.good) (hJ : PlanePrescription p ν) (hfull : ∀ᵐ y ∂ν, Full y.1)
    (hray : ∀ W : Window, (0 : ℂ) ∈ points W → IsCompact (closure (points W)) →
      ∀ᵐ a ∂ν.map Prod.fst, a ∈ Starts ∧ Leaves W a)
    (F : Fd (Background.plane p.r) P h p.r)
    (hγ : AEMeasurable γ P)
    (hlaw : HasLawOn P (fun x => (e x, reduceField p.r (moveField ⊤ z c (h x)))) ν)
    (hal : ∀ᵐ x ∂P, ∃ i : ℤ, ((e x).addIndex i).aligned p (moveField ⊤ z c (h x)) ∧
      γ x = ((e x).addIndex i).sequence)
    {O : Window} (hz : z ∈ points O) {W : ℕ → Window} (hW : Wins O z W) {N : Ω → ℤ}
    (hN : ∀ x, (Background.plane p.r).gauge.localize O (h x) =
      shift (restrictField O (h x)) (N x * p.r)) :
    RayLoc (Background.plane p.r) P h ⊤ γ N O W := by
  have hr : 0 < p.r := N21_3Fin.r_pos hp
  have hprob := hJ.1
  have htop : (⊤ : Window) = around ⊤ z := (ite_eq_left rfl).symm
  let Φ : Ω → PlanePair p := fun x => (e x, reduceField p.r (moveField ⊤ z c (h x)))
  have hΦ : AEMeasurable Φ P := hlaw.1
  have hν : P.map Φ = ν := hlaw.2
  have hfull' : ∀ᵐ x ∂P, Full (e x) := by
    rw [← hν] at hfull; exact ae_of_ae_map hΦ hfull
  let τ : ℕ → PlaneRay → ℝ := fun k a => a.exitTime (W k)
  have hτ : ∀ k, RecordStop (ν.map Prod.fst) PlaneRay.past (τ k) := fun k =>
    N26_3Fin.recordStop_exit (hW.zero k) (hray _ (hW.zero k) (hW.cpt k))
  obtain ⟨M₀, n₀, h0⟩ := exists_stopData hJ (stop_const (ν := ν) 0)
  choose m hm using fun x => exists_turn_rep hr (moveField ⊤ z c (h x))
  -- the integer of the ray
  have hstop : ∀ᵐ x ∂P, ∀ k, (Ray.stop ⊤ (W k) (γ x)).addIndex (N x) =
      ((e x).addIndex (idx M₀ n₀ (Φ x) + (m x + N x))).absolute (τ k (e x)) := by
    have h1 := align_idx hp hJ h0
    rw [← hν] at h1
    filter_upwards [ae_of_ae_map hΦ h1, hal, hfull'] with x a1 ⟨i, hi, hγ⟩ a3 k
    rw [hm x] at hi
    have h2 : i = idx M₀ n₀ (Φ x) + m x := a1 i (m x) hi
    rw [hγ, stop_plane a3 _ _ (hW.zero k) (hW.cpt k), h2, add_assoc]
  refine ⟨fun k => cmp (MeasurableSpace.comap Φ (Fst ν (τ k))) P, monotone_nat_of_le_succ
    fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_⟩
  · refine cmp_mono (MeasurableSpace.comap_mono (fst_mono hJ.2.2.1 (hτ k)
      (aem_hist hp hJ (hτ (k + 1))) ?_))
    filter_upwards [hfull] with y hy
    exact exitTime_le (hW.zero k) (Starts.tendsto hy.st) fun hh =>
      (hy.lv _ (hW.zero (k + 1)) (hW.cpt _)).1 (hW.succ k (subset_closure hh))
  · obtain ⟨M, n, hM⟩ := exists_stopData hJ (hτ k)
    refine locS_given' F hΦ hν (T := shut z (W k)) (c := c) (fst_le _) htop hM.green.1
      (k := fun φ y => y.2.character φ) (A := fun y => y.1.outside (τ k y.1))
      (fun φ hφ => ?_) (fun φ hφ => hM.green.2.2 φ hφ) (fun φ hφ => ae_of_all _ fun x =>
        N21_2Fin.character_reduce hr hφ _)
      (isCompact_shut (hW.cpt k)) (fun _ => interior_shut (hW.zero k))
      (adm_off (hW.zero k) (hW.conn k) (hW.cpt k)) ?_ le_top ?_
    · exact (integrable_const (1 : ℝ)).mono'
        ((N21_2Fin.measurable_character hr hφ).comp measurable_snd).aestronglyMeasurable
        (ae_of_all _ fun y => (norm_character _ _).le)
    · filter_upwards [hfull, hJ.2.2.1] with y hy hy'
      have hpit := pit_outside hy' (τ k y.1)
      refine ⟨hpit.op, rfl, adm_of_anch hpit.anch, fun w hw ht => ?_⟩
      have h1 := (hy.adm (p := p) (hW.zero k) (hW.cpt k)).trace_subset (hW.zero k) le_rfl
      have h2 : (y.1.exitRay (W k)).exitTime (W k) = y.1.exitTime (W k) :=
        exitTime_congr (SamePast.absolute _ _) (hy.lv _ (hW.zero k) (hW.cpt k)) le_rfl
      have h3 : (y.1.exitRay (W k)).trace (y.1.exitTime (W k)) = y.1.trace (y.1.exitTime (W k)) :=
        ((SamePast.absolute y.1 (y.1.exitTime (W k))).trace le_rfl).symm
      rw [h2, h3] at h1
      exact (mem_off_shut hw).2 (h1 ht)
    · rintro _ ⟨w, hw, rfl⟩; exact hW.sub k w hw
  · rintro A ⟨hAm, _, ⟨C, hC, rfl⟩, hAC⟩
    obtain ⟨-, B, hB, hCB⟩ := mem_readSigma.1 hC
    rw [← hν] at hCB
    have hrg : ∀ᵐ x ∂P, Rg p ⊤ (γ x) := by
      filter_upwards [hal, hfull'] with x ⟨i, _, hi⟩ hx
      rw [hi]; exact rg_plane hx i
    obtain ⟨Fk, hFk, hFe⟩ := aemeasurable_stop hrg (hW.zero k) ⟨hW.cpt k, subset_univ _⟩
    have hFγ : AEMeasurable (fun x => Fk (γ x)) P := hFk.comp_aemeasurable hγ
    have hgood : ∀ᵐ a ∂P.map fun x => Fk (γ x), a ∈ Good := by
      refine (ae_map_iff hFγ measurableSet_good).2 ?_
      filter_upwards [hFe, hrg] with x h1 h2
      rw [← h1]
      exact (h2.adm_stop (hW.zero k) ⟨hW.cpt k, subset_univ _⟩).good
    have hG : AEMeasurable (fun a : PlaneRay => a.record p.ρ (τ k a)) (P.map fun x => Fk (γ x)) :=
      N20_0.aemeasurable_plane_record (hgood.mono fun a ha => ⟨⟨ha.1, ha.2.1⟩, ha.2.2⟩)
        (aemeasurable_exitTime hgood _) p.ρ
    refine ⟨hAm, _, ⟨{q | hG.mk _ (Fk q.2) ∈ B},
      (hG.measurable_mk.comp (hFk.comp measurable_snd)) hB, rfl⟩, ?_⟩
    filter_upwards [hAC, ae_of_ae_map hΦ hCB, ae_of_ae_map hFγ hG.ae_eq_mk, hFe, hal, hfull']
      with x h1 h2 h3 h4 ⟨i, _, hi⟩ h6
    refine h1.trans (h2.trans ?_)
    show (e x).record p.ρ (τ k (e x)) ∈ B ↔ hG.mk _ (Fk (γ x)) ∈ B
    have h7 := stop_plane h6 i 0 (hW.zero k) (hW.cpt k)
    rw [addIndex_zero', ← hi, add_zero] at h7
    rw [← h3, ← h4, h7]
    have hlv : Leaves (W k) ((e x).addIndex i) := h6.lv _ (hW.zero k) (hW.cpt k)
    have h8 : τ k (((e x).addIndex i).absolute ((e x).exitTime (W k))) = τ k (e x) :=
      exitTime_congr (a := (e x).addIndex i) (SamePast.absolute ((e x).addIndex i) _) hlv le_rfl
    rw [h8, record_stop]
  · -- the values near the seed
    classical
    let O' : Window := ⟨{w | w + z ∈ points O},
      O.isOpen.preimage (continuous_id.add continuous_const)⟩
    obtain ⟨K, hK⟩ := eventually_atTop.1 (nearTest_tsupport (O := O') (by
      show 0 + z ∈ points O; rwa [zero_add]))
    have hsupp : ∀ j, K ≤ j → tsupport (atSeed z (nearTest j) : ℂ → ℝ) ⊆ points O :=
      fun j hj w hw => by
        rw [tsupport_atSeed] at hw
        have : w + -z + z ∈ points O := hK j hj hw
        rwa [neg_add_cancel_right] at this
    let Ht : ℕ → Ω → ℝ := fun j x => if hj : tsupport (atSeed z (nearTest j) : ℂ → ℝ) ⊆ points O then
      (Background.plane p.r).gauge.localize O (h x) (cutTest O (atSeed z (nearTest j)) hj) + c else 0
    refine measurable_com_congr (hstop.mono fun x hx => hx k)
      (read_lift hp hJ hΦ hν h0 (hτ k) (Ht := Ht) (K := K) (mI := fun x => m x + N x)
        ((comap_le_com hΦ (fst_le _)).trans (com_mono le_sup_left)) (fun j hj => ?_)
        (ae_of_all _ fun x j hj => ?_))
    · refine Measurable.mono ?_ (le_sup_right.trans le_com) le_rfl
      have h1 : Measurable[sees (Background.plane p.r) h O] fun x =>
          (Background.plane p.r).gauge.localize O (h x) (cutTest O (atSeed z (nearTest j))
            (hsupp j hj)) + c :=
        ((measurable_distOn_apply _).comp (comap_measurable _)).add_const c
      have h2 : Ht j = fun x => (Background.plane p.r).gauge.localize O (h x)
          (cutTest O (atSeed z (nearTest j)) (hsupp j hj)) + c :=
        funext fun x => dite_eq_left (hsupp j hj)
      rw [h2]; exact h1
    · have h2 : Ht j x = (Background.plane p.r).gauge.localize O (h x)
          (cutTest O (atSeed z (nearTest j)) (hsupp j hj)) + c := dite_eq_left (hsupp j hj)
      have h3 := move_atSeed z c htop (h x) (nearTest j) (nearTest j) fun _ => rfl
      have h4 : mass (cutTest O (atSeed z (nearTest j)) (hsupp j hj)) = 1 :=
        (mass_atSeed z (nearTest j)).trans (mass_nearTest j)
      have h5 : restrictField O (h x) (cutTest O (atSeed z (nearTest j)) (hsupp j hj)) =
          h x (atSeed z (nearTest j)) := fld_apply_cut (U := ⊤) le_top (h x) _ (hsupp j hj)
      have h6 := congrArg (fun g : PlaneField => g (nearTest j)) (hm x)
      simp only [N25_2Pin.shift_apply] at h6
      rw [h3, mass_nearTest] at h6
      rw [h2, hN x, N25_2Pin.shift_apply, h4, h5]
      show _ = (reduceField p.r (moveField ⊤ z c (h x))).rep (nearTest j) + _
      push_cast
      linarith

end IGBlueprint.Lib.N25_1Fin
