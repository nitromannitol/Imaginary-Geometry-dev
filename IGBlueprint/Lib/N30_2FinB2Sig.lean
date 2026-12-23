import IGBlueprint.Lib.N30_2FinB2Ray
import IGBlueprint.Lib.N22_1FinRelift
import IGBlueprint.Lib.N22_1FinGround
import IGBlueprint.Lib.N42_1FinRead
import IGBlueprint.Lib.N27_3K8Ref

/-!
# Node 30.2, step B2: the record of the request and the record of the plane pair

`Smp`: a plane ray sample with its turn. `sig_eq`: the record of the request (its time and the history
there) and the record of the plane ray at the stop generate the same completed events.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N30_2FinB2

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N30_2Fin
open IGBlueprint.Lib.N25_1Fin (Full rg_plane Rg entLaws_of)
open IGBlueprint.Lib.N27_1Q1 (absT angT meas_absT meas_angT absT_eq angT_eq)
open IGBlueprint.Lib.N27_3K8 (pres h21)

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- A plane ray sample with its turn. -/
structure Smp (P : Measure Ω) (p : Seed) (z : ℂ) (c : ℝ) (h : Ω → PlaneField) (γ : Ω → Ray)
    (e : Ω → PlaneRay) (I : Ω → ℤ) : Prop where
  prob : IsProbabilityMeasure P
  good : p.good
  mh : AEMeasurable h P
  mg : AEMeasurable γ P
  law : HasLawOn P (fun x => (e x, reduceField p.r (moveField ⊤ z c (h x)))) (entrance p)
  full : ∀ᵐ x ∂P, Full (e x)
  ali : ∀ᵐ x ∂P, ((e x).addIndex (I x)).aligned p (moveField ⊤ z c (h x))
  seq : ∀ᵐ x ∂P, γ x = ((e x).addIndex (I x)).sequence

/-- **Every plane sample has a turn.** -/
theorem exists_smp [hP : IsProbabilityMeasure P] {p : Seed} (hp : p.good) {z : ℂ} {θ : ℝ} {h : Ω → PlaneField}
    {γ : Ω → Ray} (hh : AEMeasurable h P) (hs : RaySample (.plane p.r) p P z θ h γ) :
    ∃ e I, Smp P p z (θ * p.σ) h γ e I := by
  classical
  obtain ⟨hz, hg, hs⟩ := hs
  obtain ⟨e, he, hal⟩ := (ite_eq_left rfl ▸ hs : ∃ e : Ω → PlaneRay, _)
  have h3 := (entLaws_of h21 hp).full
  rw [← he.2] at h3
  let Q : Ω → ℤ → Prop := fun x i =>
    ((e x).addIndex i).aligned p (moveField ⊤ z (θ * p.σ) (h x)) ∧ γ x = ((e x).addIndex i).sequence
  have hal' : ∀ᵐ x ∂P, Q x (if hx : ∃ i, Q x i then hx.choose else 0) := hal.mono fun x hx => by
    have hx' : ∃ i, Q x i := hx
    rw [dite_eq_left hx']
    exact hx'.choose_spec
  exact ⟨e, _, hP, hp, hh, hg, he, ae_of_ae_map he.1 h3, hal'.mono fun x hx => hx.1, hal'.mono fun x hx => hx.2⟩

/-- The smaller of two stops is a stop. -/
theorem stop_inf {Q : Measure PlaneRay} {a b : PlaneRay → ℝ} (ha : RecordStop Q PlaneRay.past a)
    (hb : RecordStop Q PlaneRay.past b) : RecordStop Q PlaneRay.past fun e => min (a e) (b e) := by
  refine ⟨ha.1.min hb.1, fun t => ?_⟩
  obtain ⟨C, hC, h1⟩ := known_iff.1 (ha.2 t)
  obtain ⟨C', hC', h2⟩ := known_iff.1 (hb.2 t)
  refine known_iff.2 ⟨C ∪ C', hC.union hC', ?_⟩
  filter_upwards [h1, h2] with e x1 x2
  show min (a e) (b e) ≤ t ↔ _
  rw [min_le_iff, mem_union]
  exact or_congr x1 x2

namespace Smp

variable {p : Seed} {z : ℂ} {c : ℝ} {h : Ω → PlaneField} {γ : Ω → Ray} {e : Ω → PlaneRay} {I : Ω → ℤ}
  (S : Smp P p z c h γ e I) {W : Window} {k : ℕ}

include S

theorem rg : ∀ᵐ x ∂P, Rg p ⊤ (γ x) := by
  filter_upwards [S.full, S.seq] with x x1 x2
  rw [x2]
  exact rg_plane x1 _

theorem pull {R : PlanePair p → Prop} (hR : ∀ᵐ y ∂entrance p, R y) :
    ∀ᵐ x ∂P, R (e x, reduceField p.r (moveField ⊤ z c (h x))) := by
  rw [← S.law.2] at hR
  exact ae_of_ae_map S.law.1 hR

omit S in
theorem stop_stp (hp : p.good) (hW : exitWindow W ⊤) (o : Option ℝ) :
    RecordStop ((entrance p).map Prod.fst) PlaneRay.past (stp o W) :=
  stp_stop hW.1 ((entLaws_of h21 hp).ray W hW.1 hW.2.2.1) o

omit S in
theorem stop_lv (hp : p.good) (m : ℕ) : RecordStop ((entrance p).map Prod.fst) PlaneRay.past (lv m) :=
  stop_stp hp (N29_1.exhauster_top.1 m).1 none

/-- The integer and the stages at the stop are read from the record. -/
theorem read_back (hW : exitWindow W ⊤) (o : Option ℝ) :
    ∃ g : ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord → ℝ × Ray, Measurable g ∧
      ∀ᵐ y ∂entrance p, g (hist (p := p) (stp o W) y) = (stp o W y.1, fun m =>
        (y.1.addIndex (-turn (y.1.U (min (lv 0 y.1) (stp o W y.1))))).absolute (min (lv m y.1) (stp o W y.1))) := by
  have hJ := pres S.good
  have := hJ.1
  have hτ := stop_stp S.good hW o
  have hG := ae_good_fst hJ
  have hfac : ∀ m, ∃ u : ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord → ℝ, Measurable u ∧
      ∀ᵐ y ∂entrance p, min (lv m y.1) (stp o W y.1) = u (hist (p := p) (stp o W) y) := fun m => by
    have h1 := stop_inf (stop_lv S.good m) hτ
    exact factor_of_aesm (h := (stop_time h1).mono (fst_mono hJ.2.2.1 h1 (aem_hist S.good hJ hτ)
      (ae_of_all _ fun y => min_le_right _ _)))
  choose u hu huE using hfac
  have : IsProbabilityMeasure ((entrance p).map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  obtain ⟨g, hg, hgE⟩ := read_lift hG hτ.1 0 0
  have hD : Measurable fun y : ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord => g (y.1, y.2.1) :=
    hg.comp (measurable_fst.prodMk measurable_snd.fst)
  refine ⟨fun y => (y.1, fun m => (absT (u m y, g (y.1, y.2.1))).addIndex (-turn (angT (u 0 y, g (y.1, y.2.1))))),
    measurable_fst.prodMk (measurable_pi_iff.2 fun m => measurable_addIndexP.comp (Measurable.prodMk ?_ ?_)), ?_⟩
  · exact (measurable_of_countable fun n : ℤ => -n).comp (measurable_turn.comp (meas_angT.comp ((hu 0).prodMk hD)))
  · exact meas_absT.comp ((hu m).prodMk hD)
  filter_upwards [ae_all_iff.2 huE, ae_of_ae_map measurable_fst.aemeasurable hgE,
    ae_of_ae_map measurable_fst.aemeasurable hG] with y y1 y2 y3
  set T := stp o W y.1
  set A := turn (y.1.U (min 0 T))
  have hDe : g (T, y.1.past T) = (y.1.addIndex (0 - A)).absolute T := y2.symm
  have hgood : g (T, y.1.past T) ∈ Good := by
    rw [hDe]; exact good_absolute (N26_1Fin.good_addIndex y3 _) _
  refine Prod.ext rfl (funext fun m => ?_)
  show (absT (u m (hist (p := p) (stp o W) y), g (T, y.1.past T))).addIndex
    (-turn (angT (u 0 (hist (p := p) (stp o W) y), g (T, y.1.past T)))) = _
  rw [← y1 m, ← y1 0, absT_eq hgood, angT_eq hgood, hDe, absolute_absolute _ (min_le_right _ _)]
  have h1 : ((y.1.addIndex (0 - A)).absolute T).U (min (lv 0 y.1) T) =
      y.1.U (min (lv 0 y.1) T) + ((0 - A : ℤ) : ℝ) * fullTurn := by
    show y.1.U (min T (min (lv 0 y.1) T)) + _ = _
    rw [min_eq_right (min_le_right _ _)]
  rw [h1, turn_add, ← addIndex_absolute, N25_1Fin.addIndex_addIndex]
  congr 2
  ring

/-- The time of the request. -/
theorem time_eq (hW : exitWindow W ⊤) (hk : points W ⊆ points (exhauster ⊤ k)) (o : Option ℝ) :
    ∀ᵐ x ∂P, stp o W (γ x k) = stp o W (e x) := by
  filter_upwards [S.full, S.seq] with x x1 x2
  rw [x2, stp_seq x1 _ hW.1 hk]

/-- **The two records generate the same completed events.** -/
theorem sig_eq (hW : exitWindow W ⊤) (hk : points W ⊆ points (exhauster ⊤ k)) (o : Option ℝ) :
    readSigma P (fun x => hist (p := p) (stp o W) (e x, reduceField p.r (moveField ⊤ z c (h x)))) =
      readSigma P fun x => (stp o W (γ x k), Ray.history ⊤ (γ x) (stp o W (γ x k))) := by
  obtain ⟨g, hg, hgE⟩ := S.read_back hW o
  refine le_antisymm (N42_1Fin.readSigma_mono_of
    (f := fun q : ℝ × Ray => (N20_0.planeContinuous (q.2 k)).record p.ρ q.1) ?_ ?_)
    (N42_1Fin.readSigma_mono_of hg ?_)
  · exact N20_0.measurable_record_of_cont (N20_0.measurable_planeContinuous.comp
      ((measurable_pi_apply k).comp measurable_snd)) (fun _ => N20_0.planeContinuous_cont _) measurable_fst _
  · filter_upwards [S.full, S.seq, S.time_eq hW hk o] with x x1 x2 x3
    have hle := stp_le_lv x1 hW.1 hk o
    show (e x).record p.ρ (stp o W (e x)) = _
    rw [x3, x2]
    have h1 : N20_0.planeContinuous (Ray.history ⊤ ((e x).addIndex (I x)).sequence (stp o W (e x)) k) =
        Ray.history ⊤ ((e x).addIndex (I x)).sequence (stp o W (e x)) k := by
      have h2 := good_absolute (N26_1Fin.good_addIndex x1.st.1 (-turn ((e x).U (min (lv 0 (e x))
        (stp o W (e x)))))) (stp o W (e x))
      rw [← hist_k x1 (I x) hle] at h2
      exact ite_eq_left ⟨⟨h2.1, h2.2.1⟩, h2.2.2⟩
    show _ = (N20_0.planeContinuous (Ray.history ⊤ ((e x).addIndex (I x)).sequence (stp o W (e x)) k)).record p.ρ
      (stp o W (e x))
    rw [h1, record_seq x1 (I x) hle]
  · filter_upwards [S.full, S.seq, S.time_eq hW hk o, S.pull hgE] with x x1 x2 x3 x4
    rw [x4, x3, x2]
    exact Prod.ext rfl (funext fun m => hist_seq x1 (I x) _ m)

end Smp

end IGBlueprint.Lib.N30_2FinB2
