import IGBlueprint.Lib.N40_4FinQEvt
import IGBlueprint.Lib.N47_2FinLawRstFam

/-!
# Node 40.4: in a fibre, the event of a next change and its time are measurable

`Fb`: what holds for the field in a fibre (given the walls and the entry history). `Fb.null`: the event of a next change is measurable.
`Fb.time`: the time of the next change is measurable on it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.StrictPlan (run)
open IGBlueprint.Lib.N47_2FinLaw (meas_between)
open IGBlueprint.Lib.N42_4Fin (Fair sta ins pnt state_ok angle_strict)

variable {p : Seed} {u : StrictPlan} {l : Lens} {d : Walls} {i n : ℕ} {T : ℕ → OwnTest} {μ : Measure PlaneField}

theorem ins_ok (hu : u.valid) (hT : ∀ i, (T i).valid) (n i : ℕ) :
    OwnTest.valid (ins u T n i).2 ∧ (ins u T n i).1 ∈ strictAngles := ⟨hT i, angle_strict hu (n + i)⟩

theorem meas_betw {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {A : Ω → Curve} {x y : Ω → Sph} (hA : AEMeasurable A ν)
    (hx : AEMeasurable x ν) (hy : AEMeasurable y ν) : AEMeasurable (fun ω => (A ω).between (x ω) (y ω)) ν := by
  refine ⟨fun ω => (hA.mk A ω).between (hx.mk x ω) (hy.mk y ω),
    meas_between hA.measurable_mk hx.measurable_mk hy.measurable_mk, ?_⟩
  filter_upwards [hA.ae_eq_mk, hx.ae_eq_mk, hy.ae_eq_mk] with ω a1 a2 a3
  rw [a1, a2, a3]

/-- What holds in a fibre. -/
structure Fb (u : StrictPlan) (p : Seed) (d : Walls) (l : Lens) (μ : Measure PlaneField) (n : ℕ) : Prop where
  plan : u.valid
  flow : flowing p.q
  lens : l.valid
  law : HasLawOn μ (l.field p 0) (gapHeights p.q).law
  bm : Bm u p μ
  nic : ∀ᵐ h ∂μ, Nic u p d l h
  ent : ∃ b, ∀ᵐ h ∂μ, beforeGap u p l h = b
  bef : ∀ᵐ h ∂μ, before u p l h = n

/-- The event of a next change. -/
def Ev (u : StrictPlan) (p : Seed) (l : Lens) (T : ℕ → OwnTest) (i : ℕ) : Set PlaneField :=
  {h | i < (marks u p l h).length ∧ Reached u p l h T i ∧ Held u p l h T i}

theorem Fb.fair (F : Fb u p d l μ n) (hT : ∀ i, (T i).valid) : ∀ᵐ h ∂μ, Fair p.q (ins u T n) (l.field p 0 h) := by
  have h1 := state_ok F.flow (ins_ok F.plan hT n)
  rw [← F.law.2] at h1
  exact ae_of_ae_map F.law.1 h1

theorem Fb.rns (F : Fb u p d l μ n) (hT : ∀ i, (T i).valid) (i : ℕ) :
    NullMeasurableSet (Rns p.q (ins u T n) i) (gapHeights p.q).law :=
  rns_null (alv_null F.flow (ins_ok F.plan hT n) i) (sta_aem F.flow (ins_ok F.plan hT n) i)

theorem Fb.map_eq (F : Fb u p d l μ n) (hT : ∀ i, (T i).valid) {f : HField → Curve}
    (hf : AEMeasurable f ((gapHeights p.q).law.restrict (Rns p.q (ins u T n) i)))
    (hs : ∀ g, Fair p.q (ins u T n) g → g ∈ Rns p.q (ins u T n) i → (f g).trace ⊆ closure half) {A : PlaneField → Curve} {x y : PlaneField → Sph}
    (hA : AEMeasurable A μ) (hx : AEMeasurable x μ) (hy : AEMeasurable y μ) :
    NullMeasurableSet ({h | (f (l.field p 0 h)).map l.chart = (A h).between (x h) (y h)} ∩ {h | l.field p 0 h ∈ Rns p.q (ins u T n) i}) μ := by
  have h0 := pull_null F.law.1 F.law.2 (F.rns hT i)
  have h1 := pull_aem F.law.1 F.law.2 (F.rns hT i) hf h0 (ae_of_all _ fun _ h => h)
  have h2 : AEMeasurable (fun h => (f (l.field p 0 h)).map l.chart) (μ.restrict {h | l.field p 0 h ∈ Rns p.q (ins u T n) i}) := by
    refine N42_1Fin.aemeasurable_mapCurve (F := fun _ => l.chart) (ae_of_all _ fun _ => F.lens.2.2.1) (fun _ _ => aemeasurable_const) h1 ?_
    filter_upwards [ae_restrict_mem₀ h0, ae_restrict_of_ae (F.fair hT)] with h a1 a2
    exact hs _ a2 a1
  rw [← nullMeasurableSet_restrict h0]
  exact nullMeasurableSet_eq_fun h2 (meas_betw hA hx hy).restrict

/-- **The event of a next change is measurable.** -/
theorem Fb.null (F : Fb u p d l μ n) (hT : ∀ i, (T i).valid) (i : ℕ) : NullMeasurableSet (Ev u p l T i) μ := by
  have h0 := pull_null F.law.1 F.law.2 (F.rns hT i)
  have hB : NullMeasurableSet {h | n + i < (run u p h).stages.length ∧ wpt u p (n + i) h ∈ closure l.room ∧ wpt u p (n + i) h ≠ l.exit} μ := by
    have b1 : NullMeasurableSet {h | n + i < (run u p h).stages.length} μ :=
      nullMeasurableSet_lt aemeasurable_const (N42_1Fin.measurable_length.comp_aemeasurable F.bm.stg)
    have b2 : NullMeasurableSet {h | wpt u p (n + i) h ∈ closure l.room} μ :=
      (F.bm.pts _).nullMeasurableSet_preimage isClosed_closure.measurableSet
    have b3 : NullMeasurableSet {h | wpt u p (n + i) h ≠ l.exit} μ :=
      (F.bm.pts _).nullMeasurableSet_preimage (measurableSet_singleton l.exit).compl
    exact b1.inter (b2.inter b3)
  have hC := F.map_eq (i := i) hT (rns_sm F.flow (ins_ok F.plan hT n) i).past (fun g h1 h2 => (h1.sound h2.1).1.sub) (F.bm.crv u.changes.length)
    (aemeasurable_const (b := l.entry)) (F.bm.pts (n + (i - 1)))
  have hD := F.map_eq (i := i) hT (held_aem F.flow (ins_ok F.plan hT n) i) (fun g h1 h2 => held_sub (h1.sound h2.1) h2) (F.bm.crv (n + i))
    (aemeasurable_const (b := l.entry)) (aemeasurable_const (b := l.exit))
  rw [cut_full u le_rfl] at hC
  have hI : NullMeasurableSet {_h : PlaneField | i = 0} μ := (MeasurableSet.const _).nullMeasurableSet
  refine ((h0.inter hB).inter (((hI.inter h0).union hC).inter hD)).congr ?_
  filter_upwards [F.nic, F.bef, F.fair hT] with h N hb hF
  subst hb
  refine propext (Iff.trans ?_ (evt_iff F.plan F.lens N hF).symm)
  unfold Evt
  constructor
  · rintro ⟨⟨a1, a2⟩, a3, a4, -⟩
    exact ⟨a1, a2, a3.imp (fun h => h.1) (fun h => h.1), a4⟩
  · rintro ⟨a1, a2, a3, a4⟩
    exact ⟨⟨a1, a2⟩, a3.imp (fun h => ⟨h, a1⟩) (fun h => ⟨h, a1⟩), a4, a1⟩

/-- The time of the next change. -/
def tim (u : StrictPlan) (p : Seed) (l : Lens) (T : ℕ → OwnTest) (i : ℕ) (h : PlaneField) : ℝ≥0 :=
  Classical.epsilon fun t => Stp u p l h T i t

theorem tim_spec (F : Fb u p d l μ n) (hT : ∀ i, (T i).valid) (i : ℕ) : ∀ᵐ h ∂μ, h ∈ Ev u p l T i → Stp u p l h T i (tim u p l T i h) := by
  filter_upwards [F.nic, F.bef, F.fair hT] with h N hb hF hS
  subst hb
  exact Classical.epsilon_spec (p := fun t => Stp u p l h T i t) (gap_ex F.plan F.lens N hF hS.1 hS.2.1 hS.2.2)

theorem Fb.sub (F : Fb u p d l μ n) (hT : ∀ i, (T i).valid) (i : ℕ) :
    ∀ᵐ h ∂μ, h ∈ Ev u p l T i → l.field p 0 h ∈ Rns p.q (ins u T n) i := by
  filter_upwards [F.nic, F.bef, F.fair hT] with h N hb hF hS
  subst hb
  exact ((evt_iff F.plan F.lens N hF).1 hS).1

/-- **The record and the next strand are measurable.** -/
theorem Fb.pair (F : Fb u p d l μ n) (hT : ∀ i, (T i).valid) (i : ℕ) :
    AEMeasurable (fun h => ((own u p l h T i).record, nxt u p l h T i)) (μ.restrict (Ev u p l T i)) := by
  have h1 := rns_sm F.flow (ins_ok F.plan hT n) i
  refine (pull_aem F.law.1 F.law.2 (F.rns hT i) (h1.record.prodMk (h1.strand (ins u T n i).1)) (F.null hT i) (F.sub hT i)).congr ?_
  filter_upwards [ae_restrict_of_ae F.bef] with h hb
  subst hb; rfl

theorem inv_chart (hv : l.valid) {z : Sph} (hz : z ∈ closure l.room) : l.chart (InverseOn l.chart (closure half) z) = z := by
  obtain ⟨w, hw, he⟩ := hv.2.2.2.1.surjOn hz
  exact (Classical.epsilon_spec (p := fun w => w ∈ closure half ∧ l.chart w = z) ⟨w, hw, he⟩).2

/-- **The time of the next change is measurable.** -/
theorem Fb.time (F : Fb u p d l μ n) (hT : ∀ i, (T i).valid) (i : ℕ) : AEMeasurable (tim u p l T i) (μ.restrict (Ev u p l T i)) := by
  let _ := CurveBorel.sphMetric
  have := CurveBorel.sph_secondCountable
  have := N14_1.sph_borelM
  have hv := F.lens
  have hE := ae_restrict_mem₀ (F.null hT i)
  have hg : ∀ᵐ h ∂μ.restrict (Ev u p l T i), ∀ t, pnt p.q (sta p.q (ins u T n) (l.field p 0 h) i) (ins u T n i).1 t ∈ closure half := by
    filter_upwards [hE, ae_restrict_of_ae (F.sub hT i), ae_restrict_of_ae (F.fair hT)] with h a1 a2 a3 t
    have hs := a3.sound (a2 a1).1
    exact chart_half hs.1 (eta_half (hs.2 (a2 a1)).ok.reg t)
  refine aem_first (X := fun t h => l.chart (pnt p.q (sta p.q (ins u T n) (l.field p 0 h) i) (ins u T n i).1 t)) (z := wpt u p (n + i))
    (fun t => ?_) (F.bm.pts _).restrict ?_
  · exact N42_1Fin.aemeasurable_at (K := closure half) (F := fun _ => l.chart) isClosed_closure.measurableSet (ae_of_all _ fun _ => hv.2.2.1)
      (fun _ _ => aemeasurable_const)
      (pull_aem F.law.1 F.law.2 (F.rns hT i) (pnt_aem F.flow (ins_ok F.plan hT n) i t) (F.null hT i) (F.sub hT i)) (hg.mono fun h a => a t)
  · filter_upwards [hE, ae_restrict_of_ae (F.sub hT i), ae_restrict_of_ae (F.fair hT), hg, ae_restrict_of_ae F.nic, ae_restrict_of_ae F.bef,
      ae_restrict_of_ae (tim_spec F hT i)] with h a1 a2 a3 a4 N a6 a7
    subst a6
    have hs := a3.sound (a2 a1).1
    have hr := (hs.2 (a2 a1)).ok.reg
    obtain ⟨b1, b2, b3⟩ := a7 a1
    obtain ⟨S, S', R, R', L⟩ := loc_of F.plan hv N.btw N.crs a1.1.le
    obtain ⟨s₀, -, H⟩ := L.hld hv N.btw a3 a1.2.1 a1.2.2
    have Bu : Btw u p d h := by have := N.btw u.changes.length; rwa [cut_full u le_rfl] at this
    have hz := ((lt_marks F.plan Bu.hb L.C).1 a1.1).2.1
    rw [marks_wpt F.plan Bu.hb L.C a1.1] at b3
    refine ⟨?_, b1, ?_, fun t ht => ?_⟩
    · refine hv.2.2.1.comp_continuous (hs.1.cont.comp_continuous (OnePoint.continuous_coe.comp (N2_5.continuous_eta_of_generated hr.gen)) fun t => eta_half hr t) a4
    · exact (congrArg l.chart b3).trans (inv_chart hv hz)
    · refine H.first b2 ?_
      refine hv.2.2.2.1.injOn (a4 t) (a4 _) (ht.trans ?_)
      exact ((congrArg l.chart b3).trans (inv_chart hv hz)).symm

end IGBlueprint.Lib.N40_4Fin
