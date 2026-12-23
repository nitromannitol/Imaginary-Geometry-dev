import IGBlueprint.Lib.N37_4FinTipOwJ
import IGBlueprint.Lib.N27_5FinHRJoint
import IGBlueprint.Lib.N28_2P3MeaInv

/-!
# Node 37.4: a ray after a rational time is read from the field in the charts of the indices, for the exit law

`own_joint`: almost surely, for each index which fits, the ray after the time of the index is read from the field in the chart of the index.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N37_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N22_1Fin (Adm Good)
open IGBlueprint.Lib.N27_3Fin (rcdAt Rcd Hp trace_absolute inv_absolute inv_eq)
open IGBlueprint.Lib.N27_3K2 (GoodR)

/-- **The ray `e` after the time of the index is read from the field `h`** in the chart of the index, up to the time `S`. -/
def OwnAt (p : Seed) (i : Chx) {U : Window} (e : PlaneRay) (h : Fld U) (S : ℝ) : Prop :=
  (i.tl p.ρ e S).finish ∈ i.N₀.inner.edge.trace ∧ RdAt p i.N₀ (i.χ p.ρ e) h (i.tl p.ρ e S)

theorem countable_ok : {i : Chx | i.Ok}.Countable := by
  have h1 : ({x : ℚ × ℚ × Side × ((ℂ → ℂ) × (ℂ → ℂ)) × ℚ × ℚ × ℚ × ℚ × ℚ | x.2.2.2.1 ∈ ChFam}).Countable := by
    have h2 : ((univ : Set (ℚ × ℚ × Side)) ×ˢ ChFam ×ˢ (univ : Set (ℚ × ℚ × ℚ × ℚ × ℚ))).Countable :=
      (to_countable _).prod (chFam_spec.1.prod (to_countable _))
    refine (h2.image fun x => (x.1.1, x.1.2.1, x.1.2.2, x.2.1, x.2.2)).mono fun x hx => ?_
    exact ⟨((x.1, x.2.1, x.2.2.1), x.2.2.2.1, x.2.2.2.2), ⟨trivial, hx, trivial⟩, rfl⟩
  refine (h1.image fun x => (⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1.1, x.2.2.2.1.2, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1,
    x.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2⟩ : Chx)).mono fun i hi => ?_
  exact ⟨(i.s, i.r, i.E, (i.m, i.k), i.h, i.a₁, i.a₂, i.a₃, i.a₄), hi.mem, rfl⟩

/-- The value of the chart at the origin is the tip. -/
theorem Fit.tip_mem {i : Chx} {ρ : ℝ} {e : PlaneRay} {V : Set ℂ} (hi : i.Ok) (hf : Fit ρ e V i) {T : ℝ} (hg : e.geometricTo T) (hs : (i.s : ℝ) ≤ T) :
    e.η i.s ∈ V := by
  have h1 := hf.maps 0 (Or.inr ⟨rfl, by simp⟩)
  have h2 : i.χ ρ e 0 = e.η i.s := by
    unfold Chx.χ Chx.g
    rw [hi.chart.hat_zero]
    show N24_3Fin.F (e.trace i.s) ((i.o ρ e).f 0) = _
    rw [N24_1Fin.f_zero Fit.z_pos]
    exact N24_3Fin.F_driver hg hs
  rwa [h2] at h1

/-- A Borel condition. -/
theorem own_set {T F Y : Type} [MeasurableSpace T] [MeasurableSpace F] [MeasurableSpace Y] {η : T × F → Y} (hη : Measurable η) {S : Curve → Curve}
    (hS : Measurable S) {G : Y → Curve} (hG : Measurable G) {E : Set Curve} (hE : MeasurableSet E) {W : Set Y} (hW : MeasurableSet W) :
    MeasurableSet {q : T × (Curve × F) | S q.2.1 ∈ E ∧ η (q.1, q.2.2) ∈ W ∧ G (η (q.1, q.2.2)) = S q.2.1} := by
  have hη' : Measurable fun q : T × (Curve × F) => η (q.1, q.2.2) := hη.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hS' : Measurable fun q : T × (Curve × F) => S q.2.1 := hS.comp (measurable_fst.comp measurable_snd)
  exact (hS' hE).inter ((hη' hW).inter (measurableSet_eq_fun (hG.comp hη') hS'))

/-- The reading at an index is a Borel condition on the record, the curve and the field. -/
theorem exists_own_set {p : Seed} (hk : flowing p.q) {V : Set ℂ} {U : Window} (hVU : V ⊆ points U) {i : Chx} (hi : i.Ok) :
    ∃ A : Set (FitR p.ρ V i × (Curve × Fld U)), MeasurableSet A ∧ ∀ (t : FitR p.ρ V i) (c : Curve) (k : Fld U), c.start = pt 0 →
      c.trace ⊆ closure half → ((t, (c, k)) ∈ A ↔ (i.seg c).finish ∈ i.N₀.inner.edge.trace ∧ RdAt p i.N₀ (i.χ p.ρ t.1.2) k (i.seg c)) := by
  obtain ⟨Λ, α, hB, hη⟩ := exists_fldIn (p := p) hVU hi
  obtain ⟨S, hS, hSe⟩ := hi.exists_seg
  have hE : MeasurableSet {c : Curve | c.finish ∈ i.N₀.inner.edge.trace} :=
    N1_1.measurable_finish (N37_3.isCompact_trace _).isClosed.measurableSet
  refine ⟨_, own_set hη hS (rdr_spec hk hi.valid₀).1 hE (measurableSet_vn p.q _), fun t c k h0 hc => ?_⟩
  have hK := N24_3Fin.hull_trace t.2.2.1 t.2.2.2.1.ge
  have hf := t.2.2.2.2
  rw [mem_ofPred_eq, mem_ofPred_eq, hSe c h0 hc]
  exact and_congr_right fun _ => ⟨fun h => rdAt_of_one hi.valid₀ (hf.χ_diff hi hK) (hf.χ_inj hi hK) (fun z hz => hVU (hf.maps z (Or.inl hz)))
    (hB t) h.1 h.2, fun h => h _ _ (hB t)⟩

/-- The fibre of the record at the time of the index. -/
theorem own_in_fibre {p : Seed} (hk : flowing p.q) (hp : p.good) {U V : Window} (hVU : points V ⊆ points U) {i : Chx} (hi : i.Ok)
    {e : PlaneRay} {S : ℝ} (hg : e.geometricTo S) (hs : (i.s : ℝ) ≤ S) (hf : Fit p.ρ e (points V) i) {κ : Measure (ExitPair U)} [IsProbabilityMeasure κ]
    (k2 : ∀ᵐ x' ∂κ, x'.1.absolute i.s = e.absolute i.s ∧ Adm p V x'.1 ∧ (i.s : ℝ) ≤ x'.1.exitTime V)
    (k3 : ∀ (o : Opening) (N : Nest), o.a = (e.absolute i.s).lifted p.ρ i.s → o.usable N → o.unforced →
      MapsTo (localCoord ((e.absolute i.s).inv i.s) ∘ o.f) (closure (points N.outer.inside)) (points V) → o.tested N p.q (κ.map (o.fromExit N p i.s))) :
    ∀ᵐ x' ∂κ, OwnAt p i x'.1 x'.2 (x'.1.exitTime V) := by
  have habs := absolute_abs e i.s
  have hge : (e.absolute i.s).geometricTo i.s := N30_1PastGeometry.geometricTo_absolute hg hs
  have hfe : Fit p.ρ (e.absolute i.s) (points V) i := hf.past habs.symm
  obtain ⟨N', hN'⟩ := hi.exists_nn
  have htest := k3 (i.o p.ρ (e.absolute i.s)) N' rfl (hfe.usable hi hN') hfe.unf (by
    intro w hw
    show localCoord ((e.absolute i.s).inv i.s) ((i.o p.ρ (e.absolute i.s)).f w) ∈ points V
    rw [inv_eq hge le_rfl]
    exact hfe.maps_nn hi hN' hw)
  have hηV : e.η i.s ∈ points V := hf.tip_mem hi hg hs
  have hrec : ∀ᵐ x' ∂κ, x'.1.absolute i.s = (e.absolute i.s).absolute i.s ∧ Adm p V x'.1 ∧ (i.s : ℝ) < x'.1.exitTime V := by
    filter_upwards [k2] with x' ⟨h9, h6, h7⟩
    refine ⟨h9.trans habs.symm, h6, lt_of_le_of_ne h7 fun h10 => ?_⟩
    have h11 : x'.1.η i.s = e.η i.s := by
      have := congrFun (congrArg PlaneRay.η h9) i.s
      simpa [PlaneRay.absolute] using this
    refine h6.leaves.1 ?_
    rw [← h10, h11]; exact hηV
  filter_upwards [own_fibre (U := U) (W := V) hk hp hi hfe hVU hge le_rfl hN' hrec htest, hrec] with x' h1 h2
  unfold OwnAt Chx.tl
  rw [Chx.o_past h2.1, Chx.χ_past h2.1]
  exact h1

/-- One index. -/
theorem own_joint_one {p : Seed} (hk : flowing p.q) (hp : p.good) {U V : Window} {m : ℂ → ℝ} (hU : properData U m) (hV : exitWindow V U)
    {i : Chx} (hi : i.Ok) : ∀ᵐ x ∂exitJoint p m V U, (i.s : ℝ) < x.1.exitTime V → Fit p.ρ x.1 (points V) i →
      OwnAt p i x.1 x.2 (x.1.exitTime V) := by
  have hVU : points V ⊆ points U := subset_closure.trans hV.2.2.2
  have hJ : ExitPrescription p m V (exitJoint p m V U) := Classical.epsilon_spec ((N22_1Fin.n22_1_of p U m hp hU).1 V hV).1.exists
  have hP : IsProbabilityMeasure (exitJoint p m V U) := hJ.1.1
  have hadm₀ : ∀ᵐ x ∂exitJoint p m V U, Adm p V x.1 := N22_1Fin.ae_adm hJ
  have hT : exitStop V (exitJoint p m V U) (fun e => min (i.s : ℝ) (e.exitTime V)) := N24_3Fin.stop_min hadm₀ i.s
  obtain ⟨-, hstd, hadm, hm, K, hK, hKx⟩ := N27_5FinHR.own_stop' hp hU hV hT
  obtain ⟨A, hA, hAe⟩ := exists_own_set (p := p) hk (V := points V) (U := U) hVU hi
  set T : PlaneRay → ℝ := fun e => min (i.s : ℝ) (e.exitTime V) with hTd
  let c : ExitPair U → Curve := fun x => N28_2P3.tail (N28_2P3.opn p.ρ i.r i.E x.1 (T x.1)) x.1 (T x.1) (x.1.exitTime V)
  have hc : AEMeasurable c (exitJoint p m V U) := N28_2P3.aemeas_tail hadm₀ hT hi.pole i.E
  have hgeo : ∀ᵐ x ∂exitJoint p m V U, (c x).start = pt 0 ∧ (c x).trace ⊆ closure half := hadm.mono fun x hx =>
    (N28_2P3.tail_clock hx.1.2.1.1 le_rfl hx.2 (o := N28_2P3.opn p.ρ i.r i.E x.1 (T x.1)) one_pos rfl).1
  have hcs : ∀ x : ExitPair U, T x.1 = i.s → i.seg (c x) = i.tl p.ρ x.1 (x.1.exitTime V) := fun x hx => by
    show i.seg (N28_2P3.tail (N28_2P3.opn p.ρ i.r i.E x.1 (T x.1)) x.1 (T x.1) (x.1.exitTime V)) = _
    rw [hx]; rfl
  obtain ⟨D, hD, hDt⟩ := N28_2P2c.exists_trace hA.compl
  have hD₂ : MeasurableSet {q : Rcd × ExitPair U | (q.1, (hc.mk c q.2, q.2.2)) ∈ D} :=
    (measurable_fst.prodMk ((hc.measurable_mk.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd))) hD
  filter_upwards [N28_2P3.ae_of_fibres hK hD₂, N27_1Fin.fibre_ae hK (hgeo.and hc.ae_eq_mk), hgeo, hc.ae_eq_mk, hadm, hKx]
    with x h1 h2 h3 h4 ⟨hA1, hA2⟩ ⟨k1, k2, k3⟩ hs hf
  have hTx : T x.1 = i.s := min_eq_left hs.le
  have hr : rcdAt T x.1 = ((i.s : ℝ), x.1.absolute i.s) := by unfold N27_3Fin.rcdAt; rw [hTx]
  have habs := absolute_abs x.1 i.s
  have hgx : x.1.geometricTo (x.1.exitTime V) := hA1.2.1.1
  have ht : ((i.s : ℝ), x.1.absolute i.s) ∈ FitR p.ρ (points V) i :=
    ⟨N22_1Fin.good_absolute hA1.good _, N30_1PastGeometry.geometricTo_absolute hgx hs.le, rfl, hf.past habs.symm⟩
  set t : FitR p.ρ (points V) i := ⟨((i.s : ℝ), x.1.absolute i.s), ht⟩ with htd
  have hχt : i.χ p.ρ t.1.2 = i.χ p.ρ x.1 := Chx.χ_past habs
  rw [hr] at k1 k2 k3 h1 h2
  have k2' : ∀ᵐ x' ∂K ((i.s : ℝ), x.1.absolute i.s), T x'.1 = i.s ∧ x'.1.absolute i.s = x.1.absolute i.s ∧ Adm p V x'.1 ∧ (i.s : ℝ) ≤ x'.1.exitTime V := by
    filter_upwards [k2] with x' ⟨h5, h6, h7⟩
    have h8 : T x'.1 = i.s := congrArg Prod.fst h5
    have h9 : x'.1.absolute (T x'.1) = x.1.absolute i.s := congrArg Prod.snd h5
    rw [h8] at h9
    exact ⟨h8, h9, h6, min_eq_left_iff.1 h8⟩
  have hfin := own_in_fibre hk hp hVU hi hgx hs.le hf (κ := K ((i.s : ℝ), x.1.absolute i.s)) (k2'.mono fun x' h => h.2) k3
  have key := h1 (by
    filter_upwards [hfin, h2, k2'] with x' a1 ⟨a3, a4⟩ ⟨a5, a6, _⟩ hx
    refine (hDt t _).2 hx ((hAe t _ _ (a4 ▸ a3.1) (a4 ▸ a3.2)).2 ?_)
    rw [← a4, hcs x' a5, hχt, ← Chx.χ_past (ρ := p.ρ) a6]
    exact a1)
  have h13 : (t, (hc.mk c x, x.2)) ∈ A := not_not.1 fun h14 => key ((hDt t _).1 h14)
  have h15 := (hAe t _ _ (h4 ▸ h3.1) (h4 ▸ h3.2)).1 h13
  rw [← h4, hcs x hTx, hχt] at h15
  exact h15

/-- **A ray after a rational time is read from the field in the charts of the indices.** -/
theorem own_joint {p : Seed} (hk : flowing p.q) (hp : p.good) {U V : Window} {m : ℂ → ℝ} (hU : properData U m) (hV : exitWindow V U) :
    ∀ᵐ x ∂exitJoint p m V U, ∀ i : Chx, i.Ok → (i.s : ℝ) < x.1.exitTime V → Fit p.ρ x.1 (points V) i →
      OwnAt p i x.1 x.2 (x.1.exitTime V) := (ae_ball_iff countable_ok).2 fun _ hi => own_joint_one hk hp hU hV hi

end IGBlueprint.Lib.N37_4Fin
