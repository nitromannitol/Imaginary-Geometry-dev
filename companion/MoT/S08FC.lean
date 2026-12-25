import MoT.S08FB

/-!
# Piece 8f, part C: the reading is Borel

`exists_reading`: for a fixed open domain `O` and a fixed measurable choice `β` there are Borel functions `Γ`, `Γ'` of `(e, V, z)` which are the
chart and its inverse for all data `(e, V, F)` with `Good O β e V F`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory IGBlueprint TopologicalSpace
open scoped Real NNReal Classical

namespace MoT.S08F
open Anc8 S08E S05M2

theorem measurable_ep : Measurable fun p : ℂ × ℂ => ep p.1 p.2 := by
  unfold ep
  exact measurable_const.div (measurable_const.sub ((Complex.continuous_conj.measurable.comp measurable_fst).mul measurable_snd))

theorem measurable_mb {X : Type*} [MeasurableSpace X] {p q u : X → ℂ} (hp : Measurable p) (hq : Measurable q) (hu : Measurable u) :
    Measurable fun x => mb (p x) (q x) (u x) := by
  have h := measurable_ep.comp (hp.prodMk hq)
  exact ((hp.mul hu).add (hq.mul h)).div (hu.add h)

theorem measurable_mbInv {X : Type*} [MeasurableSpace X] {p q u : X → ℂ} (hp : Measurable p) (hq : Measurable q) (hu : Measurable u) :
    Measurable fun x => mbInv (p x) (q x) (u x) := by
  have h := measurable_ep.comp (hp.prodMk hq)
  exact (h.mul (hq.sub hu)).div (hu.sub hp)

theorem measurable_lim {X : Type*} [MeasurableSpace X] {u : ℕ → X → ℂ} (hu : ∀ n, Measurable (u n)) :
    Measurable fun x => limUnder atTop fun n => u n x :=
  (StronglyMeasurable.limUnder (l := atTop) (f := u) fun n => (hu n).stronglyMeasurable).measurable

section
variable {O : Set ℂ} (hO : IsOpen O) {β : ℂ → ℕ → ℂ} (hβ : ∀ n, Measurable fun V => β V n)

theorem measurable_eval_path (s : ℝ≥0) : Measurable fun q : Par => q.1 s :=
  ((continuous_eval_const s).measurable).comp measurable_fst

include hO in
theorem measurable_off : Measurable (off O) := by
  have h1 : Measurable fun q : Par => win ((q.1 : ℝ≥0 → ℂ) '' Icc 0 1)ᶜ :=
    measurable_off_image isCompact_Icc (fun q => q.1.continuous.continuousOn) fun t _ => measurable_eval_path t
  refine measurable_window_iff.2 fun q r hr => ?_
  have h2 := measurable_window_iff.1 h1 q r hr
  have h3 : {w : Par | closedBall (rpt q) (r : ℝ) ⊆ points (off O w)} =
      {_w : Par | closedBall (rpt q) (r : ℝ) ⊆ O} ∩ {w : Par | closedBall (rpt q) (r : ℝ) ⊆ points (win ((w.1 : ℝ≥0 → ℂ) '' Icc 0 1)ᶜ)} := by
    ext w
    have h4 : points (win ((w.1 : ℝ≥0 → ℂ) '' Icc 0 1)ᶜ) = ((w.1 : ℝ≥0 → ℂ) '' Icc 0 1)ᶜ :=
      points_win (isCompact_Icc.image w.1.continuous).isClosed
    have h5 : points (off O w) = O ∩ ((w.1 : ℝ≥0 → ℂ) '' Icc 0 1)ᶜ := points_off (e := w.1) (V := w.2) hO
    simp only [mem_ofPred_eq, mem_inter_iff]
    rw [h4, h5, subset_inter_iff]
  rw [h3]
  exact (MeasurableSet.const _).inter h2

include hO hβ

theorem measurable_dt (n : ℕ) {X : Type*} [MeasurableSpace X] {q : X → Par} {z : X → ℂ} (hq : Measurable q) (hz : Measurable z) :
    Measurable (fun x => rinv (off O (q x)) (β (q x).2 n) (z x)) ∧ Measurable (fun x => rmap (off O (q x)) (β (q x).2 n) (z x)) := by
  have h := ((measurable_off hO).comp hq).prodMk (((hβ n).comp (measurable_snd.comp hq)).prodMk hz)
  exact ⟨measurable_rinv.comp h, measurable_rmap.comp h⟩

theorem measurableSet_close (n m j i : ℕ) : MeasurableSet {q : Par | Close O β q n m j i} := by
  have h1 : Measurable fun q : Par => (cpt (off O q) (β q.2 n), denseSeq ℂ i) :=
    (measurable_cpt.comp ((measurable_off hO).prodMk ((hβ n).comp measurable_snd))).prodMk measurable_const
  exact (h1 meas_mem).inter (measurableSet_lt (measurable_const.dist (measurable_eval_path _)) measurable_const)

theorem measurable_apx (n m j : ℕ) : Measurable fun q : Par => apx O β q n m j := by
  have h : Measurable fun q : Par => Nat.find (exists_ix O β q n m j) := by
    refine measurable_find _ fun i => ?_
    have h1 : {q : Par | Close O β q n m j i ∨ ∀ i', ¬ Close O β q n m j i'} =
        {q : Par | Close O β q n m j i} ∪ ⋂ i', {q : Par | Close O β q n m j i'}ᶜ := by
      ext q; simp only [mem_ofPred_eq, mem_union, mem_iInter, mem_compl_iff]
    rw [h1]
    exact (measurableSet_close hO hβ n m j i).union (MeasurableSet.iInter fun i' => (measurableSet_close hO hβ n m j i').compl)
  exact (measurable_from_nat (f := denseSeq ℂ)).comp h

theorem measurable_endP (n : ℕ) : Measurable fun q : Par => endP O β q n :=
  measurable_lim fun k => (measurable_dt hO hβ n measurable_id ((hβ k).comp measurable_snd)).1

theorem measurable_endQ (n : ℕ) : Measurable fun q : Par => endQ O β q n :=
  measurable_lim fun m => measurable_lim fun j => (measurable_dt hO hβ n measurable_id (measurable_apx hO hβ n m j)).1

theorem measurable_pre (n : ℕ) {X : Type*} [MeasurableSpace X] {q : X → Par} {z : X → ℂ} (hq : Measurable q) (hz : Measurable z) :
    Measurable fun x => pre O β (q x) n (z x) :=
  (measurable_dt hO hβ n hq (measurable_mb ((measurable_endP hO hβ n).comp hq) ((measurable_endQ hO hβ n).comp hq)
    (Complex.measurable_exp.comp hz))).2

theorem measurable_cutAt (n : ℕ) : Measurable fun q : Par => cutAt O β q n := by
  have h : ∀ x : ℝ, MeasurableSet {q : Par | Inner O β q n x} := fun x =>
    ((measurable_lim fun j => measurable_pre hO hβ n measurable_id measurable_const) hO.measurableSet).union
      ((measurable_lim fun j => measurable_pre hO hβ n measurable_id measurable_const) hO.measurableSet)
  exact measurable_ereal_toReal.comp (Measurable.iSup fun x : ℚ => Measurable.ite (h x) measurable_const measurable_const)

theorem measurable_rd (n : ℕ) : Measurable fun x : Par × ℂ => rd O β x.1 n x.2 :=
  measurable_pre hO hβ n measurable_fst
    (measurable_snd.add (Complex.measurable_ofReal.comp ((measurable_cutAt hO hβ n).comp measurable_fst)))

theorem measurable_rdInv (n : ℕ) : Measurable fun x : Par × ℂ => rdInv O β x.1 n x.2 :=
  (Complex.measurable_log.comp (measurable_mbInv ((measurable_endP hO hβ n).comp measurable_fst)
    ((measurable_endQ hO hβ n).comp measurable_fst) (measurable_dt hO hβ n measurable_fst measurable_snd).1)).sub
    (Complex.measurable_ofReal.comp ((measurable_cutAt hO hβ n).comp measurable_fst))

/-- **The Borel reading of a chart and of its inverse.** -/
theorem exists_reading (hne : O ≠ univ) : ∃ Γ Γ' : Par × ℂ → ℂ, Measurable Γ ∧ Measurable Γ' ∧
    ∀ (e : C(ℝ≥0, ℂ)) (V : ℂ) (F : ℂ → ℂ), Good O β e V F → ∀ z ∈ S, Γ ((e, V), z) = F z ∧ Γ' ((e, V), F z) = z := by
  refine ⟨fun x => limUnder atTop fun n => rd O β x.1 n x.2, fun x => limUnder atTop fun n => rdInv O β x.1 n x.2,
    measurable_lim fun n => measurable_rd hO hβ n, measurable_lim fun n => measurable_rdInv hO hβ n, fun e V F G z hz => ?_⟩
  have h : ∀ᶠ n in atTop, rd O β (e, V) n z = F z ∧ rdInv O β (e, V) n (F z) = z :=
    G.base.mono fun n hn => recover_at hO hne G hn z hz
  exact ⟨(tendsto_const_nhds.congr' (h.mono fun n hn => hn.1.symm)).limUnder_eq,
    (tendsto_const_nhds.congr' (h.mono fun n hn => hn.2.symm)).limUnder_eq⟩

end
end MoT.S08F
