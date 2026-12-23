import IGBlueprint.Lib.N30_3FinAdvT

/-!
# Node 30.3, `AdvStep`: the entry of a truncated request

`Ps q (L, e)`: from the older record `L` and the geometric entry `e` of a request, the entry of the
request truncated at the exits of the windows `W k i`, `k < q`, with `L ∈ G k i`. It is measurable
(`measurable_Ps`) and correct on regular rays (`Ps_eq`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_3FinAdv

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_2Rec
  IGBlueprint.Lib.N30_2Meas IGBlueprint.Lib.N30_2Cpl

variable {n : ℕ} (U : Window) (z : Fin n → ℂ) (W : ℕ → Fin n → Window)
  (G : ℕ → Fin n → Set (Reports n))

/-- The windows are used on the older record. -/
def gd (L : Reports n) (i : Fin n) (k : ℕ) : Prop := L ∈ G k i

/-- The exits of the windows. -/
def ex (r : Fin n → Ray) (i : Fin n) (k : ℕ) : ℝ := xt (around U (z i)) (W k i) (r i)

/-- The ray of the entry at the level of the window. -/
def ryE (k : ℕ) (e : Entry n) : PlaneRay := e.2.2.2 (lvl (around U (z e.1)) (W k e.1))

/-- The entry shows the exit of the window. -/
def OutE (k : ℕ) : Set (Entry n) := {e | ryE U z W k e ∈ Out (W k e.1)}

/-- The cut of the entry, or the exit of the window. -/
def mE (k : ℕ) (e : Entry n) : ℝ :=
  if e ∈ OutE U z W k then min (tcv e.2.1) (onGood (fun a => a.exitTime (W k e.1)) (ryE U z W k e))
  else tcv e.2.1

theorem measurable_byLabel {β γ : Type} [MeasurableSpace β] [MeasurableSpace γ] {f : Fin n × β → γ}
    (h : ∀ i, Measurable fun b => f (i, b)) : Measurable f :=
  (measurable_from_prod_countable_left (f := fun q : β × Fin n => f (q.2, q.1)) h).comp
    measurable_swap

theorem measurableSet_OutE (k : ℕ) : MeasurableSet (OutE U z W k) := by
  have h : Measurable fun e : Entry n => decide (e ∈ OutE U z W k) := by
    refine measurable_byLabel fun i => measurable_to_bool ?_
    have h1 : Measurable fun b : RayCut × Bool × Ray => b.2.2 (lvl (around U (z i)) (W k i)) :=
      (measurable_pi_apply _).comp (measurable_snd.comp measurable_snd)
    convert h1 (measurableSet_out (W k i)) using 1
    ext b
    simp only [mem_preimage, mem_singleton_iff, decide_eq_true_eq]
    rfl
  convert h (measurableSet_singleton true) using 1
  ext e
  simp

theorem measurable_mE (k : ℕ) : Measurable (mE U z W k) := by
  have hc : Measurable fun e : Entry n => tcv e.2.1 :=
    measurable_tcv.comp (measurable_fst.comp measurable_snd)
  refine Measurable.ite (measurableSet_OutE U z W k) (hc.min ?_) hc
  refine measurable_byLabel fun i => ?_
  exact (measurable_onGood (f := fun a => a.exitTime (W k i))
    (N22_1Fin.measurable_exitTime (W k i))).comp ((measurable_pi_apply (lvl (around U (z i)) (W k i))).comp (measurable_snd.comp
      measurable_snd))

/-- The cut of the truncated entry. -/
def cE (q : ℕ) (p : Reports n × Entry n) : RayCut :=
  T (gd G p.1 p.2.1) (fun k => mE U z W k p.2) q

/-- The truncated entry. -/
def Ps (q : ℕ) (p : Reports n × Entry n) : Entry n :=
  if p.2.2.1 = .seed then p.2 else
    geo U z ((p.2.1, cE U z W G q p, true, if cE U z W G q p = .seed then default else
      fun k => N27_3K2.absR (tcv (cE U z W G q p), p.2.2.2.2 k)), false)

variable {G}

theorem measurableSet_gd {α : Type} [MeasurableSpace α] (hG : ∀ k i, MeasurableSet (G k i))
    {f : α → Reports n} {l : α → Fin n} (hf : Measurable f) (hl : Measurable l) (k : ℕ) :
    MeasurableSet {a | gd G (f a) (l a) k} := by
  have : {a | gd G (f a) (l a) k} = ⋃ i, f ⁻¹' G k i ∩ l ⁻¹' {i} := by
    ext a; simp [gd]
  rw [this]
  exact MeasurableSet.iUnion fun i => (hf (hG k i)).inter (hl (measurableSet_singleton i))

theorem measurable_Ps (hG : ∀ k i, MeasurableSet (G k i)) (q : ℕ) : Measurable (Ps U z W G q) := by
  have hl : Measurable fun p : Reports n × Entry n => p.2.1 := measurable_fst.comp measurable_snd
  have hc : Measurable fun p : Reports n × Entry n => p.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hr : Measurable fun p : Reports n × Entry n => p.2.2.2.2 :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hC : Measurable (cE U z W G q) :=
    measurable_T (g := fun k (p : Reports n × Entry n) => gd G p.1 p.2.1 k)
      (m := fun k p => mE U z W k p.2)
      (measurableSet_gd hG measurable_fst hl) (fun k => (measurable_mE U z W k).comp measurable_snd) q
  refine Measurable.ite (hc measurableSet_seed) measurable_snd ((measurable_geo U z).comp
    (Measurable.prodMk (hl.prodMk (hC.prodMk (measurable_const.prodMk ?_))) measurable_const))
  refine Measurable.ite (hC measurableSet_seed) measurable_const (measurable_pi_iff.2 fun k => ?_)
  exact N27_3K2.meas_absR.comp ((measurable_tcv.comp hC).prodMk ((measurable_pi_apply k).comp hr))

variable {U z W} {p : Seed} {r : Fin n → Ray} {L : Reports n} {i : Fin n} {c : RayCut} {b : Bool}

theorem rep1_geo_ref (ref ref' : ℤ) (a : Request n) :
    rep1 U z r .geometric ref a = rep1 U z r .geometric ref' a := by
  simp [rep1, Request.shows]

/-- The integer of the geometric entry. -/
theorem rep1_cut (t : ℝ) (ref : ℤ) : ∃ j : ℤ, rep1 U z r .geometric ref ⟨i, .cut t, b⟩ =
    (i, .cut t, false, fun k => ((r i k).absolute t).addIndex j) ∧
    ∀ ref' b', rep1 U z r .geometric ref' ⟨i, .cut t, b'⟩ =
      (i, .cut t, false, fun k => ((r i k).absolute t).addIndex j) :=
  ⟨-(Request.index ⟨i, .cut t, b⟩ U z r), rfl, fun _ _ => rfl⟩

theorem mem_OutE (hN : ∀ i, Rg p (around U (z i)) (r i))
    (hW : ∀ k i, exitWindow (W k i) (around U (z i))) (k : ℕ) (t : ℝ) (ref : ℤ) :
    rep1 U z r .geometric ref ⟨i, .cut t, b⟩ ∈ OutE U z W k ↔ ex U z W r i k ≤ t := by
  obtain ⟨j, hj, -⟩ := rep1_cut (U := U) (z := z) (r := r) (i := i) (b := b) t ref
  rw [hj]
  exact out_iff (hN i) (hW k i) t j

theorem mE_eq (hN : ∀ i, Rg p (around U (z i)) (r i))
    (hW : ∀ k i, exitWindow (W k i) (around U (z i))) (k : ℕ) (t : ℝ) (ref : ℤ) :
    mE U z W k (rep1 U z r .geometric ref ⟨i, .cut t, b⟩) = min t (ex U z W r i k) := by
  have h0 := mem_OutE (b := b) (i := i) hN hW k t ref
  unfold mE
  split_ifs with h
  · have h1 := h0.1 h
    obtain ⟨j, hj, -⟩ := rep1_cut (U := U) (z := z) (r := r) (i := i) (b := b) t ref
    rw [hj]
    have h2 : ryE U z W k (i, .cut t, false, fun k => ((r i k).absolute t).addIndex j) ∈ Good :=
      good_addIndex (good_absolute ((hN i).adm _).good t) j
    rw [onGood_eq h2]
    exact congrArg (min t) (exit_eq (hN i) (hW k i) j h1)
  · rw [min_eq_left (not_le.1 fun h2 => h (h0.2 h2)).le]
    rfl

/-- **The entry of the truncated request is read from the entry of the request.** -/
theorem Ps_eq (hN : ∀ i, Rg p (around U (z i)) (r i))
    (hW : ∀ k i, exitWindow (W k i) (around U (z i))) (hc : c ≠ .full) (q : ℕ) :
    Ps U z W G q (L, rep1 U z r .geometric 0 ⟨i, c, b⟩) =
      rep1 U z r .geometric 0 ⟨i, tr (gd G L i) (ex U z W r i) c q, false⟩ := by
  cases c with
  | full => exact absurd rfl hc
  | seed =>
    rw [tr_seed_iff.2 (Or.inl rfl)]
    simp [Ps, rep1, Request.shows]
  | cut t =>
    have hC : cE U z W G q (L, rep1 U z r .geometric 0 ⟨i, .cut t, b⟩) =
        tr (gd G L i) (ex U z W r i) (.cut t) q := by
      rw [tr_of_ne (by simp)]
      exact congrArg (fun m => T (gd G L i) m q) (funext fun k => mE_eq hN hW k t 0)
    have hle := tr_le (g := gd G L i) (e := ex U z W r i) (c := .cut t) (q := q)
    unfold Ps
    rw [hC]
    generalize hc' : tr (gd G L i) (ex U z W r i) (.cut t) q = c' at hle ⊢
    have hf : c' ≠ .full := hc' ▸ tr_ne_full _ _ _ _
    set ix := Request.index ⟨i, .cut t, b⟩ U z r with hix
    rw [ite_eq_right (show (rep1 U z r .geometric 0 ⟨i, .cut t, b⟩).2.1 ≠ .seed by simp [rep1]),
      rep1_geo_ref 0 ix ⟨i, c', false⟩, geo_rep1 hN ix ⟨i, c', false⟩ .geometric]
    have hs : Request.shows (⟨i, c', false⟩ : Request n) .geometric = false := rfl
    rw [hs]
    refine congrArg (fun e => geo U z (e, false)) ?_
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
    cases c' with
    | full => exact absurd rfl hf
    | seed => simp [rep1]
    | cut a =>
      have ha : a ≤ t := hle (by simp)
      show (fun k => N27_3K2.absR (a, ((r i k).absolute t).addIndex (-ix))) =
        fun k => ((r i k).absolute a).addIndex (-ix)
      funext k
      rw [N27_3K2.absR_eq (r := (a, ((r i k).absolute t).addIndex (-ix)))
        (good_addIndex (good_absolute ((hN i).adm k).good t) _)]
      show (((r i k).absolute t).absolute a).addIndex (-ix) = _
      rw [absolute_absolute _ ha]

end IGBlueprint.Lib.N30_3FinAdv
