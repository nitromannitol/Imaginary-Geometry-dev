import IGBlueprint.Lib.N40_2RepStop
import IGBlueprint.Lib.N8_1FinGiv
import IGBlueprint.Lib.N24_2FinRestB
import IGBlueprint.Lib.N29_11FinStop

/-!
# Node 40.2, repaired form: null sets under a change of the angle

`Stage p S j θ`: the list `S` is the list of weights after some changes, the last of them to the angle `θ`. The pair of the
state and the field after the next change is a measurable function `(nxS, nxB)` of the pair before it. `step_null`: if a set
of pairs is null for the field law at every good state after the change, then its preimage is null at every good state
before the change. This is the strong Markov property of the radial kernel at the stopping time `stopT`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_2Rep
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N40_2Cor
open IGBlueprint.Lib.N20_0 (exteriorTipM)
open IGBlueprint.Lib.N21_2Fin (radC radC_of_mem measurable_radC)

variable {S : List (ℝ × ℤ)} {j : ℕ} {y : St} {e : PlaneRay} {d : Radial} {p : Seed} {K θ θ' : ℝ}

/-- `θ` in the units of the weights. -/
def unit (p : Seed) (θ : ℝ) : ℝ := θ * p.σ / lam p.q

structure Stage (p : Seed) (S : List (ℝ × ℤ)) (j : ℕ) (θ : ℝ) : Prop where
  ang : θ ∈ strictAngles
  shp : Shp p.ρ j (scaled p) S (unit p θ)

theorem unit_mem (h : θ ∈ strictAngles) : unit p θ ∈ scaled p := ⟨θ, h, rfl⟩

theorem stage_one (h : θ ∈ strictAngles) : Stage p [(p.ρ, 1)] 0 θ := ⟨h, shp_one (unit_mem h)⟩

/-- The change of the weights. -/
def dlt (p : Seed) (θ θ' : ℝ) : ℝ := (θ' - θ) * p.σ / lam p.q

theorem Stage.next (h : Stage p S j θ) (hθ : θ' ∈ strictAngles) : Stage p (turnS S (dlt p θ θ')) (j + 1) θ' := by
  have h1 := h.shp.turn (unit_mem (p := p) hθ)
  have e : unit p θ' - unit p θ = dlt p θ θ' := by unfold unit dlt; ring
  rw [e] at h1
  exact ⟨hθ, h1⟩

theorem ordinary_of_sector (hp : p.sector K) : ordinary p.q := by
  obtain ⟨hK, hpq, hg, hr⟩ := hp
  refine ⟨hg.1, ?_⟩
  rw [hpq]; unfold dual; rw [div_le_iff₀ (by linarith)]; linarith

theorem Stage.strict (h : Stage p S j θ) (hp : p.sector K) {a : CircleWord} (hS : shape a = S) (ho : a.ordered) :
    Strict p.q j a :=
  h.shp.strict hS ho (fun _ ht => (scaled_close hp ht (unit_mem h.ang)).1.le)
    (fun _ ht => (scaled_close hp ht (unit_mem h.ang)).2) hp.2.2.1.1

theorem Stage.strength (h : Stage p S j θ) {a : CircleWord} (hS : shape a = S) : a.strength p.q = p.a := by
  have h1 := N21_2Fin.seed_a p 0 0
  have h2 : (CircleWord.reciprocal 0 0 p.ρ).total = p.ρ := by
    show ∑ i : Fin 1, _ = _
    simp [CircleWord.ρ, CircleWord.reciprocal]
  unfold CircleWord.strength at h1 ⊢
  rw [h2] at h1
  rw [h.shp.total hS, h1]

/-- The radial law of a stage. -/
abbrev rlaw (p : Seed) (a : CircleWord) : Measure Radial := radial p.q (p.b / Real.sqrt p.q) a

theorem Stage.ae_from (h : Stage p S j θ) (hp : p.sector K) {a : CircleWord} (hS : shape a = S) (ho : a.ordered) :
    ∀ᵐ d ∂rlaw p a, From S j a d := by
  have h1 := h.strict hp hS ho
  filter_upwards [ae_regEv (ordinary_of_sector hp) h1 hS (h.shp.offset hS h1.lt) (p.b / Real.sqrt p.q)] with d hd
  exact ⟨reg_of_mem hd.1, hd.2⟩

/-! ### The kernel of the disk -/

/-- The coupled law of the path and the field. -/
abbrev dlaw (p : Seed) (a : CircleWord) : Measure DiskPair := diskK p.q p.b p.C a

theorem dlaw_coupling (hq : 0 < p.q) {a : CircleWord} (ha : a.ordered) :
    (dlaw p a).map Prod.fst = rlaw p a ∧ (dlaw p a).map Prod.snd = fieldLaw p a :=
  ((RepDisk.diskKernels_diskK hq).2 a ha).1

theorem isProb_dlaw (hq : 0 < p.q) {a : CircleWord} (ha : a.ordered) : IsProbabilityMeasure (dlaw p a) :=
  (RepDisk.diskKernels_diskK hq).1.2 a ha

theorem ae_dlaw_fst (hq : 0 < p.q) {a : CircleWord} (ha : a.ordered) {q : Radial → Prop} (h : ∀ᵐ d ∂rlaw p a, q d) :
    ∀ᵐ x ∂dlaw p a, q x.1 := by
  rw [← (dlaw_coupling hq ha).1] at h
  exact ae_of_ae_map measurable_fst.aemeasurable h

/-- A measurable property of the path which is read from the field and the field. -/
theorem ae_read {F : CircleWord → DiskField → Radial} (hF : Choice p F) (hq : 0 < p.q) {a : CircleWord} (ha : a.ordered)
    (hl : a.legal) {q : Radial × DiskField → Prop} (h : ∀ᵐ x ∂dlaw p a, q x) :
    ∀ᵐ b ∂fieldLaw p a, q (F a b, b) := by
  have := isProb_dlaw (p := p) hq ha
  set N := toMeasurable (dlaw p a) {x | ¬ q x}
  have hN : MeasurableSet N := measurableSet_toMeasurable _ _
  have h0 : ∀ᵐ x ∂dlaw p a, x ∉ N := by
    rw [ae_iff]; simp only [not_not]
    show (dlaw p a) N = 0
    rw [measure_toMeasurable]; exact ae_iff.1 h
  have hm : Measurable fun b => (F a b, b) := (hF.ver a hl).1.prodMk measurable_id
  have h1 : ∀ᵐ b ∂fieldLaw p a, b ∈ {b | (F a b, b) ∉ N} := by
    rw [← (dlaw_coupling hq ha).2]
    refine (ae_map_iff measurable_snd.aemeasurable (hm hN.compl)).2 ?_
    filter_upwards [h0, (hF.ver a hl).2] with x hx h2
    show (F a x.2, x.2) ∉ N
    rw [h2]; exact hx
  filter_upwards [h1] with b hb
  by_contra hn
  exact hb (subset_toMeasurable _ _ hn)

/-! ### The change of the angle as a map of pairs -/

variable (F : CircleWord → DiskField → Radial) (h : Instructions × Crd → ℝ) (E : Set (Instructions × Crd))

/-- The path of a pair. -/
def pth (x : St × DiskField) : Radial := radC (F x.1.2.2.2.2 x.2)

/-- The time to the next change. -/
def tim (j n : ℕ) (x : St × DiskField) : ℝ≥0 := stopT h E j n x.1 (pth F x)

def nxS (S : List (ℝ × ℤ)) (j n : ℕ) (p : Seed) (θ θ' : ℝ) (x : St × DiskField) : St :=
  nxt S j (dlt p θ θ') θ x.1 (pth F x) (tim F h E j n x)

def nxB (j n : ℕ) (p : Seed) (θ θ' : ℝ) (x : St × DiskField) : DiskField :=
  shift ((pth F x).rechart p.a p.σ p.b (tim F h E j n x) x.2) ((θ' - θ) * p.σ)

variable {F h E}

theorem measurable_shiftD (c : ℝ) : Measurable fun g : DiskField => shift g c := N25_2.measurable_add_fld _

theorem measurable_rawF (hF : Choice p F) : Measurable fun x : St × DiskField => F x.1.2.2.2.2 x.2 :=
  hF.meas.comp (measurable_fst.snd.snd.snd.snd.prodMk measurable_snd)

theorem measurable_tim {T : PlaneStop} (hF : Choice p F) (hR : Reads T h E) (n : ℕ) : Measurable (tim F h E j n) :=
  measurable_stopT (Y := Prod.fst) (D := fun x : St × DiskField => F x.1.2.2.2.2 x.2) hR n measurable_fst
    (measurable_rawF hF)

theorem measurable_nxS {T : PlaneStop} (hF : Choice p F) (hR : Reads T h E) (n : ℕ) (θ θ' : ℝ) :
    Measurable (nxS F h E S j n p θ θ') :=
  measurable_nxt (y := Prod.fst) (d := fun x : St × DiskField => F x.1.2.2.2.2 x.2) (v := tim F h E j n)
    j S (dlt p θ θ') θ measurable_fst (measurable_rawF hF) (measurable_tim hF hR n)

theorem measurable_triple {T : PlaneStop} (hF : Choice p F) (hR : Reads T h E) (n : ℕ) :
    Measurable fun x : St × DiskField => (x.2, tim F h E j n x, F x.1.2.2.2.2 x.2) :=
  measurable_snd.prodMk ((measurable_tim hF hR n).prodMk (measurable_rawF hF))

theorem measurable_reB {T : PlaneStop} (hF : Choice p F) (hR : Reads T h E) (n : ℕ) :
    Measurable fun x : St × DiskField => (radC (F x.1.2.2.2.2 x.2)).rechart p.a p.σ p.b (tim F h E j n x) x.2 := by
  have h2 := N21_2Fin.measurable_rechart p.a p.σ p.b
  have h1 := measurable_triple (j := j) hF hR n
  exact Measurable.comp (g := fun y : DiskField × (ℝ≥0 × Radial) => (radC y.2.2).rechart p.a p.σ p.b y.2.1 y.1)
    (f := fun x : St × DiskField => (x.2, tim F h E j n x, F x.1.2.2.2.2 x.2)) h2 h1

theorem nxB_comp (n : ℕ) (θ θ' : ℝ) : nxB F h E j n p θ θ' =
    (fun g : DiskField => shift g ((θ' - θ) * p.σ)) ∘ fun x : St × DiskField =>
      (radC (F x.1.2.2.2.2 x.2)).rechart p.a p.σ p.b (tim F h E j n x) x.2 := by
  funext x
  unfold nxB pth
  simp only [Function.comp_apply]

theorem measurable_nxB {T : PlaneStop} (hF : Choice p F) (hR : Reads T h E) (n : ℕ) (θ θ' : ℝ) :
    Measurable (nxB F h E j n p θ θ') := by
  rw [nxB_comp]
  have h2 := measurable_reB (j := j) hF hR n
  have h1 := measurable_shiftD ((θ' - θ) * p.σ)
  exact h1.comp h2

theorem measurable_nx {T : PlaneStop} (hF : Choice p F) (hR : Reads T h E) (n : ℕ) (θ θ' : ℝ) :
    Measurable fun x => (nxS F h E S j n p θ θ' x, nxB F h E j n p θ θ' x) :=
  (measurable_nxS hF hR n θ θ').prodMk (measurable_nxB hF hR n θ θ')

/-- The next state from the record at the time of the change. -/
def nxR (δ θ : ℝ) (j : ℕ) (y : St) (z : ℝ≥0 × PastR × CircleWord) : St :=
  (fun r => if r < y.2.2.1 then y.1 r else -z.2.1.1 (r - y.2.2.1).toNNReal,
    fun r => if r < y.2.2.1 then y.2.1 r else z.2.1.1 (r - y.2.2.1).toNNReal - z.2.1.2.1 j (r - y.2.2.1).toNNReal,
    y.2.2.1 + z.1, y.2.2.2.1 ++ [(θ, y.2.2.1 + z.1)], z.2.2.turn δ)

theorem measurable_nxR (δ θ : ℝ) (j : ℕ) (y : St) : Measurable (nxR δ θ j y) := by
  have hs : Measurable fun z : ℝ≥0 × PastR × CircleWord => y.2.2.1 + (z.1 : ℝ) :=
    measurable_fst.coe_nnreal_real.const_add _
  refine Measurable.prodMk (Measurable.of_eval fun t => ?_) (Measurable.prodMk (Measurable.of_eval fun t => ?_)
    (hs.prodMk (Measurable.prodMk ?_ (measurable_turnW measurable_snd.snd δ))))
  · by_cases ht : t < y.2.2.1
    · simp only [ht, ite_true]; exact measurable_const
    · simp only [ht, ite_false]; exact ((measurable_pi_apply _).comp measurable_snd.fst.fst).neg
  · by_cases ht : t < y.2.2.1
    · simp only [ht, ite_true]; exact measurable_const
    · simp only [ht, ite_false]
      exact ((measurable_pi_apply _).comp measurable_snd.fst.fst).sub
        ((measurable_pi_apply _).comp ((measurable_pi_apply j).comp measurable_snd.fst.snd.fst))
  · exact N42_1Fin.measurable_append measurable_const
      (N42_1Fin.measurable_cons (measurable_const.prodMk hs) measurable_const)

theorem nxR_record {a : CircleWord} (hS : shape a = S) (δ θ : ℝ) (y : St) (d : Radial) (v : ℝ≥0) :
    nxR δ θ j y (d.record a v) = nxt S j δ θ y d v := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl (Prod.ext rfl ?_)))
  · funext r
    show (if r < y.2.2.1 then y.1 r else -d.W (min v _)) = if r < y.2.2.1 then y.1 r else -d.W (min _ v)
    rw [min_comm]
  · funext r
    show (if r < y.2.2.1 then y.2.1 r else d.W (min v _) - d.V j (min v _)) =
      if r < y.2.2.1 then y.2.1 r else d.W (min _ v) - d.V j (min _ v)
    rw [min_comm]
  · show (d.atCut a v).turn δ = (wd S (d.W v) fun i => d.V i v).turn δ
    rw [atCut_eq_wd hS]

/-! ### Null sets -/

/-- The set `N` is null at every good state. -/
def Nul (p : Seed) (S : List (ℝ × ℤ)) (j : ℕ) (N : Set (St × DiskField)) : Prop :=
  MeasurableSet N ∧ ∀ y, GoodSt S j y → ∀ᵐ b ∂fieldLaw p y.2.2.2.2, (y, b) ∉ N

/-- **A null set after the change is null before the change.** -/
theorem step_null {T : PlaneStop} (hT : T.valid) (hR : Reads T h E) (hF : Choice p F) (hp : p.sector K)
    (hs : Stage p S j θ) (θ' : ℝ) (n : ℕ) {N : Set (St × DiskField)}
    (hN : Nul p (turnS S (dlt p θ θ')) (j + 1) N) :
    Nul p S j ((fun x => (nxS F h E S j n p θ θ' x, nxB F h E j n p θ θ' x)) ⁻¹' N) := by
  refine ⟨measurable_nx hF hR n θ θ' hN.1, fun y ⟨e, hy⟩ => ?_⟩
  have hq : 0 < p.q := hp.2.2.1.1
  set a := y.2.2.2.2 with ha
  have ho : a.ordered := hy.ord
  have hj := hs.shp.lt
  have hst := hs.strict hp hy.shp ho
  have hfr := hs.ae_from hp hy.shp ho
  have hfr' := ae_dlaw_fst hq ho hfr
  have := isProb_dlaw (p := p) hq ho
  have hτ : RecordStop (rlaw p a) Radial.past (stopT h E j n y) := stopT_stop hT hR hy hj n hfr
  obtain ⟨-, -, M, -, hM⟩ := (RepDisk.diskKernels_diskK (b := p.b) (C := p.C) hq).2 a ho
  have hG := (hM _ hτ).2.2
  have hu : (dlaw p a).restrict {x | (stopT h E j n y x.1 : ℝ≥0∞) < x.1.life} = dlaw p a := by
    rw [Measure.restrict_congr_set (t := univ) (eventuallyEqSet_univ.2 ?_), Measure.restrict_univ]
    filter_upwards [hfr'] with x hx
    show _ < x.1.life
    rw [hx.reg.life]; exact ENNReal.coe_lt_top
  rw [hu] at hG
  set H := fun x : DiskPair => x.1.record a (stopT h E j n y x.1)
  set G := fun x : DiskPair => (x.1.rest (stopT h E j n y x.1),
    x.1.rechart (a.strength p.q) (chi p.q) p.b (stopT h E j n y x.1) x.2)
  let Φ : (ℝ≥0 × PastR × CircleWord) × DiskPair → St × DiskField :=
    fun z => (nxR (dlt p θ θ') θ j y z.1, shift z.2.2 ((θ' - θ) * p.σ))
  have hΦ : Measurable Φ := ((measurable_nxR _ _ _ _).comp measurable_fst).prodMk
    ((measurable_shiftD _).comp measurable_snd.snd)
  have h1 : ∀ᵐ x ∂dlaw p a, (H x, G x) ∈ Φ ⁻¹' Nᶜ := by
    refine N8_1Fin.ae_of_given hG (hΦ hN.1.compl) ?_
    filter_upwards [hfr'] with x hx
    set v := stopT h E j n y x.1
    have hn := hy.next hj hx (dlt p θ θ') θ v
    have ho' : (x.1.atCut a v).ordered := by rw [ha, atCut_eq_wd hy.shp]; exact hx.reg.ord v
    have h2 := hN.2 _ ⟨_, hn⟩
    have h3 : (nxt S j (dlt p θ θ') θ y x.1 v).2.2.2.2 = (x.1.atCut a v).turn (dlt p θ θ') := by
      rw [ha, atCut_eq_wd hy.shp]; rfl
    rw [h3] at h2
    unfold dlt at h2
    rw [fieldLaw_turn hq, ← (dlaw_coupling hq ho').2] at h2
    have h4 := ae_of_ae_map measurable_snd.aemeasurable (ae_of_ae_map (measurable_shiftD _).aemeasurable h2)
    filter_upwards [h4] with g hg
    show (nxR (dlt p θ θ') θ j y (x.1.record a v), _) ∉ N
    rw [nxR_record hy.shp]
    exact hg
  have h5 := ae_read hF hq ho hst.legal (h1.and hfr')
  filter_upwards [h5] with b hb
  obtain ⟨h6, h7⟩ := hb
  have h8 : pth F (y, b) = F a b := radC_of_mem h7.reg.cont
  show (nxS F h E S j n p θ θ' (y, b), nxB F h E j n p θ θ' (y, b)) ∉ N
  unfold nxS nxB tim
  rw [h8]
  have h9 : (nxR (dlt p θ θ') θ j y ((F a b).record a (stopT h E j n y (F a b))),
      shift ((F a b).rechart (a.strength p.q) (chi p.q) p.b (stopT h E j n y (F a b)) b) ((θ' - θ) * p.σ)) ∉ N := h6
  rw [nxR_record hy.shp, hs.strength hy.shp] at h9
  exact h9

end IGBlueprint.Lib.N40_2Rep
