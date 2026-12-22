import IGBlueprint.Lib.N40_2RepTrk
import IGBlueprint.Lib.N21_1Sealed

/-!
# Node 40.3: a state of a held ray, seen a fixed time after its last change

`ctS`, `ctD`: the state and the disk pair at the time `v` after a state, when the angle does not change. `cut_null`: a set
of triples (state, disk pair) which is null at every good state has a null preimage under this move; this is the Markov
property of the radial kernel at a fixed time. `Held.cut`: the later state is a state of the continued ray. `read_null`:
from triples to pairs of a state and a field.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_3Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N40_2Cor IGBlueprint.Lib.N40_2Rep IGBlueprint.Lib.N23_1Fin
open IGBlueprint.Lib.N21_2Fin (radC radC_of_mem measurable_radC)

variable {S : List (ℝ × ℤ)} {j : ℕ} {y : St} {e : PlaneRay} {d : Radial} {p : Seed} {K θ : ℝ}

/-- The state at the time `v` after the state `y` along `d`, with the same angle. -/
def ctS (S : List (ℝ × ℤ)) (j : ℕ) (v : ℝ≥0) (y : St) (d : Radial) : St :=
  (froU y d v, froX j y d v, y.2.2.1 + v, y.2.2.2.1, wd S (d.W v) fun i => d.V i v)

/-- The disk pair at the time `v`. -/
def ctD (p : Seed) (v : ℝ≥0) (x : DiskPair) : DiskPair := ((radC x.1).rest v, (radC x.1).rechart p.a p.σ p.b v x.2)

theorem measurable_ctS_of {Ω : Type} [MeasurableSpace Ω] {Y : Ω → St} {R : Ω → Radial} {v : Ω → ℝ≥0} (hy : Measurable Y)
    (hd : Measurable R) (hv : Measurable v) : Measurable fun x => ctS S j (v x) (Y x) (radC (R x)) := by
  have h1 : Measurable fun x => froU (Y x) (radC (R x)) (v x) := measurable_froU hy hd hv
  have h2 : Measurable fun x => froX j (Y x) (radC (R x)) (v x) := measurable_froX j hy hd hv
  have hs : Measurable fun x => (Y x).2.2.1 + ((v x : ℝ≥0) : ℝ) := hy.snd.snd.fst.add hv.coe_nnreal_real
  have h3 : Measurable fun x => (Y x).2.2.2.1 := hy.snd.snd.snd.fst
  have h4 : Measurable fun x => wd S ((radC (R x)).W (v x)) fun i => (radC (R x)).V i (v x) :=
    measurable_wdS S (measurable_atRW hd hv) fun i => measurable_atRV hd hv i
  have h5 : Measurable fun x => ((Y x).2.2.2.1, wd S ((radC (R x)).W (v x)) fun i => (radC (R x)).V i (v x)) :=
    Measurable.prodMk h3 h4
  exact Measurable.prodMk h1 (Measurable.prodMk h2 (Measurable.prodMk hs h5))

theorem measurable_ctS {v : St → ℝ≥0} (hv : Measurable v) :
    Measurable fun x : St × DiskPair => ctS S j (v x.1) x.1 (radC x.2.1) :=
  measurable_ctS_of (Y := Prod.fst) (R := fun x : St × DiskPair => x.2.1) (v := fun x => v x.1) measurable_fst
    measurable_snd.fst (hv.comp measurable_fst)

theorem measurable_ctD {v : St → ℝ≥0} (hv : Measurable v) : Measurable fun x : St × DiskPair => ctD p (v x.1) x.2 := by
  have h0 : Measurable fun x : St × DiskPair => v x.1 := hv.comp measurable_fst
  have h4 : Measurable fun x : St × DiskPair => (v x.1, x.2.1) := h0.prodMk measurable_snd.fst
  have h1 : Measurable fun x : St × DiskPair => (x.2.2, (v x.1, x.2.1)) := measurable_snd.snd.prodMk h4
  have h2 := N21_2Fin.measurable_rechart p.a p.σ p.b
  have h3 : Measurable fun x : St × DiskPair => (radC x.2.1).rechart p.a p.σ p.b (v x.1) x.2.2 :=
    Measurable.comp (g := fun y : DiskField × (ℝ≥0 × Radial) => (radC y.2.2).rechart p.a p.σ p.b y.2.1 y.1)
      (f := fun x : St × DiskPair => (x.2.2, (v x.1, x.2.1))) h2 h1
  have h5 : Measurable fun x : St × DiskPair => (radC x.2.1).rest (v x.1) :=
    Measurable.comp (g := fun x : ℝ≥0 × Radial => (radC x.2).rest x.1) (f := fun x : St × DiskPair => (v x.1, x.2.1))
      N21_2Fin.measurable_radC_rest h4
  exact Measurable.prodMk h5 h3

/-- The later state from the record at the time `v`. -/
def ctR (j : ℕ) (y : St) (z : ℝ≥0 × PastR × CircleWord) : St :=
  (fun r => if r < y.2.2.1 then y.1 r else -z.2.1.1 (r - y.2.2.1).toNNReal,
    fun r => if r < y.2.2.1 then y.2.1 r else z.2.1.1 (r - y.2.2.1).toNNReal - z.2.1.2.1 j (r - y.2.2.1).toNNReal,
    y.2.2.1 + z.1, y.2.2.2.1, z.2.2)

theorem measurable_ctR (j : ℕ) (y : St) : Measurable (ctR j y) := by
  have hs : Measurable fun z : ℝ≥0 × PastR × CircleWord => y.2.2.1 + (z.1 : ℝ) :=
    measurable_fst.coe_nnreal_real.const_add _
  refine Measurable.prodMk (Measurable.of_eval fun t => ?_) (Measurable.prodMk (Measurable.of_eval fun t => ?_)
    (hs.prodMk (measurable_const.prodMk measurable_snd.snd)))
  · by_cases ht : t < y.2.2.1
    · simp only [ht, ite_true]; exact measurable_const
    · simp only [ht, ite_false]; exact ((measurable_pi_apply _).comp measurable_snd.fst.fst).neg
  · by_cases ht : t < y.2.2.1
    · simp only [ht, ite_true]; exact measurable_const
    · simp only [ht, ite_false]
      exact ((measurable_pi_apply _).comp measurable_snd.fst.fst).sub
        ((measurable_pi_apply _).comp ((measurable_pi_apply j).comp measurable_snd.fst.snd.fst))

theorem ctR_record {a : CircleWord} (hS : shape a = S) (y : St) (d : Radial) (v : ℝ≥0) :
    ctR j y (d.record a v) = ctS S j v y d := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl (Prod.ext rfl ?_)))
  · funext r
    show (if r < y.2.2.1 then y.1 r else -d.W (min v _)) = if r < y.2.2.1 then y.1 r else -d.W (min _ v)
    rw [min_comm]
  · funext r
    show (if r < y.2.2.1 then y.2.1 r else d.W (min v _) - d.V j (min v _)) =
      if r < y.2.2.1 then y.2.1 r else d.W (min _ v) - d.V j (min _ v)
    rw [min_comm]
  · show d.atCut a v = _
    rw [atCut_eq_wd hS]; rfl

/-- **The later state is a state of the continued ray.** -/
theorem Held.cut (h : Held S j y e) (hj : j < S.length) (hd : From S j y.2.2.2.2 d) (v : ℝ≥0) :
    Held S j (ctS S j v y d) (glued j e y.2.2.1 d) := by
  have hc : (wd S (d.W v) fun i => d.V i v) = d.atCut y.2.2.2.2 v := (atCut_eq_wd h.shp v).symm
  have h1 := h.next hj hd 0 0 v
  refine ⟨h1.gen, h1.nice, h1.U, h1.X, h1.w, fun x hx => ?_, ?_, shape_wd _ _⟩
  · have hx' : (d.atCut y.2.2.2.2 v).data[j]? = some x := by rw [← hc]; exact hx
    rw [getElem_atCut d _ v (h.lt hj)] at hx'
    rw [← Option.some.inj hx']
    show d.V j v = -(glued j e y.2.2.1 d).U (y.2.2.1 + v) - (glued j e y.2.2.1 d).X (y.2.2.1 + v)
    unfold glued; rw [cont_U_add, cont_X_add]; ring
  · show (wd S (d.W v) fun i => d.V i v).ordered
    exact hd.reg.ord v

/-- The set `M` of triples is null at every good state. -/
def Nul3 (p : Seed) (S : List (ℝ × ℤ)) (j : ℕ) (M : Set (St × DiskPair)) : Prop :=
  MeasurableSet M ∧ ∀ y, GoodSt S j y → ∀ᵐ x ∂dlaw p y.2.2.2.2, (y, x) ∉ M

/-- **A null set at the later time is null before it.** -/
theorem cut_null (hp : p.sector K) (hs : N40_2Rep.Stage p S j θ) {v : St → ℝ≥0} (hv : Measurable v)
    {M : Set (St × DiskPair)} (hM : Nul3 p S j M) :
    Nul3 p S j ((fun x : St × DiskPair => (ctS S j (v x.1) x.1 (radC x.2.1), ctD p (v x.1) x.2)) ⁻¹' M) := by
  refine ⟨((measurable_ctS hv).prodMk (measurable_ctD hv)) hM.1, fun y ⟨e, hy⟩ => ?_⟩
  generalize hvy : v y = v₀
  have hq : 0 < p.q := hp.2.2.1.1
  set a := y.2.2.2.2 with ha
  have ho : a.ordered := hy.ord
  have hj := hs.shp.lt
  have hfr' := ae_dlaw_fst hq ho (hs.ae_from hp hy.shp ho)
  have := isProb_dlaw (p := p) hq ho
  obtain ⟨-, -, W, -, hW⟩ := (RepDisk.diskKernels_diskK (b := p.b) (C := p.C) hq).2 a ho
  have hG := (hW (fun _ => v₀) (N21_1Sealed.recordStop_const _ v₀)).2.2
  have hu : (dlaw p a).restrict {x | (v₀ : ℝ≥0∞) < x.1.life} = dlaw p a := by
    rw [Measure.restrict_congr_set (t := univ) (eventuallyEqSet_univ.2 ?_), Measure.restrict_univ]
    filter_upwards [hfr'] with x hx
    show _ < x.1.life
    rw [hx.reg.life]; exact ENNReal.coe_lt_top
  rw [hu] at hG
  let Φ : (ℝ≥0 × PastR × CircleWord) × DiskPair → St × DiskPair := fun z => (ctR j y z.1, z.2)
  have hΦ : Measurable Φ := ((measurable_ctR _ _).comp measurable_fst).prodMk measurable_snd
  have h1 := N8_1Fin.ae_of_given hG (hΦ hM.1.compl) (by
    filter_upwards [hfr'] with x hx
    have h2 := hM.2 _ ⟨_, Held.cut hy hj hx v₀⟩
    have h3 : (ctS S j v₀ y x.1).2.2.2.2 = x.1.atCut a v₀ := by rw [ha, atCut_eq_wd hy.shp]; rfl
    rw [h3] at h2
    filter_upwards [h2] with g hg
    show (ctR j y (x.1.record a v₀), _) ∉ M
    rw [ctR_record hy.shp]
    exact hg)
  filter_upwards [h1, hfr'] with x h4 h5
  have h6 : radC x.1 = x.1 := radC_of_mem h5.reg.cont
  have h7 : (ctR j y (x.1.record a v₀), (x.1.rest v₀, x.1.rechart (a.strength p.q) (chi p.q) p.b v₀ x.2)) ∉ M := h4
  rw [ctR_record hy.shp, hs.strength hy.shp] at h7
  show (ctS S j (v y) y (radC x.1), ctD p (v y) x) ∉ M
  rw [hvy]
  unfold ctD
  rw [h6]
  exact h7

/-- **From triples to pairs of a state and a field.** -/
theorem read_null {F : CircleWord → DiskField → Radial} (hF : Choice p F) (hp : p.sector K) (hs : N40_2Rep.Stage p S j θ)
    {M : Set (St × DiskPair)} (hM : Nul3 p S j M) :
    Nul p S j ((fun x : St × DiskField => (x.1, (rd F x, x.2))) ⁻¹' M) := by
  refine ⟨(measurable_fst.prodMk ((measurable_rawF hF).prodMk measurable_snd)) hM.1, fun y ⟨e, hy⟩ => ?_⟩
  exact ae_read hF hp.2.2.1.1 hy.ord (hs.strict hp hy.shp hy.ord).legal (hM.2 y ⟨e, hy⟩)

end IGBlueprint.Lib.N40_3Fin
