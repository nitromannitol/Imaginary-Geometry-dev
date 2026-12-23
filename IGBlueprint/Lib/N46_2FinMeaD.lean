import IGBlueprint.Lib.N46_2FinMeaC
import IGBlueprint.Lib.N5_3FinObs
import IGBlueprint.Lib.N21_2FinPull
import IGBlueprint.Lib.N4_5I
import IGBlueprint.Lib.N27_4FinEarly

/-!
# Node 46.2: the bank marks are measurable

`measurable_ready`: the conditions of a bank mark are Borel. `obsMap`, `obsDer`, `obsArg`: the slit map, its derivative
and the argument, read pointwise from the Borel chart. `measurable_bankMark`: the mark, jointly in field and curve.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric

namespace IGBlueprint.Lib.N46_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N3_2 (BankMap BankDomain fillChart fill_at all_open)
open IGBlueprint.Lib.N5_3Fin (clampPt continuous_clampPt clampPt_eq seg argSum argSum_eq measurable_argSum)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

local instance : CompactSpace BankDomain := isCompact_iff_compactSpace.mp isClosed_closure.isCompact

theorem compact_hd (r : ℝ) : IsCompact (closure (halfDisk r)) :=
  (isBounded_ball.subset inter_subset_right).isCompact_closure

/-- The point of the chart over `z`. -/
def obsPt (x : ℚ) (F : BankMap) (z : ℂ) : Sph := F (clampPt (z + (x : ℝ)))

theorem continuous_obsPt (x : ℚ) : Continuous fun q : BankMap × ℂ => obsPt x q.1 q.2 :=
  continuous_fst.eval (continuous_clampPt.comp (continuous_snd.add continuous_const))

theorem obsPt_eq (x : ℚ) (F : BankMap) {z : ℂ} (hz : 0 ≤ z.im) : obsPt x F z = fillChart F (pt (z + (x : ℝ))) := by
  have h : 0 ≤ (z + ((x : ℝ) : ℂ)).im := by simpa using hz
  rw [obsPt, fill_at F (pt_mem_closure h)]
  congr 1
  exact Subtype.ext (clampPt_eq h)

/-- The conditions on the Borel chart. -/
def Fine (x r : ℚ) (F : BankMap) : Prop :=
  (∀ y : closure (halfDisk r), obsPt x F y ≠ pt 0) ∧
  ∀ y : {q : closure (halfDisk r) × closure (halfDisk r) | q.1 ≠ q.2},
    (obsPt x F y.1.1 ≠ pt 0 ∧ obsPt x F y.1.2 ≠ pt 0) ∧
      Complex.exp (kap (obsPt x F y.1.1)) ≠ Complex.exp (kap (obsPt x F y.1.2))

theorem measurable_fine (x r : ℚ) : MeasurableSet {F : BankMap | Fine x r F} := by
  have : CompactSpace (closure (halfDisk r)) := isCompact_iff_compactSpace.1 (compact_hd r)
  have hO : IsOpen {q : closure (halfDisk r) × closure (halfDisk r) | q.1 ≠ q.2} := isOpen_ne_fun continuous_fst continuous_snd
  have : LocallyCompactSpace {q : closure (halfDisk (r : ℝ)) × closure (halfDisk (r : ℝ)) | q.1 ≠ q.2} := hO.locallyCompactSpace
  refine MeasurableSet.inter (all_open ?_) (all_open ?_)
  · exact isOpen_ne_fun ((continuous_obsPt x).comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
      continuous_const
  · have h1 : Continuous fun z : BankMap × {q : closure (halfDisk (r : ℝ)) × closure (halfDisk (r : ℝ)) | q.1 ≠ q.2} =>
        obsPt x z.1 z.2.1.1 := (continuous_obsPt x).comp (continuous_fst.prodMk
          (continuous_subtype_val.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))))
    have h2 : Continuous fun z : BankMap × {q : closure (halfDisk (r : ℝ)) × closure (halfDisk (r : ℝ)) | q.1 ≠ q.2} =>
        obsPt x z.1 z.2.1.2 := (continuous_obsPt x).comp (continuous_fst.prodMk
          (continuous_subtype_val.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))))
    refine isOpen_iff_mem_nhds.2 fun z hz => ?_
    have e1 : ContinuousAt (fun z : BankMap × {q : closure (halfDisk (r : ℝ)) × closure (halfDisk (r : ℝ)) | q.1 ≠ q.2} =>
        Complex.exp (kap (obsPt x z.1 z.2.1.1))) z :=
      (show ContinuousAt (fun w => Complex.exp (kap w)) _ from
        Complex.continuous_exp.continuousAt.comp (kap_cont hz.1.1)).comp_of_eq h1.continuousAt rfl
    have e2 : ContinuousAt (fun z : BankMap × {q : closure (halfDisk (r : ℝ)) × closure (halfDisk (r : ℝ)) | q.1 ≠ q.2} =>
        Complex.exp (kap (obsPt x z.1 z.2.1.2))) z :=
      (show ContinuousAt (fun w => Complex.exp (kap w)) _ from
        Complex.continuous_exp.continuousAt.comp (kap_cont hz.1.2)).comp_of_eq h2.continuousAt rfl
    exact ((h1.continuousAt.eventually_ne hz.1.1).and (h2.continuousAt.eventually_ne hz.1.2)).and
      (((e1.prodMk e2).eventually (isOpen_ne_fun continuous_fst continuous_snd |>.mem_nhds hz.2)))

/-- The slit map read from the Borel chart. -/
def obsMap (x : ℚ) (c : Curve) (z : ℂ) : ℂ := value c.start + kap (obsPt x (boxOf c) z)

theorem obsMap_eq {c : Curve} (hs : c.Simple) (hp : pole ∉ c.trace) (x : ℚ) {z : ℂ} (hz : 0 ≤ z.im)
    (hf : c.slitChart (pt (z + (x : ℝ))) ≠ pole) : slitMap c x z = obsMap x c z := by
  have h : 0 ≤ (z + ((x : ℝ) : ℂ)).im := by simpa using hz
  rw [obsMap, obsPt_eq x _ hz]
  exact slit_val hs hp (pt_mem_closure h) hf

theorem ready_iff (c : Curve) (x r : ℚ) :
    Ready c x r ↔ (c.Simple ∧ pole ∉ c.trace) ∧ (0 < r ∧ r < |x|) ∧ Fine x r (boxOf c) := by
  have hpole : ∀ (hs : c.Simple) (hp : pole ∉ c.trace), ∀ z ∈ closure (halfDisk (r : ℝ)),
      (c.slitChart (pt (z + (x : ℝ))) = pole ↔ obsPt x (boxOf c) z = pt 0) := fun hs hp z hz => by
    have h : 0 ≤ (z + ((x : ℝ) : ℂ)).im := by simpa using im_nonneg hz
    rw [obsPt_eq x _ (im_nonneg hz)]; exact slit_pole hs hp (pt_mem_closure h)
  constructor
  · intro h
    have hf : ∀ z ∈ closure (halfDisk (r : ℝ)), obsPt x (boxOf c) z ≠ pt 0 := fun z hz h0 =>
      h.fin z hz ((hpole h.simple h.off z hz).2 h0)
    refine ⟨⟨h.simple, h.off⟩, ⟨h.pos, h.lt⟩, fun y => hf _ y.2, fun y => ⟨⟨hf _ y.1.1.2, hf _ y.1.2.2⟩, fun he => ?_⟩⟩
    refine y.2 (Subtype.ext (h.inj y.1.1.2 y.1.2.2 ?_))
    show Complex.exp (slitMap c x _) = Complex.exp (slitMap c x _)
    rw [obsMap_eq h.simple h.off x (im_nonneg y.1.1.2) (h.fin _ y.1.1.2),
      obsMap_eq h.simple h.off x (im_nonneg y.1.2.2) (h.fin _ y.1.2.2), obsMap, obsMap, Complex.exp_add, Complex.exp_add, he]
  · rintro ⟨⟨hs, hp⟩, ⟨h0, h1⟩, hf, hi⟩
    have hf' : ∀ z ∈ closure (halfDisk (r : ℝ)), c.slitChart (pt (z + (x : ℝ))) ≠ pole := fun z hz h =>
      hf ⟨z, hz⟩ ((hpole hs hp z hz).1 h)
    refine ⟨hs, hp, h0, h1, hf', fun a ha b hb hab => by_contra fun hne => ?_⟩
    refine (hi ⟨(⟨a, ha⟩, ⟨b, hb⟩), fun h => hne (congrArg Subtype.val h)⟩).2 ?_
    have h2 : Complex.exp (slitMap c x a) = Complex.exp (slitMap c x b) := hab
    rw [obsMap_eq hs hp x (im_nonneg ha) (hf' _ ha), obsMap_eq hs hp x (im_nonneg hb) (hf' _ hb), obsMap, obsMap,
      Complex.exp_add, Complex.exp_add] at h2
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) h2

theorem measurable_ready (x r : ℚ) : MeasurableSet {c : Curve | Ready c x r} := by
  have e : {c : Curve | Ready c x r} = ({c | c.Simple} ∩ {c | pole ∈ c.trace}ᶜ) ∩
      ({c | 0 < r ∧ r < |x|} ∩ boxOf ⁻¹' {F | Fine x r F}) := by
    ext c; exact ready_iff c x r
  rw [e]
  refine (N4_5I.measurableSet_simple.inter ?_).inter ((MeasurableSet.const _).inter (measurable_box (measurable_fine x r)))
  exact ((measurable_const.prodMk measurable_id : Measurable fun c : Curve => ((pole : Sph), c))
    N27_4Fin.measurableSet_mem_trace).compl

theorem measurable_kap : Measurable kap := N1_1.measurable_value.inv

theorem measurable_obsMap (x : ℚ) : Measurable fun q : Curve × ℂ => obsMap x q.1 q.2 := by
  refine (measurable_start.comp measurable_fst).add (measurable_kap.comp ?_)
  exact (continuous_obsPt x).measurable.comp ((measurable_box.comp measurable_fst).prodMk measurable_snd)

/-- The derivative, read along `1/n`. -/
def obsDer (x : ℚ) (c : Curve) (z : ℂ) : ℂ :=
  limUnder atTop fun n : ℕ => ((n:ℂ) + 1) * (obsMap x c (z + 1 / ((n:ℂ) + 1)) - obsMap x c z)

theorem measurable_obsDer (x : ℚ) : Measurable fun q : Curve × ℂ => obsDer x q.1 q.2 := by
  refine (StronglyMeasurable.limUnder (f := fun (n : ℕ) (q : Curve × ℂ) =>
    ((n:ℂ) + 1) * (obsMap x q.1 (q.2 + 1 / ((n:ℂ) + 1)) - obsMap x q.1 q.2)) fun n => ?_).measurable
  refine Measurable.stronglyMeasurable (measurable_const.mul (Measurable.sub ?_ (measurable_obsMap x)))
  exact (measurable_obsMap x).comp (measurable_fst.prodMk (measurable_snd.add_const _))

variable {c : Curve} {x r : ℚ}

theorem Ready.obs (h : Ready c x r) {z : ℂ} (hz : z ∈ closure (halfDisk r)) : slitMap c x z = obsMap x c z :=
  obsMap_eq h.simple h.off x (im_nonneg hz) (h.fin _ hz)

theorem Ready.obsDer (h : Ready c x r) {z : ℂ} (hz : z ∈ halfDisk r) : obsDer x c z = deriv (slitMap c x) z := by
  have hd := (h.diff.differentiableAt ((isOpen_hd r).mem_nhds hz)).hasDerivAt.tendsto_slope_zero
  have h0 : Tendsto (fun n : ℕ => 1 / ((n:ℂ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht : Tendsto (fun n : ℕ => 1 / ((n:ℂ) + 1)) atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2
    ⟨h0, Eventually.of_forall fun n => one_div_ne_zero (Nat.cast_add_one_ne_zero n)⟩
  have h1 : ∀ᶠ n : ℕ in atTop, z + 1 / ((n:ℂ) + 1) ∈ halfDisk r := by
    have : Tendsto (fun n : ℕ => z + 1 / ((n:ℂ) + 1)) atTop (𝓝 z) := by simpa using h0.const_add z
    exact this.eventually ((isOpen_hd r).mem_nhds hz)
  refine Tendsto.limUnder_eq ((hd.comp ht).congr' ?_)
  filter_upwards [h1] with n hn
  show (1 / ((n:ℂ) + 1))⁻¹ • _ = _
  rw [← h.obs (subset_closure hn), ← h.obs (subset_closure hz), smul_eq_mul]
  simp only [one_div, inv_inv]

/-- The argument of the derivative, read along the segment from the centre. -/
def obsArg (x r : ℚ) (c : Curve) (z : ℂ) : ℝ :=
  (obsDer x c (r/2*Complex.I)).arg + limUnder atTop fun n : ℕ => argSum (obsDer x c) (r/2*Complex.I) z n

theorem Ready.center' (h : Ready c x r) : (r/2*Complex.I : ℂ) ∈ halfDisk r := by simpa using h.center

theorem Ready.obsArg (h : Ready c x r) {z : ℂ} (hz : z ∈ halfDisk r) : slitLift c x r z = obsArg x r c z := by
  have h1 := argSum_eq (convex_hd r) h.lift.1.1 (g := N46_2Fin.obsDer x c)
    (fun w hw => by rw [h.obsDer hw]; exact h.lift.1.2 w hw) h.center' hz
  unfold N46_2Fin.obsArg
  rw [(tendsto_const_nhds.congr' (h1.mono fun _ e => e.symm)).limUnder_eq, h.obsDer h.center', ← h.lift.2]
  ring

theorem measurable_obsArg (x r : ℚ) (z : ℂ) : Measurable fun c : Curve => obsArg x r c z := by
  have hd := measurable_obsDer x
  refine (Complex.measurable_arg.comp (hd.comp (measurable_id.prodMk measurable_const))).add ?_
  exact (StronglyMeasurable.limUnder fun n => (measurable_argSum (g := fun c : Curve => obsDer x c) hd
    (measurable_const (a := z)) (r/2*Complex.I) n).stronglyMeasurable).measurable

theorem measurable_slitField (p : Seed) (x r : ℚ) : Measurable fun q : PlaneField × {c : Curve | Ready c x r} =>
    slitField p q.2 x r q.1 := by
  have hz : ∀ z ∈ points (hCap r), z ∈ halfDisk (r : ℝ) := fun z hz => by rwa [points_cap] at hz
  have hm : ∀ z ∈ points (hCap r), Measurable fun c : {c : Curve | Ready c x r} => slitMap c x z := fun z h => by
    have e : (fun c : {c : Curve | Ready c x r} => slitMap c x z) = fun c => obsMap x c.1 z :=
      funext fun c => c.2.obs (subset_closure (hz z h))
    rw [e]
    exact (measurable_obsMap x).comp (measurable_subtype_coe.prodMk measurable_const)
  refine N21_2Fin.measurable_pullAdd_chartFamily (U := ⊤) (V := hCap r)
    (fun c : {c : Curve | Ready c x r} => Complex.exp ∘ slitMap c.1 x)
    (fun c z => -(p.A+p.σ)*(slitMap c.1 x z).im-p.b*(slitMap c.1 x z).re-p.σ*slitLift c.1 x r z)
    (fun c => c.2.diffE) (fun c => c.2.injE) (fun _ _ _ => trivial) (fun z h => Complex.measurable_exp.comp (hm z h))
    (fun c => c.2.contg p) fun z h => ?_
  refine (((Complex.measurable_im.comp (hm z h)).const_mul _).sub ((Complex.measurable_re.comp (hm z h)).const_mul _)).sub
    (Measurable.const_mul ?_ _)
  have e : (fun c : {c : Curve | Ready c x r} => slitLift c x r z) = fun c => obsArg x r c.1 z :=
    funext fun c => c.2.obsArg (hz z h)
  rw [e]
  exact (measurable_obsArg x r z).comp measurable_subtype_coe

end IGBlueprint.Lib.N46_2Fin
