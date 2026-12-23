import IGBlueprint.Lib.N72_3FinNulCut
import IGBlueprint.Lib.N72_3FinOld
import IGBlueprint.Lib.N72_3FinRun
import IGBlueprint.Lib.N72_2FinWrd
import IGBlueprint.Lib.N61_2FinBas
import IGBlueprint.Lib.N21_1DiskFlowRead

/-!
# Node 72.3, `NullStep`: the three parts and their assembly

`bd r t y`: the boundary value of the inverse map at the turn coordinate `y`. A point of the lap on the left bank is a split point of the path
(`SplitStep`). The split points inside the disc (`InStep`) and on the circle (`RimStep`) are null, seen from the target. The split points are measurable
in the record and the point together, so the null set is measurable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair
open IGBlueprint.Lib.N23_1Fin (AllGen)
open _root_.IGBlueprint.Lib.N20_1T (tipM measurable_tipM rho rho_nonneg rho_lt_one tendsto_rho)
open InteractingSLE.Sec2.Assembly (enc)

/-- `Used72_2` holds. -/
theorem used72 : Used72_2 := fun p hp hc => (N72_2Fin.lifeStep p hp hc).mono fun _ h => ⟨h.1.life, h.1.valid, h.1.lim, h.2⟩

theorem sound' : SoundStep := soundStep_of used72

/-- The boundary value of the inverse map at the turn coordinate `y`. -/
def bd (r : Radial) (t : ℝ≥0) (y : ℝ) : ℂ := radialInv r.W t (cis (r.W t + 2 * π * y))

/-- **A point of the lap on the left bank is a split point.** -/
def SplitStep : Prop := ∀ p, Fit p → ∀ᵐ r ∂rad p, r.fullFusion (markedWord p) (T p r) → ∀ E W X R, Old r (T p r) E W X R →
  ∀ y ∈ Ioo (-1 : ℝ) 0, E (realPt y) ∈ (W .left).trace → Spl r.tip (T p r) (bd r (T p r) y)

/-- **The split points inside the disc are null.** -/
def InStep : Prop := ∀ p, Fit p → ∀ᵐ r ∂rad p, r.fullFusion (markedWord p) (T p r) →
  volume {y ∈ Icc (-1 : ℝ) 0 | Spl r.tip (T p r) (bd r (T p r) y) ∧ bd r (T p r) y ∉ circle} = 0

/-- **The split points on the circle are null.** -/
def RimStep : Prop := ∀ p, Fit p → ∀ᵐ r ∂rad p, r.fullFusion (markedWord p) (T p r) →
  volume {y ∈ Icc (-1 : ℝ) 0 | Spl r.tip (T p r) (bd r (T p r) y) ∧ bd r (T p r) y ∈ circle} = 0

/-! ### The boundary value, read from the record -/

/-- The boundary value of the inverse map, read from the path. -/
def invM (g : ℝ≥0 → ℝ) (t : ℝ≥0) (v : ℂ) : ℂ := limUnder atTop fun m : ℕ => diskInvRead (enc g, (t, (rho m : ℂ) * v))

theorem measurable_invM {X : Type*} [MeasurableSpace X] {g : X → ℝ≥0 → ℝ} (hg : Measurable g) {t : X → ℝ≥0} (ht : Measurable t) {v : X → ℂ}
    (hv : Measurable v) : Measurable fun x => invM (g x) (t x) (v x) :=
  (StronglyMeasurable.limUnder (l := atTop) (f := fun (m : ℕ) x => diskInvRead (enc (g x), (t x, (rho m : ℂ) * v x))) fun m =>
    (measurable_diskInvRead.comp ((OneStrong.measurable_enc.comp hg).prodMk (ht.prodMk (hv.const_mul _)))).stronglyMeasurable).measurable

theorem cis_cl (a : ℝ) : cis a ∈ closure D := N20_2.mem_closure_D (norm_cis a)

theorem rho_mem (m : ℕ) (a : ℝ) : (rho m : ℂ) * cis a ∈ D := by
  rw [D, Metric.mem_ball, dist_zero_right, norm_mul, norm_cis, mul_one, Complex.norm_real, Real.norm_of_nonneg (rho_nonneg m)]
  exact rho_lt_one m

theorem invM_eq {g : ℝ≥0 → ℝ} (hc : Continuous g) {t : ℝ≥0} (hi : ContinuousOn (radialInv g t) (closure D)) (a : ℝ) :
    invM g t (cis a) = radialInv g t (cis a) := by
  have h1 : ∀ m : ℕ, diskInvRead (enc g, (t, (rho m : ℂ) * cis a)) = radialInv g t ((rho m : ℂ) * cis a) := fun m => by
    unfold diskInvRead
    rw [ite_eq_left (rho_mem m a)]
    show radialInv (decodeAngle (enc g)) t _ = _
    rw [decodeAngle_enc hc]
  unfold invM
  simp only [h1]
  refine Tendsto.limUnder_eq ((hi _ (cis_cl a)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun m => subset_closure (rho_mem m a)⟩))
  have := ((Complex.continuous_ofReal.tendsto 1).comp tendsto_rho).mul_const (cis a)
  simpa using this

theorem tipM_congr {g g' : ℝ≥0 → ℝ} (hc : Continuous g) (hc' : Continuous g') {u : ℝ≥0} (h : ∀ s ≤ u, g s = g' s) : tipM u g = tipM u g' := by
  unfold tipM N20_1T.psi
  rw [N20_1T.toC_of_continuous hc, N20_1T.toC_of_continuous hc']
  congr 1
  funext m
  show radialInv g u (_ * cis (g u)) = radialInv g' u (_ * cis (g' u))
  rw [N23_1.radialInv_eq_of_prefix fun s hs => h s hs, h u le_rfl]

/-- The path in a record. -/
def pth (z : Rec) : ℝ≥0 → ℝ := z.2.1.1

theorem measurable_pth : Measurable pth := measurable_fst.comp (measurable_fst.comp measurable_snd)

/-- The angle in a record at the turn coordinate `y`. -/
def ang (z : Rec × ℝ) : ℝ := decodeAngle (enc (pth z.1)) z.1.1 + 2 * π * z.2

/-- **The null set.** -/
def nulD : Set (Rec × ℝ) :=
  ({z | Cut (fun t => tipM t (pth z.1)) z.1.1 (invM (pth z.1) z.1.1 (cis (ang z)))} ∪ {z | z.2 = -1 ∨ z.2 = 0}) ∩ {z | z.2 ∈ Icc (-1 : ℝ) 0}

/-- **The null set is measurable.** -/
theorem measurableSet_nulD : MeasurableSet nulD := by
  have hg : Measurable fun z : Rec × ℝ => pth z.1 := measurable_pth.comp measurable_fst
  have ht : Measurable fun z : Rec × ℝ => z.1.1 := measurable_fst.comp measurable_fst
  have hc : Continuous cis := by unfold cis; fun_prop
  have ha : Measurable ang := (measurable_decodeAngle_eval.comp ((OneStrong.measurable_enc.comp hg).prodMk ht)).add (measurable_snd.const_mul _)
  refine ((measurableSet_cut (fun t => (measurable_tipM t).comp hg) ht (measurable_invM hg ht (hc.measurable.comp ha))).union ?_).inter
    (measurable_snd measurableSet_Icc)
  exact (measurable_snd (measurableSet_singleton (-1 : ℝ))).union (measurable_snd (measurableSet_singleton (0 : ℝ)))

/-- The null set at the record of a path. -/
theorem mem_nulD {r : Radial} (hA : AllGen r.W) (a : CircleWord) (t : ℝ≥0) {y : ℝ} :
    (r.record a t, y) ∈ nulD ↔ y ∈ Icc (-1 : ℝ) 0 ∧ (Spl r.tip t (bd r t y) ∨ y = -1 ∨ y = 0) := by
  set g : ℝ≥0 → ℝ := fun s => r.W (min t s) with hg
  have hc : Continuous g := hA.cont.comp (continuous_const.min continuous_id)
  have he : ∀ s ≤ t, g s = r.W s := fun s hs => by simp only [hg, min_eq_right hs]
  have hp : pth (r.record a t) = g := rfl
  have hr : radialInv g t = radialInv r.W t := N23_1.radialInv_eq_of_prefix fun s hs => he s hs
  have h1 : ang (r.record a t, y) = r.W t + 2 * π * y := by
    unfold ang
    rw [hp, decodeAngle_enc hc]
    show g t + _ = _
    rw [he t le_rfl]
  have h2 : invM g t (cis (r.W t + 2 * π * y)) = bd r t y := by
    rw [invM_eq hc (by rw [hr]; exact (hA.gen0 t).1), hr]; rfl
  have h3 : ∀ u ≤ t, tipM u g = r.tip u := fun u hu =>
    (tipM_congr hc hA.cont fun s hs => he s (hs.trans hu)).trans (N20_1T.tipM_eq hA.cont (hA.gen0 u))
  have h4 : Cut (fun u => tipM u g) t (bd r t y) ↔ Spl r.tip t (bd r t y) :=
    (⟨cut_congr h3, cut_congr fun u hu => (h3 u hu).symm⟩ : _ ↔ Cut r.tip t (bd r t y)).trans (cut_iff (hA.tip0))
  show ((Cut (fun u => tipM u (pth (r.record a t))) t (invM (pth (r.record a t)) t (cis (ang (r.record a t, y)))) ∨ (y = -1 ∨ y = 0)) ∧ y ∈ Icc (-1 : ℝ) 0) ↔ _
  rw [h1, hp, h2, h4, and_comm]

/-- **`NullStep` from its three parts.** -/
theorem nullStep_of (h1 : SplitStep) (h2 : InStep) (h3 : RimStep) : NullStep := by
  intro p hp
  refine ⟨nulD, measurableSet_nulD, ?_⟩
  filter_upwards [sound' p hp, h1 p hp, h2 p hp, h3 p hp] with r hs k1 k2 k3 hf
  refine ⟨?_, fun E W X R ho y hy hl => ?_⟩
  · have h4 : volume ({-1, 0} : Set ℝ) = 0 := (Set.toFinite _).measure_zero _
    refine measure_mono_null (fun y hy => ?_) (measure_union_null (measure_union_null (k2 hf) (k3 hf)) h4)
    obtain ⟨h5, h6 | h6⟩ := (mem_nulD hs.gen _ _).1 hy
    · by_cases h7 : bd r (T p r) y ∈ circle
      · exact Or.inl (Or.inr ⟨h5, h6, h7⟩)
      · exact Or.inl (Or.inl ⟨h5, h6, h7⟩)
    · exact Or.inr h6
  · refine (mem_nulD hs.gen _ _).2 ⟨hy, ?_⟩
    rcases hy.1.eq_or_lt with h5 | h5
    · exact Or.inr (Or.inl h5.symm)
    rcases hy.2.eq_or_lt with h6 | h6
    · exact Or.inr (Or.inr h6)
    exact Or.inl (k1 hf E W X R ho y ⟨h5, h6⟩ hl)

end IGBlueprint.Lib.N72_3Fin
