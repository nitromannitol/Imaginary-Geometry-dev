import MoT.S03F3
import MoT.S04L4A
import MoT.S03F5A
import MoT.S09B1B

/-!
# Piece 9b2b, part E: the laws in the coupling (`12-inward.tex` lines 44 to 60)

`a : ℕ → ℝ` are the modes at the cut, `β` the two-sided sample of the wedge, `y` the modes of its lateral field. The level is `lvl b a = max b (a 0 + 1)`, which
is `b` as soon as `b` is large. `tim` is the time `D`, `radP` the radial path beyond the cut less its known part, `movY` the lateral modes seen from `-D`.
`law_paths`: jointly with `a`, the pair (`radP`, the moved modes started at zero) has the law of the paths of the mixed field; `law_start`: the law of the
modes at the cut and the lateral modes at `-D` does not depend on `b`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S09B2B

open S03F3 S03F5

/-- The lateral modes and their law. -/
abbrev Mds : Type := ℕ → C(ℝ, ℝ)
def mdsLaw : Measure Mds := Measure.infinitePi fun n : ℕ => modeLaw 2 (n + 1)
instance : IsProbabilityMeasure mdsLaw := by unfold mdsLaw; infer_instance

/-- The modes seen from `T`. -/
def movY (T : ℝ) (y : Mds) : Mds := fun n => S04L4.shR (T, 0, y n)

theorem movY_apply (T : ℝ) (y : Mds) (n : ℕ) (x : ℝ) : movY T y n x = y n (T + x) := by
  show y n (T + x) - 0 = _; rw [sub_zero]

theorem measurable_movY : Measurable fun p : ℝ × Mds => movY p.1 p.2 := by
  refine measurable_pi_iff.2 fun n => S04L4.continuous_shR.measurable.comp ?_
  exact measurable_fst.prodMk (measurable_const.prodMk ((measurable_pi_apply n).comp measurable_snd))

/-- The lateral modes are stationary. -/
theorem map_movY (T : ℝ) : mdsLaw.map (movY T) = mdsLaw := by
  have hm : ∀ n : ℕ, Measurable fun X : C(ℝ, ℝ) => S04L4.shR (T, 0, X) := fun _ =>
    S04L4.continuous_shR.measurable.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have h1 := Measure.infinitePi_map_pi (fun n : ℕ => modeLaw 2 (n + 1)) hm
  refine h1.trans ?_
  unfold mdsLaw
  congr 1; funext n
  refine Eq.trans ?_ (modeLaw_stationary zero_le_two (Nat.succ_pos n) T)
  congr 1; funext X
  refine ContinuousMap.ext fun x => ?_
  show X (T + x) - 0 = X (x + T)
  rw [sub_zero, add_comm]

/-- The modes may be seen from a place which is independent of them. -/
theorem mp_movY {S : Type} [MeasurableSpace S] (μ : Measure S) [SFinite μ] {T : S → ℝ} (hT : Measurable T) :
    MeasurePreserving (fun q : S × Mds => (q.1, movY (T q.1) q.2)) (μ.prod mdsLaw) (μ.prod mdsLaw) := by
  have h2 : Measurable fun q : S × Mds => movY (T q.1) q.2 := measurable_movY.comp ((hT.comp measurable_fst).prodMk measurable_snd)
  exact (MeasurePreserving.id μ).skew_product (g := fun s => movY (T s)) h2 (ae_of_all _ fun s => map_movY (T s))

/-! ## The radial path -/

def lvl (b : ℝ) (a : ℕ → ℝ) : ℝ := max b (a 0 + 1)

theorem lvl_gt (b : ℝ) (a : ℕ → ℝ) : a 0 < lvl b a := (lt_add_one _).trans_le (le_max_right _ _)

theorem measurable_lvl (b : ℝ) : Measurable (lvl b) := measurable_const.max ((measurable_pi_apply 0).add_const 1)

/-- The place `D` of the cut before the first hit. -/
def tim (d b : ℝ) (p : (ℕ → ℝ) × TwoSided) : ℝ := S04B1.hitT 2 d (lvl b p.1 - p.1 0) p.2

/-- Measurability of a function of `a 0`, the level and `β`; stated for any function, because the hitting time must not be unfolded. -/
theorem measurable_read {Z : Type} [MeasurableSpace Z] {F : (ℝ × ℝ) × TwoSided → Z} (hF : Measurable F) (b : ℝ) :
    Measurable fun p : (ℕ → ℝ) × TwoSided => F ((p.1 0, lvl b p.1), p.2) :=
  hF.comp ((((measurable_pi_apply 0).comp measurable_fst).prodMk ((measurable_lvl b).comp measurable_fst)).prodMk measurable_snd)

theorem measurable_tim (d b : ℝ) : Measurable (tim d b) :=
  measurable_read (F := fun p => ((S04B1.hitT 2 d (p.1.2 - p.1.1) p.2 : ℝ≥0) : ℝ)) (measurable_coe_nnreal_real.comp (S09B1.measurable_hitT 2 d)) b

/-- A path less its value `m` at zero and its drift. -/
def base (d : ℝ) (q : ℝ × HalfPath) : HalfPath := ⟨fun u => q.2 u - q.1 - d * u, by fun_prop⟩

theorem measurable_base (d : ℝ) : Measurable (base d) :=
  ContinuousMap.measurable_iff_eval.2 fun t => (((S04L1.measurable_eval t).comp measurable_snd).sub measurable_fst).sub_const _

def radP (d b : ℝ) (p : (ℕ → ℝ) × TwoSided) : HalfPath := base d (p.1 0, S09B1.shifted 2 d (p.1 0) (lvl b p.1) p.2)

theorem measurable_base_comp (d : ℝ) {G : (ℝ × ℝ) × TwoSided → HalfPath} (hG : Measurable G) : Measurable fun p => base d (p.1.1, G p) :=
  (measurable_base d).comp (measurable_fst.fst.prodMk hG)

theorem measurable_radP (d b : ℝ) : Measurable (radP d b) :=
  measurable_read (F := fun p => base d (p.1.1, S09B1.shifted 2 d p.1.1 p.1.2 p.2)) (measurable_base_comp d (S09B1.measurable_shifted 2 d)) b

theorem map_radP {d : ℝ} (hd : 0 ≤ d) (b : ℝ) (a : ℕ → ℝ) : twoSided.map (fun β => radP d b (a, β)) = mixRad := by
  have hb : Measurable fun x : HalfPath => base d (a 0, x) := (measurable_base d).comp measurable_prodMk_left
  have h1 := congrArg (Measure.map fun x : HalfPath => base d (a 0, x)) (S09B1.map_shifted two_pos hd (lvl_gt b a))
  rw [Measure.map_map hb (S09B1.measurable_shifted_right _ _ _ _), Measure.map_map hb (S04L1.measurable_lin_right _ _ _)] at h1
  refine Eq.trans h1 ?_
  unfold mixRad
  congr 1; funext x
  refine ContinuousMap.ext fun t => ?_
  show a 0 + √2 * x t + d * t - a 0 - d * t = √2 * x t
  ring

theorem law_radP {d : ℝ} (hd : 0 ≤ d) (b : ℝ) (α : Measure (ℕ → ℝ)) [IsProbabilityMeasure α] :
    (α.prod twoSided).map (fun p => (p.1, radP d b p)) = α.prod mixRad := by
  have h := S09B1.map_prod_congr (μ := α) (ν := twoSided) (ν' := mixRad) (f := fun a β => radP d b (a, β)) (g := fun _ x => x)
    (measurable_radP d b) measurable_snd (ae_of_all _ fun a => (map_radP hd b a).trans Measure.map_id.symm)
  exact h.trans Measure.map_id

/-! ## The joint laws -/

/-- The moved modes, started at zero. -/
def startY (y : Mds) : ℕ → HalfPath := fun n => startMode (n + 1) (y n)

theorem measurable_startMode (n : ℕ) : Measurable (startMode n) :=
  ContinuousMap.measurable_iff_eval.2 fun t => (ContinuousMap.measurable_eval (t : ℝ)).sub ((ContinuousMap.measurable_eval (0 : ℝ)).const_mul _)

theorem measurable_startY : Measurable startY := measurable_pi_iff.2 fun n => (measurable_startMode (n + 1)).comp (measurable_pi_apply n)

theorem map_startY : mdsLaw.map startY = Measure.infinitePi fun n : ℕ => mixMode (n + 1) :=
  Measure.infinitePi_map_pi (fun n : ℕ => modeLaw 2 (n + 1)) fun n => measurable_startMode (n + 1)

/-- The sample: the modes at the cut, the wedge, its lateral modes. -/
abbrev Smp : Type := ((ℕ → ℝ) × TwoSided) × Mds

def paths (d b : ℝ) (q : Smp) : (ℕ → ℝ) × HalfPath × (ℕ → HalfPath) := (q.1.1, radP d b q.1, startY (movY (-tim d b q.1) q.2))

theorem measurable_mov (d b : ℝ) : Measurable fun q : Smp => movY (-tim d b q.1) q.2 :=
  measurable_movY.comp ((((measurable_tim d b).comp measurable_fst).neg).prodMk measurable_snd)

theorem measurable_paths (d b : ℝ) : Measurable (paths d b) :=
  measurable_fst.fst.prodMk (((measurable_radP d b).comp measurable_fst).prodMk (measurable_startY.comp (measurable_mov d b)))

/-- **The paths beyond the cut are those of the mixed field, independent of the modes at the cut.** -/
theorem law_paths {d : ℝ} (hd : 0 ≤ d) (b : ℝ) (α : Measure (ℕ → ℝ)) [IsProbabilityMeasure α] :
    ((α.prod twoSided).prod mdsLaw).map (paths d b) = α.prod mixPaths := by
  have h1 := mp_movY (α.prod twoSided) (T := fun p => -tim d b p) (measurable_tim d b).neg
  have hg : Measurable fun p : (ℕ → ℝ) × TwoSided => (p.1, radP d b p) := measurable_fst.prodMk (measurable_radP d b)
  have h2 : ((α.prod twoSided).prod mdsLaw).map (Prod.map (fun p => (p.1, radP d b p)) startY) = (α.prod mixRad).prod (Measure.infinitePi fun n : ℕ => mixMode (n + 1)) := by
    rw [← Measure.map_prod_map _ _ hg measurable_startY, law_radP hd, map_startY]
  have h4 := (measurePreserving_prodAssoc α mixRad (Measure.infinitePi fun n : ℕ => mixMode (n + 1))).map_eq
  have mP := hg.prodMap measurable_startY
  have mA : Measurable (MeasurableEquiv.prodAssoc : ((ℕ → ℝ) × HalfPath) × (ℕ → HalfPath) ≃ᵐ _) := MeasurableEquiv.measurable _
  have e : paths d b = (MeasurableEquiv.prodAssoc ∘ Prod.map (fun p => (p.1, radP d b p)) startY) ∘ fun q : Smp => (q.1, movY (-tim d b q.1) q.2) := rfl
  rw [e, ← Measure.map_map (mA.comp mP) h1.measurable, h1.map_eq, ← Measure.map_map mA mP, h2]
  exact h4

/-- **The law of the modes at the cut and the lateral modes at `-D` does not depend on `b`.** -/
theorem law_start (d b : ℝ) (α : Measure (ℕ → ℝ)) [IsProbabilityMeasure α] :
    ((α.prod twoSided).prod mdsLaw).map (fun q => (q.1.1, movY (-tim d b q.1) q.2)) = ((α.prod twoSided).prod mdsLaw).map fun q => (q.1.1, q.2) := by
  have h1 := mp_movY (α.prod twoSided) (T := fun p => -tim d b p) (measurable_tim d b).neg
  have hF : Measurable fun q : Smp => (q.1.1, q.2) := measurable_fst.fst.prodMk measurable_snd
  have h2 := congrArg (Measure.map fun q : Smp => (q.1.1, q.2)) h1.map_eq
  rwa [Measure.map_map hF h1.measurable] at h2

end MoT.S09B2B
