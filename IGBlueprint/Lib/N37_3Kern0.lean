import IGBlueprint.Lib.N37_3Recover
import IGBlueprint.Lib.N37_3Given
import IGBlueprint.Lib.N37_3Kernel
import IGBlueprint.Lib.N37_3G1
import IGBlueprint.Lib.N37_3Pull
import IGBlueprint.Lib.N15_1Markov
import IGBlueprint.Lib.N2_2
import InteractingSLE.Impl.ForceBoundaryData
import InteractingSLE.Spec.Ito.Mean
import InteractingSLE.Spec.Restart.RetPlumbLine

/-!
# Node 37.3, kernel assembly for the mean `u₀` of the word

The kernel clause of `RootData.graph` at the reference mean `u₀ = d.word.mean d.k`.

* `meanK k w a`: the bounded harmonic extension of the centred marks of the stage `a` at its
  lifetime, given by Leo's explicit formula `Impl.forceExt` (a finite sum of `arg (z − x)/π`)
  with the marks read through dyadic times below the lifetime (`rd`). It is jointly measurable,
  so `a ↦ ∫ meanK k w a · φ` is measurable (`measurable_integral_meanK`) and the kernel
  `a ↦ gffLaw hWin (meanK k w a)` is measurable.
* On a stage with continuous drive, `meanK` agrees on `H` with every bounded harmonic
  extension of the centred marks (`eqOn_meanK`), in particular with the mean of the reworded
  word (`eqOn_meanK_reword`); hence the first two clauses of `carried` (`harmonic_meanK`,
  `reflectsOn_meanK`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N37_3K0

open IGBlueprint

/-! ### Values read through dyadic times -/

/-- The value of `f` at `T`, read as the limit along the dyadic times below `T`. -/
def rd (f : ℝ≥0 → ℝ) (T : ℝ≥0) : ℝ := limUnder atTop fun n => f (StageLaw.dB n T)

theorem dB_zeroK0 (n : ℕ) : StageLaw.dB n 0 = 0 := by
  simp [StageLaw.dB, StageLaw.dIdx]

theorem rd_eq {f : ℝ≥0 → ℝ} (hf : Continuous f) (T : ℝ≥0) : rd f T = f T := by
  rcases eq_zero_or_pos T with h | h
  · subst h
    simp only [rd, dB_zeroK0]
    exact tendsto_const_nhds.limUnder_eq
  · exact ((hf.tendsto T).comp ((StageLaw.tendsto_dB h).mono_right nhdsWithin_le_nhds)).limUnder_eq

theorem measurable_rd {α : Type*} [MeasurableSpace α] {F : α → ℝ≥0 → ℝ}
    (hF : ∀ t, Measurable fun a => F a t) {T : α → ℝ≥0} (hT : Measurable T) :
    Measurable fun a => rd (F a) (T a) := by
  have hterm : ∀ n, Measurable fun a => F a (StageLaw.dB n (T a)) := by
    intro n
    have hH : Measurable fun q : α × ℕ => F q.1 ((q.2 : ℝ≥0) / 2 ^ n) :=
      measurable_from_prod_countable_left fun k =>
        show Measurable fun x => F x ((k : ℝ≥0) / 2 ^ n) from hF _
    have h := hH.comp (measurable_id.prodMk ((StageLaw.measurable_dIdx n).comp hT))
    exact h
  exact (StronglyMeasurable.limUnder fun n => (hterm n).stronglyMeasurable).measurable

/-! ### The mean at the lifetime -/

/-- The lifetime as a time. -/
def lifeT (a : Stage) : ℝ≥0 := a.life.toNNReal

theorem measurable_lifeT : Measurable lifeT :=
  ENNReal.measurable_toNNReal.comp PathMeasurable.measurable_life

/-- The centred left marks at the lifetime. -/
def vL (w : Word) (a : Stage) (i : Fin w.left.length) : ℝ :=
  rd (a.V .left i) (lifeT a) - rd a.W (lifeT a)

/-- The centred right marks at the lifetime. -/
def vR (w : Word) (a : Stage) (j : Fin w.right.length) : ℝ :=
  rd (a.V .right j) (lifeT a) - rd a.W (lifeT a)

/-- **The mean at the lifetime**: Leo's explicit bounded harmonic extension of the force data. -/
def meanK (k : ℝ) (w : Word) (a : Stage) : ℂ → ℝ :=
  InteractingSLE.Impl.forceExt k (InteractingSLE.Ito.weightWord w.ρL w.ρR) (vL w a) (vR w a)

theorem measurable_vL (w : Word) (i : Fin w.left.length) : Measurable fun a => vL w a i :=
  (measurable_rd (fun t => N37_3Stage.measurable_V_at .left i t) measurable_lifeT).sub
    (measurable_rd (fun t => N37_3Stage.measurable_W_at t) measurable_lifeT)

theorem measurable_vR (w : Word) (j : Fin w.right.length) : Measurable fun a => vR w a j :=
  (measurable_rd (fun t => N37_3Stage.measurable_V_at .right j t) measurable_lifeT).sub
    (measurable_rd (fun t => N37_3Stage.measurable_W_at t) measurable_lifeT)

theorem measurable_jumpExt {α : Type*} [MeasurableSpace α] {b : α → ℝ} (hb : Measurable b) :
    Measurable fun p : α × ℂ => InteractingSLE.Impl.jumpExt (b p.1) p.2 := by
  simp_rw [InteractingSLE.Impl.jumpExt_eq]
  exact measurable_const.sub ((Complex.measurable_arg.comp
    (measurable_snd.sub (Complex.measurable_ofReal.comp (hb.comp measurable_fst)))).div_const _)

theorem meanK_apply (k : ℝ) (w : Word) (a : Stage) (z : ℂ) :
    meanK k w a z = Real.pi / Real.sqrt k * (-1 + 2 * InteractingSLE.Impl.jumpExt 0 z
      - ∑ i : Fin w.left.length, w.ρL i * (1 - InteractingSLE.Impl.jumpExt (min 0 (vL w a i)) z)
      + ∑ j : Fin w.right.length, w.ρR j * InteractingSLE.Impl.jumpExt (max 0 (vR w a j)) z) :=
  rfl

theorem measurable_meanK (k : ℝ) (w : Word) :
    Measurable fun p : Stage × ℂ => meanK k w p.1 p.2 := by
  have h0 : Measurable fun p : Stage × ℂ => InteractingSLE.Impl.jumpExt 0 p.2 :=
    measurable_jumpExt (b := fun _ : Stage => (0 : ℝ)) measurable_const
  have hL : Measurable fun p : Stage × ℂ => ∑ i : Fin w.left.length,
      w.ρL i * (1 - InteractingSLE.Impl.jumpExt (min 0 (vL w p.1 i)) p.2) :=
    Finset.measurable_sum _ fun i _ => (measurable_const.sub
      (measurable_jumpExt (measurable_const.min (measurable_vL w i)))).const_mul _
  have hR : Measurable fun p : Stage × ℂ => ∑ j : Fin w.right.length,
      w.ρR j * InteractingSLE.Impl.jumpExt (max 0 (vR w p.1 j)) p.2 :=
    Finset.measurable_sum _ fun j _ =>
      (measurable_jumpExt (measurable_const.max (measurable_vR w j))).const_mul _
  have e : (fun p : Stage × ℂ => meanK k w p.1 p.2) = fun p => Real.pi / Real.sqrt k *
      (-1 + 2 * InteractingSLE.Impl.jumpExt 0 p.2
      - ∑ i : Fin w.left.length, w.ρL i * (1 - InteractingSLE.Impl.jumpExt (min 0 (vL w p.1 i)) p.2)
      + ∑ j : Fin w.right.length, w.ρR j * InteractingSLE.Impl.jumpExt (max 0 (vR w p.1 j)) p.2) :=
    funext fun p => meanK_apply k w p.1 p.2
  rw [e]
  exact ((((h0.const_mul 2).const_add (-1)).sub hL).add hR).const_mul _

theorem measurable_integral_meanK (k : ℝ) (w : Word) (φ : HTest) :
    Measurable fun a => ∫ z, meanK k w a z * φ z := by
  have hj : Measurable fun p : Stage × ℂ => meanK k w p.1 p.2 * φ p.2 :=
    (measurable_meanK k w).mul (φ.continuous.measurable.comp measurable_snd)
  exact (hj.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℂ))).measurable

/-- The mean is a bounded harmonic extension of the centred marks read at the lifetime. -/
theorem isBHE_meanK (k : ℝ) (w : Word) (a : Stage) :
    InteractingSLE.IsBoundedHarmonicExtension
      (InteractingSLE.forceBoundaryData k w.ρL w.ρR (vL w a) (vR w a))
      (InteractingSLE.forceJumpSet (vL w a) (vR w a)) (meanK k w a) :=
  InteractingSLE.Impl.isBoundedHarmonicExtension_forceExt k _ _ _

theorem harmonic_meanK (k : ℝ) (w : Word) (a : Stage) : Harmonic H (meanK k w a) :=
  (isBHE_meanK k w a).1

theorem locInt_meanK (k : ℝ) (w : Word) (a : Stage) :
    LocallyIntegrableOn (meanK k w a) (points hWin) := by
  have h := harmonic_meanK k w a
  exact ContinuousOn.locallyIntegrableOn (fun z hz => (h z hz).1.continuousAt.continuousWithinAt)
    QuantumZipper.isOpen_H.measurableSet

theorem measurable_kernel (k : ℝ) (w : Word) :
    Measurable fun a => gffLaw hWin (meanK k w a) :=
  N37_3.measurable_gffLaw_comp (locInt_meanK k w) (measurable_integral_meanK k w)

/-- A bounded harmonic extension stays one off a larger exceptional set. -/
theorem isBHE_mono {g : ℝ → ℝ} {S S' : Set ℝ} {u : ℂ → ℝ}
    (hu : InteractingSLE.IsBoundedHarmonicExtension g S u) (hS : S ⊆ S') :
    InteractingSLE.IsBoundedHarmonicExtension g S' u :=
  ⟨hu.1, hu.2.1, fun x hx => hu.2.2 x fun h => hx (hS h)⟩

/-- Two bounded harmonic extensions of the same data off finite sets agree on `H`. -/
theorem eqOn_of_isBHE {g : ℝ → ℝ} {S S' : Set ℝ} (hS : S.Finite) (hS' : S'.Finite)
    {u v : ℂ → ℝ} (hu : InteractingSLE.IsBoundedHarmonicExtension g S u)
    (hv : InteractingSLE.IsBoundedHarmonicExtension g S' v) : EqOn u v H := by
  have hu' : InteractingSLE.Impl.IsBoundedHarmonicExtension g (S ∪ S') u :=
    isBHE_mono hu subset_union_left
  have hv' : InteractingSLE.Impl.IsBoundedHarmonicExtension g (S ∪ S') v :=
    isBHE_mono hv subset_union_right
  exact InteractingSLE.Impl.eqOn_of_isBoundedHarmonicExtension (hS.union hS') hv' hu'

theorem forceJumpSet_finite {nL nR : ℕ} (vL : Fin nL → ℝ) (vR : Fin nR → ℝ) :
    (InteractingSLE.forceJumpSet vL vR).Finite :=
  ((Set.finite_range vL).union (Set.finite_range vR)).insert 0

/-- Functions equal on `H` have the same pairing with tests on `H`. -/
theorem integral_eq_of_eqOn {u v : ℂ → ℝ} (h : EqOn u v H) (φ : HTest) :
    ∫ z, u z * φ z = ∫ z, v z * φ z := by
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ H
  · simp only [h hz]
  · have : φ z = 0 := image_eq_zero_of_notMem_tsupport fun hs => hz (φ.tsupport_subset hs)
    simp [this]

/-- On a stage whose driver and marks are continuous, the marks read at the lifetime are the
values at the lifetime. -/
theorem vL_eq {w : Word} {a : Stage} (hW : Continuous a.W) (hV : ∀ i, Continuous (a.V .left i))
    (i : Fin w.left.length) :
    vL w a i = a.toDrive.left w i (lifeT a) - a.W (lifeT a) := by
  rw [vL, rd_eq (hV _), rd_eq hW]
  rfl

theorem vR_eq {w : Word} {a : Stage} (hW : Continuous a.W) (hV : ∀ i, Continuous (a.V .right i))
    (j : Fin w.right.length) :
    vR w a j = a.toDrive.right w j (lifeT a) - a.W (lifeT a) := by
  rw [vR, rd_eq (hV _), rd_eq hW]
  rfl

/-- **The mean agrees with every bounded harmonic extension of the centred marks.** -/
theorem eqOn_meanK {k : ℝ} {w : Word} {a : Stage} (hW : Continuous a.W)
    (hV : ∀ s i, Continuous (a.V s i)) {u : ℂ → ℝ}
    (hu : InteractingSLE.IsBoundedHarmonicExtension
      (InteractingSLE.forceBoundaryData k w.ρL w.ρR
        (fun i => a.toDrive.left w i (lifeT a) - a.W (lifeT a))
        (fun j => a.toDrive.right w j (lifeT a) - a.W (lifeT a)))
      (InteractingSLE.forceJumpSet (fun i => a.toDrive.left w i (lifeT a) - a.W (lifeT a))
        (fun j => a.toDrive.right w j (lifeT a) - a.W (lifeT a))) u) :
    EqOn (meanK k w a) u H := by
  have eL : vL w a = fun i => a.toDrive.left w i (lifeT a) - a.W (lifeT a) :=
    funext fun i => vL_eq hW (hV .left) i
  have eR : vR w a = fun j => a.toDrive.right w j (lifeT a) - a.W (lifeT a) :=
    funext fun j => vR_eq hW (hV .right) j
  have h := isBHE_meanK k w a
  rw [eL, eR] at h
  exact eqOn_of_isBHE (forceJumpSet_finite _ _) (forceJumpSet_finite _ _) h hu

/-- **The mean agrees with the mean of the reworded word.** -/
theorem eqOn_meanK_reword {k : ℝ} {w : Word} {a : Stage} (hW : Continuous a.W)
    (hV : ∀ s i, Continuous (a.V s i)) :
    EqOn (meanK k w a) ((a.reword w (lifeT a)).mean k) H := by
  set w' := a.reword w (lifeT a)
  have hspec : InteractingSLE.IsBoundedHarmonicExtension (w'.heights k) w'.marks (w'.mean k) := by
    obtain ⟨u, hu, -⟩ := InteractingSLE.existsUnique_isBoundedHarmonicExtension_forceBoundaryData
      k w'.ρL w'.ρR w'.xL w'.xR
    exact Classical.epsilon_spec (p := InteractingSLE.IsBoundedHarmonicExtension (w'.heights k)
      w'.marks) ⟨u, hu⟩
  have hg : w'.heights k = InteractingSLE.forceBoundaryData k w.ρL w.ρR
      (fun i => a.toDrive.left w i (lifeT a) - a.W (lifeT a))
      (fun j => a.toDrive.right w j (lifeT a) - a.W (lifeT a)) := by
    funext x
    exact InteractingSLE.Restart.RetAux79.forceBoundaryData_eq_of_cast N15_1M.length_left_rw
      N15_1M.length_right_rw (fun i => N15_1M.ρL_rw i) (fun j => N15_1M.ρR_rw j)
      (fun i => N15_1M.xL_rw i) (fun j => N15_1M.xR_rw j) x
  have eL : vL w a = fun i => a.toDrive.left w i (lifeT a) - a.W (lifeT a) :=
    funext fun i => vL_eq hW (hV .left) i
  have eR : vR w a = fun j => a.toDrive.right w j (lifeT a) - a.W (lifeT a) :=
    funext fun j => vR_eq hW (hV .right) j
  have h := isBHE_meanK k w a
  rw [eL, eR, ← hg] at h
  rw [Word.heights] at hg
  exact eqOn_of_isBHE (forceJumpSet_finite _ _) (forceJumpSet_finite _ _) h hspec

/-- **Clause two of `carried`**: the mean minus the reworded mean reflects across every point. -/
theorem reflectsOn_meanK {k : ℝ} {w : Word} {a : Stage} (hW : Continuous a.W)
    (hV : ∀ s i, Continuous (a.V s i)) (A : Set ℝ) :
    reflectsOn A (meanK k w a - (a.reword w (lifeT a)).mean k) := by
  intro x _
  refine ⟨1, one_pos, fun _ => 0, fun z _ => InnerProductSpace.harmonicAt_const 0,
    fun z hz => ?_, fun _ _ => by simp⟩
  have hz' : z + x ∈ H := by
    have : 0 < z.im := hz.1
    show 0 < (z + x).im
    simpa using this
  simp only [Pi.sub_apply]
  rw [eqOn_meanK_reword hW hV hz', sub_self]

end IGBlueprint.Lib.N37_3K0
