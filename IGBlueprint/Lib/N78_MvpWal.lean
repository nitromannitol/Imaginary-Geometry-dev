import IGBlueprint.Lib.N78_MvpRun
import IGBlueprint.Lib.N4_5ZP

/-!
# Node 78.1, `PathSidesStep`: a wall next to a run

`wall_map`: along a wall the chart is a strictly increasing real map. `free_point`: a wall has a point off the past. `wall_seen`: seen at the time `T`, a wall
of the right (left) half line has a point whose image is right of `bR` (left of `bL`), with the integer of the wall.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mvp

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin (Reg)
open IGBlueprint.Lib.N78_Kmv (drv)
open QuantumZipper (fwdHull fwdMap logDerivFwd)
open InteractingSLE.Sec5.Aux61TwoS (IsPosReflect)

variable {k : ℝ} {w : Word} {a : Stage} {G : ℂ → ℝ} {φ : ℂ → ℂ} {A : ℂ → ℝ} {s t : ℝ} {T : ℝ≥0}

/-- **Along a wall the chart is a strictly increasing real map.** -/
theorem wall_map (C : Ch a φ A s t) {u v : ℝ} (hs : Ioo u v ⊆ Ioo s t) (h : ∀ x ∈ Ioo u v, (φ x).im = 0) :
    StrictMonoOn (fun x : ℝ => (φ x).re) (Ioo u v) ∧ ContinuousOn (fun x : ℝ => (φ x).re) (Ioo u v) := by
  obtain ⟨p, h1, h2, h3⟩ := N78_Mva.real_map C.diff (fun z hz => (C.off z hz).1) C.inj fun x hx => by
    have := (Complex.continuous_im.tendsto _).comp (C.lim (hs hx))
    rwa [h x hx] at this
  have e : ∀ x ∈ Ioo u v, (φ x).re = p x := fun x hx => by
    have : (𝓝[H] (x : ℂ)).NeBot := InteractingSLE.Exist.StagedLaw.neBot_nhdsWithin_H_real x
    rw [tendsto_nhds_unique (C.lim (hs hx)) ((h3 x hx).1.mono_right nhdsWithin_le_nhds), Complex.ofReal_re]
  exact ⟨h1.congr fun x hx => (e x hx).symm, h2.congr e⟩

/-- An interval of the real line is not contained in the past. -/
theorem not_past (h : Reg w a) (hT : (T : ℝ≥0∞) < a.life) {c d : ℝ} (hcd : c < d) : ∃ y ∈ Icc c d, (y : ℂ) ∉ a.η '' Icc 0 T := by
  by_contra! hall
  let f : Icc (0 : ℝ≥0) T → ℂ := fun r => a.η r
  have hf : Continuous f := h.cont.comp continuous_subtype_val
  have hle : ∀ r : Icc (0 : ℝ≥0) T, ((r : ℝ≥0) : ℝ≥0∞) ≤ a.life := fun r => (ENNReal.coe_le_coe.2 r.2.2).trans hT.le
  have hi : Function.Injective f := fun r r' e => Subtype.ext (h.inj (hle r) (hle r') e)
  have hK : IsPreconnected ((fun y : ℝ => (y : ℂ)) '' Icc c d) := isPreconnected_Icc.image _ Complex.continuous_ofReal.continuousOn
  have hP := (hK.preimage_of_isClosedMap hi hf.isClosedMap (by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨r, hr, e⟩ := hall y hy
    exact ⟨⟨r, hr⟩, e⟩)).image _ continuous_subtype_val.continuousOn
  obtain ⟨r₁, h1, e1⟩ := hall c ⟨le_rfl, hcd.le⟩
  obtain ⟨r₂, h2, e2⟩ := hall d ⟨hcd.le, le_rfl⟩
  have hne : r₁ ≠ r₂ := by
    rintro rfl
    exact hcd.ne (Complex.ofReal_injective (e1.symm.trans e2))
  have m1 : r₁ ∈ Subtype.val '' (f ⁻¹' ((fun y : ℝ => (y : ℂ)) '' Icc c d)) := ⟨⟨r₁, h1⟩, ⟨c, ⟨le_rfl, hcd.le⟩, e1.symm⟩, rfl⟩
  have m2 : r₂ ∈ Subtype.val '' (f ⁻¹' ((fun y : ℝ => (y : ℂ)) '' Icc c d)) := ⟨⟨r₂, h2⟩, ⟨d, ⟨hcd.le, le_rfl⟩, e2.symm⟩, rfl⟩
  have key : ∀ {r r' : ℝ≥0}, r < r' → r ∈ Subtype.val '' (f ⁻¹' ((fun y : ℝ => (y : ℂ)) '' Icc c d)) →
      r' ∈ Subtype.val '' (f ⁻¹' ((fun y : ℝ => (y : ℂ)) '' Icc c d)) → False := fun {r r'} hlt hr hr' => by
    have hl : (r' : ℝ≥0∞) ≤ a.life := by obtain ⟨q, -, rfl⟩ := hr'; exact hle q
    obtain ⟨q, hq, hq'⟩ := N42_4Fin.strand_int h hlt hl
    obtain ⟨q', ⟨y, -, e⟩, rfl⟩ := hP.Icc_subset hr hr' ⟨hq.1.le, hq.2.le⟩
    have h3 : (a.η q').im = 0 := by rw [show a.η q' = (y : ℂ) from e.symm, Complex.ofReal_im]
    exact (show 0 < (a.η q').im from hq').ne' h3
  rcases lt_or_gt_of_ne hne with h3 | h3
  · exact key h3 m1 m2
  · exact key h3 m2 m1

/-- **A wall has a point off the closed hull.** -/
theorem free_point (E : Env k w a G) (C : Ch a φ A s t) (hT : (T : ℝ≥0∞) < a.life) (hal : ∀ u ∈ H, φ u ∉ fwdHull (drv a) T) {u v : ℝ} (huv : u < v)
    (hs : Ioo u v ⊆ Ioo s t) (h : ∀ x ∈ Ioo u v, (φ x).im = 0) : ∃ x ∈ Ioo u v, φ x = (((φ x).re : ℝ) : ℂ) ∧ φ x ∉ closure (fwdHull (drv a) T) := by
  obtain ⟨h1, h2⟩ := wall_map C hs h
  obtain ⟨u', h3, h4⟩ := exists_between huv
  obtain ⟨v', h5, h6⟩ := exists_between h4
  have hsub : Icc u' v' ⊆ Ioo u v := Icc_subset_Ioo h3 h6
  obtain ⟨y, hy, hy'⟩ := not_past E.reg hT (h1 ⟨h3, h4⟩ ⟨h3.trans h5, h6⟩ h5)
  obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc h5.le (h2.mono hsub) hy
  have e : φ x = (((φ x).re : ℝ) : ℂ) := Complex.ext (by simp) (by rw [Complex.ofReal_im]; exact h x (hsub hx))
  refine ⟨x, hsub hx, e, ?_⟩
  change (((φ x).re : ℝ) : ℂ) ∉ _ at hy'
  rw [← e] at hy'
  have hcl : IsClosed (a.η '' Icc 0 T) := (N79_1Rul.Lau.path_compact E.reg T).isClosed
  obtain ⟨ε, hε, h7⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl _ hy'
  have hx' := hs (hsub hx)
  have : (𝓝[H] (x : ℂ)).NeBot := InteractingSLE.Exist.StagedLaw.neBot_nhdsWithin_H_real x
  obtain ⟨z, h8, h9⟩ := (((C.lim hx').eventually (ball_mem_nhds (φ x) hε)).and self_mem_nhdsWithin).exists
  have hconv : IsPreconnected (ball (φ x) ε ∩ QuantumZipper.H) := ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hoff : ball (φ x) ε ∩ QuantumZipper.H ⊆ N4_5L.offAt a T := by
    rw [N4_5ZP.offAt_eq, ENNReal.toNNReal_coe]
    exact fun q hq => ⟨hq.2, h7 hq.1⟩
  intro h10
  obtain ⟨q, h11, h12⟩ := mem_closure_iff.1 h10 _ isOpen_ball (mem_ball_self hε)
  exact N78_Kmv.conn_open E.facts hT hconv hoff ⟨h8, (C.off z h9).1⟩ (hal z h9) ⟨h11, h12.1⟩ h12

/-- What `turn` asks at one point. -/
def Pin (a : Stage) (T : ℝ≥0) (φ : ℂ → ℂ) (A : ℂ → ℝ) (x M : ℝ) (n : ℤ) : Prop :=
  (∃ F r, IsPosReflect (mu a T φ) F x r ∧ F x = ((M : ℝ) : ℂ)) ∧ Tendsto (Am a T φ A) (𝓝[H] (x : ℂ)) (𝓝 (2 * π * n))

theorem Fr.pin {u v : ℝ} {m : ℝ → ℝ} {n : ℤ} (F : Fr a T φ A u v m n) {x : ℝ} (hx : x ∈ Ioo u v) : Pin a T φ A x (m x) n := ⟨F.refl x hx, F.arg x hx⟩

/-- **A wall, seen at the time `T`.** -/
theorem wall_seen (E : Env k w a G) (C : Ch a φ A s t) (hT : (T : ℝ≥0∞) < a.life) (hal : ∀ u ∈ H, φ u ∉ fwdHull (drv a) T) {u v : ℝ} (huv : u < v)
    (hs : Ioo u v ⊆ Ioo s t) {n : ℤ} (h : OnWall φ A u v n) :
    ((∀ x ∈ Ioo u v, 0 < (φ x).re) → ∃ x ∈ Ioo u v, ∃ M, bR (drv a) T ≤ M ∧ Pin a T φ A x M n) ∧
    ((∀ x ∈ Ioo u v, (φ x).re < 0) → ∃ x ∈ Ioo u v, ∃ M, M ≤ bL (drv a) T ∧ Pin a T φ A x M n) := by
  obtain ⟨x, hx, e, hc⟩ := free_point E C hT hal huv hs fun x hx => (h x hx).1
  obtain ⟨m, n', F⟩ := frame E C hT hal huv hs fun x hx => .inl (h x hx).1
  have : (𝓝[H] (x : ℂ)).NeBot := InteractingSLE.Exist.StagedLaw.neBot_nhdsWithin_H_real x
  have hin : Tendsto φ (𝓝[H] (x : ℂ)) (𝓝[QuantumZipper.H] (((φ x).re : ℝ) : ℂ)) :=
    tendsto_nhdsWithin_iff.2 ⟨e ▸ C.lim (hs hx), by filter_upwards [self_mem_nhdsWithin] with y hy using (C.off y hy).1⟩
  rw [e] at hc
  have h1 := (InteractingSLE.Supp8.BHMean.tendsto_im_logDerivFwd_of_notMem_closure (drv_c E.reg) (drv_z E.reg) T.coe_nonneg hc).comp hin
  have h2 : Tendsto (Am a T φ A) (𝓝[H] (x : ℂ)) (𝓝 (2 * π * n)) := by
    have := (h x hx).2.add h1
    rwa [add_zero] at this
  have key : ∀ M : ℝ, Tendsto (fwdMap (drv a) T) (𝓝[QuantumZipper.H] (((φ x).re : ℝ) : ℂ)) (𝓝 (M : ℂ)) → Pin a T φ A x M n := fun M hM => by
    have h3 : m x = M := Complex.ofReal_injective (tendsto_nhds_unique ((F.lim x hx).mono_right nhdsWithin_le_nhds) (hM.comp hin))
    exact ⟨h3 ▸ F.refl x hx, h2⟩
  constructor
  · intro hp
    obtain ⟨M, h3, h4⟩ := wall_right E.reg (hp x hx) hc
    exact ⟨x, hx, M, h3, key M h4⟩
  · intro hp
    obtain ⟨M, h3, h4⟩ := wall_left E.reg (hp x hx) hc
    exact ⟨x, hx, M, h3, key M h4⟩

/-- **The integers at two points.** -/
theorem pins (E : Env k w a G) (C : Ch a φ A s t) (hal : ∀ u ∈ H, φ u ∉ fwdHull (drv a) T) {x₁ x₂ M₁ M₂ : ℝ} {n₁ n₂ : ℤ} (hx : x₁ < x₂)
    (h1 : Pin a T φ A x₁ M₁ n₁) (h2 : Pin a T φ A x₂ M₂ n₂) : (M₁ < M₂ → n₂ = n₁) ∧ (M₂ < M₁ → n₂ = n₁ + 1) :=
  turn (mu_diff E C hal) (mu_maps E C hal) (mu_inj E C hal) (mu_lift E C hal) hx h1 h2

/-! ### The sign of a wall -/

theorem real_tendsto (C : Ch a φ A s t) {x0 : ℝ} (hx : x0 ∈ Ioo s t) : ContinuousAt (fun x : ℝ => (φ x).re) x0 := by
  have h1 : ContinuousWithinAt φ (H ∪ N78_Mva.bar s t) (x0 : ℂ) := C.cont (x0 : ℂ) (.inr ⟨x0, hx, rfl⟩)
  have h2 : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝 x0) (𝓝[H ∪ N78_Mva.bar s t] (x0 : ℂ)) := tendsto_nhdsWithin_iff.2
    ⟨Complex.continuous_ofReal.tendsto _, by filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using .inr ⟨y, hy, rfl⟩⟩
  exact (Complex.continuous_re.tendsto _).comp (h1.tendsto.comp h2)

/-- A wall which ends at `y`. -/
theorem wall_before (C : Ch a φ A s t) {x0 : ℝ} (hx : x0 ∈ Ioo s t) (h : ∀ x ∈ Ioo s x0, (φ x).im = 0) {x : ℝ} (hx' : x ∈ Ioo s x0) : (φ x).re < (φ x0).re := by
  have h1 := (wall_map C (Ioo_subset_Ioo le_rfl hx.2.le) h).1
  obtain ⟨y, h2, h3⟩ := exists_between hx'.2
  refine (h1 hx' ⟨hx'.1.trans h2, h3⟩ h2).trans_le (ge_of_tendsto ((real_tendsto C hx).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio x0))) ?_)
  filter_upwards [Ioo_mem_nhdsLT h3] with z hz
  exact (h1 ⟨hx'.1.trans h2, h3⟩ ⟨(hx'.1.trans h2).trans hz.1, hz.2⟩ hz.1).le

/-- A wall which begins at `y`. -/
theorem wall_after (C : Ch a φ A s t) {x0 : ℝ} (hx : x0 ∈ Ioo s t) (h : ∀ x ∈ Ioo x0 t, (φ x).im = 0) {x : ℝ} (hx' : x ∈ Ioo x0 t) : (φ x0).re < (φ x).re := by
  have h1 := (wall_map C (Ioo_subset_Ioo hx.1.le le_rfl) h).1
  obtain ⟨y, h2, h3⟩ := exists_between hx'.1
  refine lt_of_le_of_lt (le_of_tendsto ((real_tendsto C hx).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi x0))) ?_) (h1 ⟨h2, h3.trans hx'.2⟩ hx' h3)
  filter_upwards [Ioo_mem_nhdsGT h2] with z hz
  exact (h1 ⟨hz.1, hz.2.trans (h3.trans hx'.2)⟩ ⟨h2, h3.trans hx'.2⟩ hz.2).le

end IGBlueprint.Lib.N78_Mvp
