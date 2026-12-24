import IGBlueprint.Lib.N78_MvpTip
import IGBlueprint.Lib.N78_MvpVal
import IGBlueprint.Lib.N78_MvpTur
import IGBlueprint.Lib.N78_MvaRef
import IGBlueprint.Lib.N4_5CompactMeanLimit

/-!
# Node 78.1, `PathSidesStep`: a chart seen from the tip at the time `T`

`Env`: a stage and the limit `G` of its means. `Ch`: a chart of a component of the complement of the whole path. `alive`: the component is not swallowed at
the time `T` when an end point of the chart is a later point of the path in the half plane. `frame`: the real map on an interval whose points are real or on
the past; `value`: the value of `G` at a hidden point.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mvp

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Fin (Facts)
open IGBlueprint.Lib.N42_1Fin (Reg)
open IGBlueprint.Lib.N18_1Fin (toClose)
open IGBlueprint.Lib.N4_5K (offTr)
open IGBlueprint.Lib.N78_Kmv (drv)
open IGBlueprint.Lib.N78_Mva (bar)
open QuantumZipper (fwdHull fwdMap logDerivFwd)
open InteractingSLE.Sec5.Aux61TwoS (IsPosReflect)

/-- A stage of an ordered word and the limit of its means, along some times which tend to the closing time. -/
structure Env (k : ℝ) (w : Word) (a : Stage) (G : ℂ → ℝ) : Prop where
  facts : Facts w a
  reg : Reg w a
  ord : w.ordered
  pos : 0 < a.life
  lim : ∀ z ∈ offTr a.path, ∃ l : Filter ℝ≥0, l.NeBot ∧ l ≤ toClose a z ∧ Tendsto (fun s : ℝ≥0 => N4_5W.stageMean k w a s z) l (𝓝 (G z))

/-- A chart of a component off the whole path, continuous up to an interval. -/
structure Ch (a : Stage) (φ : ℂ → ℂ) (A : ℂ → ℝ) (s t : ℝ) : Prop where
  diff : DifferentiableOn ℂ φ H
  inj : InjOn φ H
  off : ∀ u ∈ H, φ u ∈ offTr a.path
  conn : IsPreconnected (φ '' H)
  lift : Lift H φ A
  cont : ContinuousOn φ (H ∪ bar s t)

variable {k : ℝ} {w : Word} {a : Stage} {G : ℂ → ℝ} {φ : ℂ → ℂ} {A : ℂ → ℝ} {s t : ℝ} {T : ℝ≥0}

theorem ch_of (h : IsChart a.path.finiteTrace φ A) (hc : ContinuousOn φ (H ∪ bar s t)) : Ch a φ A s t := by
  obtain ⟨z₀, -, h1, h2, h3, h4⟩ := h
  exact ⟨h1, h2, fun u hu => connectedComponentIn_subset _ _ (h3 ▸ mem_image_of_mem φ hu), h3 ▸ isPreconnected_connectedComponentIn, h4, hc⟩

theorem Ch.sub (C : Ch a φ A s t) {s' t' : ℝ} (hs : s ≤ s') (ht : t' ≤ t) : Ch a φ A s' t' :=
  ⟨C.diff, C.inj, C.off, C.conn, C.lift, C.cont.mono (union_subset_union_right _ (image_mono (Ioo_subset_Ioo hs ht)))⟩

theorem Ch.lim (C : Ch a φ A s t) {x : ℝ} (hx : x ∈ Ioo s t) : Tendsto φ (𝓝[H] (x : ℂ)) (𝓝 (φ x)) :=
  (C.cont (x : ℂ) (.inr ⟨x, hx, rfl⟩)).tendsto.mono_left (nhdsWithin_mono _ subset_union_left)

theorem Ch.im_nonneg (C : Ch a φ A s t) {x : ℝ} (hx : x ∈ Ioo s t) : 0 ≤ (φ x).im := by
  have : (𝓝[H] (x : ℂ)).NeBot := InteractingSLE.Exist.StagedLaw.neBot_nhdsWithin_H_real x
  exact ge_of_tendsto ((Complex.continuous_im.tendsto _).comp (C.lim hx)) (by filter_upwards [self_mem_nhdsWithin] with u hu using le_of_lt (C.off u hu).1)

/-- **The component is alive** at each time before a point of the path in the half plane which is on its boundary. -/
theorem alive (E : Env k w a G) (C : Ch a φ A s t) {x : ℝ} (hx : x ∈ Ioo s t) {T' : ℝ≥0} (hT : T < T') (hl : (T' : ℝ≥0∞) < a.life) (he : φ x = a.η T')
    (hi : a.η T' ∈ H) : ∀ u ∈ H, φ u ∉ fwdHull (drv a) T := by
  have h1 : a.η T' ∈ H \ fwdHull (drv a) T := ⟨hi, N79_1Rul.Lau.later_off E.reg hT hl.le hi⟩
  have : (𝓝[H] (x : ℂ)).NeBot := InteractingSLE.Exist.StagedLaw.neBot_nhdsWithin_H_real x
  obtain ⟨u₀, h2, h3⟩ := (((he ▸ C.lim hx).eventually ((N79_1Rul.Lau.compl_open E.reg T).mem_nhds h1)).and self_mem_nhdsWithin).exists
  have hTl : (T : ℝ≥0∞) < a.life := (ENNReal.coe_lt_coe.2 hT).trans hl
  exact fun u hu => N78_Kmv.conn_open E.facts hTl C.conn
    (N4_5CompactMeanLimit.subset_offAt E.facts.gen (by rintro _ ⟨v, hv, rfl⟩; exact C.off v hv) _) (mem_image_of_mem φ h3) h2.2 (mem_image_of_mem φ hu)

/-- The map at the time `T` read in the chart. -/
def mu (a : Stage) (T : ℝ≥0) (φ : ℂ → ℂ) (u : ℂ) : ℂ := fwdMap (drv a) T (φ u)

/-- The argument of its derivative. -/
def Am (a : Stage) (T : ℝ≥0) (φ : ℂ → ℂ) (A : ℂ → ℝ) (u : ℂ) : ℝ := A u + (logDerivFwd (drv a) T (φ u)).im

section
variable (E : Env k w a G) (C : Ch a φ A s t) (hT : (T : ℝ≥0∞) < a.life) (hal : ∀ u ∈ H, φ u ∉ fwdHull (drv a) T)
set_option linter.unusedSectionVars false
include E C hal

theorem mem_out {u : ℂ} (hu : u ∈ H) : φ u ∈ QuantumZipper.H \ fwdHull (drv a) T := ⟨(C.off u hu).1, hal u hu⟩

theorem mu_diff : DifferentiableOn ℂ (mu a T φ) H :=
  (QuantumZipper.FwdHolo.differentiableOn_fwdMap (drv_c E.reg) T.coe_nonneg).comp C.diff fun _ hu => mem_out E C hal hu

theorem mu_maps : MapsTo (mu a T φ) H H := fun _ hu => QuantumZipper.FwdHolo.mapsTo_fwdMap (drv_c E.reg) T.coe_nonneg (mem_out E C hal hu)

theorem mu_inj : InjOn (mu a T φ) H := fun _ hu _ hv e =>
  C.inj hu hv (QuantumZipper.FwdHolo.injOn_fwdMap (drv_c E.reg) T.coe_nonneg (mem_out E C hal hu) (mem_out E C hal hv) e)

theorem mu_lift : Lift H (mu a T φ) (Am a T φ A) := by
  have hO := QuantumZipper.isOpen_H
  refine ⟨C.lift.1.add fun z hz => ?_, fun z hz => ?_⟩
  · have h1 := N6_3Arg.continuousAt_logDerivFwd (drv_c E.reg) T.coe_nonneg (mem_out E C hal hz)
    exact (Complex.continuous_im.continuousAt.comp (h1.comp ((C.diff z hz).continuousWithinAt.continuousAt (hO.mem_nhds hz)))).continuousWithinAt
  · have h2 := QuantumZipper.FwdHolo.hasDerivAt_fwdMap (drv_c E.reg) T.coe_nonneg (mem_out E C hal hz)
    have h3 := h2.comp z ((C.diff z hz).differentiableAt (hO.mem_nhds hz)).hasDerivAt
    have h4 : deriv (mu a T φ) z = deriv φ z * Complex.exp (logDerivFwd (drv a) T (φ z)) := by rw [mul_comm]; exact h3.deriv
    rw [h4]
    refine argOf_mul' (C.lift.2 z hz) ⟨Complex.exp_ne_zero _, ?_⟩
    rw [N78_Mva.cis_real, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]

/-- A point which is real or on the past has a real image. -/
def Hid (a : Stage) (T : ℝ≥0) (p : ℂ) : Prop := p.im = 0 ∨ ∃ r ≤ T, p = a.η r

include hT in
theorem mu_real {x : ℝ} (hx : x ∈ Ioo s t) (h : Hid a T (φ x)) : Tendsto (fun u => (mu a T φ u).im) (𝓝[H] (x : ℂ)) (𝓝 0) := by
  have h1 : φ x ∈ fwdHull (drv a) T ∨ (φ x).im = 0 := by
    rcases (C.im_nonneg hx).eq_or_lt with h2 | h2
    · exact .inr h2.symm
    · obtain ⟨r, hr, he⟩ := h.resolve_left h2.ne'
      exact .inl (N4_5ZD.mem_hull_of_trace E.facts.gen hT ⟨r, ⟨bot_le, hr⟩, he.symm⟩ h2)
  exact (QuantumZipper.RS.tendsto_im_fwdMap_hull (drv_c E.reg) T.coe_nonneg h1).comp (tendsto_nhdsWithin_iff.2 ⟨C.lim hx, by
    filter_upwards [self_mem_nhdsWithin] with u hu using mem_out E C hal hu⟩)

end

/-- The real map of `mu` on an interval, with the integer of the argument. -/
structure Fr (a : Stage) (T : ℝ≥0) (φ : ℂ → ℂ) (A : ℂ → ℝ) (u v : ℝ) (m : ℝ → ℝ) (n : ℤ) : Prop where
  mono : StrictMonoOn m (Ioo u v)
  lim : ∀ x ∈ Ioo u v, Tendsto (mu a T φ) (𝓝[H] (x : ℂ)) (𝓝[H] ((m x : ℝ) : ℂ))
  refl : ∀ x ∈ Ioo u v, ∃ F r, IsPosReflect (mu a T φ) F x r ∧ F x = ((m x : ℝ) : ℂ)
  arg : ∀ x ∈ Ioo u v, Tendsto (Am a T φ A) (𝓝[H] (x : ℂ)) (𝓝 (2 * π * n))

/-- **The real map.** -/
theorem frame (E : Env k w a G) (C : Ch a φ A s t) (hT : (T : ℝ≥0∞) < a.life) (hal : ∀ u ∈ H, φ u ∉ fwdHull (drv a) T) {u v : ℝ} (huv : u < v)
    (hs : Ioo u v ⊆ Ioo s t) (h : ∀ x ∈ Ioo u v, Hid a T (φ x)) : ∃ m n, Fr a T φ A u v m n := by
  obtain ⟨m, h1, -, h2⟩ := N78_Mva.real_map (mu_diff E C hal) (mu_maps E C hal) (mu_inj E C hal) fun x hx => mu_real E C hT hal (hs hx) (h x hx)
  obtain ⟨n, hn⟩ := N78_Mva.arg_const (mu_lift E C hal) huv fun x hx => by
    obtain ⟨F, r, h3, -⟩ := (h2 x hx).2; exact ⟨F, r, h3⟩
  exact ⟨m, n, h1, fun x hx => (h2 x hx).1, fun x hx => (h2 x hx).2, hn⟩

/-- **The value at a hidden point.** -/
theorem value (E : Env k w a G) (C : Ch a φ A s t) (hT : (T : ℝ≥0∞) < a.life) (hal : ∀ u ∈ H, φ u ∉ fwdHull (drv a) T) {u v : ℝ} {m : ℝ → ℝ} {n : ℤ}
    (F : Fr a T φ A u v m n) {x : ℝ} (hx : x ∈ Ioo u v) {θ : ℝ} (hs : OnSide (drv a) T (m x) θ) :
    Tendsto (fun y => G (φ y) - chi k * A y) (𝓝[H] (x : ℂ)) (𝓝 (lam k * (1 - 2 * θ / π) - 2 * π * chi k * (n : ℝ))) := by
  obtain ⟨F', r, h1, h2⟩ := F.refl x hx
  have h3 := core_val E.facts E.ord E.lim C.off C.conn hT hal (F.lim x hx) (by
    obtain ⟨δ, hδ, h⟩ := InteractingSLE.Sec5.Aux61Cpt.IsPosReflect.exists_local_preimage h1
    rw [h2] at h
    refine ⟨δ, hδ, fun y hy => ?_⟩
    obtain ⟨y', h4, h5, h6, -⟩ := h y hy.1
    have h7 : y' ∈ H := h6 hy.2
    exact ⟨y', h7, (h1.eqOn ⟨h7, h4⟩).symm.trans h5⟩) hs
  have h4 := h3.sub ((F.arg x hx).const_mul (chi k))
  refine (h4.congr fun y => ?_).trans (by rw [show chi k * (2 * π * (n : ℝ)) = 2 * π * chi k * (n : ℝ) by ring])
  unfold Am; ring

end IGBlueprint.Lib.N78_Mvp
