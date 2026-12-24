import IGBlueprint.Lib.N78_MucSdc
import IGBlueprint.Lib.PocketExist

/-!
# Node 78.1: the turn of a chamber in another chart

`HtF I B C h τ` is `HeldTurn` with a map `h` in the place of the chart of the chamber (`PtF`: the same for `PocketTurn`). It goes over to `h ∘ dilation a`
with `τ (a z)` (`ht_dil`, `pt_dil`). `StF`: the same for `SecantTurn`, `StP`: two points of the positive side on the lifted path.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real
open QuantumZipper (H)
open IGBlueprint.E3 (SideChart ChartTurn PocketTurn SideReached SecantTurn HeldTurn)
open Function (invFunOn)

namespace IGBlueprint.Lib.N78_Muc

attribute [-instance] IGBlueprint.curveTopology

variable {I : AnnularCut} {B C : Curve} {h h' : SphereMap} {a : ℝ} {τ τ' : ℂ → ℝ}

/-- Near `x` the half line goes to `S`. -/
def Nr (h : SphereMap) (S : Set Sph) (x : ℝ) : Prop := ∀ᶠ ξ in 𝓝 x, h (realPt ξ) ∈ S

def CtF (I : AnnularCut) (B C : Curve) (h : SphereMap) (τ : ℂ → ℝ) : Prop :=
  Lift H (localCoord h) τ ∧
    ∃ E : Curve, (E = B ∨ E = C) ∧ (∃ x : ℝ, 0 < x ∧ Nr h E.trace x) ∧
      ∃ (Φ : ℂ → ℂ) (α : ℂ → ℝ), SideChart I E (localCoord h Complex.I) Φ α ∧
        ∀ x : ℝ, 0 < x → Nr h E.trace x → Tendsto (fun ζ => τ ζ - α (invFunOn Φ H (localCoord h ζ))) (𝓝[H] (x : ℂ)) (𝓝 0)

def PtF (I : AnnularCut) (h : SphereMap) (τ : ℂ → ℝ) : Prop :=
  Lift H (localCoord h) τ ∧ (∃ x : ℝ, x ≠ 0 ∧ Nr h I.base x) ∧ ∀ x : ℝ, x ≠ 0 → Nr h I.base x → Tendsto τ (𝓝[H] (x : ℂ)) (𝓝 (-(π / 2)))

def SrF (I : AnnularCut) (B C : Curve) (h : SphereMap) : Prop :=
  ∃ E : Curve, (E = B ∨ E = C) ∧ (∃ x : ℝ, 0 < x ∧ Nr h E.trace x) ∧
    ∃ y : ℝ, pt ((I.modulus : ℂ) + y * Complex.I) ∉ E.trace ∧
      (I.modulus : ℂ) + y * Complex.I ∈ closure (connectedComponentIn (I.openStrip \ pt ⁻¹' E.trace) (localCoord h Complex.I))

def StF (I : AnnularCut) (B : Curve) (h : SphereMap) (τ : ℂ → ℝ) : Prop :=
  Lift H (localCoord h) τ ∧ ∃ T : ℂ → ℂ → ℝ, PairLift (closure H) (localCoord h) T ∧
    (∀ z ∈ H, Tendsto (T z) (𝓝[≠] z) (𝓝 (τ z))) ∧
      ∀ x y : ℝ, 0 < x → x < y → ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, h (realPt x) = B.run s → h (realPt y) = B.run t →
        logSecants univ (I.extendedLine B).pos s t = T x y

/-- Two points of the positive side, in order, on the lifted path, in order. -/
def StP (B : Curve) (h : SphereMap) : Prop :=
  ∃ x y : ℝ, 0 < x ∧ x < y ∧ ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, s < t ∧ h (realPt x) = B.run s ∧ h (realPt y) = B.run t

def HtF (I : AnnularCut) (B C : Curve) (h : SphereMap) (τ : ℂ → ℝ) : Prop :=
  CtF I B C h τ ∨ (¬ SrF I B C h ∧ PtF I h τ) ∨ (¬ SrF I B C h ∧ (¬ ∃ x : ℝ, x ≠ 0 ∧ Nr h I.base x) ∧ StF I B h τ)

theorem ht_iff {D : Chamber} : HeldTurn I B C D τ ↔ HtF I B C D.chart τ := Iff.rfl

theorem st_iff {D : Chamber} : SecantTurn I B D τ ↔ StF I B D.chart τ := Iff.rfl

theorem pt_iff {D : Chamber} : PocketTurn I D τ ↔ PtF I D.chart τ := Iff.rfl

/-- The map sends the half plane into the strip off the two curves. -/
def Ins (I : AnnularCut) (B C : Curve) (h : SphereMap) : Prop :=
  ContinuousOn (localCoord h) H ∧ ∀ z ∈ H, localCoord h z ∈ I.openStrip ∧ pt (localCoord h z) ∉ B.trace ∧ pt (localCoord h z) ∉ C.trace

theorem i_mem : Complex.I ∈ H := show (0 : ℝ) < Complex.I.im by simp

theorem mulH (ha : 0 < a) {z : ℂ} (hz : z ∈ H) : (a : ℂ) * z ∈ H := by
  show 0 < ((a : ℂ) * z).im
  rw [Complex.im_ofReal_mul]; exact mul_pos ha hz

theorem half_pt {z : ℂ} (hz : z ∈ H) : pt z ∈ closure half := subset_closure (N17_2Chart.mem_half.2 hz)

theorem lc_dil (hh : EqOn h' (h ∘ dilation a) (closure half)) {z : ℂ} (hz : z ∈ H) : localCoord h' z = localCoord h (a * z) := by
  show value (h' (pt z)) = value (h (pt (a * z)))
  rw [hh (half_pt hz), Function.comp, PocketExist.dilation_pt]

theorem dil_symm (ha : 0 < a) (hh : EqOn h' (h ∘ dilation a) (closure half)) : EqOn h (h' ∘ dilation a⁻¹) (closure half) := fun q hq => by
  show h q = h' (dilation a⁻¹ q)
  rw [hh (N6_5.dilation_mapsTo_closure_half (inv_pos.2 ha) hq)]
  show h q = h (dilation a (dilation a⁻¹ q))
  congr 1
  induction q using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show _ = dilation a (dilation a⁻¹ (pt z))
    rw [PocketExist.dilation_pt, PocketExist.dilation_pt, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ ha.ne', Complex.ofReal_one, one_mul]; rfl

theorem nr_dil (ha : 0 < a) (hh : EqOn h' (h ∘ dilation a) (closure half)) {S : Set Sph} {x : ℝ} : Nr h' S x ↔ Nr h S (a * x) := by
  unfold Nr
  have e := (Homeomorph.mulLeft₀ a ha.ne').map_nhds_eq x
  have e' : (Homeomorph.mulLeft₀ a ha.ne') x = a * x := rfl
  rw [e'] at e
  rw [← e, eventually_map]
  refine eventually_congr (.of_forall fun ξ => ?_)
  rw [hh (N9_8.realPt_mem_closure_half _), Function.comp, N6_5.dilation_realPt]; rfl

theorem lim_dil (ha : 0 < a) {Y : Type*} {g : ℂ → Y} {l : Filter Y} {x : ℝ} (hg : Tendsto g (𝓝[H] ((a * x : ℝ) : ℂ)) l) :
    Tendsto (fun z => g (a * z)) (𝓝[H] (x : ℂ)) l := by
  refine hg.comp (tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun z hz => mulH ha hz⟩)
  rw [Complex.ofReal_mul]
  exact ((continuous_const.mul continuous_id).tendsto _).mono_left nhdsWithin_le_nhds

theorem lift_dil (ha : 0 < a) (hh : EqOn h' (h ∘ dilation a) (closure half)) (ht : EqOn τ' (fun z => τ (a * z)) H) (hL : Lift H (localCoord h) τ)
    (hd : DifferentiableOn ℂ (localCoord h) H) : Lift H (localCoord h') τ' := by
  refine ⟨(hL.1.comp (by fun_prop) fun z hz => mulH ha hz).congr ht, fun z hz => ?_⟩
  have h1 : localCoord h' =ᶠ[𝓝 z] fun w => localCoord h (a * w) := by
    filter_upwards [H_isOpen.mem_nhds hz] with w hw using lc_dil hh hw
  have h2 : HasDerivAt (localCoord h) (deriv (localCoord h) (a * z)) (a * z) := (hd.differentiableAt (H_isOpen.mem_nhds (mulH ha hz))).hasDerivAt
  have h3 : HasDerivAt (fun w : ℂ => localCoord h (a * w)) (deriv (localCoord h) (a * z) * a) z := by
    have := h2.comp z ((hasDerivAt_id z).const_mul (a : ℂ))
    rw [mul_one] at this
    exact this
  obtain ⟨h4, h5⟩ := hL.2 _ (mulH ha hz)
  rw [h1.deriv_eq, h3.deriv, ht hz]
  refine ⟨mul_ne_zero h4 (Complex.ofReal_ne_zero.2 ha.ne'), ?_⟩
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le]
  conv_lhs => rw [h5]
  push_cast; ring

theorem pt_dil (ha : 0 < a) (hh : EqOn h' (h ∘ dilation a) (closure half)) (ht : EqOn τ' (fun z => τ (a * z)) H)
    (hd : DifferentiableOn ℂ (localCoord h) H) (hP : PtF I h τ) : PtF I h' τ' := by
  obtain ⟨h1, ⟨x, hx, hx'⟩, h3⟩ := hP
  refine ⟨lift_dil ha hh ht h1 hd, ⟨a⁻¹ * x, mul_ne_zero (inv_ne_zero ha.ne') hx, (nr_dil ha hh).2 ?_⟩, fun y hy hy' => ?_⟩
  · rwa [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
  · exact (lim_dil ha (h3 _ (mul_ne_zero ha.ne' hy) ((nr_dil ha hh).1 hy'))).congr' (ht.symm.eventuallyEq_of_mem self_mem_nhdsWithin)

/-- All points of the chamber give the same component. -/
theorem comp_base (hi : Ins I B C h) {E : Curve} (hE : E = B ∨ E = C) {z w : ℂ} (hz : z ∈ H) (hw : w ∈ H) :
    localCoord h w ∈ connectedComponentIn (I.openStrip \ pt ⁻¹' E.trace) (localCoord h z) := by
  have hp : IsPreconnected (localCoord h '' H) := ((convex_halfSpace_im_gt 0).isPreconnected).image _ hi.1
  refine hp.subset_connectedComponentIn ⟨z, hz, rfl⟩ ?_ ⟨w, hw, rfl⟩
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨h1, h2, h3⟩ := hi.2 v hv
  exact ⟨h1, by rcases hE with rfl | rfl <;> assumption⟩

theorem sr_dil (ha : 0 < a) (hh : EqOn h' (h ∘ dilation a) (closure half)) (hi : Ins I B C h) (hS : SrF I B C h) : SrF I B C h' := by
  obtain ⟨E, hE, ⟨x, hx, hx'⟩, y, h1, h2⟩ := hS
  refine ⟨E, hE, ⟨a⁻¹ * x, mul_pos (inv_pos.2 ha) hx, (nr_dil ha hh).2 ?_⟩, y, h1, ?_⟩
  · rwa [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
  · rwa [lc_dil hh i_mem, ← connectedComponentIn_eq (comp_base hi hE i_mem (mulH ha i_mem))]

theorem ct_dil (ha : 0 < a) (hh : EqOn h' (h ∘ dilation a) (closure half)) (ht : EqOn τ' (fun z => τ (a * z)) H)
    (hd : DifferentiableOn ℂ (localCoord h) H) (hi : Ins I B C h) (hS : CtF I B C h τ) : CtF I B C h' τ' := by
  obtain ⟨h1, E, hE, ⟨x, hx, hx'⟩, Φ, α, h2, h3⟩ := hS
  refine ⟨lift_dil ha hh ht h1 hd, E, hE, ⟨a⁻¹ * x, mul_pos (inv_pos.2 ha) hx, (nr_dil ha hh).2 ?_⟩, Φ, α, ?_, fun y hy hy' => ?_⟩
  · rwa [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
  · unfold SideChart at h2 ⊢
    rwa [lc_dil hh i_mem, ← connectedComponentIn_eq (comp_base hi hE i_mem (mulH ha i_mem))]
  · refine (lim_dil ha (h3 _ (mul_pos ha hy) ((nr_dil ha hh).1 hy'))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [ht hz, lc_dil hh hz]

theorem ins_dil (ha : 0 < a) (hh : EqOn h' (h ∘ dilation a) (closure half)) (hi : Ins I B C h) : Ins I B C h' :=
  ⟨(hi.1.comp (f := fun z : ℂ => (a : ℂ) * z) (by fun_prop) fun z hz => mulH ha hz).congr fun z hz => lc_dil hh hz,
    fun z hz => by rw [lc_dil hh hz]; exact hi.2 _ (mulH ha hz)⟩

theorem mul_cl (ha : 0 < a) {z : ℂ} (hz : z ∈ closure H) : (a : ℂ) * z ∈ closure H :=
  map_mem_closure (f := fun w : ℂ => (a : ℂ) * w) (by fun_prop) hz fun _ hw => mulH ha hw

theorem half_cl {z : ℂ} (hz : z ∈ closure H) : pt z ∈ closure half :=
  map_mem_closure OnePoint.continuous_coe hz fun _ hw => N17_2Chart.mem_half.2 hw

theorem lc_dil' (hh : EqOn h' (h ∘ dilation a) (closure half)) {z : ℂ} (hz : z ∈ closure H) : localCoord h' z = localCoord h (a * z) := by
  show value (h' (pt z)) = value (h (pt (a * z)))
  rw [hh (half_cl hz), Function.comp, PocketExist.dilation_pt]

theorem real_dil (hh : EqOn h' (h ∘ dilation a) (closure half)) (x : ℝ) : h' (realPt x) = h (realPt (a * x)) := by
  rw [hh (N9_8.realPt_mem_closure_half _), Function.comp, N6_5.dilation_realPt]

/-- The turn from the secants in another chart. -/
theorem st_dil (ha : 0 < a) (hh : EqOn h' (h ∘ dilation a) (closure half)) (ht : EqOn τ' (fun z => τ (a * z)) H)
    (hd : DifferentiableOn ℂ (localCoord h) H) (hS : StF I B h τ) : StF I B h' τ' := by
  obtain ⟨h1, T, ⟨h2, h3⟩, h4, h5⟩ := hS
  have a0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  refine ⟨lift_dil ha hh ht h1 hd, fun z w => T (a * z) (a * w), ⟨?_, fun z hz w hw hzw => ?_⟩, fun z hz => ?_, fun x y hx hxy s hs t ht' e1 e2 => ?_⟩
  · exact h2.comp (f := fun p : ℂ × ℂ => ((a : ℂ) * p.1, (a : ℂ) * p.2)) (by fun_prop) fun p hp =>
      ⟨mul_cl ha hp.1, mul_cl ha hp.2.1, fun e => hp.2.2 (mul_left_cancel₀ a0 e)⟩
  · obtain ⟨⟨k1, k2⟩, k3⟩ := h3 _ (mul_cl ha hz) _ (mul_cl ha hw) fun e => hzw (mul_left_cancel₀ a0 e)
    refine ⟨?_, k3⟩
    have hwz : w - z ≠ 0 := sub_ne_zero.2 (Ne.symm hzw)
    have e : (localCoord h' w - localCoord h' z) / (w - z) = (a : ℂ) * ((localCoord h (a * w) - localCoord h (a * z)) / (a * w - a * z)) := by
      rw [lc_dil' hh hz, lc_dil' hh hw, ← mul_sub]; field_simp
    rw [e]
    refine ⟨mul_ne_zero a0 k1, ?_⟩
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le]
    conv_lhs => rw [k2]
    push_cast; ring
  · rw [ht hz]
    refine (h4 _ (mulH ha hz)).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · exact ((continuous_const.mul continuous_id).tendsto z).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw using fun e => hw (mul_left_cancel₀ a0 e)
  · have := h5 (a * x) (a * y) (mul_pos ha hx) (mul_lt_mul_of_pos_left hxy ha) s hs t ht' (by rw [← real_dil hh]; exact e1) (by rw [← real_dil hh]; exact e2)
    rw [this]; push_cast; rfl

theorem stp_dil (ha : 0 < a) (hh : EqOn h' (h ∘ dilation a) (closure half)) (hS : StP B h) : StP B h' := by
  obtain ⟨x, y, hx, hxy, s, hs, t, ht, hst, e1, e2⟩ := hS
  have e : ∀ u : ℝ, a * (a⁻¹ * u) = u := fun u => by rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
  exact ⟨a⁻¹ * x, a⁻¹ * y, mul_pos (inv_pos.2 ha) hx, mul_lt_mul_of_pos_left hxy (inv_pos.2 ha), s, hs, t, ht, hst, by rw [real_dil hh, e]; exact e1,
    by rw [real_dil hh, e]; exact e2⟩

/-- **The turn in another chart.** -/
theorem ht_dil (ha : 0 < a) (hh : EqOn h' (h ∘ dilation a) (closure half)) (ht : EqOn τ' (fun z => τ (a * z)) H)
    (hd : DifferentiableOn ℂ (localCoord h) H) (hi : Ins I B C h) (hS : HtF I B C h τ) : HtF I B C h' τ' := by
  rcases hS with hS | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · exact .inl (ct_dil ha hh ht hd hi hS)
  · exact .inr (.inl ⟨fun k => h1 (sr_dil (inv_pos.2 ha) (dil_symm ha hh) (ins_dil ha hh hi) k), pt_dil ha hh ht hd h2⟩)
  · refine .inr (.inr ⟨fun k => h1 (sr_dil (inv_pos.2 ha) (dil_symm ha hh) (ins_dil ha hh hi) k), ?_, st_dil ha hh ht hd h3⟩)
    rintro ⟨x, hx, hx'⟩
    exact h2 ⟨a * x, mul_ne_zero ha.ne' hx, (nr_dil ha hh).1 hx'⟩

end IGBlueprint.Lib.N78_Muc
