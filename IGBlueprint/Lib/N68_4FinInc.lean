import InteractingSLE.Foundations.OrientationWinding
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Complex.CoveringMap

/-!
# Node 68.4: the increment of the logarithm along a path

`inc γ a b` is `L b - L a` for a continuous logarithm `L` of `γ` on `[a, b]`. `log_open`: a continuous function without zeros on an open convex set has a logarithm.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N68_4Fin

/-- A continuous function without zeros on an open convex set has a continuous logarithm. -/
theorem log_open {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E} (hS : IsOpen S) (hc : Convex ℝ S) {F : E → ℂ} (hF : ContinuousOn F S)
    (h0 : ∀ x ∈ S, F x ≠ 0) : ∃ L : E → ℂ, ContinuousOn L S ∧ ∀ x ∈ S, Complex.exp (L x) = F x := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact ⟨0, continuousOn_empty _, fun x hx => absurd hx (notMem_empty x)⟩
  have : ContractibleSpace S := hc.contractibleSpace ⟨a, ha⟩
  have : SimplyConnectedSpace S := SimplyConnectedSpace.ofContractible _
  have : LocallyPathConnectedSpace S := hS.locallyPathConnectedSpace
  let f : C(S, {z : ℂ // z ≠ 0}) := ⟨fun x => ⟨F x, h0 x x.2⟩, (continuousOn_iff_continuous_domRestrict.1 hF).subtype_mk _⟩
  obtain ⟨L, ⟨-, h2⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts f ⟨a, ha⟩ (Complex.log (F a))
    (Subtype.ext (Complex.exp_log (h0 a ha)))
  refine ⟨fun x => if h : x ∈ S then L ⟨x, h⟩ else 0, ?_, fun x hx => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine L.continuous.congr fun x => ?_
    simp
  · simp only [hx, dite_true]
    exact congrArg Subtype.val (congrFun h2 ⟨x, hx⟩)

/-- `L` is a continuous logarithm of `γ` on `[a, b]`. -/
def IsLog (γ L : ℝ → ℂ) (a b : ℝ) : Prop := ContinuousOn L (Icc a b) ∧ ∀ t ∈ Icc a b, Complex.exp (L t) = γ t

/-- `γ` is continuous without zeros on `[a, b]`. -/
def Nz (γ : ℝ → ℂ) (a b : ℝ) : Prop := ContinuousOn γ (Icc a b) ∧ ∀ t ∈ Icc a b, γ t ≠ 0

open Classical in
/-- The increment of the logarithm. -/
def inc (γ : ℝ → ℂ) (a b : ℝ) : ℂ := if h : ∃ L, IsLog γ L a b then h.choose b - h.choose a else 0

variable {γ δ L : ℝ → ℂ} {a b m : ℝ}

theorem IsLog.nz (h : IsLog γ L a b) : Nz γ a b :=
  ⟨(h.1.cexp).congr fun t ht => (h.2 t ht).symm, fun t ht => by rw [← h.2 t ht]; exact Complex.exp_ne_zero _⟩

theorem Nz.mono {a' b' : ℝ} (h : Nz γ a b) (ha : a ≤ a') (hb : b' ≤ b) : Nz γ a' b' :=
  ⟨h.1.mono (Icc_subset_Icc ha hb), fun t ht => h.2 t (Icc_subset_Icc ha hb ht)⟩

theorem IsLog.mono {a' b' : ℝ} (h : IsLog γ L a b) (ha : a ≤ a') (hb : b' ≤ b) : IsLog γ L a' b' :=
  ⟨h.1.mono (Icc_subset_Icc ha hb), fun t ht => h.2 t (Icc_subset_Icc ha hb ht)⟩

/-- The projection to `[a, b]`. -/
def cl (a b t : ℝ) : ℝ := max a (min b t)

theorem cl_cont : Continuous (cl a b) := continuous_const.max (continuous_const.min continuous_id)
theorem cl_mem (h : a ≤ b) (t : ℝ) : cl a b t ∈ Icc a b := ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩
theorem cl_of {t : ℝ} (h : t ∈ Icc a b) : cl a b t = t := by unfold cl; rw [min_eq_right h.2, max_eq_right h.1]

theorem comp_cl (h : a ≤ b) {F : ℝ → ℂ} (hF : ContinuousOn F (Icc a b)) : Continuous fun t => F (cl a b t) :=
  hF.comp_continuous cl_cont (cl_mem h)

theorem Nz.log (h : Nz γ a b) (hab : a ≤ b) : ∃ L, IsLog γ L a b := by
  obtain ⟨L, h1, h2⟩ := log_open (F := fun t => γ (cl a b t)) isOpen_univ convex_univ (comp_cl hab h.1).continuousOn fun t _ => h.2 _ (cl_mem hab t)
  exact ⟨L, h1.mono (subset_univ _), fun t ht => by rw [h2 t (mem_univ t), cl_of ht]⟩

theorem inc_eq (h : IsLog γ L a b) (hab : a ≤ b) : inc γ a b = L b - L a := by
  have h' : ∃ L, IsLog γ L a b := ⟨L, h⟩
  rw [inc, dite_eq_left h']
  have h1 := h'.choose_spec
  have := QuantumZipper.FieldLawler.flts_sub_const isPreconnected_Icc h1.1 h.1 (fun t ht => by rw [h1.2 t ht, h.2 t ht]) (right_mem_Icc.2 hab) (left_mem_Icc.2 hab)
  linear_combination this

theorem inc_exp (h : Nz γ a b) (hab : a ≤ b) : Complex.exp (inc γ a b) = γ b / γ a := by
  obtain ⟨L, hL⟩ := h.log hab
  rw [inc_eq hL hab, Complex.exp_sub, hL.2 b (right_mem_Icc.2 hab), hL.2 a (left_mem_Icc.2 hab)]

theorem inc_self (h : γ a ≠ 0) : inc γ a a = 0 := by
  have : IsLog γ (fun _ => Complex.log (γ a)) a a := ⟨continuousOn_const, fun _ ht => by
    rw [show _ = a from le_antisymm ht.2 ht.1]; exact Complex.exp_log h⟩
  rw [inc_eq this le_rfl, sub_self]

theorem inc_congr (hab : a ≤ b) (hγ : Nz γ a b) (e : EqOn γ δ (Icc a b)) : inc γ a b = inc δ a b := by
  obtain ⟨L, hL⟩ := hγ.log hab
  rw [inc_eq hL hab, inc_eq (γ := δ) ⟨hL.1, fun t ht => (hL.2 t ht).trans (e ht)⟩ hab]

theorem inc_add (h : Nz γ a b) (ha : a ≤ m) (hb : m ≤ b) : inc γ a m + inc γ m b = inc γ a b := by
  obtain ⟨L, hL⟩ := h.log (ha.trans hb)
  rw [inc_eq hL (ha.trans hb), inc_eq (hL.mono le_rfl hb) ha, inc_eq (hL.mono ha le_rfl) hb]
  ring

theorem inc_mul (hγ : Nz γ a b) (hδ : Nz δ a b) (hab : a ≤ b) : inc (fun t => γ t * δ t) a b = inc γ a b + inc δ a b := by
  obtain ⟨L, hL⟩ := hγ.log hab
  obtain ⟨M, hM⟩ := hδ.log hab
  rw [inc_eq hL hab, inc_eq hM hab, inc_eq (L := fun t => L t + M t) ⟨hL.1.add hM.1, fun t ht => by rw [Complex.exp_add, hL.2 t ht, hM.2 t ht]⟩ hab]
  ring

theorem inc_neg (hγ : Nz γ a b) (hab : a ≤ b) : inc (fun t => -γ t) a b = inc γ a b := by
  obtain ⟨L, hL⟩ := hγ.log hab
  rw [inc_eq hL hab, inc_eq (L := fun t => L t + π * Complex.I) ⟨hL.1.add continuousOn_const, fun t ht => by
    rw [Complex.exp_add, hL.2 t ht, Complex.exp_pi_mul_I, mul_neg_one]⟩ hab]
  ring

/-- With a logarithm on a set which contains the path. -/
theorem inc_of_log {F ℓ : ℂ → ℂ} {S : Set ℂ} (hℓ : ContinuousOn ℓ S) (he : ∀ z ∈ S, Complex.exp (ℓ z) = F z) {p : ℝ → ℂ} (hp : ContinuousOn p (Icc a b))
    (hS : MapsTo p (Icc a b) S) (hab : a ≤ b) : inc (fun t => F (p t)) a b = ℓ (p b) - ℓ (p a) :=
  inc_eq (L := fun t => ℓ (p t)) ⟨hℓ.comp hp hS, fun _ ht => he _ (hS ht)⟩ hab

/-- An affine change of the clock. -/
theorem inc_affine {c d : ℝ} (hab : a ≤ b) (hc : 0 ≤ c) (h : Nz γ (c * a + d) (c * b + d)) :
    inc (fun t => γ (c * t + d)) a b = inc γ (c * a + d) (c * b + d) := by
  have h1 : c * a + d ≤ c * b + d := by nlinarith
  obtain ⟨L, hL⟩ := h.log h1
  have hm : MapsTo (fun t => c * t + d) (Icc a b) (Icc (c * a + d) (c * b + d)) := fun t ht => ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  rw [inc_eq hL h1, inc_eq (L := fun t => L (c * t + d)) ⟨hL.1.comp (by fun_prop) hm, fun t ht => hL.2 _ (hm ht)⟩ hab]

/-- A change of the clock which runs backwards. -/
theorem inc_rev {d : ℝ} (hab : a ≤ b) (h : Nz γ (d - b) (d - a)) : inc (fun t => γ (d - t)) a b = -inc γ (d - b) (d - a) := by
  have h1 : d - b ≤ d - a := by linarith
  obtain ⟨L, hL⟩ := h.log h1
  have hm : MapsTo (fun t => d - t) (Icc a b) (Icc (d - b) (d - a)) := fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rw [inc_eq hL h1, inc_eq (L := fun t => L (d - t)) ⟨hL.1.comp (by fun_prop) hm, fun t ht => hL.2 _ (hm ht)⟩ hab]
  ring

/-- **Small changes**: the quotient of the two paths stays near one. -/
theorem inc_near (hab : a ≤ b) (hγ : Nz γ a b) (hδ : ContinuousOn δ (Icc a b)) (h : ∀ t ∈ Icc a b, ‖δ t - γ t‖ < ‖γ t‖) :
    inc δ a b - inc γ a b = Complex.log (δ b / γ b) - Complex.log (δ a / γ a) := by
  have hs : ∀ t ∈ Icc a b, δ t / γ t ∈ Complex.slitPlane := fun t ht => by
    have h0 := hγ.2 t ht
    refine Complex.ball_one_subset_slitPlane ?_
    rw [mem_ball, dist_eq_norm, div_sub_one h0, norm_div, div_lt_one (norm_pos_iff.2 h0)]
    exact h t ht
  have hq : IsLog (fun t => δ t / γ t) (fun t => Complex.log (δ t / γ t)) a b :=
    ⟨(hδ.div hγ.1 hγ.2).clog hs, fun t ht => Complex.exp_log (Complex.slitPlane_ne_zero (hs t ht))⟩
  have h1 := inc_mul hγ hq.nz hab
  rw [inc_eq hq hab] at h1
  have h2 : inc δ a b = inc (fun t => γ t * (δ t / γ t)) a b := inc_congr hab
    ⟨hδ, fun t ht h' => by have := h t ht; rw [h', zero_sub, norm_neg] at this; exact lt_irrefl _ this⟩ fun t ht => (mul_div_cancel₀ _ (hγ.2 t ht)).symm
  rw [h2, h1]; ring

end IGBlueprint.Lib.N68_4Fin
