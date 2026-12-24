import IGBlueprint.Lib.N78_CcdFinLow
import IGBlueprint.Lib.N79_1CrossMeas
import IGBlueprint.Lib.N79_1FedBevCrv

/-!
# `CutCoding` of node 78.1: the lines of a crossing pair

A curve which misses `∞` is coded by a path `β : C([0,1], ℂ)` (`Lk β B`). `ln β j` is its line, moved up by `j` turns. `shared_iff`: two such
lines share a piece exactly when a rational piece of the first is inside the second; so this is an event (`shared_meas`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open IGBlueprint.Lib.N79_1Cross (Good sph line lineSet Arc)

namespace IGBlueprint.Lib.N78_CcdFin

/-- Paths in the plane. -/
abbrev Pth := C(unitInterval, ℂ)

scoped instance : MeasurableSpace Pth := borel Pth
scoped instance : BorelSpace Pth := ⟨rfl⟩

/-- `β` is the canonical representative of the curve `B`, which misses `∞`. -/
def Lk (β : Pth) (B : Curve) : Prop := ∀ t : unitInterval, pt (β t) = B.run t

abbrev pj (t : ℝ) : unitInterval := projIcc 0 1 zero_le_one t

/-- The line of a path: a horizontal ray to the left, the path, a horizontal ray to the right; `j` turns up. -/
def ln (β : Pth) (j : ℤ) (t : ℝ) : ℂ := deck j (β (pj t) + ((t - pj t : ℝ) : ℂ))

theorem Lk.val {β : Pth} {B : Curve} (h : Lk β B) {t : ℝ} (ht : t ∈ unitInterval) : value (B.run t) = β ⟨t, ht⟩ := by
  rw [← h ⟨t, ht⟩]; rfl

theorem Lk.ne {β : Pth} {B : Curve} (h : Lk β B) {t : ℝ} (ht : t ∈ unitInterval) : B.run t ≠ OnePoint.infty := by
  rw [← h ⟨t, ht⟩]; exact OnePoint.coe_ne_infty _

theorem Lk.off {β : Pth} {B : Curve} (h : Lk β B) : pole ∉ B.trace := fun ⟨_, ht, he⟩ => h.ne ht he

theorem Lk.ext_eq {β : Pth} {B : Curve} (h : Lk β B) (t : ℝ) : N79_1Cross.ext B t = β (pj t) + ((t - pj t : ℝ) : ℂ) := by
  have h0 : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  unfold N79_1Cross.ext
  split_ifs with a b
  · rw [show pj t = ⟨0, h0⟩ from projIcc_of_le_left _ a.le, show B.start = B.run 0 from rfl, h.val h0]; simp
  · rw [show pj t = ⟨t, not_lt.1 a, b⟩ from projIcc_of_mem _ ⟨not_lt.1 a, b⟩, h.val ⟨not_lt.1 a, b⟩]; simp
  · rw [show pj t = ⟨1, h1⟩ from projIcc_of_right_le _ (not_le.1 b).le, show B.finish = B.run 1 from rfl, h.val h1]

theorem Lk.pos_eq {β : Pth} {B : Curve} (h : Lk β B) (m : ℝ) (j : ℤ) : ((line m B).translate j).pos = ln β j := by
  funext t
  show deck j (N79_1Cross.ext B t) = _
  rw [h.ext_eq]; rfl

theorem deck_eq (j : ℤ) (z : ℂ) : deck j z = z + fullTurn * j * Complex.I := rfl

theorem deck_re (j : ℤ) (z : ℂ) : (deck j z).re = z.re := by simp [deck]

theorem ln_lin (β : Pth) (j : ℤ) : Lin (ln β j) := by
  obtain ⟨M, hM⟩ := (isCompact_range β.continuous).isBounded.exists_norm_le
  have h1 : ∀ t : ℝ, |(β (pj t)).re| ≤ M := fun t => (Complex.abs_re_le_norm _).trans (hM _ ⟨_, rfl⟩)
  have h2 : ∀ t : ℝ, (ln β j t).re = (β (pj t)).re + (t - pj t) := fun t => by rw [ln, deck_re]; simp
  refine ⟨?_, ?_, ?_⟩
  · unfold ln deck
    have : Continuous pj := continuous_projIcc
    fun_prop
  · refine tendsto_atBot_mono (g := fun t => (ln β j t).re) (f := fun t => t + M) (fun t => ?_) (show Tendsto (fun t : ℝ => t + M) atBot atBot from tendsto_atBot_add_const_right atBot M tendsto_id)
    rw [h2]
    have := (pj t).2.1; have := (abs_le.1 (h1 t)).2; show _ ≤ t + M; linarith
  · refine tendsto_atTop_mono (f := fun t => t - (M + 1)) (g := fun t => (ln β j t).re) (fun t => ?_) (show Tendsto (fun t : ℝ => t - (M + 1)) atTop atTop from tendsto_atTop_add_const_right atTop (-(M + 1)) tendsto_id)
    rw [h2]
    have := (pj t).2.2; have := (abs_le.1 (h1 t)).1; show t - (M + 1) ≤ _; linarith

variable {Ω : Type*} [MeasurableSpace Ω]

theorem ev_meas {β : Ω → Pth} (h : Measurable β) (t : unitInterval) : Measurable fun ω => β ω t :=
  (ContinuousEvalConst.continuous_eval_const t).measurable.comp h

theorem ln_fam {β : Ω → Pth} (h : Measurable β) (j : ℤ) : Fam fun ω => ln (β ω) j where
  lin ω := ln_lin _ _
  meas t := by
    unfold ln deck
    exact ((ev_meas h _).add_const _).add_const _

theorem Lk.lineSet {β : Pth} {B : Curve} (h : Lk β B) (j : ℤ) : lineSet B (fullTurn * j * Complex.I) = range (ln β j) := by
  unfold N79_1Cross.lineSet
  congr 1
  funext t
  rw [h.ext_eq]; rfl

/-- **Two lines share a piece exactly when a rational piece of the first is inside the second.** -/
theorem shared_iff {m : ℝ} {a b : Curve} {β β' : Pth} (ha : Good m a) (hb : Good m b) (h : Lk β a) (h' : Lk β' b) (i k : ℤ) :
    ((line m a).translate i).sharedAny ((line m b).translate k) ↔ ∃ s u : ℚ, s < u ∧ ∀ t ∈ Icc (s : ℝ) u, ln β i t ∈ range (ln β' k) := by
  rw [N79_1Cross.sharedAny_iff ha hb]
  have e : ∀ t, sph a (fullTurn * i * Complex.I) t = pt (ln β i t) := by
    intro t
    rw [N79_1Cross.sph_eq_pt ha fun h0 => ?_, h.ext_eq]
    · rfl
    · obtain ⟨h1, h2⟩ := N79_1Cross.sph_infty ha h0
      exact h.ne h1 h2
  have hi : Function.Injective (ln β i) := by
    intro s t hst
    refine N79_1Cross.injective_sph ha (N79_1Cross.shift_re i) ?_
    rw [e, e, hst]
  rw [h.lineSet, h'.lineSet]
  constructor
  · rintro (h1 | h1 | h1 | ⟨γ, hγ, h1⟩)
    · exact absurd h1.1 h.off
    · exact absurd h1.1 h.off
    · exact absurd h1.1 h'.off
    · obtain ⟨s, u, hsu, h2⟩ := N79_1Cross.exists_interval ha (N79_1Cross.shift_re i) γ hγ fun v => by
        obtain ⟨t, ht⟩ := (h1 v).1
        exact ⟨t, by rw [e, ht]⟩
      obtain ⟨p, hp, hp'⟩ := exists_rat_btwn hsu
      obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hp'
      refine ⟨p, q, by exact_mod_cast hq, fun t ht => ?_⟩
      have h3 : sph a (fullTurn * i * Complex.I) t ∈ sph a (fullTurn * i * Complex.I) '' Icc s u :=
        ⟨t, ⟨hp.le.trans ht.1, ht.2.trans hq'.le⟩, rfl⟩
      rw [h2] at h3
      obtain ⟨v, hv⟩ := h3
      rw [e] at hv
      rw [← OnePoint.coe_injective hv]
      exact (h1 v).2
  · rintro ⟨s, u, hsu, h1⟩
    have hsu' : (0 : ℝ) < u - s := by rw [sub_pos]; exact_mod_cast hsu
    refine .inr (.inr (.inr ⟨⟨fun v => ln β i (s + (u - s) * v), (ln_lin β i).cont.comp (by fun_prop)⟩, fun v w hvw => ?_, fun v => ⟨⟨_, rfl⟩, h1 _ ?_⟩⟩))
    · have := hi hvw
      exact Subtype.ext (mul_left_cancel₀ hsu'.ne' (by linarith))
    · have := v.2.1; have := v.2.2
      constructor <;> nlinarith

theorem shared_meas {γ δ : Ω → ℝ → ℂ} (h : Fam γ) (h' : Fam δ) : MeasurableSet {ω | ∃ s u : ℚ, s < u ∧ ∀ t ∈ Icc (s : ℝ) u, γ ω t ∈ range (δ ω)} := by
  have e : {ω | ∃ s u : ℚ, s < u ∧ ∀ t ∈ Icc (s : ℝ) u, γ ω t ∈ range (δ ω)} =
      ⋃ s : ℚ, ⋃ u : ℚ, ⋃ _ : s < u, ⋂ q : ℚ, ⋂ _ : (s : ℝ) < q ∧ (q : ℝ) < u, {ω | γ ω q ∈ range (δ ω)} := by
    ext ω
    simp only [mem_iUnion, mem_iInter]
    constructor
    · rintro ⟨s, u, hsu, h1⟩
      exact ⟨s, u, hsu, fun q hq => h1 q ⟨hq.1.le, hq.2.le⟩⟩
    · rintro ⟨s, u, hsu, h1⟩
      refine ⟨s, u, hsu, ?_⟩
      exact N79_1FedBev.rat_closed (S := {t | γ ω t ∈ range (δ ω)}) ((h'.lin ω).closed.preimage (h.lin ω).cont) (by exact_mod_cast hsu)
        fun r h2 h3 => h1 r ⟨h2, h3⟩
  rw [e]
  exact .iUnion fun s => .iUnion fun u => .iUnion fun _ => .iInter fun q => .iInter fun _ => (measurable_id.prodMk (h.meas q)) h'.code.mem

end IGBlueprint.Lib.N78_CcdFin
