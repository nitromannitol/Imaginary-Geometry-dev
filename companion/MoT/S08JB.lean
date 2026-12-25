import MoT.S07IA
import MoT.S08BD
import MoT.S03F1A
import MoT.S08FH

/-!
# Piece 8j, part B: one ray

`Ray a`: the almost sure facts on one ray. After this there is no probability in the geometry.
* `gapOf`: the gap of the collisions around a time; `cutOf`: the coordinate of the cut in one chart of the component of the gap;
* `gD`, `jD`: the Borel functions of piece 8f for the disk;
* `flow_self`, `flow_flow`: the reverse flow composes; `flow_apart`: an earlier domain misses the present component.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal Real Classical

namespace MoT.S08J
open Anc6 Anc7 Anc8 S08C S08D S08E S07I

/-- The almost sure facts on one ray. -/
structure Ray (a : PlaneRay) : Prop where
  ln : N37_4Fin.Ln a
  contX : Continuous a.X
  early : ∀ m, ∃ v ∈ collisions a, v < m

variable {a : PlaneRay}

namespace Ray
variable (H : Ray a)
include H

theorem gen : a.generated := H.ln.fine.gen
theorem contU : Continuous a.U := (N20_0.continuous_of_generated H.gen).1
theorem mem (t : ℝ) : a.X t ∈ Icc 0 (2 * π) := ((H.gen t).2.2.2 t le_rfl).1
theorem col : repeatTimes a.η = collisions a := repeatTimes_eq H.ln
theorem closed : IsClosed (collisions a) := H.col ▸ isClosed_repeatTimes H.ln
theorem contP : Continuous fun t => cis (a.w t) := by
  simp only [N29_6Fin.cis_w]
  exact S03F1.continuous_cis.comp H.contU.neg

end Ray

/-! ### The separation -/

/-- The chord distance of the two marks at the reverse time `t`. -/
def sepR (a : PlaneRay) (t : ℝ) : ℝ := ‖rayTip a t - rayForce a t‖

theorem rayForce_eq (a : PlaneRay) (t : ℝ) : rayForce a t = rayTip a t * cis (-a.X (-t)) := by
  unfold rayForce rayTip PlaneRay.v
  rw [← N29_6Fin.cis_add]; rfl

theorem sepR_eq (a : PlaneRay) (t : ℝ) : sepR a t = ‖1 - cis (-a.X (-t))‖ := by
  unfold sepR
  rw [rayForce_eq, show rayTip a t - rayTip a t * cis (-a.X (-t)) = rayTip a t * (1 - cis (-a.X (-t))) by ring, norm_mul]
  unfold rayTip
  rw [ArcNonconstancy.norm_cis, one_mul]

theorem Ray.sep_zero (H : Ray a) (t : ℝ) : sepR a t = 0 ↔ -t ∈ collisions a := by
  rw [sepR_eq, norm_eq_zero, sub_eq_zero]
  have h := H.mem (-t)
  constructor
  · intro h1
    unfold cis at h1
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h1.symm
    have h2 : a.X (-t) = -n * (2 * π) := by
      have h3 := congrArg Complex.im hn
      simp at h3
      linarith
    have hp := Real.pi_pos
    have h4 : 0 ≤ -n := by
      have : (0 : ℝ) ≤ -(n : ℝ) := by
        by_contra h5; have := h.1; rw [h2] at this; nlinarith
      exact_mod_cast this
    have h5 : -n ≤ 1 := by
      have : -(n : ℝ) ≤ 1 := by
        by_contra h5; have := h.2; rw [h2] at this; nlinarith
      exact_mod_cast this
    rcases (by omega : -n = 0 ∨ -n = 1) with h6 | h6
    · left; rw [h2, show -(n : ℝ) = ((-n : ℤ) : ℝ) by push_cast; ring, h6]; simp
    · right; rw [h2, show -(n : ℝ) = ((-n : ℤ) : ℝ) by push_cast; ring, h6]; simp
  · rintro (h1 | h1)
    · rw [h1]; simp [cis]
    · rw [h1]; unfold cis
      rw [show ((-(2 * π) : ℝ) : ℂ) * Complex.I = -(2 * π * Complex.I) by push_cast; ring, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]

theorem Ray.sep_cont (H : Ray a) : Continuous (sepR a) := by
  rw [funext (sepR_eq a)]
  exact (continuous_const.sub (S03F1.continuous_cis.comp (H.contX.comp continuous_neg).neg)).norm

/-! ### Gaps and charts -/

/-- `c` is the coordinate of the cut, in a chart of the component of the gap `(v₀, v₁)`. -/
def IsCutOf (a : PlaneRay) (v₀ v₁ : ℝ) (c : ℝ → ℝ) : Prop :=
  ∃ s₀ u₀ s₁ u₁ Ψ x₁ x₂, max s₀ u₀ = v₀ ∧ max s₁ u₁ = v₁ ∧ Consecutive a.tipLog s₀ u₀ s₁ u₁ ∧
    LensChart a.tipLog s₀ u₀ s₁ u₁ Ψ x₁ x₂ ∧ c = cutCoord x₁ x₂ s₁ u₁

/-- One choice of it for each gap. -/
def cutOf (a : PlaneRay) (v₀ v₁ : ℝ) : ℝ → ℝ := if h : ∃ c, IsCutOf a v₀ v₁ c then h.choose else 0

/-- The collision before and after a time. -/
def prevC (a : PlaneRay) (v : ℝ) : ℝ := sSup (collisions a ∩ Iic v)
def nextC (a : PlaneRay) (v : ℝ) : ℝ := sInf (collisions a ∩ Ici v)

theorem prev_eq {v₀ v₁ v : ℝ} (g : TimeGap (collisions a) v₀ v₁) (hv : v ∈ Ioo v₀ v₁) : prevC a v = v₀ :=
  IsGreatest.csSup_eq ⟨⟨g.left, hv.1.le⟩, fun c hc => not_lt.1 fun h => g.free c ⟨h, (show c ≤ v from hc.2).trans_lt hv.2⟩ hc.1⟩

theorem next_eq {v₀ v₁ v : ℝ} (g : TimeGap (collisions a) v₀ v₁) (hv : v ∈ Ioo v₀ v₁) : nextC a v = v₁ :=
  IsLeast.csInf_eq ⟨⟨g.right, hv.2.le⟩, fun c hc => not_lt.1 fun h => g.free c ⟨hv.1.trans_le (show v ≤ c from hc.2), h⟩ hc.1⟩

/-- A time which is no collision, before a collision, is in a gap. -/
theorem Ray.exists_gap (H : Ray a) {v c : ℝ} (hv : v ∉ collisions a) (hc : c ∈ collisions a) (hvc : v ≤ c) :
    ∃ v₀ v₁, TimeGap (collisions a) v₀ v₁ ∧ v ∈ Ioo v₀ v₁ ∧ v₁ ≤ c := by
  obtain ⟨d, hd, hdv⟩ := H.early v
  have h0 := (H.closed.inter isClosed_Iic).csSup_mem ⟨d, hd, hdv.le⟩ (⟨v, fun x hx => hx.2⟩ : BddAbove (collisions a ∩ Iic v))
  have h1 := (H.closed.inter isClosed_Ici).csInf_mem ⟨c, hc, hvc⟩ (⟨v, fun x hx => hx.2⟩ : BddBelow (collisions a ∩ Ici v))
  have e0 : prevC a v < v := lt_of_le_of_ne h0.2 fun h => hv (h ▸ h0.1)
  have e1 : v < nextC a v := lt_of_le_of_ne h1.2 fun h => hv (h ▸ h1.1)
  refine ⟨_, _, ⟨e0.trans e1, h0.1, h1.1, fun x hx hxc => ?_⟩, ⟨e0, e1⟩, csInf_le ⟨v, fun x hx => hx.2⟩ ⟨hc, hvc⟩⟩
  rcases le_total x v with h | h
  · exact hx.1.not_ge (le_csSup ⟨v, fun x hx => hx.2⟩ ⟨hxc, h⟩)
  · exact hx.2.not_ge (csInf_le ⟨v, fun x hx => hx.2⟩ ⟨hxc, h⟩)

/-- **The chosen chart of a gap.** -/
theorem Ray.exists_chart (H : Ray a) {v₀ v₁ : ℝ} (g : TimeGap (collisions a) v₀ v₁) : ∃ s₀ u₀ s₁ u₁ Ψ x₁ x₂,
    max s₀ u₀ = v₀ ∧ max s₁ u₁ = v₁ ∧ cutOf a v₀ v₁ = cutCoord x₁ x₂ s₁ u₁ ∧
      ∀ v ∈ Ioo v₀ v₁, Cut a a.tipLog s₀ u₀ s₁ u₁ Ψ x₁ x₂ v := by
  have hl := H.ln.fine.cont
  have he := H.ln.fine.exp
  rw [← H.col] at g
  have hx := g.left
  have hy := g.right
  rw [← range_max H.ln hl he] at hx hy
  obtain ⟨⟨x, hx⟩, rfl⟩ := hx
  obtain ⟨⟨y, hy⟩, rfl⟩ := hy
  dsimp only at g ⊢
  have h1 := (gap_iff H.ln hl he hx hy).1 g
  have c : Consecutive a.tipLog x.2 x.1 y.2 y.1 := ⟨hx, hy, (pair_order H.ln hl he hx hy).1 h1.1, fun z hz hzI =>
    h1.2 z hz ⟨(pair_order H.ln hl he hx hz).2 hzI.1, (pair_order H.ln hl he hz hy).2 hzI.2⟩⟩
  obtain ⟨Ψ, x₁, x₂, ch⟩ := exists_lensChart H.ln hl he hx hy g
  have hex : ∃ c, IsCutOf a (max x.1 x.2) (max y.1 y.2) c := ⟨_, _, _, _, _, Ψ, x₁, x₂, max_comm _ _, max_comm _ _, c, ch, rfl⟩
  obtain ⟨s₀, u₀, s₁, u₁, Ψ', x₁', x₂', e0, e1, c', ch', e⟩ := hex.choose_spec
  refine ⟨s₀, u₀, s₁, u₁, Ψ', x₁', x₂', e0, e1, ?_, fun v hv => ⟨H.ln, hl, he, c', ch', by rw [e0, e1]; exact hv⟩⟩
  rw [cutOf, dite_eq_left hex]; exact e

/-! ### The Borel functions of 8f -/

def gD : C(ℝ≥0, ℂ × ℝ) × ℂ → ℂ := S08F.chart_disk.choose
def jD : C(ℝ≥0, ℂ × ℝ) × ℝ≥0 → ℝ := S08F.chart_disk.choose_spec.choose
theorem measurable_gD : Measurable gD := S08F.chart_disk.choose_spec.choose_spec.1
theorem measurable_jD : Measurable jD := S08F.chart_disk.choose_spec.choose_spec.2.1

theorem read_disk {l : ℝ → ℂ} {s₀ u₀ s₁ u₁ : ℝ} {Ψ : ℂ → ℂ} {x₁ x₂ : ℝ → ℝ} {v : ℝ} (C : Cut a l s₀ u₀ s₁ u₁ Ψ x₁ x₂ v)
    {p : C(ℝ≥0, ℂ × ℝ)} (hp : ∀ s, p s = Sk08.aheadD a v s) :
    (∀ F : ℂ → ℂ, (∀ z ∈ S, F z ∈ D ∧ rayChart a (-v) (F z) = Complex.exp (Ψ z)) →
      ∀ z ∈ S, F (z + cutCoord x₁ x₂ s₁ u₁ v) = gD (p, z)) ∧
    ∀ r : ℝ≥0, v + r < max s₁ u₁ → cutCoord x₁ x₂ s₁ u₁ v - cutCoord x₁ x₂ s₁ u₁ (v + r) = jD (p, r) :=
  S08F.chart_disk.choose_spec.choose_spec.2.2 C p fun s _ => hp s

/-! ### The reverse flow -/

theorem flow_mem (ha : a.generated) {s t : ℝ} (h : s ≤ t) {z : ℂ} (hz : z ∈ D) : S07H.revFlow a s t z ∈ D := by
  have := (conf_flow ha h).maps
  rw [pts] at this; exact this hz

theorem flow_self (ha : a.generated) (t : ℝ) {z : ℂ} (hz : z ∈ D) : S07H.revFlow a t t z = z :=
  chart_inj ha t (flow_mem ha le_rfl hz) hz (chart_flow ha le_rfl hz)

theorem flow_flow (ha : a.generated) {s t u : ℝ} (h : s ≤ t) (h' : t ≤ u) {z : ℂ} (hz : z ∈ D) :
    S07H.revFlow a t u (S07H.revFlow a s t z) = S07H.revFlow a s u z := by
  refine chart_inj ha u (flow_mem ha h' (flow_mem ha h hz)) (flow_mem ha (h.trans h') hz) ?_
  rw [chart_flow ha h' (flow_mem ha h hz), chart_flow ha h hz, chart_flow ha (h.trans h') hz]

/-- **An earlier domain misses the present component**, if there is a collision in between. -/
theorem flow_apart {l : ℝ → ℂ} {s₀ u₀ s₁ u₁ : ℝ} {Ψ : ℂ → ℂ} {x₁ x₂ : ℝ → ℝ} {s t : ℝ} {F : ℂ → ℂ}
    (C : Cut a l s₀ u₀ s₁ u₁ Ψ x₁ x₂ (-t)) (B : Chart a Ψ (-t) F) (hst : s ≤ t) (h : max s₁ u₁ ≤ -s) :
    Disjoint (S07H.revFlow a s t '' D) (F '' S) := by
  have hgen : diskGenerated (a.inward (-t)).W (t - s).toNNReal := (step_at C.gen hst).1
  have h0 : (0 : ℂ) ∈ D := Metric.mem_ball_self one_pos
  have him : S07H.revFlow a s t '' D ⊆ connectedComponentIn (D \ (a.inward (-t)).tip '' Icc 0 (t - s).toNNReal) 0 := by
    refine (hgen.2.2.1.mapsTo.image_subset).trans_eq ?_
    exact hgen.2.2.2.2.2
  have hle : (max s₁ u₁ - -t).toNNReal ≤ (t - s).toNNReal := Real.toNNReal_le_toNNReal (by linarith)
  have hsub : S07H.revFlow a s t '' D ⊆ D \ (a.inward (-t)).tip '' Icc 0 (max s₁ u₁ - -t).toNNReal := fun z hz =>
    have h1 := connectedComponentIn_subset _ _ (him hz)
    ⟨h1.1, fun h2 => h1.2 (image_mono (Icc_subset_Icc_right hle) h2)⟩
  have hd := (conf_flow C.gen hst).diff.continuousOn
  rw [pts] at hd
  have hcon : IsPreconnected (S07H.revFlow a s t '' D) := (convex_ball _ _).isPreconnected.image _ hd
  refine disjoint_left.2 fun z hz hz' => B.zero_notMem C ?_
  obtain ⟨x, -, e⟩ := B.isComp C
  rw [e] at hz' ⊢
  rw [connectedComponentIn_eq hz']
  exact hcon.subset_connectedComponentIn hz hsub ⟨0, h0, flow_zero C.gen hst⟩

/-! ### Changing a chart -/

theorem freeEnd_congr {𝒟 : Anc6.Frame} {F F' : ℂ → ℂ} {U V : ℂ} (h : EqOn F' F S) (H : FreeEnd 𝒟 F U V) : FreeEnd 𝒟 F' U V := by
  have hr : points rightStrip ⊆ S := fun z hz => (mem_rightStrip.1 hz).1
  refine ⟨⟨H.conf.diff.congr h, H.conf.inj.congr h.symm, H.conf.maps.congr h.symm⟩, H.tip, H.force, H.ne, fun e => ?_, fun x hx y hy => ?_, ?_, ?_⟩
  · have := H.zero e
    show (0 : ℂ) ∉ F' '' S
    rw [h.image_eq]; exact this
  · obtain ⟨ζ, h1, h2, h3, h4⟩ := H.sides x hx y hy
    exact ⟨ζ, h1, h2, h3, h4.congr' (eventually_nhdsWithin_of_forall fun z hz => (h hz).symm)⟩
  · obtain ⟨ε, h1, h2⟩ := H.near
    exact ⟨ε, h1, by rwa [(h.mono hr).image_eq]⟩
  · obtain ⟨ε, h1, g, h2, h3, h4, h5⟩ := H.analytic
    exact ⟨ε, h1, g, h2, h3, h4, fun z hz hz' => (h hz).trans (h5 z hz hz')⟩

theorem runs_shift {x : ℝ → ℝ} {s s' : ℝ} (h : Runs x s s') (m : ℝ) : Runs (fun t => x t - m) s s' := by
  refine ⟨fun u hu v hv huv => sub_lt_sub_right (h.anti hu hv huv) m, h.cont.sub continuousOn_const, eq_univ_of_forall fun r => ?_⟩
  obtain ⟨t, ht, e⟩ := Runs.exists_eq h (r + m)
  exact ⟨t, ht, by show x t - m = r; rw [e]; ring⟩

/-- A translated strip chart. -/
theorem lens_shift {l : ℝ → ℂ} {s₀ u₀ s₁ u₁ : ℝ} {Ψ : ℂ → ℂ} {x₁ x₂ : ℝ → ℝ} (h : LensChart l s₀ u₀ s₁ u₁ Ψ x₁ x₂) (m : ℝ) :
    LensChart l s₀ u₀ s₁ u₁ (fun z => Ψ (z + m)) (fun t => x₁ t - m) (fun t => x₂ t - m) where
  diff := h.diff.comp (by fun_prop) fun z hz => add_mem_S m hz
  inj z hz w hw e := add_right_cancel (h.inj (add_mem_S m hz) (add_mem_S m hw) e)
  run₁ := runs_shift h.run₁ m
  run₂ := runs_shift h.run₂ m
  low s hs := (h.low s hs).comp (by simpa using tendsto_shift (x₁ s - m) 0 m)
  up u hu := (h.up u hu).comp (by simpa using tendsto_shift (x₂ u - m) π m)
  neg := h.neg.comp (S08B.tendsto_add_neg m)
  pos := h.pos.comp (S08B.tendsto_add_pos m)

end MoT.S08J
