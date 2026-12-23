import IGBlueprint.Lib.N14_1FinTrcFwdSpl
import IGBlueprint.Lib.N14_1FinTrcFwdLow
import IGBlueprint.Lib.N14_1FinTrcTrfLow
import IGBlueprint.Lib.N14_1FinTrcRomSlt
import IGBlueprint.Lib.N42_1FinGeo

/-!
# The low route behind a slit

A chord of the region between a curve `X` and the wall, from `∞` to `0`, is stopped at its first visit of the level `-b`. Below this place the way to the
wall is clear.
* `Sto`: the chart `f` of the region, the chart `Z` of the slit `q`, the place `ζ₀` of the tip.
* `Sto.land`: a point of the wall below the level `-b` is on the bank behind the slit.
* `Sto.stay`: a connected set off the slit and the curve is in the region behind the slit if it meets it.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N14_1FinTrcFwd
open IGBlueprint
open IGBlueprint.Lib.N10_7Fin (Zp)
open IGBlueprint.Lib.N14_1FinTrcRom (iv path_set)

attribute [-instance] curveTopology

local notation "I" => unitInterval

variable {s : Side} {X q : Curve} {f Z : SphereMap} {b φ : ℝ} {ζ₀ : ℂ}

/-- A chord which is stopped at its first visit of the level `-b`. -/
structure Sto (s : Side) (X : Curve) (f Z : SphereMap) (q : Curve) (b φ : ℝ) (ζ₀ : ℂ) : Prop where
  dom : Dom s X f
  geo : N42_1Fin.Geo Z q
  zp : Zp Z
  tip : ∀ p ∈ closure half, Z p = q.finish → p = pt 0
  slit : ∀ p ∈ q.trace, f p = logPoint ζ₀ ∨ high (-b) (f p)
  fin : f q.finish = logPoint ζ₀
  mem : ζ₀ ∈ Zone s φ
  im0 : 0 < ζ₀.im
  im1 : ζ₀.im < π
  re : ζ₀.re = -b
  clear : ∀ ζ ∈ Zone s φ, -b - 1 ≤ ζ.re → ζ.re ≤ -b → logPoint ζ ∉ X.trace

theorem sgn_ne (i : Side) : i.sign ≠ 0 := by cases i <;> simp [Side.sign]

theorem log_half {ζ : ℂ} (h0 : 0 < ζ.im) (h1 : ζ.im < π) : logPoint ζ ∈ half :=
  ⟨_, by show 0 < (Complex.exp ζ).im; rw [Complex.exp_im]; exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi h0 h1), rfl⟩

theorem high_log {ζ : ℂ} {h : ℝ} : high h (logPoint ζ) ↔ h < ζ.re := by
  constructor
  · rintro (e | ⟨-, e⟩)
    · exact absurd e (OnePoint.coe_ne_infty _)
    · rwa [N10_7Fin.level_logPoint] at e
  · exact fun e => .inr ⟨fun e' => Complex.exp_ne_zero ζ (OnePoint.coe_injective e'), by rwa [N10_7Fin.level_logPoint]⟩

/-- The point of the wall at the level `h`. -/
def wal (s : Side) (h : ℝ) : ℂ := ⟨h, bankCoord s⟩

theorem wal_eq (s : Side) (h : ℝ) : logPoint (wal s h) = realPt (s.sign * Real.exp h) := by
  exact congrArg pt (N9_3Fin.exp_bank (s := s) (z := wal s h) rfl)

namespace Sto

theorem tip_half (h : Sto s X f Z q b φ ζ₀) : logPoint ζ₀ ∈ half := log_half h.im0 h.im1

theorem fin_half (h : Sto s X f Z q b φ ζ₀) : q.finish ∈ half := by
  have h1 : q.finish ∈ closure half := h.geo.sub ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  have h2 := h.tip_half
  rw [← h.fin] at h2
  have hX : f q.finish ∉ X.trace := h.fin ▸ h.clear ζ₀ h.mem (by linarith [h.re]) h.re.le
  rcases N7_3Fin.closed_cases h1 with h3 | h3 | ⟨x, h3⟩
  · exact h3
  · rw [h3, h.dom.f1] at h2; exact absurd (N17_2Chart.mem_half.1 h2) (lt_irrefl _)
  · rw [h3] at h2 hX
    rcases ray_or x s with rfl | hx | hx
    · rw [N7_3Fin.realPt_zero, h.dom.f0] at h2; exact absurd h2 N42_1Fin.pole_not_half
    · exact absurd (open_sub X (h.dom.crv ▸ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ : f (realPt x) ∈ X.openTrace)) hX
    · exact absurd h2 (ray_pt (h.dom.ray ▸ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ : f (realPt x) ∈ s.physicalRay)).2.2

/-- The level on the wall, read in the chart `f`. -/
theorem low_of (h : Sto s X f Z q b φ ζ₀) {y y₀ : ℝ} {l : ℝ} (hy : y ∈ s.opp.ray) (hy₀ : y₀ ∈ s.opp.ray) (e : f (realPt y₀) = logPoint (wal s l))
    (hle : |y₀| ≤ |y|) : ∃ r ≤ l, f (realPt y) = logPoint (wal s r) := by
  have h1 : f (realPt y) ∈ s.physicalRay := h.dom.ray ▸ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  obtain ⟨r, hr, e'⟩ := h1
  have h2 := h.dom.wall_order hy₀ hy (e.trans (wal_eq s l)) e'.symm hle
  have h3 : 0 < |r| := abs_pos.2 (ray_ne hr)
  rw [abs_mul, sgn_abs, one_mul, abs_of_pos (Real.exp_pos _)] at h2
  refine ⟨Real.log |r|, (Real.log_le_iff_le_exp h3).2 h2, ?_⟩
  rw [wal_eq, Real.exp_log h3, ← e']
  congr 1
  cases s <;> simp only [Side.ray, Side.sign, mem_ofPred_eq] at hr ⊢
  · rw [abs_of_neg (by linarith)]; ring
  · rw [abs_of_pos (by linarith)]; ring

theorem not_slit (h : Sto s X f Z q b φ ζ₀) {p : Sph} {r : ℝ} (hr : r < -b) (e : f p = logPoint (wal s r)) : p ∉ q.trace := fun hp => by
  have h0 : ¬ f p ∈ half := by
    rw [e, wal_eq]; exact real_not _
  rcases h.slit p hp with h1 | h1
  · exact h0 (h1 ▸ h.tip_half)
  · rw [e, high_log] at h1; exact lt_asymm h1 hr

/-- **The landing.** -/
theorem land (h : Sto s X f Z q b φ ζ₀) {l y₀ : ℝ} (hl : l < -b) (hy₀ : y₀ ∈ s.opp.ray) (e : f (realPt y₀) = logPoint (wal s l)) :
    ∃ x ∈ s.opp.ray, Z (realPt x) = realPt y₀ := by
  set i := s.opp with hi
  have sg : ∀ {y : ℝ}, 0 ≤ i.sign * y → i.sign * y = |y| := fun {y} hy => by rw [← abs_of_nonneg hy, abs_mul, sgn_abs, one_mul]
  have hy1 : i.sign * y₀ = |y₀| := sg (le_of_lt hy₀)
  set T : Set Sph := realPt '' {x | 0 ≤ i.sign * x}
  have hT : IsPreconnected (insert pole T) := by
    have h1 : IsPreconnected T := ((convex_Ici (0 : ℝ)).linear_preimage (LinearMap.mulLeft ℝ i.sign)).isPreconnected.image _
      (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousOn
    refine h1.subset_closure (subset_insert _ _) (insert_subset ?_ subset_closure)
    have h2 : Tendsto (fun n : ℕ => realPt (i.sign * n)) atTop (𝓝 pole) := by
      have h3 : Tendsto (fun n : ℕ => ((i.sign * n : ℝ) : ℂ)) atTop (cocompact ℂ) := by
        rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
        refine tendsto_natCast_atTop_atTop.congr fun n => ?_
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, sgn_abs, one_mul, abs_of_nonneg n.cast_nonneg]
      rw [← Filter.coclosedCompact_eq_cocompact] at h3
      exact OnePoint.tendsto_coe_infty.comp h3
    refine mem_closure_of_tendsto h2 (Eventually.of_forall fun n => ⟨_, ?_, rfl⟩)
    show 0 ≤ i.sign * (i.sign * n)
    have : i.sign * i.sign = 1 := by cases i <;> simp [Side.sign]
    rw [← mul_assoc, this, one_mul]; exact n.cast_nonneg
  have hTc : insert pole T ⊆ closure half := insert_subset N17_2Chart.pole_mem (by rintro _ ⟨x, -, rfl⟩; exact N2_9.realPt_mem_closure_half x)
  have hTi := (hT.image Z (h.geo.cont.mono hTc))
  set S₁ : Set Sph := q.trace ∪ realPt '' {y | 0 ≤ i.sign * y ∧ |y| ≤ |y₀|}
  set S₂ : Set Sph := {p | p = pole ∨ ∃ y : ℝ, |y₀| ≤ i.sign * y ∧ p = realPt y}
  have c1 : IsClosed S₁ := by
    refine (isCompact_Icc.image_of_continuousOn (N11_3Fin.run_cont q)).isClosed.union (IsCompact.isClosed ?_)
    refine IsCompact.image ?_ (OnePoint.continuous_coe.comp Complex.continuous_ofReal)
    refine (isCompact_Icc (a := -|y₀|) (b := |y₀|)).of_isClosed_subset ?_ fun y hy => abs_le.1 hy.2
    exact (isClosed_le continuous_const (continuous_const.mul continuous_id)).inter (isClosed_le continuous_abs continuous_const)
  have c2 : IsClosed S₂ := by
    refine (OnePoint.isClosed_iff_of_mem (show pole ∈ S₂ from .inl rfl)).2 ?_
    have : (OnePoint.some ⁻¹' S₂ : Set ℂ) = {z | z.im = 0 ∧ |y₀| ≤ i.sign * z.re} := by
      ext z
      constructor
      · rintro (e1 | ⟨y, hy, e1⟩)
        · exact absurd e1 (OnePoint.coe_ne_infty _)
        · have : z = (y : ℂ) := OnePoint.coe_injective e1
          rw [this]; exact ⟨Complex.ofReal_im _, by rwa [Complex.ofReal_re]⟩
      · rintro ⟨h1, h2⟩
        exact .inr ⟨z.re, h2, congrArg pt (Complex.ext (by simp) (by simp [h1]))⟩
    rw [this]
    exact (isClosed_eq Complex.continuous_im continuous_const).inter (isClosed_le continuous_const (continuous_const.mul Complex.continuous_re))
  have cov : Z '' insert pole T ⊆ S₁ ∪ S₂ := by
    rintro _ ⟨p, rfl | ⟨x, hx, rfl⟩, rfl⟩
    · exact .inr (.inl h.geo.inf)
    · rcases (show 0 ≤ i.sign * x from hx).eq_or_lt with h1 | h1
      · have : x = 0 := by
          exact (mul_eq_zero.1 h1.symm).resolve_left (sgn_ne i)
        rw [this, N7_3Fin.realPt_zero, h.geo.tip]
        exact .inl (.inl ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)
      · rcases h.geo.bd i x h1 with h2 | ⟨y, hy, h2⟩
        · exact .inl (.inl h2)
        · rw [h2]
          rcases le_total |y| |y₀| with h3 | h3
          · exact .inl (.inr ⟨y, ⟨le_of_lt hy, h3⟩, rfl⟩)
          · exact .inr (.inr ⟨y, by rw [sg (le_of_lt hy)]; exact h3, rfl⟩)
  obtain ⟨_, ⟨p, hp, rfl⟩, p1, p2⟩ := isPreconnected_closed_iff.1 hTi S₁ S₂ c1 c2 cov
    ⟨Z (pt 0), ⟨pt 0, .inr ⟨0, by simp, N7_3Fin.realPt_zero⟩, rfl⟩, .inl (h.geo.tip ▸ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)⟩
    ⟨Z pole, ⟨pole, .inl rfl, rfl⟩, .inl h.geo.inf⟩
  have key : Z p = realPt y₀ := by
    rcases p2 with p2 | ⟨y, hy, p2⟩
    · rcases p1 with p1 | ⟨y, -, p1⟩
      · exact absurd (p2 ▸ p1) h.geo.fin
      · exact absurd (p1.trans p2) (OnePoint.coe_ne_infty _)
    · have hy2 : 0 < i.sign * y := (abs_pos.2 (ray_ne hy₀)).trans_le hy
      rcases p1 with p1 | ⟨y', ⟨h1, h2⟩, p1⟩
      · obtain ⟨r, hr, e1⟩ := h.low_of (y := y) hy2 hy₀ e (by rw [← sg hy2.le]; exact hy)
        exact absurd (p2 ▸ p1) (h.not_slit (hr.trans_lt hl) e1)
      · have : y' = y := Complex.ofReal_injective (OnePoint.coe_injective (p1.trans p2))
        subst this
        rw [p2]; congr 1
        exact ray_eq (s := i) hy2 hy₀ (le_antisymm h2 (by rwa [sg hy2.le] at hy))
  rcases hp with rfl | ⟨x, hx, rfl⟩
  · rw [h.geo.inf] at key; exact absurd key.symm (OnePoint.coe_ne_infty _)
  · refine ⟨x, show 0 < i.sign * x from lt_of_le_of_ne hx fun h1 => ?_, key⟩
    have : x = 0 := by
      exact (mul_eq_zero.1 h1.symm).resolve_left (sgn_ne i)
    rw [this, N7_3Fin.realPt_zero, h.geo.tip] at key
    exact real_not _ (key ▸ h.fin_half)

/-- **A connected set off the slit and the curve, which meets the region behind the slit, is in it.** -/
theorem stay (h : Sto s X f Z q b φ ζ₀) {C : Set Sph} (hC : IsPreconnected C) (hh : C ⊆ half) (hS : ∀ p ∈ q.trace, f p ∉ C) (hX : ∀ p ∈ C, p ∉ X.trace)
    (hm : (C ∩ (f ∘ Z) '' half).Nonempty) : C ⊆ (f ∘ Z) '' half := by
  have hz : Zp (f ∘ Z) := N10_4Fin.zp_comp h.dom.cht h.zp
  have h1 : IsClosed ((f ∘ Z) '' closure half) := (isClosed_closure.isCompact.image_of_continuousOn hz.cont).isClosed
  have h2 : C ∩ (f ∘ Z) '' closure half ⊆ (f ∘ Z) '' half := by
    rintro _ ⟨hc, p, hp, rfl⟩
    rcases N7_3Fin.closed_cases hp with h3 | h3 | ⟨x, h3⟩
    · exact ⟨p, h3, rfl⟩
    · have h4 := hh hc
      rw [h3, Function.comp_apply, h.geo.inf, h.dom.f1] at h4
      exact absurd (N17_2Chart.mem_half.1 h4) (lt_irrefl _)
    · exfalso
      rw [h3] at hc
      by_cases hx : x = 0
      · rw [hx, N7_3Fin.realPt_zero, Function.comp_apply, h.geo.tip] at hc
        exact hS _ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩ hc
      · obtain ⟨i, hi⟩ : ∃ i : Side, x ∈ i.ray := by
          rcases ray_or x s with h4 | h4 | h4
          · exact absurd h4 hx
          · exact ⟨_, h4⟩
          · exact ⟨_, h4⟩
        rcases h.geo.bd i x hi with h4 | ⟨y, hy, h4⟩
        · exact hS _ h4 hc
        · rw [Function.comp_apply, h4] at hc
          rcases side_or i s with rfl | rfl
          · exact hX _ hc (open_sub X (h.dom.crv ▸ ⟨_, ⟨y, hy, rfl⟩, rfl⟩))
          · exact (ray_pt (h.dom.ray ▸ ⟨_, ⟨y, hy, rfl⟩, rfl⟩ : f (realPt y) ∈ s.physicalRay)).2.2 (hh hc)
  intro r hr
  by_contra hn
  obtain ⟨p, hp, hp1, hp2⟩ := hC _ _ hz.isOpen_image h1.isOpen_compl (fun p hp => by
    by_cases h3 : p ∈ (f ∘ Z) '' closure half
    · exact .inl (h2 ⟨hp, h3⟩)
    · exact .inr h3) hm ⟨r, hr, fun h3 => hn (h2 ⟨hr, h3⟩)⟩
  exact hp2 (image_mono subset_closure hp1)

end Sto
end IGBlueprint.Lib.N14_1FinTrcFwd
