import IGBlueprint.Lib.N72_9FinCovLft
import IGBlueprint.Lib.N66_2FinMir

/-!
# Node 72.9, `CoverStep`: the reflection

`swept_neg`: the path with the opposite driver is `Swept` too. `mirror_ax`, `proj_mirror`: the reflection on the cover.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal ComplexConjugate

namespace IGBlueprint.Lib.N72_9FinCov
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_9Fin.Cut
open IGBlueprint.Lib.N72_2Fin (Whole)
open IGBlueprint.Lib.N72_2Fin.Fo (w_gen w_tip)

theorem conj_cis (y : ℝ) : conj (cis y) = cis (-y) := by
  unfold cis
  rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  congr 1; push_cast; ring

theorem argOf_conj {a : ℝ} {z : ℂ} (h : ArgOf a z) : ArgOf (-a) (conj z) := by
  refine ⟨fun e => h.1 (by simpa using congrArg conj e), ?_⟩
  rw [Complex.norm_conj, ← conj_cis]
  conv_lhs => rw [h.2]
  rw [map_mul, Complex.conj_ofReal]

variable {r r' : Radial} {T : ℝ≥0}

/-- **The reflected path.** -/
theorem swept_neg (hW : r'.W = fun t => -r.W t) (hl : r'.life = r.life) (h : Swept r T) : Swept r' T := by
  have hr := h.whole
  have htip : ∀ t, r'.tip t = conj (r.tip t) := fun t => by
    show radialTip r'.W t = _
    rw [hW]; exact N66_2Fin.tip_neg hr.cont (w_gen hr t)
  have hdom : ∀ t z, z ∈ r'.dom t ↔ conj z ∈ r.dom t := fun t z => by
    show z ∈ radialDomain r'.W t ↔ _
    rw [hW]; exact N66_2Fin.domain_neg
  have htr : ∀ t z, z ∈ r'.trace t ↔ conj z ∈ r.trace t := fun t z => by
    constructor
    · rintro ⟨s, hs, rfl⟩; exact ⟨s, hs, by rw [htip, Complex.conj_conj]⟩
    · rintro ⟨s, hs, e⟩; exact ⟨s, hs, by rw [htip, e, Complex.conj_conj]⟩
  have hct : Continuous r'.tip := by
    rw [show r'.tip = fun t => conj (r.tip t) from funext htip]; exact Complex.continuous_conj.comp (w_tip hr)
  have hcl : ∀ t y, cis y ∈ closure (r'.dom t) → cis (-y) ∈ closure (r.dom t) := fun t y hy => by
    have h1 : MapsTo conj (r'.dom t) (r.dom t) := fun z hz => (hdom t z).1 hz
    rw [← conj_cis]
    exact h1.closure Complex.continuous_conj hy
  refine ⟨⟨hl.trans hr.life, ⟨hct.continuousOn, fun t _ => ?_⟩, ?_, by rw [hW]; exact hr.cont.neg⟩, fun y => ?_, fun y y' h1 h2 => ?_, fun t ht => ?_⟩
  · rw [hW]; exact N66_2Fin.gen_neg hr.cont fun s _ => w_gen hr s
  · rw [show r'.tip = fun t => conj (r.tip t) from funext htip]
    have := (Complex.continuous_conj.tendsto 0).comp hr.lim
    rwa [map_zero] at this
  · rw [htr, conj_cis]; exact h.all _
  · have := h.touch _ _ (hcl T y h1) (hcl T y' h2)
    rw [← conj_cis, ← conj_cis] at this
    simpa using congrArg conj this
  · obtain ⟨ω, w1, w2⟩ := h.arg t ht
    refine ⟨fun z => -ω (conj z), (w1.comp Complex.continuous_conj.continuousOn fun z hz => (htr t z).1 hz).neg, fun z hz => ?_⟩
    have := argOf_conj (w2 _ ((htr t z).1 hz))
    rwa [Complex.conj_conj] at this

theorem mirror_kp (v : ℂ) : mirror (kp v) = kp (conj v) := by
  rcases eq_or_ne v 0 with rfl | hv
  · rw [map_zero, kp_zero]; rfl
  · rw [kp_eq hv, kp_eq (by simpa using hv)]
    show pt (-(star _)) = _
    congr 1
    unfold coverTurn
    show -(conj (-Complex.I / v)) = _
    rw [map_div₀, map_neg, Complex.conj_I]; ring

theorem mirror_ax (y : ℝ) : mirror (ax y) = ax (-y) := by
  unfold ax
  rw [mirror_kp, map_mul, Complex.conj_I, Complex.conj_ofReal]
  congr 1; push_cast; ring

theorem mirror_source : mirror (pt 0) = pt 0 := by show pt (-(star 0)) = _; simp

theorem proj_mirror (x : Sph) : coneProjection (mirror x) = atInfinity conj (coneProjection x) := by
  by_cases h : x = pt 0
  · rw [h, mirror_source, proj_source]; show _ = pt (conj 0); rw [map_zero]
  · rw [← kp_kv h, mirror_kp, proj_kp, proj_kp, Complex.exp_conj]; rfl

theorem conj_cont : Continuous (atInfinity conj) := by
  have : atInfinity conj = mirror ∘ dilation (-1) := by
    funext x
    induction x using OnePoint.rec with
    | infty => rfl
    | coe z => show pt (conj z) = pt (-(star (((-1 : ℝ) : ℂ) * z))); congr 1; simp
  rw [this]
  exact N1_1.iso_mirror.continuous.comp (N61_1.continuous_dilation (k := -1) (by norm_num))

theorem mirror_invol (x : Sph) : mirror (mirror x) = x := N1_1.mirror_mirror x

theorem proj_mirror_cont {S : Set Sph} (h : ContinuousOn coneProjection S) : ContinuousOn coneProjection (mirror '' S) := by
  have h1 : ContinuousOn (fun x => atInfinity conj (coneProjection (mirror x))) (mirror '' S) := by
    refine conj_cont.comp_continuousOn (h.comp N1_1.iso_mirror.continuous.continuousOn ?_)
    rintro _ ⟨z, hz, rfl⟩; rw [mirror_invol]; exact hz
  refine h1.congr fun x _ => ?_
  show coneProjection x = atInfinity conj (coneProjection (mirror x))
  rw [← proj_mirror, mirror_invol]

end IGBlueprint.Lib.N72_9FinCov
