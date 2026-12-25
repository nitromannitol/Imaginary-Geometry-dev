import MoT.S11C3D
import MoT.S13C2E

/-!
# 11.C3, part E: a Borel choice of the two charts

For each curve of a good Borel set `𝒢` the chart of the piece on the side `s` is chosen in a Borel way (13.C2). It is then normalized:
the point at distance `p` on the ray corresponds to the point at distance one in the chart (`lam`, `cht`), and the field in this
chart is `X`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open QuantumZipper (IsSimpleChord)
open IGBlueprint.Lib
open IGBlueprint.Lib.CurveBorel
open scoped Classical ENNReal

namespace MoT.S11C3

open Anc Sk11 S13C2

attribute [local instance] sphMetric sph_secondCountable polish_sph borel_sph

variable {γ : ℝ} {𝒢 : Set Curve} {s : Side} {c : Curve} {η : ℝ → ℂ}

/-- The two walls of the side `s` of one curve. -/
def wl (s : Side) (c : Curve) : Side → Curve := walls (sideOf s) fun _ : Fin 1 => c

theorem measurable_wl (s t : Side) : Measurable fun c => wl s c t := by
  by_cases h : t = s
  · subst h
    rw [show (fun c => wl t c t) = fun _ => rayCurve t from funext fun c => wall_ray t c]
    exact measurable_const
  · have h' : t = s.opp := by cases s <;> cases t <;> simp_all [Side.opp]
    subst h'
    rw [show (fun c => wl s c s.opp) = id from funext fun c => wall_opp s c]
    exact measurable_id

/-- The codes of one side. -/
theorem exists_code_sel (γ : ℝ) (s : Side) (h𝒢 : MeasurableSet 𝒢) (hg : ∀ c ∈ 𝒢, S13C0.GoodWalls (wl s c))
    (hp : ∀ c ∈ 𝒢, ∃ p, IsPiece half (wl s c) p) : ∃ (q : Curve → Code) (Φ : HField × Curve → HField), Measurable q ∧ Measurable Φ ∧
      ∀ c ∈ 𝒢, (∃ z, IsCode hWin (wl s c) z (q c)) ∧ ∀ g, Φ (g, c) = chg γ hWin (localCoord (q c).map) g := by
  have : StandardBorelSpace Curve := inferInstance
  choose D σ hD hσ hc hall using fun j => exists_sel (V := hWin) (measurable_wl s) h𝒢 hg (TopologicalSpace.denseSeq ℂ j)
  choose Φ hΦ hΦe using fun j => exists_field γ (hD j) (hσ j) (hc j)
  let P : ℕ → Curve → Prop := fun n c => c ∈ D n ∨ c ∉ ⋃ j, D j
  have hP : ∀ c, ∃ n, P n c := fun c => by
    by_cases h : c ∈ ⋃ j, D j
    · obtain ⟨n, hn⟩ := mem_iUnion.1 h; exact ⟨n, Or.inl hn⟩
    · exact ⟨0, Or.inr h⟩
  have hPm : ∀ n, MeasurableSet {c | P n c} := fun n => (hD n).union (MeasurableSet.iUnion hD).compl
  have hN : Measurable fun c => Nat.find (hP c) := measurable_find hP hPm
  refine ⟨fun c => σ (Nat.find (hP c)) c, fun x => Φ (Nat.find (hP x.2)) x, ?_, ?_, fun c h => ?_⟩
  · exact (measurable_from_prod_countable_right (f := fun x : ℕ × Curve => σ x.1 x.2) hσ).comp (hN.prodMk measurable_id)
  · exact (measurable_from_prod_countable_right (f := fun x : ℕ × (HField × Curve) => Φ x.1 x.2) hΦ).comp
      ((hN.comp measurable_snd).prodMk measurable_id)
  · have h1 : ∃ n, c ∈ D n := by
      obtain ⟨p, hp⟩ := hp c h
      have hU : IsOpen p.U := (hp.2 .left).1.1.1.2.1.1
      obtain ⟨z0, hz0, eU⟩ := hp.1
      have hz : z0 ∈ p.U := eU ▸ mem_connectedComponentIn hz0
      obtain ⟨w, -, rfl⟩ := hz0.1
      obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_mem_open (hU.preimage OnePoint.continuous_coe) ⟨w, hz⟩
      refine ⟨n, hall n c h (exists_code (V := hWin) hp hn fun e => ?_)⟩
      have : (0 : ℂ) ∈ points (gap hWin (wl s c)) := e ▸ mem_univ _
      exact lt_irrefl (0 : ℝ) this.1
    have h2 : c ∈ D (Nat.find (hP c)) := by
      rcases Nat.find_spec (hP c) with h3 | h3
      · exact h3
      · exact absurd (mem_iUnion.2 h1) h3
    exact ⟨⟨_, hc _ c h2⟩, fun g => hΦe _ g c h2⟩

/-- A Borel choice of the chart on both sides, on a good set of curves. -/
structure Pick (γ : ℝ) (𝒢 : Set Curve) where
  q : Side → Curve → Code
  Φ : Side → HField × Curve → HField
  meas_q : ∀ s, Measurable (q s)
  meas_Φ : ∀ s, Measurable (Φ s)
  code : ∀ s, ∀ c ∈ 𝒢, ∃ z, IsCode hWin (wl s c) z (q s c)
  field : ∀ s, ∀ c ∈ 𝒢, ∀ g, Φ s (g, c) = chg γ hWin (localCoord (q s c).map) g

theorem exists_pick (γ : ℝ) (h𝒢 : MeasurableSet 𝒢) (hg : ∀ c ∈ 𝒢, ∀ s, S13C0.GoodWalls (wl s c))
    (hp : ∀ c ∈ 𝒢, ∀ s, ∃ p, IsPiece half (wl s c) p) : Nonempty (Pick γ 𝒢) := by
  choose q Φ h1 h2 h3 using fun s => exists_code_sel γ s h𝒢 (fun c hc => hg c hc s) fun c hc => hp c hc s
  exact ⟨⟨q, Φ, h1, h2, fun s c hc => (h3 s c hc).1, fun s c hc => (h3 s c hc).2⟩⟩

namespace Pick

variable (S : Pick γ 𝒢)

/-- The chosen chart, before the normalization. -/
def F (s : Side) (c : Curve) : SphereMap := (S.q s c).map
/-- The time on the curve at the distance `x` in the chosen chart. -/
def tim (s : Side) (c : Curve) (x : ℝ) : ℝ := (S.q s c).2.2.2 s.opp (tm x)

theorem piece (hc : c ∈ 𝒢) (s : Side) : ∃ p, IsPiece half (wl s c) p ∧ p.F = S.F s c ∧ p.u s.opp = S.tim s c := by
  obtain ⟨z, hz⟩ := S.code s c hc
  exact ⟨_, hz.isPiece, rfl, rfl⟩

theorem measurable_F (s : Side) {x : Sph} (hx : x ∈ closure half) : Measurable fun c => value (S.F s c x) := by
  have e : (fun c => value (S.F s c x)) = fun c => value ((S.q s c).2.2.1 ⟨x, hx⟩) := funext fun c => congrArg value ((S.q s c).map_eq hx)
  rw [e]
  exact Lib.N34_4.OfChordMeas.measurable_value.comp ((continuous_eval_const _).measurable.comp
    (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (S.meas_q s)))))

/-- The distance on the ray. -/
def rr (s : Side) (c : Curve) (x : ℝ) : ℝ := s.sign * (value (S.F s c (realPt (s.sign * x)))).re

/-- The point which is mapped to the distance `p` on the ray, first as an extended number. -/
def lam' (s : Side) (c : Curve) (p : ℝ) : ℝ≥0∞ := ⨅ x : ℚ, if 0 < (x : ℝ) ∧ p < S.rr s c x then ENNReal.ofReal x else ⊤

/-- The scale of the normalization. -/
def lam (s : Side) (c : Curve) (p : ℝ) : ℝ := if 0 < (S.lam' s c p).toReal then (S.lam' s c p).toReal else 1

theorem lam_pos (s : Side) (c : Curve) (p : ℝ) : 0 < S.lam s c p := by
  unfold lam; split_ifs with h
  exacts [h, one_pos]

theorem measurable_lam (s : Side) : Measurable fun x : Curve × ℝ => S.lam s x.1 x.2 := by
  have h1 : ∀ r : ℝ, Measurable fun c => S.rr s c r := fun r =>
    (Complex.measurable_re.comp (S.measurable_F s (Lib.N34_4.OfChordMeas.real_mem_cl _))).const_mul _
  have h2 : Measurable fun x : Curve × ℝ => S.lam' s x.1 x.2 := by
    refine Measurable.iInf fun r => Measurable.ite ?_ measurable_const measurable_const
    exact (MeasurableSet.const _).inter (measurableSet_lt measurable_snd ((h1 r).comp measurable_fst))
  have h3 : Measurable fun x : Curve × ℝ => (S.lam' s x.1 x.2).toReal := h2.ennreal_toReal
  exact Measurable.ite (measurableSet_lt measurable_const h3) h3 measurable_const

theorem lam_eq {r : ℝ → ℝ} (hr : StrictMonoOn r (Ioi 0)) (h : ∀ x : ℝ, 0 < x → S.F s c (realPt (s.sign * x)) = realPt (s.sign * r x))
    {x : ℝ} (hx : 0 < x) : S.lam s c (r x) = x := by
  have h1 : ∀ x : ℝ, 0 < x → S.rr s c x = r x := fun x hx => by
    unfold rr; rw [h x hx]
    show s.sign * ((s.sign * r x : ℝ) : ℂ).re = r x
    rw [Complex.ofReal_re, ← mul_assoc, sign_sq, one_mul]
  have h2 : S.lam' s c (r x) = ENNReal.ofReal x := by
    refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun a ha => ?_) (le_iInf fun y => ?_)
    · obtain ⟨b, hb, hba⟩ := ENNReal.lt_iff_exists_real_btwn.1 ha
      obtain ⟨y, hy1, hy2⟩ := exists_rat_btwn ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hx.le).1 hba.1)
      have hy : 0 < (y : ℝ) := hx.trans hy1
      refine (iInf_le _ y).trans ?_
      rw [ite_eq_left ⟨hy, by rw [h1 _ hy]; exact hr hx hy hy1⟩]
      exact (ENNReal.ofReal_le_ofReal hy2.le).trans hba.2.le
    · split_ifs with h3
      · rw [h1 _ h3.1] at h3
        exact ENNReal.ofReal_le_ofReal ((hr.lt_iff_lt hx h3.1).1 h3.2).le
      · exact le_top
  unfold lam; rw [h2, ENNReal.toReal_ofReal hx.le, ite_eq_left hx]

/-- The normalized chart. -/
def cht (s : Side) (p : ℝ) (c : Curve) (z : ℂ) : ℂ := localCoord (S.F s c) (S.lam s c p * z)

/-- The field in the normalized chart. -/
def X (s : Side) (p : ℝ) (x : HField × Curve) : HField := chg γ hWin (mulChart (S.lam s x.2 p)) (S.Φ s x)

theorem measurable_X (s : Side) : Measurable fun x : ℝ × HField × Curve => S.X s x.1 x.2 := by
  have h1 : Measurable fun x : ℝ × HField × Curve => (⟨_, S.lam_pos s x.2.2 x.1⟩ : {ε : ℝ // 0 < ε}) :=
    ((S.measurable_lam s).comp ((measurable_snd.comp measurable_snd).prodMk measurable_fst)).subtype_mk
  have h2 : Measurable fun x : ℝ × HField × Curve => (S.Φ s x.2, (⟨_, S.lam_pos s x.2.2 x.1⟩ : {ε : ℝ // 0 < ε})) :=
    ((S.meas_Φ s).comp measurable_snd).prodMk h1
  have h3 := (S11ZA.measurable_dil (γ := γ)).comp h2
  exact h3

theorem measurable_cht (s : Side) {z : ℂ} (hz : z ∈ H) : Measurable fun x : ℝ × Curve => S.cht s x.1 x.2 z := by
  have h1 : Measurable fun x : ℝ × Curve => (⟨_, S.lam_pos s x.2 x.1⟩ : {ε : ℝ // 0 < ε}) :=
    ((S.measurable_lam s).comp measurable_swap).subtype_mk
  let e : {ε : ℝ // 0 < ε} → closure half := fun l => ⟨pt ((l.1 : ℂ) * z), pt_mem_cl (scale_H l.2 hz)⟩
  have he : Continuous e := Continuous.subtype_mk (OnePoint.continuous_coe.comp
    ((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const)) _
  have h2 : Measurable fun x : ℝ × Curve => ((S.q s x.2).2.2.1, e ⟨_, S.lam_pos s x.2 x.1⟩) :=
    (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp ((S.meas_q s).comp measurable_snd)))).prodMk (he.measurable.comp h1)
  have h3 := Lib.N34_4.OfChordMeas.measurable_value.comp ((continuous_eval (X := closure half) (Y := Sph)).measurable.comp h2)
  have h4 : (fun x : ℝ × Curve => S.cht s x.1 x.2 z) = fun x => value ((S.q s x.2).2.2.1 (e ⟨_, S.lam_pos s x.2 x.1⟩)) :=
    funext fun x => congrArg value ((S.q s x.2).map_eq (pt_mem_cl (scale_H (S.lam_pos s x.2 x.1) hz)))
  rw [h4]; exact h3

end Pick

end MoT.S11C3
