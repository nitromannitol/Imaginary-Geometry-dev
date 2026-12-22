import IGBlueprint.Lib.N11_1FinCapPul
import IGBlueprint.Lib.N11_1FinTop

/-! # Node 11.1, `CapDensity`: the two gates have matching rails (`rails`) -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open Filter Topology Set Function Metric InnerProductSpace
open IGBlueprint.Lib.N11_1FinCov
open IGBlueprint.Lib.N11_1FinRail
open IGBlueprint.Lib.N11_1FinGeo
open IGBlueprint.Lib.N11_1FinDefs
open IGBlueprint.Lib.N11_1FinSta (common_sub common_rel gate_half right_not core_half wall_ne core_maps core_inj
  core_cont core_zero closure_common left_mem gate_ne gate_cont gate_inj half_iff wall_iff wall_same rect_sub
  real_mem real_not pole_mem pole_not closed_cases)

namespace IGBlueprint.Lib.N11_1FinCap

open IGBlueprint

/-- The marks of a word. -/
def bad (w : Word) : Finset ℝ := (N4_1.marks_finite w).toFinset

theorem mem_bad {w : Word} {x : ℝ} : x ∈ bad w ↔ x ∈ w.marks := (N4_1.marks_finite w).mem_toFinset

/-- The means of the two fields have a common bound. -/
theorem dat (w w' : Word) (k : ℝ) : ∃ B, Dat (w.mean k) B (bad w) (w.heights k) ∧
    Dat (w'.mean k) B (bad w') (w'.heights k) := by
  obtain ⟨h1, ⟨B, hB⟩, h3⟩ := N4_1.mean_spec' k w
  obtain ⟨h1', ⟨B', hB'⟩, h3'⟩ := N4_1.mean_spec' k w'
  exact ⟨max B B', ⟨h1, fun ζ hζ => (hB ζ hζ).trans (le_max_left _ _), fun x hx => h3 x fun h => hx (mem_bad.2 h)⟩,
    ⟨h1', fun ζ hζ => (hB' ζ hζ).trans (le_max_right _ _), fun x hx => h3' x fun h => hx (mem_bad.2 h)⟩⟩

/-- The order of the two rails is the same for all points of the upper rail. -/
theorem top_const {P : ℂ → ℂ} (hP : Rail P) {x y : ℝ} (hx : x ∈ J) (hy : y ∈ J)
    (h : (P (x + Complex.I)).re < (P q).re) : (P (y + Complex.I)).re < (P q).re := by
  by_contra hcon
  have hc : ContinuousOn (fun t : ℝ => (P (t + Complex.I)).re) J :=
    Complex.continuous_re.comp_continuousOn (hP.cont.comp (by fun_prop) fun t ht => top_tall ht)
  obtain ⟨t, ht, e⟩ := (isPreconnected_Ioo (a := (-4 : ℝ)) (b := 4)).intermediate_value hx hy hc
    (⟨h.le, not_lt.1 hcon⟩ : (P q).re ∈ Icc _ _)
  exact rail_ne_q hP (p := t + Complex.I) (top_tall ht).1 (Or.inr (by simp)) (fun h1 => by
    have := congrArg Complex.im h1
    simp [q] at this) e

variable {n : ℕ} {C : Comparison n} {s : Twin} {m : SphereMap} {N : ℕ} {B δ k : ℝ}

theorem good_rails (hC : C.valid N B δ) (i : Fin n) {p : ℂ} (hp : p.re ∈ J) (hr : p.im = 0 ∨ p.im = 1) :
    (gp (C.A true) i p).re ∉ bad (C.A true).d.w ∧ (gp (C.A false) i p).re ∉ bad (C.A false).d.w ∧
      (C.A true).d.w.heights k (gp (C.A true) i p).re = (C.A false).d.w.heights k (gp (C.A false) i p).re := by
  have hv := hC.2.2.2.1
  have hpt : p ∈ tall := ⟨hp, by rcases hr with h | h <;> rw [h] <;> norm_num⟩
  have hpr : p ∈ withRails := withRails_eq ▸ hpt
  have hinj : ∀ {v v' : ℝ}, realPt v = realPt v' → v = v' := fun e => Complex.ofReal_injective (pt_inj e)
  have hg : ∀ t, (C.A t).gate i p = realPt (gp (C.A t) i p).re ∧ (gp (C.A t) i p).re ∉ (C.A t).d.w.marks :=
    fun t => by
      obtain ⟨sd, x, -, hx, hm⟩ := gate_rail (hv t) i hp hr
      have e : gp (C.A t) i p = (x : ℂ) := pt_inj (by rw [← gate_pt (hv t) i hpt, hx]; rfl)
      rw [e, Complex.ofReal_re]
      exact ⟨hx, hm⟩
  refine ⟨fun h1 => (hg true).2 (mem_bad.1 h1), fun h1 => (hg false).2 (mem_bad.1 h1), ?_⟩
  have hnr : p ∉ rect := fun h1 => by
    have := h1.2
    rcases hr with h | h <;> rw [h] at this
    · exact lt_irrefl _ this.1
    · exact lt_irrefl _ this.2
  rcases hC.2.2.2.2.2 i p ⟨hpr, hnr⟩ with h5 | h5 | ⟨sd, r, hr1, r', hr2, h5, h6, h7⟩
  · exact absurd h5.1 (gate_ne (hv false) i hpr).2.1
  · exact absurd h5.1 (gate_ne (hv false) i hpr).2.2
  · have e2 : (gp (C.A false) i p).re = r := hinj ((hg false).1.symm.trans h5)
    have e3 : (gp (C.A true) i p).re = r' := hinj ((hg true).1.symm.trans h6)
    have h1 := (hg false).2
    have h2 := (hg true).2
    rw [e2] at h1 ⊢
    rw [e3] at h2 ⊢
    rw [N42_1Fin.heights_cum (hv false).1.1.1 hr1 h1, N42_1Fin.heights_cum (hv true).1.1.1 hr2 h2]
    exact congrArg (fun c => sd.sign * lam k * (1 + c)) h7.symm

/-- **Matching rails.** -/
theorem rails (hC : C.valid N B δ) (h : s.Ok k) (hS : Starts C s m) (i : Fin n) (c : ℝ) :
    Rails (gp (C.A true) i) (gp (C.A false) i) (bad (C.A true).d.w) (bad (C.A false).d.w)
      ((C.A true).d.w.heights k) ((C.A false).d.w.heights k) c where
  good := fun p hp hr => good_rails hC i hp hr
  top := fun _ x hx => by
    have hv := hC.2.2.2.1
    have hpi := Real.pi_pos
    have h2J : (-2 : ℝ) ∈ J := by rw [mem_J]; norm_num
    have hR := fun t => gp_rail (hv t) i
    -- it is enough to look at one point on the left
    have hred : ∀ t, ((gp (C.A t) i (x + Complex.I)).re < (gp (C.A t) i q).re ↔
        (gp (C.A t) i (((-2 : ℝ) : ℂ) + Complex.I)).re < (gp (C.A t) i q).re) := fun t =>
      ⟨fun h1 => top_const (hR t) hx h2J h1, fun h1 => top_const (hR t) h2J hx h1⟩
    rw [hred true, hred false]
    have hpre : (((-2 : ℝ) : ℂ) + Complex.I).re = -2 := by simp
    have hpim : (((-2 : ℝ) : ℂ) + Complex.I).im = 1 := by simp
    obtain ⟨y, hy, hl⟩ := left_rail hC h hS i (p := ((-2 : ℝ) : ℂ) + Complex.I) (by rw [hpre]; exact h2J)
      (by rw [hpre]; norm_num) (Or.inr hpim)
    have h3 : Tendsto (fun w => s.a true (iz C s (gf (C.A false) i w)) - s.a false (iz C s (gf (C.A false) i w)))
        (𝓝[box J 0 1] (((-2 : ℝ) : ℂ) + Complex.I)) (𝓝 0) := by
      simpa using ((h.arg true y hy).comp (hl true).2).sub ((h.arg false y hy).comp (hl false).2)
    have h4 : ∀ t, Tendsto (lf (C.A t) i) (𝓝[box J 0 1] (((-2 : ℝ) : ℂ) + Complex.I)) (𝓝 (if
        (gp (C.A t) i (((-2 : ℝ) : ℂ) + Complex.I)).re < (gp (C.A t) i q).re then Real.pi else -Real.pi)) :=
      fun t => (lf_spec (hv t) i).top (hR t) q_mem h2J
    have h5 := (h4 true).sub (h4 false)
    have h6 : {v : ℂ | v.re < 0} ∈ 𝓝 (((-2 : ℝ) : ℂ) + Complex.I) :=
      (isOpen_lt Complex.continuous_re continuous_const).mem_nhds (by simp)
    have h7 : Tendsto (fun w => lf (C.A true) i w - lf (C.A false) i w)
        (𝓝[box J 0 1] (((-2 : ℝ) : ℂ) + Complex.I)) (𝓝 0) := by
      refine h3.congr' ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h6] with v hv1 hv2 using cons hC h hS i hv1 hv2
    have := (sp_lim' (top_tall h2J)).neBot
    have h8 := tendsto_nhds_unique h5 h7
    constructor <;> intro h9
    · by_contra h10
      rw [ite_eq_left h9, ite_eq_right h10] at h8
      linarith
    · by_contra h10
      rw [ite_eq_left h9, ite_eq_right h10] at h8
      linarith

end IGBlueprint.Lib.N11_1FinCap
