import IGBlueprint.Lib.N29_12FinPath
import IGBlueprint.Lib.N30_1SurveyParts
import IGBlueprint.Lib.PrintedP5Carry

/-!
# IG IV, Theorem 1.7: the start of a flow line

Near its start the line is a time change of an ordinary ray in a good plane field. `start_cases`: either
the line is injective on a first interval, or it closes Jordan loops around its start at arbitrarily early
times.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real
open InteractingSLE.WangWu (jordanIn)
open LQGMetric.JordanMap (IsJordanCurve)

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin
  IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N29_12Fin

variable {p : Seed} {F : WPField (sd p.q).r → PlaneRay} {hk : flowing p.q} {hG : PlaneGraph (sd p.q)}
  {φ v : ℝ} {U : Window} {h : Fld U} {u : ℂ}

/-- The loops of a path around a point, at arbitrarily early positive times. -/
def Loops (α : ℝ → ℂ) (w : ℂ) : Prop :=
  ∀ S > 0, ∃ m n : ℝ, 0 < m ∧ m < n ∧ n ≤ S ∧ IsJordanCurve (α '' Icc m n) ∧ w ∈ jordanIn (α '' Icc m n)

/-- The closed loops of a ray, seen from its start. -/
theorem jordan_pos {e : PlaneRay} (he : Nice e) (z : ℂ) {m n : ℝ} (hc : e.closes m n) :
    IsJordanCurve (pos e z '' Icc m n) ∧ z ∈ jordanIn (pos e z '' Icc m n) := by
  obtain ⟨h1, h2⟩ := N30_1RayLoops.closes_jordan he.cont.continuousOn hc
  have h3 : pos e z '' Icc m n = (fun q => q + z) '' (e.η '' Icc m n) :=
    (image_image (fun q => q + z) e.η _).symm
  rw [h3]
  refine ⟨InteractingSLE.Foundations.Schoenflies.isJordanCurve_image h1
    (continuous_id.add continuous_const).continuousOn fun _ _ _ _ h => add_right_cancel h, ?_⟩
  simpa using N30_1SurveyParts.translated_mem_jordanIn (z := z) h2

/-- **Near its start the line is an ordinary ray.** -/
theorem start_read (hv : φ * (sd p.q).σ = v)
    (hh : ∀ L : Lab, L.ok U → ∃ g, Gst hk hG F φ (Complex.exp u) g ∧ Fits p.q p h L g) {a : OffRay}
    (ha : a.continuation p u v h) (hu : Complex.exp u ∈ points U) :
    ∃ (e : PlaneRay) (T t : ℝ) (ς : ℝ → ℝ), Nice e ∧ N30_1Fin.Mode (sd p.q) e ∧ 0 < t ∧ ς 0 = 0 ∧
      ς t = 1 ∧ Fol a.pos (ini (Complex.exp u) (pos e (Complex.exp u)) T) 0 t ς := by
  obtain ⟨d, l, hd, hx, hz, hl, hlog, -⟩ := exists_travel hu rfl
  obtain ⟨hmax, h2, -⟩ := ha
  obtain ⟨t, ht, hf⟩ := h2 d hd hx l hz hl hlog
  obtain ⟨q, ρ, rfl, hρ, hok⟩ := allowed_cases hd
  have h0 : (0 : ℂ) ∉ Metric.ball (ratC q) (2 * (ρ : ℝ)) := by
    have := (hok 0).notMem
    simpa [cl] using this
  obtain ⟨N, hN⟩ := exists_label (q := ratC q) (ρ := 2 * (ρ : ℝ)) (by linarith) h0 hz hl
  obtain ⟨g, ⟨⟨hg, hgr⟩, hm⟩, hfit⟩ := hh _ (hok N)
  have hn : Nice (ray F φ (Complex.exp u) g) := (hg.rd 0).nice
  have hR := hn.ridge (Complex.exp u)
  have h3 := (read_eq hk hv hρ hfit hgr (i := 0) hx hN).trans (exit_arc hn _ _)
  have h4 : arc a.pos 0 t = arc (ini (Complex.exp u) (pos (ray F φ (Complex.exp u) g) (Complex.exp u))
      ((ray F φ (Complex.exp u) g).exitTime
        (around (TravelDisk.inside ⟨ratC q, ρ⟩) (Complex.exp u)))) 0 1 := hf.trans h3
  obtain ⟨ς, e1, e2, hς⟩ := fol_of_arcs ht zero_lt_one
    (Complex.continuous_exp.comp hmax.1).continuousOn
    (fun r hr => locArc_of (hmax.2.2.2.1 r hr.1)) (ini_continuous hR _).continuousOn
    (fun r hr => ini_arc hR hr.1) h4
  exact ⟨_, _, t, ς, hn, hm, ht, e1, e2, hς⟩

/-- **The two kinds of starts.** -/
theorem start_cases (hv : φ * (sd p.q).σ = v)
    (hh : ∀ L : Lab, L.ok U → ∃ g, Gst hk hG F φ (Complex.exp u) g ∧ Fits p.q p h L g) {a : OffRay}
    (ha : a.continuation p u v h) (hu : Complex.exp u ∈ points U) :
    (∃ r > 0, InjOn a.pos (Icc 0 r)) ∨ Loops a.pos (Complex.exp u) := by
  obtain ⟨e, T, t, ς, he, hm, ht, e1, e2, hς⟩ := start_read hv hh ha hu
  set w := Complex.exp u
  have hmaps : ∀ r ∈ Icc 0 t, ς r ∈ Icc (0 : ℝ) 1 := fun r hr => by
    rw [← e1, ← e2]; exact hς.maps hr
  rcases le_or_gt (avoid (sd p.q).q) (sd p.q).ρ with hc | hc
  · refine Or.inl ⟨t, ht, fun r hr s hs hrs => hς.mono.injOn hr hs ?_⟩
    have h1 : ini w (pos e w) T (ς r) = ini w (pos e w) T (ς s) := by
      rw [hς.pos r hr, hς.pos s hs, hrs]
    have hne : ∀ x, pos e w x ≠ w := fun x hx =>
      N27_1.ForcePersist.eta_ne_zero_of_ordinary (he.ord x) le_rfl (add_eq_right.1 hx)
    rcases (hmaps r hr).1.eq_or_lt with h2 | h2 <;> rcases (hmaps s hs).1.eq_or_lt with h3 | h3
    · rw [← h2, ← h3]
    · rw [← h2, ini_nonpos le_rfl, ini_pos h3] at h1
      exact absurd h1.symm (hne _)
    · rw [← h3, ini_nonpos le_rfl, ini_pos h2] at h1
      exact absurd h1 (hne _)
    · rw [ini_pos h2, ini_pos h3] at h1
      exact Real.log_injOn_pos h2 h3 (add_left_cancel (hm.1 hc (add_right_cancel h1)))
  · refine Or.inr fun S hS => ?_
    -- a loop of the ray before the time which corresponds to `min S t`
    have hS' : 0 < min S t := lt_min hS ht
    have hSm : min S t ∈ Icc 0 t := ⟨hS'.le, min_le_right _ _⟩
    have h1 : 0 < ς (min S t) := by
      rw [← e1]; exact hς.mono ⟨le_rfl, ht.le⟩ hSm hS'
    obtain ⟨m, n, hmn, hn, hcl⟩ := hm.2 hc (T + Real.log (ς (min S t)))
    obtain ⟨j1, j2⟩ := jordan_pos he w hcl
    -- the times of the loop on the clock of the reading
    have hE : ∀ x ≤ n, Real.exp (x - T) ∈ Icc (0 : ℝ) (ς (min S t)) := fun x hx =>
      ⟨(Real.exp_pos _).le, (Real.le_log_iff_exp_le h1).1 (by linarith)⟩
    have hsur : Icc (0 : ℝ) (ς (min S t)) ⊆ ς '' Icc 0 (min S t) := by
      have := intermediate_value_Icc hS'.le (hς.cont.mono (Icc_subset_Icc le_rfl (min_le_right _ _)))
      rwa [e1] at this
    obtain ⟨m', hm', em⟩ := hsur (hE m hmn.le)
    obtain ⟨n', hn', en⟩ := hsur (hE n le_rfl)
    have hsub : Icc 0 (min S t) ⊆ Icc 0 t := Icc_subset_Icc le_rfl (min_le_right _ _)
    have hm0 : 0 < m' := by
      refine hm'.1.lt_of_ne fun h2 => ?_
      rw [← h2, e1] at em
      exact (Real.exp_pos _).ne em
    have hmn' : m' < n' := by
      refine (hς.mono.lt_iff_lt (hsub hm') (hsub hn')).1 ?_
      rw [em, en]; exact Real.exp_lt_exp.2 (by linarith)
    have himg : a.pos '' Icc m' n' = pos e w '' Icc m n := by
      ext z
      constructor
      · rintro ⟨r, hr, rfl⟩
        have hr' : r ∈ Icc 0 t := hsub ⟨hm0.le.trans hr.1, hr.2.trans hn'.2⟩
        have h2 : Real.exp (m - T) ≤ ς r := by rw [← em]; exact hς.mono.monotoneOn (hsub hm') hr' hr.1
        have h3 : ς r ≤ Real.exp (n - T) := by rw [← en]; exact hς.mono.monotoneOn hr' (hsub hn') hr.2
        have h4 : 0 < ς r := (Real.exp_pos _).trans_le h2
        refine ⟨T + Real.log (ς r), ⟨?_, ?_⟩, ?_⟩
        · linarith [(Real.le_log_iff_exp_le h4).2 h2]
        · linarith [(Real.log_le_iff_le_exp h4).2 h3]
        · rw [← hς.pos r hr', ini_pos h4]
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨r, hr, er⟩ := hsur (hE x hx.2)
        refine ⟨r, ⟨?_, ?_⟩, ?_⟩
        · refine (hς.mono.le_iff_le (hsub hm') (hsub hr)).1 ?_
          rw [em, er]; exact Real.exp_le_exp.2 (by linarith [hx.1])
        · refine (hς.mono.le_iff_le (hsub hr) (hsub hn')).1 ?_
          rw [en, er]; exact Real.exp_le_exp.2 (by linarith [hx.2])
        · rw [← hς.pos r (hsub hr), er, ini_pos (Real.exp_pos _), Real.log_exp, add_sub_cancel]
    exact ⟨m', n', hm0, hmn', hn'.2.trans (min_le_left _ _), by rw [himg]; exact j1,
      by rw [himg]; exact j2⟩

end IGBlueprint.PrintedP5
