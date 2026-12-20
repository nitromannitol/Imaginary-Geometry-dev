import IGBlueprint.Lib.N4_3Event
import IGBlueprint.Lib.N4_5ZF

/-! Transfer an interior excursion back through the canonical clock.
Take the first preimage of its terminal parameter so that the interval
before it stays open even if the terminal value is held constant. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
local notation "I" => unitInterval

namespace IGBlueprint.Lib.N4_3
open PathMeasurable N4_3Rep N4_5ZF

theorem physical_excursion {a : Stage} (hg : a.generated) {x : ℝ} (hx : x ≠ 0)
    (hl : a.path ∈ landing x) :
    ∃ t p : ℝ≥0, (t : ℝ≥0∞) ≤ a.life ∧ 0 < p ∧ p < t ∧
      (∀ s : ℝ≥0, p ≤ s → s < t → a.η s ∈ QuantumZipper.H) ∧ a.η t = x := by
  obtain ⟨u,v,hu,huv,hv,hi⟩ := landing_interval hl
  have hL : 0 < Curve.clock (raw a) 1 := by
    rcases (clock_nonneg (raw a) 1).lt_or_eq with h|h
    · exact h
    exfalso
    have htr : realPt x ∈ a.path.trace :=
      ⟨v,v.2,(N1_2.run_eq_rep a.path v).trans hv⟩
    rw [path_eq_raw (good_of_generated hg), N4_7Dim.trace_ofRaw] at htr
    obtain ⟨b,hb⟩ := htr
    have hc : Curve.clock (raw a) 0 = Curve.clock (raw a) b := by
      rw [clock_zero]
      exact le_antisymm (clock_nonneg _ _) (h ▸ clock_mono _ (unitInterval.le_one b))
    have hh := (eq_of_clock_eq _ (unitInterval.nonneg b) hc).trans hb
    rw [raw_lt hg (by simp : ((0 : I) : ℝ) < 1)] at hh
    have he : a.η (tm (0 : I)) = (x : ℂ) := OnePoint.coe_injective hh
    simp [tm,hg.1.1] at he
    exact hx (Complex.ofReal_injective (he.symm.trans Complex.ofReal_zero.symm))
  have hrep : ∀ b, a.path.rep (Phi (raw a) b) = raw a b := by
    intro b
    rw [path_eq_raw (good_of_generated hg)]
    exact N1_1.rep_ofRaw_Phi hL b
  obtain ⟨b,hb⟩ := Phi_surj (raw a) hL v
  have hcl : IsClosed (Phi (raw a) ⁻¹' {v}) :=
    isClosed_singleton.preimage (Phi_continuous _)
  obtain ⟨z,hz,hmin⟩ := hcl.isCompact.exists_isMinOn ⟨b,hb⟩ continuousOn_id
  change Phi (raw a) z = v at hz
  have hend : raw a z = realPt x := by rw [← hrep, hz, hv]
  have hbound : ∀ r : I, ¬ Alive a r → z ≤ r := by
    intro r hr
    by_contra hn
    have eq : Phi (raw a) r = v := le_antisymm
      (hz ▸ Phi_mono (raw a) (not_le.1 hn).le)
      (by rw [Phi_dead hg hL hr]; exact unitInterval.le_one v)
    exact hn (hmin (show r ∈ Phi (raw a) ⁻¹' {v} from eq))
  have hphys : (z : ℝ) < 1 ∧ (tm z : ℝ≥0∞) ≤ a.life := by
    by_cases hf : a.life = ⊤
    · refine ⟨lt_of_le_of_ne z.2.2 ?_, by rw [hf]; exact le_top⟩
      intro he
      have e : z = 1 := Subtype.ext he
      rw [e,raw_one hg hf] at hend
      exact OnePoint.coe_ne_infty _ hend.symm
    · have hdead : ¬ Alive a (par a.life.toNNReal) := by
        intro h
        have he := h.2
        rw [tm_par, ENNReal.coe_toNNReal hf] at he
        exact lt_irrefl _ he
      have hb := hbound _ hdead
      have h1 : (z : ℝ) < 1 := lt_of_le_of_lt hb (par_lt _)
      refine ⟨h1,?_⟩
      have he := tm_strictMonoOn.monotoneOn ⟨z.2.1,h1⟩
        ⟨(par a.life.toNNReal).2.1,par_lt _⟩ hb
      rw [tm_par] at he
      exact (ENNReal.coe_le_coe.2 he).trans (ENNReal.coe_toNNReal hf).le
  obtain ⟨r,hr⟩ := Phi_surj (raw a) hL u
  have hr0 : (0 : ℝ) < r := by
    by_contra hn
    have e : r = 0 := Subtype.ext (le_antisymm (not_lt.1 hn) r.2.1)
    rw [e,Phi_zero _ hL] at hr
    exact hu.ne hr
  have hrz : (r : ℝ) < z :=
    lt_of_not_ge fun h => (not_le.2 huv) (by rw [← hz, ← hr]; exact Phi_mono (raw a) h)
  have hr1 : (r : ℝ) < 1 := hrz.trans hphys.1
  refine ⟨tm z,tm r,hphys.2,?_,tm_strictMonoOn ⟨r.2.1,hr1⟩ ⟨z.2.1,hphys.1⟩ hrz,?_,?_⟩
  · simpa [tm] using (tm_strictMonoOn (a := 0) (b := (r : ℝ))
      (by simp) ⟨r.2.1,hr1⟩ hr0)
  · intro s hrs hsz
    have hps : (par s : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨(par s).2.1,par_lt _⟩
    have hrp : r ≤ par s := by
      by_contra hn
      have h := tm_strictMonoOn hps ⟨r.2.1,hr1⟩ (not_le.1 hn)
      rw [tm_par] at h
      exact (not_lt.2 hrs) h
    have hpz : par s < z := by
      by_contra hn
      have h := tm_strictMonoOn.monotoneOn ⟨z.2.1,hphys.1⟩ hps (not_lt.1 hn)
      rw [tm_par] at h
      exact (not_lt.2 h) hsz
    have hu' : u ≤ Phi (raw a) (par s) := hr ▸ Phi_mono (raw a) hrp
    have hv' : Phi (raw a) (par s) < v := by
      refine lt_of_le_of_ne (hz ▸ Phi_mono (raw a) hpz.le) fun h => ?_
      exact (not_le.2 hpz) (hmin (show par s ∈ Phi (raw a) ⁻¹' {v} from h))
    have h := hi _ ⟨hu',hv'⟩
    rw [hrep, raw_par hg] at h
    obtain ⟨w,hw,he⟩ := h
    have e : w = a.η s := OnePoint.coe_injective he
    exact e ▸ hw
  · rw [raw_lt hg hphys.1] at hend
    exact OnePoint.coe_injective hend

end IGBlueprint.Lib.N4_3
