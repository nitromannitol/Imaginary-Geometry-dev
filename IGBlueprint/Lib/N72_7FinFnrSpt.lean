import IGBlueprint.Lib.N72_7FinFnrGls
import IGBlueprint.Lib.N72_7FinFnrAsm

/-!
# Node 72.7: `SpotStep` from its parts

`starts_sees`: the start of a pair does not depend on the marks. `spotStep_of`, `nearStep_of_parts`: the assembly.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Fnr

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T)
open IGBlueprint.Lib.N72_3Fin.Roo (cv)
open IGBlueprint.Lib.N72_4Fin (fut Fut Sees)

variable {p : ConeProfile} {𝒢 : Set HField} {δ ρ : ℝ}

/-- The start of a pair is read from its driver and its field. -/
theorem starts_sees {u : DiskPair} (h : Sees (Starts p 𝒢 δ ρ) u) : Starts p 𝒢 δ ρ u := by
  obtain ⟨⟨r, f⟩, h1, -, h3, g, hg, m, e, V, O, κ, h⟩ := h
  have hc : cv r = cv u.1 := by funext t; unfold cv; rw [show r.W = u.1.W from h1]
  have h3' : f = u.2 := h3
  have h1' : r.W 0 = u.1.W 0 := congrFun h1 0
  refine ⟨g, hg, m, e, V, O, κ, h.ext, h.inj, h.sub, h.small, h.zero, h.pos, h.real, h.near, h.onto, h.upper, h.neg, ?_, h.turn, h.flat, h.opn, h.win, h.here, ?_⟩
  · have := h.path; rwa [show cv (r, f).1 = cv u.1 from hc] at this
  · have := h.field; rwa [show (r, f).1.W 0 = u.1.W 0 from h1', show (r, f).2 = u.2 from h3'] at this

/-- **`SpotStep` from its parts.** -/
theorem spotStep_of (s1 : FlankStep) (s2 : StartStep) (s3 : MarkovStep) (s4 : GlueStep) (s5 : SpotCrit) : SpotStep := by
  intro p hp 𝒢 h𝒢
  rcases (N72_3Fin.crit_le hp).eq_or_lt with hc | hc
  · exact s5 p hp hc.symm 𝒢 h𝒢
  have hn : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  choose ρ hρ 𝒜 hm hu hA using fun n : ℕ => s2 p hp 𝒢 h𝒢 _ (hn n)
  filter_upwards [N72_3Fin.pairStep p hp _ (N72_3Fin.ae_good N72_3Fin.used72 hp), s1 p hp hc, ae_all_iff.2 fun n : ℕ => s3 p hp _ (hn n) (𝒜 n) (hm n) (hu n)]
    with x h1 h2 h3 hf d hd N hN
  have h4 := s4 p hp 𝒢 x (h1 hf) d hd (h2 hf).1 (h2 hf).2 (fun n => ⟨ρ n, hρ n, fun s hs t ht hg => ?_⟩) N hN
  · have e : (fut p x).1.W 0 = x.1.W (T p x.1) := by
      show x.1.W (_ + 0) = _
      rw [add_zero]; rfl
    rwa [e] at h4
  · obtain ⟨v, a, b, c, h⟩ := h3 n hf s hs t ht hg
    exact starts_sees ⟨v, a, b, c, hA n v h⟩

/-- **`NearStep` from the parts of `SpotStep`.** -/
theorem nearStep_of_parts (s1 : FlankStep) (s2 : StartStep) (s3 : MarkovStep) (s4 : GlueStep) (s5 : SpotCrit) : Fot.NearStep :=
  nearStep_of (spotStep_of s1 s2 s3 s4 s5)

/-- **`NearStep` from the parts which are left**: `GlueStep` is proved (`glueStep`). -/
theorem nearStep_of_four (s1 : FlankStep) (s2 : StartStep) (s3 : MarkovStep) (s5 : SpotCrit) : Fot.NearStep :=
  nearStep_of_parts s1 s2 s3 glueStep s5

end IGBlueprint.Lib.N72_7Fin.Fnr
