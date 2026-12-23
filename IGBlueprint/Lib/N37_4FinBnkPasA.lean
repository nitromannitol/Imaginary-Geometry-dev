import IGBlueprint.Lib.N37_4FinBnkTwA

/-!
# Node 37.4, `TwinRead`: the second ray before the opening of a face

`Duo.before_ext`: before a contact of the first ray with its translate, the line of the second ray is on the trace or in a pocket which is
closed before the contact, so it is not in the exterior of the past. `pastStep : PastStep`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open InteractingSLE.WangWu (jordanIn)

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N25_6Fin IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin
open IGBlueprint.Lib.N29_8Geo (il il_mem lt_il)

variable {U : Window} {a q : Ray} {T t₁ s t u τ : ℝ} {e : PlaneRay} {k : ℝ → ℂ}

/-- **Up to a contact the line is not in the exterior of the past.** -/
theorem Duo.before_ext (D : Duo U a q T t₁ e k) (h : e.tipLog s = (deck 1 ∘ e.tipLog) t) (hs : s ≤ T) (ht : t ≤ T) (hu : k u = e.tipLog s)
    (hτ : τ ≤ u) : Complex.exp (k τ) ∉ e.exterior T := by
  intro hx
  have hoff : Complex.exp (k τ) ∉ e.trace T := ext_sub e T hx
  rcases hτ.eq_or_lt with rfl | hlt
  · exact hoff (by rw [hu, D.m.ln.fine.exp]; exact mem_trace_of hs)
  obtain ⟨x₀, x₁, y₀, y₁, c, hJ, -⟩ := exists_cell D.m.ln.fine.line D.m.ln.line' D.m.ln.below (D.early_gap h hs ht hu hτ hoff)
  obtain ⟨h2, h3⟩ := closed_before c D.m.ln.fine.line D.line D.m.ln.line' D.lo D.hi h hu hJ hlt
  have hx1 : x₁ ∈ Ioo (0 : ℝ) 1 := ⟨c.s0.trans_lt c.slt, h2.trans_lt (il_mem s).2⟩
  have hy1 : y₁ ∈ Ioo (0 : ℝ) 1 := ⟨c.t0.trans_lt c.tlt, h3.trans_lt (il_mem t).2⟩
  have P : Pck e T x₀ x₁ y₀ y₁ := ⟨c, hx1.2, hy1.2, ((lt_le_iff hx1 (il_mem s)).2 h2).trans ((lt_il s).trans_le hs),
    ((lt_le_iff hy1 (il_mem t)).2 h3).trans ((lt_il t).trans_le ht)⟩
  exact P.not_ext D.m.ln ⟨k τ, hJ, rfl⟩ hx

/-- **The second ray before the opening of a face** is not in the exterior of the past. -/
theorem pastStep : PastStep := by
  intro U a q H T e m u hu h1 h2 σ hh τ hτ hx
  obtain ⟨e', k, D⟩ := H.duo T m.live σ hh.1
  rw [← H.r.clock_ext m le_rfl, H.r.clock_ext D.m le_rfl, D.at_time H.fine hτ] at hx
  exact D.before_ext (D.contact hu h1 h2) h1 h2 ((D.hit_iff h1 le_rfl).1 hh) hτ hx

end IGBlueprint.Lib.N37_4Fin
