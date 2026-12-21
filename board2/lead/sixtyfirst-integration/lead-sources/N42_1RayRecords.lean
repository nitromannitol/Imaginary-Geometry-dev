import IGBlueprint.Lib.N42_1RawRecords
import IGBlueprint.Lib.N42_1FreshJoin

/-! The entire terminal real advance, including its infinite endpoint,
is ordered on the actual forward ray. -/

set_option autoImplicit false
noncomputable section

open Set Topology
open scoped Classical

namespace IGBlueprint.Lib.N42_1RayRecords

open N5_2 N42_1RawRecords N42_1RayProfile N42_1LiveChart

/-- Along a complete real ray, same-side real records strictly increase. -/
theorem ray_records (s : Side) : Outward.recordsOnly (alongRay s) := by
  rw [ray_along_eq]
  apply records_ofRaw (ray_formula_injective s)
  intro r u v huv x hx y hy hxu hyv
  change (if (u:ℝ)<1 then realPt (s.sign*(u:ℝ)/(1-(u:ℝ))) else pole)=realPt x at hxu
  change (if (v:ℝ)<1 then realPt (s.sign*(v:ℝ)/(1-(v:ℝ))) else pole)=realPt y at hyv
  have hv : (v:ℝ)<1 := by
    by_contra! h
    rw [if_neg h] at hyv
    exact OnePoint.infty_ne_coe _ hyv
  have hu : (u:ℝ)<1 := (show (u:ℝ)<(v:ℝ) from huv).trans hv
  rw [if_pos hu] at hxu
  rw [if_pos hv] at hyv
  have hX := N61_1.realPt_injective hxu
  have hY := N61_1.realPt_injective hyv
  rw [←hX,←hY,abs_div,abs_div,abs_mul,abs_mul,ray_abs_sign,one_mul,one_mul,
    abs_of_nonneg u.2.1,abs_of_nonneg v.2.1,abs_of_pos (sub_pos.2 hu),abs_of_pos (sub_pos.2 hv)]
  apply (div_lt_div_iff₀ (sub_pos.2 hu) (sub_pos.2 hv)).2
  have hlt : (u:ℝ)<(v:ℝ) := huv
  nlinarith

/-- Every point of a complete real ray is its root, its pole or a genuine
finite point on the selected side. -/
theorem ray_trace_cases (s : Side) {z : Sph} (hz : z∈(alongRay s).trace) :
    z=realPt 0 ∨ z=pole ∨ ∃ x∈s.ray,z=realPt x := by
  have he := trace_open_or_endpoint (alongRay s) hz
  rw [ray_along_openTrace,ray_along_start,ray_along_finish] at he
  rcases he with h|h
  · obtain ⟨x,hx,rfl⟩ := h
    exact Or.inr (Or.inr ⟨x,hx,rfl⟩)
  · rcases h with h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl (mem_singleton_iff.1 h))

/-- The actual complete forward connector is fresh except for its root
and reaches the pole without any additional interior cut. -/
theorem complete_ray_geometry {c : Cursor} (hc : LiveChart c) (hp : N42_1RayProfile.Profile c)
    (hStart : c.past.start=realPt 0) (hOld : c.past.trace⊆closure half)
    (hSimple : c.past.Nontrivial→c.past.Simple) (hRecord : Outward.recordsOnly c.past)
    (s : Side) (hfresh : ∀ x∈s.ray,c.chart (realPt x)∉c.past.trace) :
    let d := c.complete (alongRay s)
    d.past.start=realPt 0 ∧ d.past.finish=pole ∧ d.past.trace⊆closure half ∧
      (d.past.Nontrivial→d.past.Simple) ∧ Outward.recordsOnly d.past := by
  have ht : (alongRay s).trace⊆closure half := by
    intro z hz
    rcases ray_trace_cases s hz with h|h|⟨x,hx,h⟩
    · rw [h]; exact N17_2Chart.pt_zero_mem
    · rw [h]; exact N17_2Chart.pole_mem
    · rw [h]; exact N1_1.pt_mem_cl (show (x:ℂ)∈Hbar by simp)
  have hf : ∀ z∈(alongRay s).trace,z≠realPt 0 → c.chart z∉c.past.trace := by
    intro z hz h0
    rcases ray_trace_cases s hz with h|h|⟨x,hx,h⟩
    · exact False.elim (h0 h)
    · rw [h,hc.infinity];exact hc.finitePast
    · rw [h];exact hfresh x hx
  have hSimpleRay : (alongRay s).Simple := by
    rw [ray_along_eq]
    exact N4_5B.simple_ofRaw (ray_formula_injective s)
  obtain ⟨hstart,hfinish,_,htr,hs,hr⟩ := N42_1FreshJoin.fresh_join hc hp hStart hOld hSimple hRecord
    ht (ray_along_start s) (fun _=>hSimpleRay) (ray_records s) hf
  rw [ray_along_finish,hc.infinity] at hfinish
  exact ⟨hstart,hfinish,htr,hs,hr⟩

end IGBlueprint.Lib.N42_1RayRecords

#print axioms IGBlueprint.Lib.N42_1RayRecords.ray_records
#print axioms IGBlueprint.Lib.N42_1RayRecords.ray_trace_cases
#print axioms IGBlueprint.Lib.N42_1RayRecords.complete_ray_geometry
