import IGBlueprint.Lib.N78_MtoLaw
import IGBlueprint.Lib.N78_MhgGeo
import IGBlueprint.Lib.N79_1RulWtrDet

/-!
# Node 78.1, the change of the target: the last chamber of a held line with an ordered partner

`last_facts`: the planar facts which `edge_law` needs hold for each chamber that reaches the outer edge. `last_same`: these chambers have one region
and one entrance. Only the order of the pair is used, not the places of landing.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Mto

open IGBlueprint IGBlueprint.Lib.N79_1RulHld
open IGBlueprint.Lib.N79_1Rul (IsLast)
open IGBlueprint.Lib.N78_Mhd (exists_seat last_of)

variable {I : AnnularCut} {A B : Curve} {second : Bool} {D D' : Chamber}

/-- The base points of the first chamber, each on its side (`N78_Mhg.base_in` with the side). -/
theorem base_side (hI : I.marked) (o : I.ordered (if second then (A, B) else (B, A))) (hs : second = false) (hD : D ∈ I.disks A second)
    (he : D.enter = I.start false) (σ : Side) :
    ∃ x : ℝ, 0 ≤ σ.sign * x ∧ D.chart (realPt x) = pt ((I.nearestBase A σ : ℂ) * Complex.I) := by
  obtain ⟨l, l', φ, φ', e, e', s₀, s₀', H, Y, Y', X⟩ := N78_Mhg.exists_set hI o
  obtain ⟨T, P, -, h⟩ := N79_1RulWal.halves X hD
  obtain ⟨m, G, ψ, ρ, c, r₀, T₁, y, h', a, a', S⟩ := h σ
  obtain ⟨-, ha⟩ := S.first_iff.1 ⟨hs, he⟩
  have h2 : 1 < a' := by
    rcases S.first hs with h | h
    · exact h.2
    · linarith
  obtain ⟨x, hx, hx1⟩ := S.L.surj (t := 1) ⟨by rw [ha]; exact one_pos, h2⟩
  refine ⟨x, le_of_lt (show 0 < σ.sign * x from hx), ?_⟩
  show D.chart (pt (x : ℂ)) = _
  rw [P.val _ (N79_1RulWal.real_cl x), ← S.L.eq hx, hx1, S.B.mid zero_le_one le_rfl, S.near hs]; congr 2; push_cast; ring

/-- **The facts about a chamber which reaches the outer edge.** -/
theorem last_facts (hI : I.marked) (o : I.ordered (if second then (A, B) else (B, A))) (hD : D ∈ I.disks A second)
    (h : (closure D.U ∩ I.oneEdge).Nonempty) : Root782.ChamberFacts I A second D := by
  obtain ⟨-, -, -, f, g, e, e', s₀, s₀', H, Y, Y', ρ, σ, S⟩ := exists_seat hI o
  have hL := last_of S.stage hD h
  obtain ⟨-, h0, hr, hl, -⟩ := N79_1RulWtr.edge_set S.stage hL hD.2.1
  refine ⟨hL.2, fun x t hx ht => ?_, fun hs he τ => base_side hI o hs hD he τ, N78_Mhg.far_pole hI o hD⟩
  have hx : x ∈ N79_1RulWtr.edgeSet I D := hx
  show t * x ∈ N79_1RulWtr.edgeSet I D
  rcases lt_trichotomy x 0 with h1 | h1 | h1
  · exact hl x hx h1 _ (by nlinarith)
  · exact absurd (h1 ▸ hx) h0
  · exact hr x hx h1 _ (by nlinarith)

/-- **All chambers which reach the outer edge have one region and one entrance.** -/
theorem last_same (hI : I.marked) (o : I.ordered (if second then (A, B) else (B, A))) (hD : D ∈ I.disks A second) (hD' : D' ∈ I.disks A second)
    (h : (closure D.U ∩ I.oneEdge).Nonempty) (h' : (closure D'.U ∩ I.oneEdge).Nonempty) : D.U = D'.U ∧ D.enter = D'.enter := by
  obtain ⟨-, -, -, f, g, e, e', s₀, s₀', H, Y, Y', ρ, σ, S⟩ := exists_seat hI o
  have S := S.stage
  have hL := last_of S hD h
  have hL' := last_of S hD' h'
  refine ⟨?_, (S.last_spec hL).1.trans (S.last_spec hL').1.symm⟩
  obtain ⟨V, -, hVo, hV, hU, -⟩ := N79_1RulWtr.last_region S hL
  obtain ⟨V', -, hVo', hV', hU', -⟩ := N79_1RulWtr.last_region S hL'
  -- a common point beside the edge
  obtain ⟨y, hy⟩ := exists_between S.frame.X.ends
  set z : ℂ := (I.modulus : ℂ) + (y : ℂ) * Complex.I with hz
  have hre : z.re = I.modulus := by simp [hz]
  have him : z.im = y := by simp [hz]
  obtain ⟨δ, hδ, hδ'⟩ := Metric.isOpen_iff.1 (hVo.inter hVo') z ⟨hV ⟨hre, by rwa [him]⟩, hV' ⟨hre, by rwa [him]⟩⟩
  set u : ℂ := z - ((δ / 2 : ℝ) : ℂ) with hu
  have hub : u ∈ ball z δ := by
    rw [mem_ball, dist_eq_norm, hu, sub_sub_cancel_left, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
    linarith
  have hur : u.re < I.modulus := by rw [hu, Complex.sub_re, hre, Complex.ofReal_re]; linarith
  have h1 : pt u ∈ D.U := by rw [hU]; exact ⟨u, ⟨(hδ' hub).1, hur⟩, rfl⟩
  have h2 : pt u ∈ D'.U := by rw [hU']; exact ⟨u, ⟨(hδ' hub).2, hur⟩, rfl⟩
  obtain ⟨⟨a, -, ha⟩, -⟩ := hD
  obtain ⟨⟨a', -, ha'⟩, -⟩ := hD'
  rw [ha] at h1 ⊢
  rw [ha'] at h2 ⊢
  rw [connectedComponentIn_eq h1, connectedComponentIn_eq h2]

end IGBlueprint.Lib.N78_Mto
