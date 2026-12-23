import IGBlueprint.Lib.S2_N11_4FreMono
import IGBlueprint.Lib.S2_N11_4FreWin
import IGBlueprint.Lib.N11_3FinGeo
import IGBlueprint.Lib.N14_1RecordLimit
import IGBlueprint.Lib.N1_1Stage

/-!
# Node 11.4: the model of the walk-free departure from its parts

`freeModelW`: the parts `DomainStep`, `ChartStep`, `GateStep`, `LiftStep`, `MarkStep`, `ReverseStep`,
`FrontRoomStep` and `RearRoomStep` give `FreeModelW`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4Fre

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F

section Facts

variable {J : Junction} {r : Side → ℝ} {r₀ : ℝ} {K₁ U S : Set Sph} {a : ChordData} {b ℓ : Side → ℝ}

/-- The fronts lie in their hull. -/
theorem front_hull (hJ : J.OK) (D : FreeDomain J r₀ K₁ U S) {c : Curve} (hf : (J.box .free).F.front c)
    (hch : c.trace ⊆ closure half) : c.trace ⊆ S := by
  have hbox := hJ.models.midBox J.i
  obtain ⟨h1, -, h3, h4, h5⟩ := hf
  have hE : (J.box .free).F.box.valid := hbox.valid.1
  obtain ⟨T, σ, k, -, -⟩ := N11_3Fin.exists_cut hE c
  have hcC := N11_3Fin.run_cont c
  have hσ : σ ∈ unitInterval := ⟨k.σ_mem.1, k.σ_mem.2.trans k.T_mem.2⟩
  have htr : c.trace = ((J.box .free).F.box.toV c).trace ∪ ((J.box .free).F.box.crossing c).trace := by
    conv_lhs => rw [h1, k.toW]
    rw [k.toV, k.cross, N11_3Fin.seg_trace hcC N11_3Fin.I0 k.T_mem,
      N11_3Fin.seg_trace hcC N11_3Fin.I0 hσ, N11_3Fin.seg_trace hcC hσ k.T_mem,
      uIcc_of_le k.T_mem.1, uIcc_of_le k.σ_mem.1, uIcc_of_le k.σ_mem.2, ← image_union,
      Icc_union_Icc_eq_Icc k.σ_mem.1 k.σ_mem.2]
  rw [htr]
  refine union_subset ?_ ?_
  · have h6 := h5.1
    have h := D.outer _ h4 (by
      rw [k.toV, (N11_3Fin.seg_ends hcC N11_3Fin.I0 hσ).2] at h6
      rw [k.toV, N11_3Fin.seg_rev hcC N11_3Fin.I0 hσ, (N11_3Fin.seg_ends hcC hσ N11_3Fin.I0).1]
      exact h6)
    rw [N14_1.trace_rev_eq] at h
    exact h fun q hq => hch (htr ▸ Or.inl hq)
  · refine ((hbox.valid.2.2.2.2.2.2.2.1 _ h3).2.2.2).trans (Subset.trans ?_ D.crossing)
    exact image_mono fun z hz => ⟨hz.2, hz.1.2.le⟩

/-- Before its second mark each side reads the whole weight. -/
theorem read (C : FreeChart J r r₀ K₁ U a b ℓ) {s : Side} {y : ℝ} (h : |y| < b s) : a.w.cum s |y| = r s := by
  have hb : 0 < b s := (C.short s).1.trans (C.short s).2
  have h1 : |s.sign * b s| = b s := by
    cases s <;> simp [Side.sign, abs_of_pos hb]
  rw [cum_eq, C.word s]
  simp [h1, not_le.2 h]

theorem marks_far (C : FreeChart J r r₀ K₁ U a b ℓ) (s : Side) : ∀ m ∈ a.w.marks, m ∈ s.ray → ℓ s ≤ |m| := by
  intro m hm hs
  have h0 : m ≠ 0 := by
    rintro rfl
    have h : 0 < s.sign * (0 : ℝ) := hs
    simp at h
  by_contra hlt
  refine notMem_marks h0 (fun t p hp e => ?_) hm
  rw [C.word t] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact h0 e.symm
  have hb : 0 < b t := (C.short t).1.trans (C.short t).2
  have hs' : 0 < s.sign * (t.sign * b t) := by
    have : 0 < s.sign * m := hs
    rwa [← e] at this
  have ht : s = t := by
    cases s <;> cases t <;> simp [Side.sign] at hs' ⊢ <;> linarith
  subst ht
  refine hlt ?_
  rw [← e]
  show ℓ s ≤ |s.sign * b s|
  have h1 : |s.sign * b s| = b s := by
    cases s <;> simp [Side.sign, abs_of_pos hb]
  rw [h1]
  exact (C.short s).2.le

theorem ray_off (t : Side) {p : Sph} (hp : p ∈ t.physicalRay) : p ∉ closure t.opp.physicalRay := by
  obtain ⟨x, hx, rfl⟩ := hp
  intro h
  have ho : IsOpen (pt '' {z : ℂ | 0 < t.sign * z.re}) :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt continuous_const (by fun_prop))
  obtain ⟨q, ⟨z, hz, rfl⟩, y, hy, e⟩ := mem_closure_iff.1 h _ ho ⟨(x : ℂ), hx, rfl⟩
  obtain rfl := OnePoint.coe_injective e
  have h1 : 0 < t.sign * y := hz
  have h2 : 0 < t.opp.sign * y := hy
  cases t <;> simp [Side.sign, Side.opp] at h1 h2 <;> linarith

theorem ray_ends (e : End) (t : Side) {p : Sph} (hp : p ∈ t.physicalRay) :
    p ≠ e.turn (pt 0) ∧ p ≠ e.turn pole := by
  obtain ⟨x, hx, rfl⟩ := hp
  have hx0 : x ≠ 0 := by
    rintro rfl
    have : 0 < t.sign * (0 : ℝ) := hx
    simp at this
  have h1 : realPt x ≠ pt 0 := fun h => hx0 (by exact_mod_cast OnePoint.coe_injective h)
  have h2 : realPt x ≠ pole := OnePoint.coe_ne_infty _
  cases e
  · exact ⟨h1, h2⟩
  · have e1 : End.top.turn (pt 0) = pole := by
      show dilation (-1) (invert (pt 0)) = pole
      rw [show invert (pt 0) = pole from if_pos rfl]; rfl
    have e2 : End.top.turn pole = pt 0 := by
      show pt (((-1 : ℝ) : ℂ) * 0) = pt 0
      rw [mul_zero]
    rw [e1, e2]
    exact ⟨h2, h1⟩

theorem side_opp (e : End) (s : Side) : departSide e s.opp = (departSide e s).opp := by
  unfold departSide
  split_ifs <;> rfl

end Facts

end Lib.N11_4Fre
end IGBlueprint
