import IGBlueprint.Lib.N66_1FinRGen
import IGBlueprint.Lib.N66_1FinRVal
import IGBlueprint.Lib.N63_1FinRea

/-!
# Node 66.1, `ReadStep`: the heights in one cell

`Cel.mix`: the value at a contact which is not genuine. `Cel.side`: the value at the points of a side which are not genuine, off a countable set. `heights_of`: `Heights` from the values near all points off a countable set (no probability).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N66_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2FinLaw (cl_iff)
open IGBlueprint.Lib.N62_8Fin

variable {Z : BankPair} {X : Curve} {C : Chamber} {d : RoundCell} {u : ℂ} {s : Side} {x K : ℝ} {φ : ℝ → ℝ} {a : ℝ → ℝ → ℝ} {ω : HField}

theorem ray_open (s : Side) : IsOpen s.ray := isOpen_lt continuous_const (continuous_const.mul continuous_id)

theorem Clk.at_ (Q : Clk Z d s φ) (hx : x ∈ s.ray) : (Z s).run (φ |x|) = d.f (realPt x) := by
  have h0 : (0 : ℝ) ∈ Ioo (-|x|) |x| := by
    have : 0 < |x| := by rw [← ray_abs hx]; exact hx
    exact ⟨by linarith, this⟩
  have := Q.run' hx h0
  unfold tm at this
  rw [add_zero, ray_abs hx, Complex.ofReal_zero, add_zero] at this
  exact this

theorem ray_mem (hx : x ∈ s.ray) : 0 < |x| := by rw [← ray_abs hx]; exact hx

/-- The image of a point of a side is in the half-plane or on the real line. -/
theorem Cel.dich (c : Cel Z X C d u) (Q : Clk Z d s φ) (hx : x ∈ s.ray) : coverOut u (d.f (realPt x)) ∈ half ∨ coverOut u (d.f (realPt x)) ∈ range realPt := by
  have D := c.disc Q hx
  have h0 : (0 : ℝ) ∈ Ioo (-|x|) |x| := ⟨by linarith [ray_mem hx], ray_mem hx⟩
  have h1 := ((D.cont _ (mem_base h0)).mono half_base).mem_closure (real_closure h0) D.up
  have h2 : gc d u ((x : ℂ) + ((0 : ℝ) : ℂ)) = value (coverOut u (d.f (realPt x))) := by rw [Complex.ofReal_zero, add_zero]; rfl
  have h3 : coverOut u (d.f (realPt x)) ≠ pole := by rw [← Q.at_ hx]; exact c.ne s _ (Q.mem _ (ray_mem hx))
  have h4 := N57_2Fin.pt_value h3
  rw [h2] at h1
  rcases (cl_iff.1 h1).lt_or_eq with h5 | h5
  · left; rw [← h4]; exact ⟨_, h5, rfl⟩
  · right; exact ⟨(value (coverOut u (d.f (realPt x)))).re, Eq.trans (congrArg pt (Complex.ext (by simp) (by simpa using h5))) h4⟩

/-- Genuine means real nearby. -/
theorem Cel.genuine_iff (c : Cel Z X C d u) (Q : Clk Z d s φ) (hx : x ∈ s.ray) :
    x ∈ (d.projected u).genuine u ↔ ∀ᶠ y in 𝓝 x, coverOut u (d.f (realPt y)) ∈ range realPt := by
  have h1 : x ∈ (d.projected u).genuine u ↔ ∀ᶠ y in 𝓝 x, coverOut u (d.f (realPt y)) ∈ frontier half := mem_interior_iff_mem_nhds
  rw [h1]
  refine eventually_congr ?_
  filter_upwards [(ray_open s).mem_nhds hx] with y hy
  refine front_real ?_
  rw [← Q.at_ hy]; exact c.ne s _ (Q.mem _ (ray_mem hy))

/-- **The value at a contact which is not genuine.** -/
theorem Cel.mix (c : Cel Z X C d u) (hK : 4 < K) (Q : Clk Z d s φ) (hS : Sec Z d s a) (hx : x ∈ s.ray)
    (hI : ∀ t ∈ Ioo (0 : ℝ) 1, coverOut u ((Z s).run t) ∈ half → RidAt (dual K) u ω (Z s) a s 0 t) (hO : OneVal (dual K) ω u (Z s) (φ |x|))
    (hg : x ∉ (d.projected u).genuine u) :
    ∃ r > 0, boundaryValue (coordField hWin (gc d u) (d.projected u).arg (chi (dual K)) ω) (Ioo (x - r) (x + r)) (-s.sign * lam K) := by
  obtain ⟨v, r, hr, h⟩ := hO _ _ _ _ _ (c.disc Q hx)
  have h1 := c.back h
  refine ⟨r, hr.1, ?_⟩
  rw [c.genuine_iff Q hx] at hg
  have h2 : ∃ᶠ y in 𝓝 x, y ∈ Ioo (x - r) (x + r) ∩ s.ray ∧ coverOut u (d.f (realPt y)) ∈ half := by
    have h3 := (not_eventually.1 hg).and_eventually (inter_mem (Ioo_mem_nhds (by linarith [hr.1]) (by linarith [hr.1])) ((ray_open s).mem_nhds hx) : ∀ᶠ y in 𝓝 x, y ∈ Ioo (x - r) (x + r) ∩ s.ray)
    exact h3.mono fun y hy => ⟨hy.2, (c.dich Q hy.2.2).resolve_right hy.1⟩
  obtain ⟨y, hy, hyh⟩ := h2.exists
  obtain ⟨q, hq, h4⟩ := c.int hK Q hS hy.2 (hI _ (Q.mem _ (ray_mem hy.2)) (by rw [Q.at_ hy.2]; exact hyh))
  have h5 : v = -s.sign * lam K :=
    N59_2Fin.boundaryValue_unique (I := Ioo (x - r) (x + r) ∩ Ioo (y - q) (y + q)) (isOpen_Ioo.inter isOpen_Ioo) ⟨y, hy.1, by linarith, by linarith⟩
      (bv_mono h1 inter_subset_left) (bv_mono h4 inter_subset_right)
  rwa [← h5]

/-- **Off countably many points of a side** each point which is not genuine has the value of the colour. -/
theorem Cel.side (c : Cel Z X C d u) (hK : 4 < K) (Q : Clk Z d s φ) (hS : Sec Z d s a)
    (hI : ∀ t ∈ Ioo (0 : ℝ) 1, coverOut u ((Z s).run t) ∈ half → RidAt (dual K) u ω (Z s) a s 0 t) {B : Set ℝ} (hB : B.Countable)
    (hO : ∀ T ∈ Ioo (0 : ℝ) 1, T ∉ B → coverOut u ((Z s).run T) ∈ range realPt → T ∉ interior (Rs u (Z s)) → OneVal (dual K) ω u (Z s) T) :
    ∃ E : Set ℝ, E.Countable ∧ ∀ x ∈ s.ray, x ∉ E → x ∉ (d.projected u).genuine u →
      ∃ r > 0, boundaryValue (coordField hWin (gc d u) (d.projected u).arg (chi (dual K)) ω) (Ioo (x - r) (x + r)) (-s.sign * lam K) := by
  refine ⟨{x ∈ s.ray | φ |x| ∈ B}, ?_, fun x hx hxE hg => ?_⟩
  · refine MapsTo.countable_of_injOn (f := fun x => φ |x|) (t := B) (fun x hx => hx.2) (fun x hx y hy h => ?_) hB
    have h1 := Q.mono.injOn (ray_mem hx.1) (ray_mem hy.1) h
    rw [← ray_abs hx.1, ← ray_abs hy.1] at h1
    cases s <;> simp only [Side.sign] at h1 <;> linarith
  · have hT := Q.mem _ (ray_mem hx)
    rcases c.dich Q hx with h1 | h1
    · exact c.int hK Q hS hx (hI _ hT (by rw [Q.at_ hx]; exact h1))
    · refine c.mix hK Q hS hx hI (hO _ hT (fun h => hxE ⟨hx, h⟩) (by rw [Q.at_ hx]; exact h1) fun h2 => hg ((c.genuine_iff Q hx).2 ?_)) hg
      have h3 : Tendsto (fun y => φ |y|) (𝓝 x) (𝓝 (φ |x|)) :=
        ContinuousAt.comp (g := φ) (f := fun y : ℝ => |y|) (Q.cont.continuousAt (Ioi_mem_nhds (ray_mem hx))) continuous_abs.continuousAt
      filter_upwards [h3.eventually (mem_interior_iff_mem_nhds.1 h2), (ray_open s).mem_nhds hx] with y hy hys
      rw [← Q.at_ hys]; exact hy

/-- **The heights in a cell** from the values near all points off a countable set. -/
theorem heights_of {b : Steps} (hb : b.valid) {h : HField} {E : Set ℝ} (hE : E.Countable)
    (H : ∀ x ∉ E, x ≠ 0 → x ∉ b.changes → ∃ r > 0, boundaryValue h (Ioo (x - r) (x + r)) (b.value x)) : Heights b h := by
  refine ⟨{x | ∃ r > 0, boundaryValue h (Ioo (x - r) (x + r)) (b.value x) ∧ ∀ y ∈ Ioo (x - r) (x + r), b.value y = b.value x}ᶜ, ?_, ?_, fun x hx => ?_⟩
  · refine isClosed_compl_iff.2 (isOpen_iff_mem_nhds.2 ?_)
    rintro x ⟨r, hr, h1, h2⟩
    filter_upwards [Ioo_mem_nhds (show x - r / 2 < x by linarith) (show x < x + r / 2 by linarith)] with y hy
    have hs : Ioo (y - r / 2) (y + r / 2) ⊆ Ioo (x - r) (x + r) := fun z hz => ⟨by linarith [hz.1, hy.1], by linarith [hz.2, hy.2]⟩
    have hyx : b.value y = b.value x := h2 y (hs ⟨by linarith, by linarith⟩)
    exact ⟨r / 2, by positivity, by rw [hyx]; exact bv_mono h1 hs, fun z hz => by rw [hyx]; exact h2 z (hs hz)⟩
  · refine ((hE.union (countable_singleton 0)).union b.changes.countable_toSet).mono fun x hx => ?_
    by_contra hn
    simp only [mem_union, mem_singleton_iff, not_or] at hn
    obtain ⟨r, hr, h1⟩ := H x hn.1.1 hn.1.2 hn.2
    obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 (hb x hn.2)
    refine hx ⟨min r ε, lt_min hr hε, bv_mono h1 fun z hz => ⟨by linarith [hz.1, min_le_left r ε], by linarith [hz.2, min_le_left r ε]⟩, fun y hy => ?_⟩
    have h3 := h2 (y := y) (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hy.1, min_le_right r ε], by linarith [hy.2, min_le_right r ε]⟩)
    exact h3
  · obtain ⟨r, hr, h1, -⟩ := not_not.1 hx
    exact ⟨_, isOpen_Ioo, ⟨by linarith, by linarith⟩, h1⟩

end IGBlueprint.Lib.N66_1Fin
