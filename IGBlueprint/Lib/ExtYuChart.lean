import IGBlueprint.Lib.ExtYuBranch
import IGBlueprint.Lib.ExtYuPocket

/-!
# The chart of a right pocket as a map of the closed half-plane

The facts on `F = localCoord p.chart` that enter the comparison of hulls: `F` is continuous and injective on
the closed half-plane, holomorphic on the open one, with image the pocket, which is a component of the
complement of `L`; the positive real line goes to the base, the negative one to the arc.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.ExtYu

open IGBlueprint IGBlueprint.Lib.N5_3Fin IGBlueprint.Lib.N6_6Region

namespace Pair

variable {c : Curve} {L R : ℝ≥0 → ℂ} {p : Pocket} (S : Pair c L R)
include S

theorem chart_ne_pole (hp : p.ofChord c) {z : ℂ} (hz : z ∈ QuantumZipper.Hbar) : p.chart (pt z) ≠ pole := by
  intro h
  have hcl : p.chart (pt z) ∈ closure (onSphere p.dom) := by
    rw [← N6_6Branch.closed_image hp]; exact mem_image_of_mem _ (mem_Hbar_iff.2 hz)
  have h1 : c.run 1 = pole := S.good.2.2.1
  rw [h, ← h1] at hcl
  have h2 := (run_mem hp S.good.1 ⟨zero_le_one, le_rfl⟩).1 hcl
  have h3 : p.last = 1 := le_antisymm hp.2.2.1 h2.2
  have h4 : p.chart pole = pole := by rw [chart_pole hp, h3, h1]
  exact pt_ne z (chart_inj hp (mem_Hbar_iff.2 hz) N1_1.pole_mem_closure_half (h.trans h4.symm))

theorem chart_coord (hp : p.ofChord c) {z : ℂ} (hz : z ∈ QuantumZipper.Hbar) :
    p.chart (pt z) = pt (localCoord p.chart z) := (ptValue (S.chart_ne_pole hp hz)).symm

theorem coord_continuousOn (hp : p.ofChord c) : ContinuousOn (localCoord p.chart) QuantumZipper.Hbar :=
  fun _ hz => coord_cont hp hz (S.chart_ne_pole hp hz)

theorem coord_injOn (hp : p.ofChord c) : InjOn (localCoord p.chart) QuantumZipper.Hbar := fun z hz w hw h => by
  refine ptInj (chart_inj hp (mem_Hbar_iff.2 hz) (mem_Hbar_iff.2 hw) ?_)
  rw [S.chart_coord hp hz, S.chart_coord hp hw, h]

omit S in
theorem coord_image (hp : p.ofChord c) : localCoord p.chart '' QuantumZipper.H = points p.dom := by
  refine Subset.antisymm ?_ fun z hz => ?_
  · rintro _ ⟨z, hz, rfl⟩; exact (coord_mem hp hz).1
  · obtain ⟨x, ⟨w, hw, rfl⟩, hx⟩ := hp.2.2.2.2.1.1.1.1.2.2.1.surjOn (mem_image_of_mem pt hz)
    refine ⟨w, hw, ?_⟩
    show value (p.chart (pt w)) = z
    rw [hx]; rfl

theorem coord_comp (hp : p.ofChord c) : ∃ z₀ ∈ QuantumZipper.H \ (range L ∩ QuantumZipper.H),
    localCoord p.chart '' QuantumZipper.H =
      connectedComponentIn (QuantumZipper.H \ (range L ∩ QuantumZipper.H)) z₀ := by
  obtain ⟨z₀, hz₀, he⟩ := hp.2.2.2.1
  have h1 : QuantumZipper.H \ (range L ∩ QuantumZipper.H) = IGBlueprint.H \ c.finiteTrace := by
    rw [S.tr]; ext z
    exact ⟨fun h => ⟨h.1, fun h' => h.2 ⟨h', h.1⟩⟩, fun h => ⟨h.1, fun h' => h.2 h'.1⟩⟩
  exact ⟨z₀, by rw [h1]; exact hz₀, by rw [h1, coord_image hp, he]⟩

omit S in
theorem coord_base_pos (hp : p.ofChord c) (hs : p.side = .right) {x : ℝ} (hx : 0 < x) :
    (localCoord p.chart x).im = 0 ∧ 0 < (localCoord p.chart x).re := by
  have hu : x ∈ p.side.ray := by rw [hs]; show (0:ℝ) < 1 * x; linarith
  have h := coord_base hp hu
  rw [h.2.1]
  have h2 := h.2.2
  rw [hs] at h2
  have h3 : (0 : ℝ) < 1 * p.atReal x := h2
  exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; linarith⟩

theorem coord_bdry (hp : p.ofChord c) (hs : p.side = .right) {x : ℝ} (hx : x ≠ 0) :
    localCoord p.chart x ∈ range L ∩ QuantumZipper.H ∪ {z : ℂ | z.im = 0} := by
  rcases lt_or_gt_of_ne hx with h | h
  · have h1 : p.chart (realPt x) ∈ bank p.chart p.side.opp := by
      refine mem_image_of_mem _ ⟨x, ?_, rfl⟩
      rw [hs]; show (0:ℝ) < -1 * x; linarith
    rw [hp.2.2.2.2.2.2.2.1] at h1
    have hxH : (x : ℂ) ∈ QuantumZipper.Hbar := show (0 : ℝ) ≤ (x : ℂ).im by simp
    have h2 : pt (localCoord p.chart x) ∈ c.trace := by
      rw [← S.chart_coord hp hxH]
      obtain ⟨u, hu, he⟩ := h1
      have h3 : (p.arc c).run u ∈ (p.arc c).trace := mem_image_of_mem _ (Ioo_subset_Icc_self hu)
      rw [he, Pocket.arc, N15_1.trace_part c hp.1 hp.2.1.le hp.2.2.1] at h3
      obtain ⟨v, hv, hv'⟩ := h3
      exact ⟨v, time_unit hp hv, hv'⟩
    have h3 : 0 ≤ (localCoord p.chart x).im := by
      have h4 : p.chart (pt x) ∈ closure half := closure_mono (fun y hy => (dom_in hp hy).1)
        (by rw [← N6_6Branch.closed_image hp]; exact mem_image_of_mem _ (mem_Hbar_iff.2 hxH))
      rw [S.chart_coord hp hxH] at h4
      exact mem_Hbar_iff.1 h4
    rcases h3.eq_or_lt with h4 | h4
    · exact Or.inr h4.symm
    · exact Or.inl ⟨S.mem_trace.1 h2, h4⟩
  · exact Or.inr (coord_base_pos hp hs h).1

omit S in
theorem coord_arg (hp : p.ofChord c) (hs : p.side = .right) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun z => (pocketLog p z).im) (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 0) := by
  simp only [pocketLog_im]
  exact hp.2.2.2.2.2.2.2.2.2.2 x (by rw [hs]; show (0:ℝ) < 1 * x; linarith)

omit S in
theorem coord_zero {e : ℝ≥0} {l : ℝ≥0∞} (hp : p.ofChord c) (hT : Times R p e l) : localCoord p.chart 0 = R e := by
  show value (p.chart (pt 0)) = R e
  rw [chart_zero hp, ← entry_eq hp, hT.entry]; rfl

end Pair

end IGBlueprint.Lib.ExtYu
