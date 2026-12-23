import IGBlueprint.Lib.N48_2FinDet
import IGBlueprint.Lib.N34_5FinWal
import IGBlueprint.Lib.N34_5FinPinDk

/-!
# Node 48.2: the new sides run along the rays from the mark

`Sc.rim`: the boundary values of the chart of the piece. `Tw.ride`: between the last point and the change of the color the boundary values run along
the ray from the mark which bounds the second disk on the left, away from the mark; on the other part they run along the other ray.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Function
open scoped Real Classical

namespace IGBlueprint.Lib.N48_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N34_5Fin (Geo Sites wls)
open IGBlueprint.Lib.N29_11Fin (line)

variable {k : ℝ} {u : ℂ} {q : ℕ → ℂ} {L R L' R' : ℕ → Ray} {c c' : Contour} {i m : ℕ} {l l' : Lens} {B : Curve} {ℓ : ℂ}

/-- The boundary values of the chart of a disk at the exchanged point. -/
theorem Sc.rim (S : Sc k q u L R c i m l B ℓ) (y : ℝ) :
    Tendsto (fun w => pt (Ps l (q i) (B.byLabel ℓ) w)) (𝓝[H] (y : ℂ)) (𝓝 (l.chartAt (q i) (exchange (pt (Fc (B.byLabel ℓ) y))))) := by
  set A := B.byLabel ℓ with hA
  have hc := S.cut
  have cE : Continuous exchange := N17_2Rev.continuous_exchange
  have := N43_5Fin.Two.neBot y
  have h0 : pt (Fc A y) ∈ closure half := by
    have h1 : Fc A y ∈ closure H := mem_closure_of_tendsto (hc.lim y) (by filter_upwards [self_mem_nhdsWithin] with w hw using Fc_mem hc hw)
    exact map_mem_closure OnePoint.continuous_coe h1 fun w hw => ⟨w, hw, rfl⟩
  have h1 : ∀ x ∈ half, exchange x ∈ half := by
    rintro _ ⟨w, hw, rfl⟩
    rw [exch_pt (N43_5Fin.ne_zero_of_H hw)]; exact ⟨_, inv_H hw, rfl⟩
  have h2 : exchange (pt (Fc A y)) ∈ closure half := map_mem_closure cE h0 h1
  have h3 : Tendsto (fun w => exchange (pt (Fc A w))) (𝓝[H] (y : ℂ)) (𝓝[closure half] (exchange (pt (Fc A y)))) := by
    refine tendsto_nhdsWithin_iff.2 ⟨((cE.comp OnePoint.continuous_coe).tendsto _).comp (hc.lim y), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with w hw using subset_closure (h1 _ ⟨_, Fc_mem hc hw, rfl⟩)
  refine ((S.ext.2 _ h2).tendsto.comp h3).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  show l.chartAt (q i) (exchange (pt (Fc A w))) = _
  rw [exch_pt (N43_5Fin.ne_zero_of_H (Fc_mem hc hw))]
  exact S.at_ps hw

/-- The boundary value, read in the second disk. -/
theorem Tw.rim' (S : Tw k q u L R L' R' c c' i m l l' B ℓ) {y s : ℝ} (hs : s ≠ 0) (hok : N29_7Fin.LiftOK l')
    (h : Tendsto (Bb l l' (q i) (q m) (B.byLabel ℓ)) (𝓝[H] (y : ℂ)) (𝓝[H] (s : ℂ))) :
    l.chartAt (q i) (exchange (pt (Fc (B.byLabel ℓ) y))) = pt (Complex.exp (l'.liftMap s) + q m) := by
  have := N43_5Fin.Two.neBot y
  have hcl : (s : ℂ) ∈ closure H \ {0} := ⟨N29_7Fin.ofReal_clH s, fun h => hs (Complex.ofReal_eq_zero.1 h)⟩
  rw [← N34_5Fin.chart_lift hok (q m) hcl]
  refine tendsto_nhds_unique (S.toSc.rim y) ?_
  have h1 := (N36_2Fin.disk_data S.geo' S.fit'.1).1
  have h2 : Tendsto (fun w => pt (Bb l l' (q i) (q m) (B.byLabel ℓ) w)) (𝓝[H] (y : ℂ)) (𝓝[closure half] (pt (s : ℂ))) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.tendsto _).comp (h.mono_right nhdsWithin_le_nhds), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with w hw using subset_closure ⟨_, S.bb_mem hw, rfl⟩
  have h3 : pt (s : ℂ) ∈ closure half := map_mem_closure OnePoint.continuous_coe hcl.1 fun w hw => ⟨w, hw, rfl⟩
  refine ((h1.2 _ h3).tendsto.comp h2).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  show l'.chartAt (q m) (pt (Bb l l' (q i) (q m) (B.byLabel ℓ) w)) = _
  rw [S.at_pt' (S.bb_mem hw), S.bb_eq hw]

/-- **The new sides run along the two rays from the mark.** -/
theorem Tw.ride (S : Tw k q u L R L' R' c c' i m l l' B ℓ) {EL ER : PlaneRay} {n : ℤ} (h1 : Nice EL) (h2 : Nice ER)
    (hw : wls (L' m) (R' m) = (EL.sequence, (ER.addIndex n).sequence)) {α : ℂ → ℝ} {xl xr W : ℝ} {i₀ n₀ : ℤ} (hl : (B.byLabel ℓ).endImage .left = xl)
    (hr : (B.byLabel ℓ).endImage .right = xr) (hR : Rsp (Bb l l' (q i) (q m) (B.byLabel ℓ)) α xl xr i₀ W n₀) :
    (∃ κ : ℝ → ℝ, ContinuousOn κ (Ioo xl W) ∧ StrictAntiOn κ (Ioo xl W) ∧
      ∀ x ∈ Ioo xl W, l.chartAt (q i) (exchange (pt (Fc (B.byLabel ℓ) x))) = pt (pos EL (q m) (κ x))) ∧
    ∃ κ : ℝ → ℝ, ContinuousOn κ (Ioo W xr) ∧ StrictMonoOn κ (Ioo W xr) ∧
      ∀ x ∈ Ioo W xr, l.chartAt (q i) (exchange (pt (Fc (B.byLabel ℓ) x))) = pt (pos ER (q m) (κ x)) := by
  subst hl hr
  obtain ⟨p, a, -, hpc, hpm, hp⟩ := exists_ivl S.along
  have hat := S.fit'.1
  rw [hw] at hat
  obtain ⟨hok, τ, σ, w⟩ := N34_5Fin.Pin.walls_of h1 h2 hat
  have sl : Ioo ((B.byLabel ℓ).endImage .left) W ⊆ Ioo ((B.byLabel ℓ).endImage .left) ((B.byLabel ℓ).endImage .right) := Ioo_subset_Ioo_right hR.mem.2
  have sr : Ioo W ((B.byLabel ℓ).endImage .right) ⊆ Ioo ((B.byLabel ℓ).endImage .left) ((B.byLabel ℓ).endImage .right) := Ioo_subset_Ioo_left hR.mem.1
  have nl : ∀ x ∈ Ioo ((B.byLabel ℓ).endImage .left) W, p x < 0 := fun x hx => (hR.sgn x (sl hx) _ (hp x (sl hx)).1).1 hx.2
  have nr : ∀ x ∈ Ioo W ((B.byLabel ℓ).endImage .right), 0 < p x := fun x hx => (hR.sgn x (sr hx) _ (hp x (sr hx)).1).2 hx.1
  refine ⟨⟨σ ∘ p, w.lc.comp (hpc.mono sl) nl, fun x hx y hy hxy => w.la (nl x hx) (nl y hy) (hpm (sl hx) (sl hy) hxy), fun x hx => ?_⟩,
    τ ∘ p, w.rc.comp (hpc.mono sr) nr, fun x hx y hy hxy => w.rm (nr x hx) (nr y hy) (hpm (sr hx) (sr hy) hxy), fun x hx => ?_⟩
  · rw [S.rim' (nl x hx).ne hok (hp x (sl hx)).1, w.left _ (nl x hx)]
    exact congrArg pt (N31_6Fin.exp_line h1 0 _)
  · rw [S.rim' (nr x hx).ne' hok (hp x (sr hx)).1, w.right _ (nr x hx)]
    exact congrArg pt (N31_6Fin.exp_line h2 n _)

end IGBlueprint.Lib.N48_2Fin
