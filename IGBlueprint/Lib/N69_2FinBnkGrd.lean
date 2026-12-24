import IGBlueprint.Lib.N69_2FinBnkGrc

/-!
# Node 69.2, `BankStep`: the way between the cover and the outward half-plane

**`go_down`**: a common arc of the bank `Z` and the walk `mtV` of a copy gives common incoming paths of the image `A` of the bank and the walk `wlkV` in the outward chart. **`go_up`**: the way
back for the outgoing paths; the outward chart is injective near the point.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_2Fin (Co neg)
open IGBlueprint.Lib.N59_1Fin (Meet Ahead arc_run)
open IGBlueprint.Lib.N67_1Fin (Pic Both both_of co_comp co_move co_move_neg co_lift)
open IGBlueprint.Lib.N69_3Fin (toO)

variable {A Z W : Curve} {F O : SphereMap} {t v t' : ℝ} {φ κ : ℝ → ℝ}

/-- A map of the sphere on finite points. -/
def onFin (F : SphereMap) (ζ : ℂ) : ℂ := value (F (pt ζ))

theorem both_up (p : Pic F Z φ) (hs : StrictMonoOn φ (Icc 0 1)) (ht : t ∈ Ioo (0 : ℝ) 1) (hh : Z.run t ≠ pole) :
    Both (fun r => onFin F (value (Z.run r))) (fun r => value ((Z.map F).run r)) t (φ t) := by
  obtain ⟨ε, hε, h1⟩ := fin_near Z hh
  refine (both_ev ?_).trans (both_fin p hs ht)
  filter_upwards [Ioo_mem_nhds (show t - ε < t by linarith) (show t < t + ε by linarith)] with r hr
  show value (F (pt (value (Z.run r)))) = _
  rw [fin_val (h1 r hr)]

theorem both_lo (p : Pic O W κ) (hs : StrictMonoOn κ (Icc 0 1)) (hv : v ∈ Ioo (0 : ℝ) 1) (hh : (W.map O).run (κ v) ≠ pole) :
    Both (fun r => value (F (O (W.run r)))) (fun r => onFin F (value ((W.map O).run r))) v (κ v) := by
  have hI := Icc_mem_nhds hv.1 hv.2
  obtain ⟨ε, hε, h1⟩ := fin_near _ hh
  have hc : ContinuousAt κ v := p.cts.continuousAt hI
  have hn : κ ⁻¹' Ioo (κ v - ε) (κ v + ε) ∩ Icc 0 1 ∈ 𝓝 v := inter_mem (hc.preimage_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith))) hI
  refine both_of hn (p.cts.mono inter_subset_right) (hs.mono inter_subset_right) fun r hr => ?_
  show value (F (pt (value ((W.map O).run (κ r))))) = _
  rw [fin_val (h1 _ hr.1), p.run r hr.2]

/-- **Down.** -/
theorem go_down (hZ : Z.Simple) (hT : (W.map O).Simple) (hX : (Z.map F).Simple) (hA : A.Simple) (p : Pic F Z φ) (sp : StrictMonoOn φ (Icc 0 1))
    (q : Pic O W κ) (sq : StrictMonoOn κ (Icc 0 1)) (ht : t ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) (ht' : t' ≤ 1) (h1 : Z.run t ≠ pole) (h2 : F (Z.run t) ≠ pole)
    (hm : Meet Z (W.map O) t (κ v)) (hx : Meet (Z.map F) A (φ t) t') :
    Co (neg fun r => value (A.run r)) (neg fun r => value (F (O (W.run r)))) (-t') (-v) := by
  have hr : Z.run t = (W.map O).run (κ v) := by obtain ⟨a, -, b, -, e⟩ := hm; exact (arc_run e).2
  have hκ := (q.inner sq hv).2.le
  have hφ := (p.inner sp ht).2.le
  have a1 := co_comp (onFin F) (co_meet hZ hT ht.2.le hκ hm h1)
  have a2 := co_move_neg (both_up p sp ht h1) (both_lo (F := F) q sq hv (hr ▸ h1)).symm a1
  have a3 := co_meet hX hA hφ ht' hx (by rw [p.run t ⟨ht.1.le, ht.2.le⟩]; exact h2)
  exact a3.symm.trans a2

/-- **Up.** -/
theorem go_up (hZ : Z.Simple) (hT : (W.map O).Simple) (hX : (Z.map F).Simple) (hA : A.Simple) (p : Pic F Z φ) (sp : StrictMonoOn φ (Icc 0 1))
    (q : Pic O W κ) (sq : StrictMonoOn κ (Icc 0 1)) (ht : t ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) (ht' : 0 ≤ t') (h1 : Z.run t ≠ pole) (h2 : F (Z.run t) ≠ pole)
    (hr : Z.run t = (W.map O).run (κ v)) {N : Set ℂ} (hN : N ∈ 𝓝 (value (Z.run t))) (hi : InjOn (onFin F) N) (hx : Ahead (Z.map F) A (φ t) t')
    (hc : Co (fun r => value (A.run r)) (fun r => value (F (O (W.run r)))) t' v) : Ahead Z (W.map O) t (κ v) := by
  have hκ := q.inner sq hv
  have hφ := p.inner sp ht
  have h3 : (W.map O).run (κ v) ≠ pole := hr ▸ h1
  have a3 := co_ahead hX hA hφ.1.le ht' hx (by rw [p.run t ⟨ht.1.le, ht.2.le⟩]; exact h2)
  have a2 := co_move (both_up p sp ht h1).symm (both_lo (F := F) q sq hv h3) (a3.trans hc)
  exact ahead_co hZ hT ⟨ht.1.le, ht.2⟩ ⟨hκ.1.le, hκ.2⟩ h1 h3 (co_lift (val_cont Z h1) (val_cont _ h3) (congrArg value hr) hN hi a2)

end IGBlueprint.Lib.N69_2Fin
