import IGBlueprint.Lib.N69_2FinBnkCov
import IGBlueprint.Lib.N69_2FinBnkAsm
import IGBlueprint.Lib.N65_4FinRay
import IGBlueprint.Lib.N67_1FinRex

/-!
# Node 69.2, `BankStep`: the walks of the copies run along listed rays at interior times

`low_germ`: at a time at which the walk of the copy is in its open half-plane, its outward image has the germ of a listed ray of the outward field.
`mt_out`: the outward image is the image of the walk in the cover (`mtV`) under `coverOut u`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N69_3Fin (toO toO_cont toO_maps)
open IGBlueprint.Lib.N28_4Fin (Germ)
open IGBlueprint.Lib.N43_2Fin (Xr Lv)
open IGBlueprint.Lib.N43_1Fin (Basis ratW ratW_basis)

variable {K : ℝ} {w : Word} {u : ℂ} {a : Arrival} {i : ℕ} {Ψ : SphereMap} {S : Curve} {l : ℝ} {s : Side} {z : ℕ → ℂ} {g : HField}

theorem toO_half (hz : N62_7Fin.Slit a.stem a.z a.x a.port a.seam) (hg : gapV a i ≠ 0) : MapsTo (toO a i) half half := by
  rintro _ ⟨z, hz', rfl⟩
  rw [(toO_pt hz hg hz').1]; exact ⟨_, (toO_conf hz hg).maps hz', rfl⟩

theorem toO_inj (hz : N62_7Fin.Slit a.stem a.z a.x a.port a.seam) (hg : gapV a i ≠ 0) : InjOn (toO a i) half := by
  rintro _ ⟨z, hz', rfl⟩ _ ⟨z', hz'', rfl⟩ e
  rw [(toO_pt hz hg hz').1, (toO_pt hz hg hz'').1] at e
  exact congrArg pt ((toO_conf hz hg).inj hz' hz'' (OnePoint.coe_injective e))

/-- The walk of a copy runs along a listed ray near the time `t`. -/
def GermV (K : ℝ) (w : Word) (z : ℕ → ℂ) (g : HField) (a : Arrival) (i : ℕ) (s : Side) (t : ℝ) : Prop :=
  ∃ j, ∃ τ ∈ Lv (dual K) s.θ (w.outerSteps K) (z j) (centeredOut (dual K) g),
    Germ (fun x => value (toO a i ((wlkV K a i s).run x))) (Xr (dual K) s.θ (w.outerSteps K) (z j) (centeredOut (dual K) g)) t τ

/-- **At interior times the walks run along listed rays.** -/
theorem low_germ (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (hz : denseList hWin z) : ∀ᵐ g ∂w.field K, N65_4Fin.RayGood K w z g →
    N62_7Fin.Slit (low K w u g).stem (low K w u g).z (low K w u g).x (low K w u g).port (low K w u g).seam → (low K w u g).regularHit →
      ∀ i ≤ (low K w u g).index.natAbs, ∀ s : Side, (wlkV K (low K w u g) i s).Simple →
        ∀ t ∈ Ioo (0 : ℝ) 1, (wlkV K (low K w u g) i s).run t ∈ half → GermV K w z g (low K w u g) i s t := by
  have hk := N47_2Fin.dual_flowing hK.1
  have hb := N47_2Fin.outerSteps_valid K w
  filter_upwards [low_cvd hK hw hu hz (ratW_basis (points hWin)),
    ae_all_iff.2 fun s : Side => N65_4Fin.out_ae w (N47_2Fin.Pie.rays_known hk hb hz s.θ)] with g h1 h3 h2 hS hr i hi s hsim t ht hh
  have hg := gap_ne (i := i) hS.mid
  have ho : {x | (wlkV K (low K w u g) i s).run x ∈ half} ∩ Ioo 0 1 ∈ 𝓝 t := inter_mem
    ((N17_2Window.continuous_run _).continuousAt.preimage_mem_nhds (N17_2Far.isOpen_half.mem_nhds hh)) (Ioo_mem_nhds ht.1 ht.2)
  obtain ⟨ε, hε, h4⟩ := Metric.mem_nhds_iff.1 ho
  rw [Real.ball_eq_Ioo] at h4
  have hA : max 0 (t - ε) < t := max_lt ht.1 (by linarith)
  have hB : t < min 1 (t + ε) := lt_min ht.2 (by linarith)
  exact N65_3Fin.cvd_germ (h1 hr i hi s) hsim (fun i => hz.1 (mem_range_self i)) (fun i => (h2.good i s).1.1) (fun q => ⟨q.1.1, (h3 s).1 q⟩)
    (le_max_left _ _) (min_le_left _ _) ⟨hA, hB⟩ (fun x hx => (h4 ⟨(le_max_right _ _).trans_lt hx.1, hx.2.trans_le (min_le_right _ _)⟩).1)
    ((toO_cont hS hg).mono subset_closure) (toO_inj hS hg) (toO_half hS hg)

/-- **The walk in the cover and its outward image.** -/
theorem mt_out (hS : StemGood u a S l) (hU : Unfold u a S l Ψ) {x : Sph} (hx : x ∈ closure half) :
    coverOut u (outF a i Ψ x) = toO a i x := by
  have h := cht_out (i := i) (gap_ne hS.slit.mid) hU hx
  exact h

end IGBlueprint.Lib.N69_2Fin
