import IGBlueprint.Lib.N50_2FinGbh
import IGBlueprint.Lib.N50_2FinDet
import IGBlueprint.Lib.N15_7FinGap

/-!
# Node 50.2, `LaterStep` and `InnerStep`: the field of the common disk, explicitly

`Rch d F` is the chart of the common disk with zero at its leaving point, `Pm₀ d` the map to the chart of the lower disk. `out_form`: the field of the
closing chord, read outwards, in the outer coordinate of the target, with the argument written out.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Bornology
open scoped Real

namespace IGBlueprint.Lib.N50_2Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N57_2Fin (clH_half gi coverIn_pt gi_mem gi_diff neg_inv_mem neg_inv_inv arg_neg_inv arg_contH H_ne)
open IGBlueprint.Lib.N47_2FinLaw (cl_iff isOpen_H convex_H conf_neginv)
open IGBlueprint.Lib.N42_1Fin (Conf)

/-- The chart of the common disk with zero at the leaving point. -/
def Rch (F : SphereMap) (z : ℂ) : ℂ := localCoord (F ∘ exchange) z

/-- The map from the chart of the common disk to the chart of the lower disk. -/
def Pv (d : Host) (z : ℂ) : ℂ := -(N48_2Fin.Fc (cut d) (-z⁻¹ + (driver d : ℂ)))⁻¹

/-- The outer coordinate of the target on the common disk. -/
def Mo (d : Host) (F : SphereMap) (z : ℂ) : ℂ := -(gi d.q (Rch F z))⁻¹

/-- The ground indices of the two walls. -/
def ni (d : Host) : ℤ := (d.b.ray d.i .right).groundIndex
def nj (d : Host) : ℤ := (d.b.ray d.j .right).groundIndex

/-- The argument of the map between the two charts. -/
def Apv (d : Host) (z : ℂ) : ℝ := 2 * (Pv d z).arg - 2 * z.arg + N48_2Fin.Ac (cut d) (-z⁻¹ + (driver d : ℂ))

/-- The angle which the outward field collects over the target. -/
def Etg (d : Host) (v : ℂ) : ℝ := coverArgument v + 2 * (gi d.q v).arg + phs d.C (gi d.q v)

variable {d : Host} {F : SphereMap} {C : Chamber}

/-- The strip chart of the common disk from its leaving point. -/
theorem Fra.strip' (h : Fra d F C) : StripChart (F ∘ exchange) C.U C.leave C.enter := N15_7Fin.chart_exchange h.strip

theorem Fra.fin (h : Fra d F C) {z : ℂ} (hz : z ∈ closure H) : (F ∘ exchange) (pt z) ≠ pole := fun e => by
  have h1 : (F ∘ exchange) pole = pole := h.strip'.1.2.2.trans h.enter
  exact OnePoint.coe_ne_infty z (h.strip'.2 (clH_half hz) N1_1.pole_mem_closure_half (e.trans h1.symm))

theorem Fra.val (h : Fra d F C) {z : ℂ} (hz : z ∈ closure H) : pt (Rch F z) = (F ∘ exchange) (pt z) := N57_2Fin.pt_value (h.fin hz)

theorem Fra.rcont (h : Fra d F C) : ContinuousOn (Rch F) (closure H) := fun z hz => by
  have h1 : ContinuousAt value ((F ∘ exchange) (pt z)) := by rw [← h.val hz]; exact N59_2Fin.continuousAt_value
  exact ContinuousAt.comp_continuousWithinAt (g := value) (f := (F ∘ exchange) ∘ pt) h1
    ((h.strip'.1.1.2 (pt z) (clH_half hz)).comp OnePoint.continuous_coe.continuousWithinAt fun w hw => clH_half hw)

theorem Fra.rinj (h : Fra d F C) : InjOn (Rch F) (closure H) := fun z hz w hw e => by
  have h1 := h.val hz
  rw [e, h.val hw] at h1
  exact OnePoint.coe_injective (h.strip'.2 (clH_half hz) (clH_half hw) h1.symm)

theorem Fra.rU (h : Fra d F C) {z : ℂ} (hz : z ∈ H) : pt (Rch F z) ∈ C.U := by
  rw [h.val (subset_closure hz)]; exact h.strip'.1.1.1.2.2.1.mapsTo ⟨z, hz, rfl⟩

theorem Fra.rmaps (h : Fra d F C) : MapsTo (Rch F) H H := fun z hz => by
  obtain ⟨w, hw, e⟩ := h.sub (h.rU hz)
  rw [← OnePoint.coe_injective e]; exact hw

theorem Fra.rdiff (h : Fra d F C) : DifferentiableOn ℂ (Rch F) H := fun z hz =>
  (h.strip'.1.1.1.2.2.2.2 z ⟨z, hz, rfl⟩ (h.fin (subset_closure hz))).differentiableWithinAt

theorem Fra.rinf (h : Fra d F C) : Tendsto (Rch F) (cobounded ℂ ⊓ 𝓟 (closure H)) (cobounded ℂ) := by
  have hco : Tendsto (fun z : ℂ => pt z) (cobounded ℂ) (𝓝 pole) := by
    rw [Metric.cobounded_eq_cocompact, ← coclosedCompact_eq_cocompact]
    exact OnePoint.tendsto_coe_infty
  have h1 : Tendsto (fun z : ℂ => pt z) (cobounded ℂ ⊓ 𝓟 (closure H)) (𝓝[closure half] pole) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hco.mono_left inf_le_left, ?_⟩
    filter_upwards [mem_inf_of_right (mem_principal_self (closure H))] with z hz using clH_half hz
  have h2 := (h.strip'.1.1.2 pole N1_1.pole_mem_closure_half).tendsto.comp h1
  rw [h.strip'.1.2.2, h.enter] at h2
  rw [show Tendsto (Rch F) (cobounded ℂ ⊓ 𝓟 (closure H)) (cobounded ℂ) ↔ Tendsto (Rch F) (cobounded ℂ ⊓ 𝓟 (closure H)) (comap OnePoint.some (𝓝 OnePoint.infty)) by
    rw [OnePoint.comap_coe_nhds_infty, coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact], tendsto_comap_iff]
  refine h2.congr' ?_
  filter_upwards [mem_inf_of_right (mem_principal_self (closure H))] with z hz
  exact (h.val hz).symm

theorem Pv_mem (S : Site d) {z : ℂ} (hz : z ∈ H) : Pv d z ∈ H := by
  refine neg_inv_mem (N48_2Fin.Fc_mem S.bdd ?_)
  have := neg_inv_mem hz
  show 0 < (-z⁻¹ + (driver d : ℂ)).im
  rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact this

/-- **The two charts over the plane.** -/
theorem proj_eq (hc : d.clean) (S : Site d) (R : resolved d) (h : Fra d F C) {z : ℂ} (hz : z ∈ H) :
    d.C.project (gi d.q (Rch F z)) + d.z = d.V.project (Pv d z) + d.u := by
  have vC : d.C.valid := hc.2.1.1.1
  have vV : d.V.valid := S.walls.1.1
  have hw := neg_inv_mem hz
  have hw' : -z⁻¹ + (driver d : ℂ) ∈ H := by
    show 0 < (-z⁻¹ + (driver d : ℂ)).im
    rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hw
  have hy := gi_mem S.q_mem (h.rmaps hz)
  refine OnePoint.coe_injective ?_
  show pt (d.C.project (gi d.q (Rch F z)) + d.z) = pt (d.V.project (Pv d z) + d.u)
  rw [← N34_5FinPrj.chartAt_pt vC d.z hy, ← N34_5FinPrj.chartAt_pt vV d.u (Pv_mem S hz)]
  have e1 : exchange (pt z) = pt (-z⁻¹) := N6_3.exchange_pt (H_ne hz)
  have e4 := h.eq (subset_closure ⟨_, hw, rfl⟩ : pt (-z⁻¹) ∈ closure half)
  have e5 : d.inC (pt (gi d.q (Rch F z))) = inD d (pt (-z⁻¹)) := by
    rw [← e4]
    show _ = d.inC (coverIn d.q (F (pt (-z⁻¹))))
    rw [← e1, show F (exchange (pt z)) = pt (Rch F z) from (h.val (subset_closure hz)).symm, coverIn_pt (h.rmaps hz)]
  show d.inC (pt (gi d.q (Rch F z))) = _
  rw [e5]
  have e6 : (cut d).hydroChart (pt (-z⁻¹ + (driver d : ℂ))) = pt (N48_2Fin.Fc (cut d) (-z⁻¹ + (driver d : ℂ))) := by
    refine (N14_2Fin.pt_value_eq fun e => ?_).symm
    have h7 := R.2.2.2.2.2.2.2.2.2.1.1.1.2.2.1.mapsTo (show pt (-z⁻¹ + (driver d : ℂ)) ∈ half from ⟨_, hw', rfl⟩)
    rw [e] at h7
    obtain ⟨x, -, h8⟩ := h7
    exact OnePoint.coe_ne_infty x h8
  show d.V.chartAt d.u (exchange ((cut d).hydroChart (pt (-z⁻¹ + (driver d : ℂ))))) = _
  rw [e6, N6_3.exchange_pt (N43_5Fin.ne_zero_of_H (N48_2Fin.Fc_mem S.bdd hw'))]
  rfl

theorem Mo_mem (S : Site d) (h : Fra d F C) {z : ℂ} (hz : z ∈ H) : Mo d F z ∈ H := neg_inv_mem (gi_mem S.q_mem (h.rmaps hz))

/-- **Reading outwards.** -/
theorem conj_out {k : ℝ} {ψ : ℂ → ℂ} {a : ℂ → ℝ} (hd : DifferentiableOn ℂ ψ H) (hi : InjOn ψ H) (hm : MapsTo ψ H H) (ha : ContinuousOn a H) (Y : HField) :
    centeredOut k (pullAdd hWin ψ (fun z => chi k * a z) Y) = coordField hWin (fun z => -(ψ (-z⁻¹))⁻¹)
      (fun z => a (-z⁻¹) - 2 * z.arg + 2 * (-(ψ (-z⁻¹))⁻¹).arg) (chi k) (centeredOut k Y) := by
  have hJ := conf_neginv
  have hψ : Conf ψ := ⟨hd, hi, hm⟩
  have hm' : Conf fun z => -(ψ (-z⁻¹))⁻¹ := ⟨hJ.hol.comp (hd.comp hJ.hol hJ.maps) fun z hz => hm (hJ.maps hz),
    fun z hz w hw e => hJ.inj hz hw (hi (hJ.maps hz) (hJ.maps hw) (inv_injective (neg_injective e))), fun z hz => neg_inv_mem (hm (hJ.maps hz))⟩
  have cJ : ContinuousOn (fun z : ℂ => chi k * (2 * z.arg - π)) H := continuousOn_const.mul ((continuousOn_const.mul arg_contH).sub continuousOn_const)
  have ca : ContinuousOn (fun z => -(chi k * a z)) H := (continuousOn_const.mul ha).neg
  have cb : ContinuousOn (fun z => -chi k * (a (-z⁻¹) - 2 * z.arg + 2 * (-(ψ (-z⁻¹))⁻¹).arg)) H :=
    continuousOn_const.mul (((ha.comp hJ.hol.continuousOn hJ.maps).sub (continuousOn_const.mul arg_contH)).add
      (continuousOn_const.mul (arg_contH.comp hm'.hol.continuousOn hm'.maps)))
  have e1 : -(pullAdd hWin ψ (fun z => chi k * a z) Y) = pullAdd hWin ψ (fun z => -(chi k * a z)) (-Y) := by
    refine Eq.trans ?_ (N34_5FinDsk.pull_neg (U := hWin) (V := hWin) hd hi hm ca Y).symm
    refine congrArg Neg.neg (congrArg (fun b => pullAdd hWin ψ b Y) (funext fun z => ?_)); exact (neg_neg _).symm
  show pullAdd hWin (fun z => -z⁻¹) (fun z => chi k * (2 * z.arg - π)) (-(pullAdd hWin ψ (fun z => chi k * a z) Y)) =
    pullAdd hWin (fun z => -(ψ (-z⁻¹))⁻¹) (fun z => -chi k * (a (-z⁻¹) - 2 * z.arg + 2 * (-(ψ (-z⁻¹))⁻¹).arg))
      (pullAdd hWin (fun z => -z⁻¹) (fun z => chi k * (2 * z.arg - π)) (-Y))
  rw [e1, hψ.pullAdd_comp hJ ca cJ, hJ.pullAdd_comp hm' cJ cb]
  refine N14_1.pullAdd_congrOn (V := hWin) (fun z _ => ?_) (fun z hz => ?_) _
  · show ψ (-z⁻¹) = -(-(ψ (-z⁻¹))⁻¹)⁻¹
    exact (neg_inv_inv _).symm
  · show -(chi k * a (-z⁻¹)) + chi k * (2 * z.arg - π) = chi k * (2 * (-(ψ (-z⁻¹))⁻¹).arg - π) +
      -chi k * (a (-z⁻¹) - 2 * z.arg + 2 * (-(ψ (-z⁻¹))⁻¹).arg)
    ring

end IGBlueprint.Lib.N50_2Fin
