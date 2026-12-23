import IGBlueprint.Lib.N47_4FinTrn
import IGBlueprint.Lib.N64_6FinDsk
import IGBlueprint.Lib.N47_4FinCvg

/-!
# Node 47.4: the chart of a cell in the outward half-plane

For a cell of a band in the closed disc the chart `localCoord (toOut u ∘ f)` is finite, continuous and injective on the closed half-plane and holomorphic
inside.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (edge_times edge_free contact_on run_mem)

theorem open_cdisc {O : Set Sph} (hO : IsOpen O) (h : O ⊆ closure disc) : O ⊆ disc := by
  intro x hx
  obtain ⟨z, hz, rfl⟩ : ∃ z : ℂ, z ∈ Metric.closedBall (0 : ℂ) 1 ∧ pt z = x := by
    have := h hx; rwa [N47_2Fin.cdisc_eq] at this
  have h1 : pt ⁻¹' O ⊆ Metric.closedBall (0 : ℂ) 1 := fun w hw => by
    have h2 := h hw
    rw [N47_2Fin.cdisc_eq] at h2
    obtain ⟨w', h3, e⟩ := h2
    exact OnePoint.coe_injective e ▸ h3
  have h2 : z ∈ interior (Metric.closedBall (0 : ℂ) 1) := mem_interior.2 ⟨_, h1, hO.preimage OnePoint.continuous_coe, hx⟩
  rw [interior_closedBall _ one_ne_zero] at h2
  exact ⟨z, h2, rfl⟩

namespace Rnd

variable {K : ℝ} {u : ℂ} {Z : BankPair} {X : Curve} {τ : Sph} (h : Rnd K u Z X τ) {C : Chamber} {f : SphereMap}
include h

theorem disk (hC : C ∈ Z.disks) : C.U ⊆ disc :=
  open_cdisc (Bnd.cell_open hC).1 fun x hx => h.band.2.2.1 (Or.inl (mem_iUnion₂.2 ⟨C, hC, hx⟩))

theorem cl_disk (hC : C ∈ Z.disks) : closure C.U ⊆ closure disc := closure_mono (h.disk hC)

theorem no_pole (hC : C ∈ Z.disks) : pole ∉ C.U := fun hh => N47_2Fin.pole_cdisc (subset_closure (h.disk hC hh))

theorem opening_end (s : Side) : (Z s).run 1 = pt (cis (2*u.arg)) := (h.band.1.1 s).2.2.trans h.opening

theorem chart_mem (hC : C ∈ Z.disks) (hf : Z.fits C f) {z : ℂ} (hz : z ∈ closure H) : f (pt z) ∈ closure disc := by
  refine h.cl_disk hC ?_
  rw [(N38_1Fin.frontier_strip hf.1).2.1]; exact mem_image_of_mem f (N47_2FinLaw.pt_cl hz)

/-- **The chart is finite.** -/
theorem chart_fin (hC : C ∈ Z.disks) (hf : Z.fits C f) {z : ℂ} (hz : z ∈ closure H) : toOut u (f (pt z)) ≠ pole := by
  intro e
  have hI1 : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  have e1 : f (pt z) = pt (cis (2*u.arg)) := N64_6Fin.out_injective h.hu (e.trans (out_opening h.hu).symm)
  have hoc : pt (cis (2*u.arg)) ∈ Z.contacts := ⟨h.opening_end .left ▸ run_mem _ hI1, h.opening_end .right ▸ run_mem _ hI1⟩
  rcases (clH.1 hz).eq_or_lt with h0 | h0
  · have e2 : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by simpa using h0.symm)
    by_cases hx : z.re = 0
    · have h1 : C.leave = pt (cis (2*u.arg)) := by rw [← hf.1.1.2.1, ← e1, e2, hx]; norm_num
      obtain ⟨l, hl, m, hm, hlm, e3, -, -⟩ := edge_times (h.simple .left) hC
      rw [h1, ← h.opening_end .left] at e3
      have := h.simple .left hl hI1 e3
      linarith [hm.2]
    · obtain ⟨s, hs⟩ : ∃ s : Side, z.re ∈ s.ray := N9_3Fin.sign_pos_or hx
      have h1 : f (pt z) ∈ (Z.across C s).openTrace := by rw [← hf.2 s, e2]; exact ⟨_, ⟨_, hs, rfl⟩, rfl⟩
      exact edge_free h.simple h.order hC h1 (e1 ▸ hoc)
  · have h1 : f (pt z) ∈ C.U := hf.1.1.1.1.2.2.1.mapsTo ⟨z, h0, rfl⟩
    exact Set.disjoint_left.1 h.occ_rim (mem_iUnion₂.2 ⟨C, hC, h1⟩) (Or.inl (e1 ▸ hoc.1))

theorem chart_cont (hC : C ∈ Z.disks) (hf : Z.fits C f) : ContinuousOn (localCoord (toOut u ∘ f)) (closure H) := fun z hz => by
  have h1 : ContinuousOn (fun z => toOut u (f (pt z))) (closure H) := (N64_6Fin.out_cont h.hu).comp_continuousOn
    (hf.1.1.1.2.comp OnePoint.continuous_coe.continuousOn fun z hz => N47_2FinLaw.pt_cl hz)
  exact (N4_5.continuousAt_value (h.chart_fin hC hf hz)).comp_continuousWithinAt (f := fun z => toOut u (f (pt z))) (h1 z hz)

theorem chart_inj (hC : C ∈ Z.disks) (hf : Z.fits C f) : InjOn (localCoord (toOut u ∘ f)) (closure H) := fun z hz w hw e => by
  have h1 : toOut u (f (pt z)) = toOut u (f (pt w)) := by
    rw [← N17_2Chart.pt_value (h.chart_fin hC hf hz), ← N17_2Chart.pt_value (h.chart_fin hC hf hw)]; exact congrArg pt e
  exact OnePoint.coe_injective (hf.1.2 (N47_2FinLaw.pt_cl hz) (N47_2FinLaw.pt_cl hw) (N64_6Fin.out_injective h.hu h1))

theorem chart_hol (hC : C ∈ Z.disks) (hf : Z.fits C f) : DifferentiableOn ℂ (localCoord (toOut u ∘ f)) H := fun z hz => by
  have h1 : f (pt z) ∈ C.U := hf.1.1.1.1.2.2.1.mapsTo ⟨z, hz, rfl⟩
  have hne : ∀ w ∈ H, f (pt w) ≠ pole := fun w hw e => h.no_pole hC (e ▸ hf.1.1.1.1.2.2.1.mapsTo ⟨w, hw, rfl⟩)
  have h2 : DifferentiableAt ℂ (localCoord f) z := hf.1.1.1.1.2.2.2.2 z ⟨z, hz, rfl⟩ (hne z hz)
  have hval : ∀ w ∈ H, pt (localCoord f w) = f (pt w) := fun w hw => N17_2Chart.pt_value (hne w hw)
  have h3 : DifferentiableAt ℂ (localCoord (toOut u)) (localCoord f z) :=
    ((N64_6Fin.emb_out h.hu fun C hC => h.disk hC).conf C hC _ (by rw [hval z hz]; exact h1)).2
  refine ((h3.comp z h2).congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [QuantumZipper.isOpen_H.mem_nhds hz] with w hw
  show value (toOut u (f (pt w))) = value (toOut u (pt (localCoord f w)))
  rw [hval w hw]

theorem chart_half (hC : C ∈ Z.disks) (hf : Z.fits C f) {z : ℂ} (hz : z ∈ H) : localCoord (toOut u ∘ f) z ∈ H := by
  obtain ⟨w, hw, e⟩ := N64_6Fin.out_half h.hu (h.disk hC (hf.1.1.1.1.2.2.1.mapsTo ⟨z, hz, rfl⟩))
  show value (toOut u (f (pt z))) ∈ H
  rw [← e]; exact hw

end Rnd

/-! ### Two sets of data for one chart -/

variable {K : ℝ} {w : Word} {u : ℂ} {R R' : RoundCell}

/-- **The means of two data for one chart agree.** -/
theorem mean_same (hf : ∀ x : ℝ, R.chart u (realPt x) = R'.chart u (realPt x)) (hp : ∀ x : ℝ, R.chart u (realPt x) ≠ pole)
    (h : R.inherits K w u) (h' : R'.inherits K w u) : EqOn R.b.mean R'.b.mean QuantumZipper.H := by
  have h1 := N49_5Fin.inh_same hf (fun x _ => hp x) h h'
  intro z hz
  rw [mean_poisson h.1 hz, mean_poisson h'.1 hz]
  refine MeasureTheory.integral_congr_ae ?_
  have hN : (insert (0 : ℝ) ((R.b.changes : Set ℝ) ∪ R'.b.changes)).Countable := ((R.b.changes.countable_toSet).union R'.b.changes.countable_toSet).insert 0
  filter_upwards [MeasureTheory.compl_mem_ae_iff.2 (hN.measure_zero MeasureTheory.volume)] with x hx
  simp only [mem_compl_iff, mem_insert_iff, mem_union, Finset.mem_coe, not_or] at hx
  rw [cln_off hx.2.1, cln_off hx.2.2, h1 x hx.1 hx.2.1 hx.2.2]

theorem SameCell.cellMean (h : SameCell R R') (hp : ∀ x : ℝ, R.chart u (realPt x) ≠ pole) (h1 : R.inherits K w u) (h2 : R'.inherits K w u) :
    EqOn (cellMean K R) (cellMean K R') QuantumZipper.H := fun z hz => by
  unfold N47_4Fin.cellMean
  rw [mean_same (fun x => h.chart (N47_2Fin.real_cl x)) hp h1 h2 hz, h.arg hz]

end IGBlueprint.Lib.N47_4Fin
