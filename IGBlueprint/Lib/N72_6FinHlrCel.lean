import IGBlueprint.Lib.N72_6FinHlrRid
import IGBlueprint.Lib.N72_6FinClrDefs
import IGBlueprint.Lib.N72_6FinCar
import IGBlueprint.Lib.N72_8FinGoiSee

/-!
# Node 72.6, the banks which ride: from the bank to the cells

`rd_of_bank`: a bank which has the heights of its angle at the time `t`, in the plane of the banks and for its normalised secants, gives the cells the value of its side at `t`.
(As `carry_rd`, with the bank itself in place of the walk and the identity in place of the chart.) `field_plane`: the field of a cell is the field of the plane.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N72_6Fin.Hlr

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N62_8Fin
open IGBlueprint.Lib.N72_6Fin.Fib IGBlueprint.Lib.N72_6Fin.Car
open IGBlueprint.Lib.N66_1Fin (cp reoff cell_clk)
open IGBlueprint.Lib.N46_3Fin (dpts)
open IGBlueprint.Lib.N72_5Fin (SecantLift)
open IGBlueprint.Lib.N57_2Fin (Arc0)
open IGBlueprint.Lib.N72_8Fin.Goi (plane proj_facts)

variable {p : ConeProfile} {x : DiskPair} {Z : BankPair} {C : Chamber} {d : RoundCell} {s : Side} {W : Window} {α : ℝ → ℝ → ℝ} {t : ℝ}

/-- **The field of the plane is the field of the cell.** -/
theorem field_plane (hK : 0 < p.K) (h : shape p x Z) (hC : C ∈ Z.disks) (hf : Z.fits C d.f) (hg : Lift H (localCoord d.f) d.arg) (hW : points W ⊆ H)
    (hWi : InjOn (localCoord coneProjection) (points W)) {y r : ℝ} {Ξ : ℂ → ℂ} {A : ℂ → ℝ}
    (k1 : DifferentiableOn ℂ Ξ (halfDisk r)) (k2 : InjOn Ξ (halfDisk r)) (k3 : MapsTo Ξ (halfDisk r) (points W)) (k4 : ContinuousOn A (halfDisk r))
    (k5 : ∀ z ∈ halfDisk r, Ξ z = localCoord d.f (y + z)) (k6 : ∀ z ∈ halfDisk r, A z = d.arg (y + z)) :
    coordField (hCap r) Ξ A (chi (dual p.K)) (plane p x W) = coordField (hCap r) (fun z => (y : ℂ) + z) (fun _ => 0) (chi (dual p.K)) (outC p d x) := by
  rw [← cap_pts] at k1 k2 k3 k4 k5 k6
  have q1 : ContinuousOn (fun z => -chi (dual p.K) * A z) (points (hCap r)) := continuousOn_const.mul k4
  have w1 : MapsTo (ech d) (points hWin) (points dWin) := fun z hz => by rw [dpts]; exact ech_D h hC hf hz
  have e1 : coordField (hCap r) Ξ A (chi (dual p.K)) (plane p x W) = pullAdd (hCap r) Ξ (fun z => -chi (dual p.K) * A z)
      (pullAdd W (localCoord coneProjection) (N72_8Fin.Goi.corr p) (-x.2)) := rfl
  have e2 : coordField (hCap r) (fun z => (y : ℂ) + z) (fun _ => 0) (chi (dual p.K)) (outC p d x) =
      pullAdd (hCap r) (fun z => (y : ℂ) + z) (fun z => -chi (dual p.K) * 0) (pullAdd hWin (ech d) (Fib.corr p d) (-x.2)) := by rw [outC_ech h hC hf hg]; rfl
  obtain ⟨g1, g2⟩ := proj_facts hW
  rw [e1, e2, N4_6FieldCompose.pullAdd_comp g1 hWi g2 (N72_8Fin.Goi.corr_cont.mono hW) k1 k2 k3 q1,
    N4_6FieldCompose.pullAdd_comp (ech_diff h hC hf) (ech_inj h hC hf) w1 (corr_cont h hC hf hg) (by fun_prop) (fun z _ w _ e => add_left_cancel e)
      (fun z hz => cap_up hz) continuousOn_const]
  refine N21_2Fin.pullAdd_congr_window _ (fun z hz => ?_) fun z hz => ?_
  · show localCoord coneProjection (Ξ z) = ech d (y + z)
    rw [N72_8Fin.Goi.proj_plane (hW (k3 hz)), k5 z hz]; rfl
  · have h1 := add_eq (p := p) (d := d) (f := id) (a := fun _ => 0) (ζ := Ξ z) hK (cap_up (y := y) hz) (k5 z hz)
    rw [k6 z hz, mul_zero, add_zero, ← h1, sub_zero]
    congr 1
    show _ = padd p id (fun _ => 0) (Ξ z)
    unfold padd N72_8Fin.Goi.corr
    simp only [add_zero]; rfl

/-- The bank is carried to itself by the identity, without a turn. -/
theorem wd_self {k o q w : ℝ} {B : Curve} (hq : 0 ≤ q) (hw : w ≤ 1) (ht : t ∈ Ioo q w) : Wd k o id (fun _ => 0) B B α α q w id 0 t := by
  refine ⟨univ, id, fun _ _ => 0, fun _ => 0, ⟨isOpen_univ, differentiableOn_id, injOn_id _, ⟨continuousOn_const, fun z _ w _ hzw => ⟨?_, rfl⟩⟩, fun z _ => tendsto_const_nhds,
    continuousOn_const, fun z _ hz => ⟨hz, rfl, by simp⟩⟩, Ioo q w, Ioo_mem_nhds ht.1 ht.2, subset_rfl, ⟨?_, ?_, strictMonoOn_id, continuousOn_id, fun r _ => ⟨mem_univ _, rfl⟩, ?_⟩⟩
  · simp only [id]
    rw [div_self (sub_ne_zero.2 hzw.symm)]
    exact ⟨one_ne_zero, by simp [cis]⟩
  · exact fun r hr => ⟨hq.trans_lt hr.1, hr.2.trans_le hw⟩
  · exact fun r hr => ⟨hq.trans_lt hr.1, hr.2.trans_le hw⟩
  · intro r _ r' _ _
    simp [reoff, cp]

/-- **From the bank to the cells.** -/
theorem rd_of_bank (hp : p.good) (h : shape p x Z) (hα : SecantLift (Z s) α) (ht : t ∈ Ioo (0 : ℝ) 1) {P : ℂ} (hP : (Z s).run t = pt P) (hPW : P ∈ points W) (hW : points W ⊆ H)
    (hWi : InjOn (localCoord coneProjection) (points W)) (hb : Banked (dual p.K) (plane p x W) (reoff (cp (Z s) α) (-s.θ * chi (dual p.K))) t) : Rd 0 p x Z s t := by
  intro C hC d hd y hy e
  have hB := arc_of h s
  refine ⟨fun _ => ?_, fun hn => absurd ?_ hn⟩
  swap
  · rw [← e, hP]; exact ⟨P, hW hPW, rfl⟩
  have Gs := cell_gst h hC hd.fits
  obtain ⟨φ, Q⟩ := cell_clk Gs s
  have hS := sec_of hB hα hd.ground
  have hφ : id t = φ |y| := hB.simple (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self (Q.mem _ (N66_1Fin.ray_mem hy))) (e.trans (Q.at_ hy).symm)
  obtain ⟨ρ, Ξ, L, A, τ, D⟩ := exists_hdc (φ := φ) (O' := onSphere W) hp.1 (wd_self (q := t / 2) (w := (t + 1) / 2) (by linarith [ht.1]) (by linarith [ht.2]) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    Gs hd.ground.1 Q hS hy hφ (OnePoint.isOpenMap_coe _ W.isOpen) ⟨P, hPW, hP.symm⟩ (hB.fin t (Ioo_subset_Ico_self ht))
  have hin : MapsTo Ξ (halfDisk ρ) (points W) := fun z hz => by
    obtain ⟨z', h1, h2⟩ := D.off z hz
    exact OnePoint.coe_injective h2 ▸ h1
  obtain ⟨r', hr', h2⟩ := hb _ _ _ _ _ _ D.chart hin
  have hr0 := hr'.1
  have h3 := h2 0 ⟨by linarith, hr0⟩ (r' / 2) ⟨by linarith, by linarith⟩ (by linarith)
  rw [D.height (r' / 2) ⟨by linarith, by linarith [hr'.2]⟩] at h3
  have hm := half_mono hr'.2
  refine ⟨r', hr0, back_cell (χ := chi (dual p.K)) ?_⟩
  rw [add_zero, ← field_plane (Ξ := Ξ) (A := A) (by linarith [hp.1]) h hC hd.fits hd.ground.2.1 hW hWi (D.chart.diff.mono hm) ((D.chart.inj.mono half_base).mono hm) (hin.mono_left hm)
    ((hd.ground.2.1.1.comp (f := fun z : ℂ => (y : ℂ) + z) (by fun_prop) fun z hz => N66_1Fin.half_up hz).congr fun z hz => by rw [D.arg z (hm hz)]; exact sub_zero _)
    (fun z hz => D.img z (hm hz)) fun z hz => by rw [D.arg z (hm hz)]; exact sub_zero _]
  exact h3

end IGBlueprint.Lib.N72_6Fin.Hlr
