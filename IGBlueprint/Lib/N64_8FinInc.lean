import IGBlueprint.Lib.N64_8FinRaw
import IGBlueprint.Lib.N64_8FinHyd
import IGBlueprint.Lib.N64_8FinJor
import IGBlueprint.Lib.N64_8FinExt
import IGBlueprint.Lib.N64_6FinOld
import IGBlueprint.Lib.N21_1DiskLog

/-!
# Node 64.8: the inclusion of the two regions

`qq`: the projection in the coordinates of the disk. `Gs`: the inclusion of the region of the exit into the region of the target, in the two charts.
`gs_spec`: it extends to the closed half-plane. `pr`: the four maps satisfy the hypotheses of `Pr.pair`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N64_8Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.N9_4Fin (mem_shut)
open IGBlueprint.Lib.N49_3Fin (toH toD pt_toD toH_toD toD_toH norm_toD continuous_toH continuousOn_toD toH_mem_half toD_mem_D)
open IGBlueprint.Lib.N57_2Fin (Kap)

local notation "I" => unitInterval

/-- The projection in the coordinates of the disk. -/
def qq (u : ℂ) (F : SphereMap) (y : Sph) : ℂ := toD u (coverIn u (F y))
/-- The inclusion in the two charts. -/
def Gs (u : ℂ) (r : Radial) (F : SphereMap) (x : HalfPath) (ρ s : ℝ≥0) : SphereMap := extendFrom half fun y => pt (r.g s (qq u F (x.f ρ y)))

theorem clD {z : ℂ} : z ∈ closure D ↔ ‖z‖ ≤ 1 := by rw [D, closure_ball _ one_ne_zero, mem_closedBall_zero_iff]
theorem mD {z : ℂ} : z ∈ D ↔ ‖z‖ < 1 := mem_ball_zero_iff

theorem pt_cl (z : ℂ) : pt z ∈ closure half ↔ z ∈ {z : ℂ | 0 ≤ z.im} := mem_shut

theorem fx_H {x : HalfPath} (hx : x.valid) (t : ℝ≥0) {z : ℂ} (hz : z ∈ H) : fx x t z ∈ H := ((f_spec hx t).mem z hz).1.1

namespace Box

variable {u : ℂ} {r : Radial} {κ : ℝ≥0 → ℝ} {X : ℝ → Sph} {U : Region} {F : SphereMap} {a b : ℝ} (h : Box u r X U F a b) (k : Kap r κ)
include h

theorem Q_cl {w : ℂ} (hw : 0 ≤ w.im) : coverIn u (F (pt w)) ∈ closure half := by
  have h1 : w ∈ closure H := by rw [show closure H = QuantumZipper.Hbar from InteractingSLE.closure_H]; exact hw
  have h2 := ((h.Q_cont w hw).mono fun z (hz : z ∈ H) => (show (0:ℝ) < z.im from hz).le).mem_closure_image h1
  refine closure_mono ?_ h2
  rintro _ ⟨z, hz, rfl⟩; exact P_half h.hu (h.sub (h.FU hz))

theorem F_cl {y : Sph} (hy : y ∈ closure half) : F y ∈ closure U := by rw [h.Ucl]; exact ⟨y, hy, rfl⟩

/-- The projection separates a point of the disk from all points of its closure. -/
theorem Q_sep {z w : ℂ} (hz : z ∈ H) (hw : 0 ≤ w.im) (e : coverIn u (F (pt z)) = coverIn u (F (pt w))) : z = w := by
  have h1 : F (pt z) = F (pt w) := by
    have h2 := h.F_cl (mem_shut.2 hw)
    rw [closure_eq_self_union_frontier] at h2
    rcases h2 with h2 | h2
    · exact h.injU (h.FU hz) h2 e
    · obtain ⟨t, ht, e'⟩ := h.front h2
      rw [← e'] at e ⊢
      exact (h.inj _ (h.FU hz) t (h.sI ht) e).symm
  exact OnePoint.coe_injective (h.strip.2 (mem_shut.2 (show (0:ℝ) < z.im from hz).le) (mem_shut.2 hw) h1)

theorem toH_qq {w : ℂ} (hw : 0 ≤ w.im) : toH u (qq u F (pt w)) = coverIn u (F (pt w)) := toH_toD h.hu (h.Q_cl hw)

theorem qq_cont : ContinuousOn (fun w => qq u F (pt w)) {z | 0 ≤ z.im} := (continuousOn_toD h.hu).comp h.Q_cont fun _ hw => h.Q_cl hw

theorem qq_sep {z w : ℂ} (hz : z ∈ H) (hw : 0 ≤ w.im) (e : qq u F (pt z) = qq u F (pt w)) : z = w := by
  refine h.Q_sep hz hw ?_
  rw [← h.toH_qq (show (0:ℝ) < z.im from hz).le, e, h.toH_qq hw]

theorem qq_D {z : ℂ} (hz : z ∈ H) : qq u F (pt z) ∈ D := toD_mem_D h.hu (P_half h.hu (h.sub (h.FU hz)))

theorem qq_open {V : Set ℂ} (hs : V ⊆ H) (hV : IsOpen V) : IsOpen ((fun w => qq u F (pt w)) '' V) := by
  have e : (fun w => qq u F (pt w)) '' V = toH u ⁻¹' ((fun z => coverIn u (F (pt z))) '' V) ∩ D := by
    ext y; constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨⟨w, hw, (h.toH_qq (show (0:ℝ) < w.im from hs hw).le).symm⟩, h.qq_D (hs hw)⟩
    · rintro ⟨⟨w, hw, e⟩, hy⟩
      refine ⟨w, hw, ?_⟩
      show toD u (coverIn u (F (pt w))) = y
      rw [show coverIn u (F (pt w)) = toH u y from e, toD_toH h.hu (mD.1 hy).le]
  rw [e]
  exact ((h.Q_open hV hs).preimage (continuous_toH h.hu)).inter isOpen_ball

/-- The chart of the disk in coordinates. -/
theorem F_ne {z : ℂ} (hz : z ∈ H) : ∃ w ∈ H, F (pt z) = pt w ∧ w ≠ 0 := by
  obtain ⟨w, hw, e⟩ := h.sub (h.FU hz)
  exact ⟨w, hw, e.symm, fun h0 => lt_irrefl (0:ℝ) (by rw [h0] at hw; exact hw)⟩

theorem F_diff {z : ℂ} (hz : z ∈ H) : DifferentiableAt ℂ (localCoord F) z := by
  obtain ⟨w, -, e, -⟩ := h.F_ne hz
  exact h.strip.1.1.1.2.2.2.2 z ⟨z, hz, rfl⟩ (by rw [e]; exact OnePoint.coe_ne_infty w)

theorem qq_diff : DifferentiableOn ℂ (fun w => qq u F (pt w)) H := by
  have e : ∀ z ∈ H, qq u F (pt z) = localCoord (coverDisk u) (localCoord F z) := fun z hz => by
    obtain ⟨w, hw, e, -⟩ := h.F_ne hz
    have h2 : F (pt z) ∈ half := h.sub (h.FU hz)
    show value (roundIn u (diskToHalf u (coverDisk u (F (pt z))))) = value (coverDisk u (pt (value (F (pt z)))))
    rw [N47_2Fin.roundIn_dth h.hu (subset_closure (N57_2Fin.cov_disc u h2)), e]; rfl
  intro z hz
  obtain ⟨w, hw, e', h0⟩ := h.F_ne hz
  have h1 : localCoord F z = w := by show value (F (pt z)) = w; rw [e']; rfl
  have h2 : DifferentiableAt ℂ (localCoord (coverDisk u)) (localCoord F z) := by rw [h1]; exact (N64_6Fin.cov_diff u h0).2
  exact ((h2.comp z (h.F_diff hz)).differentiableWithinAt).congr e (e z hz)

include k

section At
variable {ρ s : ℝ≥0} (hs : κ s = tm a b ρ)
include hs

omit k in
theorem hsI : κ s ∈ Ico a b := by rw [hs]; exact tm_mem h.hab ρ

omit k in
theorem track_eq : (raw F X a b).track ρ = Kt F X a (κ s) := by rw [hs, h.track_K]

/-- The projection of the region of the exit is in the region of the target. -/
theorem q_dom {w : ℂ} (hw : w ∈ H) : qq u F (pt w) ∈ r.dom s ↔ w ∈ fx (raw F X a b) ρ '' H := by
  rw [fx_image h.raw_valid, h.track_eq hs, h.surv k (h.hsI hs) hw]
  rw [← h.toH_qq (show (0:ℝ) < w.im from hw).le]
  constructor
  · exact fun h1 => ⟨_, h1, rfl⟩
  · rintro ⟨y, hy, e⟩
    rw [← N51_1Fin.Tre.toH_inj h.hu e]; exact hy

omit k hs in
theorem mW : ContinuousOn (fun t : ℝ => r.W t.toNNReal) (Icc 0 (s:ℝ)) := RadSew.contW h.gen.cont s

theorem g_spec {z : ℂ} (hz : z ∈ H) : r.g s (qq u F (pt (fx (raw F X a b) ρ z))) ∈ D ∧
    r.inv s (r.g s (qq u F (pt (fx (raw F X a b) ρ z)))) = qq u F (pt (fx (raw F X a b) ρ z)) := by
  have h1 := fx_H h.raw_valid ρ hz
  have h2 := (h.q_dom k hs h1).2 ⟨z, hz, rfl⟩
  obtain ⟨-, -, hb, hi, -⟩ := h.whole.gen s
  refine ⟨?_, hi.2 h2⟩
  obtain ⟨y, hy, e⟩ := hb.surjOn h2
  have h3 := hi.1 hy
  show radialMap r.W s _ ∈ D
  rw [← e, h3]; exact hy

/-- **The inclusion extends to the closed half-plane.** -/
theorem gs_lim {y : Sph} (hy : y ∈ closure half) : ∃ c ∈ closure D, r.inv s c = qq u F ((raw F X a b).f ρ y) ∧
    Tendsto (fun y => pt (r.g s (qq u F ((raw F X a b).f ρ y)))) (𝓝[half] y) (𝓝 (pt c)) := by
  have hne : (𝓝[half] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hy
  have hv := h.raw_valid
  obtain ⟨mc, md, hb, hi, -⟩ := h.whole.gen s
  have hfE : ContinuousOn ((raw F X a b).f ρ) (closure half) := (hydro_of hv ρ).1.2
  have hfm : ∀ y ∈ closure half, (raw F X a b).f ρ y ∈ closure half := fun y hy => by
    induction y using OnePoint.rec with
    | infty => rw [show (raw F X a b).f ρ OnePoint.infty = pole from f_pole hv ρ]; exact N17_2Chart.pole_mem
    | coe z => rw [show (raw F X a b).f ρ (z : Sph) = _ from f_eq hv ρ (mem_shut.1 hy)]; exact mem_shut.2 (fx_im hv ρ (mem_shut.1 hy))
  have hPc : ∀ y ∈ closure half, coverIn u (F y) ∈ closure half := fun y hy => by
    have h2 := ((h.cont.comp h.Fc fun y hy => h.F_cl hy) y hy).mono (subset_closure (s := half)) |>.mem_closure_image hy
    refine closure_mono ?_ h2
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact P_half h.hu (h.sub (h.FU hz))
  have hqc : ContinuousOn (qq u F) (closure half) := (continuousOn_toD h.hu).comp (h.cont.comp h.Fc fun y hy => h.F_cl hy) hPc
  have hpc : ContinuousOn (fun y => qq u F ((raw F X a b).f ρ y)) (closure half) := hqc.comp hfE hfm
  have hin : ∀ y ∈ half, r.g s (qq u F ((raw F X a b).f ρ y)) ∈ D ∧ r.inv s (r.g s (qq u F ((raw F X a b).f ρ y))) = qq u F ((raw F X a b).f ρ y) ∧
      qq u F ((raw F X a b).f ρ y) ∈ r.dom s := by
    rintro _ ⟨z, hz, rfl⟩
    have h1 := h.g_spec k hs hz
    rw [f_eq hv ρ (show (0:ℝ) < z.im from hz).le]
    refine ⟨h1.1, h1.2, ?_⟩
    have := hb.mapsTo h1.1
    rwa [show radialInv r.W s = r.inv s from rfl, h1.2] at this
  obtain ⟨c, hc, h1, h2⟩ := lim_ex mc md hb.injOn (l := 𝓝[half] y) (S := half) (G := fun y => r.g s (qq u F ((raw F X a b).f ρ y)))
    (q := qq u F ((raw F X a b).f ρ y))
    ((RadGen.continuousOn_radialMap (h.mW)).comp (hpc.mono subset_closure) fun y hy => (hin y hy).2.2) (half_conn y)
    (by filter_upwards [self_mem_nhdsWithin] with y hy using subset_closure (hin y hy).1)
    (((hpc y hy).mono subset_closure).tendsto.congr' (by filter_upwards [self_mem_nhdsWithin] with y hy using (hin y hy).2.1.symm))
  exact ⟨c, hc, h1, (OnePoint.continuous_coe.tendsto _).comp h2⟩

/-- **The inclusion.** -/
theorem gs_spec {y : Sph} (hy : y ∈ closure half) : ∃ c ∈ closure D, Gs u r F (raw F X a b) ρ s y = pt c ∧ r.inv s c = qq u F ((raw F X a b).f ρ y) := by
  obtain ⟨c, hc, h1, h2⟩ := h.gs_lim k hs hy
  exact ⟨c, hc, extendFrom_eq hy h2, h1⟩

theorem gs_cont : ContinuousOn (Gs u r F (raw F X a b) ρ s) (closure half) :=
  continuousOn_extendFrom le_rfl fun _ hy => let ⟨c, _, _, h2⟩ := h.gs_lim k hs hy; ⟨pt c, h2⟩

theorem gs_half {z : ℂ} (hz : z ∈ H) : Gs u r F (raw F X a b) ρ s (pt z) = pt (r.g s (qq u F (pt (fx (raw F X a b) ρ z)))) := by
  have hv := h.raw_valid
  obtain ⟨-, -, hb, hi, -⟩ := h.whole.gen s
  have hzh : pt z ∈ half := ⟨z, hz, rfl⟩
  obtain ⟨c, hc, h1, h2⟩ := h.gs_lim k hs (subset_closure hzh)
  rw [show Gs u r F (raw F X a b) ρ s (pt z) = pt c from extendFrom_eq (subset_closure hzh) h2]
  have h3 := h.g_spec k hs hz
  rw [f_eq hv ρ (show (0:ℝ) < z.im from hz).le] at h1
  -- the limit is the value
  have h4 : Tendsto (fun y => pt (r.g s (qq u F ((raw F X a b).f ρ y)))) (𝓝[half] (pt z)) (𝓝 (pt (r.g s (qq u F (pt (fx (raw F X a b) ρ z)))))) := by
    rw [N17_2Far.isOpen_half.nhdsWithin_eq hzh]
    have h5 : ContinuousAt (fun w => r.g s (qq u F (pt (fx (raw F X a b) ρ w)))) z := by
      have h6 := fx_H hv ρ hz
      have hHo : IsOpen H := QuantumZipper.isOpen_H
      have h7 : ContinuousAt (fx (raw F X a b) ρ) z := ((f_spec hv ρ).differentiableOn.continuousOn).continuousAt (hHo.mem_nhds hz)
      have h8 : ContinuousAt (fun w => qq u F (pt w)) (fx (raw F X a b) ρ z) := (h.qq_diff.continuousOn).continuousAt (hHo.mem_nhds h6)
      have h9 : ContinuousAt (radialMap r.W s) (qq u F (pt (fx (raw F X a b) ρ z))) :=
        (RadGen.continuousOn_radialMap (h.mW)).continuousAt ((RadGen.isOpen_radialDomain (h.mW)).mem_nhds ((h.q_dom k hs h6).2 ⟨z, hz, rfl⟩))
      exact ContinuousAt.comp (f := fun w => qq u F (pt (fx (raw F X a b) ρ w))) h9 (ContinuousAt.comp (f := fx (raw F X a b) ρ) h8 h7)
    rw [show 𝓝 (pt z) = map pt (𝓝 z) from (OnePoint.isOpenEmbedding_coe.map_nhds_eq z).symm, tendsto_map'_iff]
    refine (((OnePoint.continuous_coe.tendsto _).comp h5.tendsto).congr' ?_)
    filter_upwards [QuantumZipper.isOpen_H.mem_nhds hz] with w hw
    show _ = pt (r.g s (qq u F ((raw F X a b).f ρ (pt w))))
    rw [f_eq hv ρ (show (0:ℝ) < w.im from hw).le]; rfl
  have hne : (𝓝[half] (pt z)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (subset_closure hzh)
  exact tendsto_nhds_unique h2 h4

end At

end Box

end IGBlueprint.Lib.N64_8Fin
