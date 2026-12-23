import IGBlueprint.Lib.ExtYuChart
import InteractingSLE.Spec.Supplement.CounterflowNoReturnBack
import InteractingSLE.Spec.Supplement.WalkNormSide
import InteractingSLE.Spec.Supplement.GW2GmJ32Shift

/-!
# Miller–Wu, intersection dimension: half discs at the two sides of a simple trace

`Smp W η`: `η` is a simple transient trace driven by `W`. At a real point `x ≠ 0` whose boundary value under the
inverse map at time `τ` is in `ℍ`, a half disc is mapped off the whole trace (`Smp.half_disc`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open QuantumZipper (Hbar fwdHull fwdMap fwdMapInv)
open QuantumZipper.RS (shiftDrive)
open InteractingSLE
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtMillerWu

/-- A simple transient trace with its driver. -/
structure Smp (W : ℝ → ℝ) (η : ℝ → ℂ) : Prop where
  tr : IsLoewnerTrace W η
  c : Continuous W
  z : W 0 = 0
  inj : InjOn η (Ici 0)
  inf : Tendsto (fun t => ‖η t‖) atTop atTop

/-- The boundary extension of the inverse map. -/
def Fb (W : ℝ → ℝ) (τ : ℝ) : ℂ → ℂ := extendFrom QuantumZipper.H (fwdMapInv W τ)

/-- The trace after `τ` read at time `τ`. -/
def tp (W : ℝ → ℝ) (τ : ℝ) (u : ℝ) : ℂ := loewnerTip (shiftDrive W τ) u

variable {W : ℝ → ℝ} {η : ℝ → ℂ} {τ : ℝ}

theorem of_mem_Hbar (x : ℝ) : (x : ℂ) ∈ Hbar := show (0 : ℝ) ≤ (x : ℂ).im by simp

theorem Fb_H (hW : Continuous W) (hW0 : W 0 = 0) (hτ : 0 ≤ τ) {z : ℂ} (hz : z ∈ QuantumZipper.H) : Fb W τ z = fwdMapInv W τ z :=
  RealContact.Term.extendFrom_fwdMapInv_of_mem hW hW0 hτ hz

namespace Smp

variable (S : Smp W η)
include S

theorem tp_eq (hτ : 0 ≤ τ) {u : ℝ} (hu : 0 ≤ u) : Fb W τ (tp W τ u) = η (τ + u) :=
  (S.tr.isLoewnerTrace_shift_and_extendFrom S.c S.z hτ).2 u hu

theorem tp_tr (hτ : 0 ≤ τ) : IsLoewnerTrace (shiftDrive W τ) (tp W τ) :=
  (S.tr.isLoewnerTrace_shift_and_extendFrom S.c S.z hτ).1

theorem tp_bar (hτ : 0 ≤ τ) {u : ℝ} (hu : 0 ≤ u) : tp W τ u ∈ Hbar :=
  Theorem14.GW2TipSystem.Gm.loewnerTrace_mem_Hbar (S.tp_tr hτ) (QuantumZipper.RS.continuous_shiftDrive S.c τ)
    (QuantumZipper.RS.shiftDrive_zero W τ) hu

theorem tp_inj (hτ : 0 ≤ τ) : InjOn (tp W τ) (Ici 0) := fun u hu v hv h => by
  have h1 := S.tp_eq hτ hu
  rw [h, S.tp_eq hτ hv] at h1
  have := S.inj (show (0 : ℝ) ≤ τ + v by linarith [mem_Ici.1 hv]) (show (0 : ℝ) ≤ τ + u by linarith [mem_Ici.1 hu]) h1
  linarith

theorem Fb_cont (hτ : 0 ≤ τ) : ContinuousOn (Fb W τ) Hbar := (S.tr.hasBdryLimits S.c S.z hτ).continuousOn

theorem Fb_tendsto (hτ : 0 ≤ τ) {x : ℂ} (hx : x ∈ Hbar) : Tendsto (fwdMapInv W τ) (𝓝[QuantumZipper.H] x) (𝓝 (Fb W τ x)) :=
  (S.tr.hasBdryLimits S.c S.z hτ).tendsto hx

theorem Fb_sub (hτ : 0 ≤ τ) : ∃ C : ℝ, ∀ x ∈ Hbar, ‖Fb W τ x - x‖ ≤ C := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := τ)).exists_bound_of_continuousOn S.c.continuousOn
  have e : shiftDrive W 0 = W := by funext r; simp [shiftDrive, S.z]
  refine ⟨24 * M + 8 * √τ, fun x hx => ?_⟩
  have := CfNoReturn.norm_extendFrom_shift_sub_le S.tr S.c S.z le_rfl hτ (M := M)
    (fun r hr => by simpa [S.z] using hM r hr) hx
  rwa [e] at this

theorem tp_inf (hτ : 0 ≤ τ) : Tendsto (fun u => ‖tp W τ u‖) atTop atTop := by
  obtain ⟨C, hC⟩ := S.Fb_sub hτ
  have h1 : Tendsto (fun u : ℝ => ‖η (τ + u)‖ - C) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (S.inf.comp (tendsto_atTop_add_const_left _ τ tendsto_id))
  refine tendsto_atTop_mono' _ ?_ h1
  filter_upwards [eventually_ge_atTop 0] with u hu
  have h2 := hC _ (S.tp_bar hτ hu)
  rw [S.tp_eq hτ hu] at h2
  have := norm_sub_norm_le (η (τ + u)) (tp W τ u)
  linarith

/-- Off a point which the later trace misses there is a ball which it misses. -/
theorem exists_ball (hτ : 0 ≤ τ) {x : ℂ} (hx : ∀ u, 0 ≤ u → tp W τ u ≠ x) :
    ∃ δ > 0, ∀ u, 0 ≤ u → tp W τ u ∉ ball x δ := by
  obtain ⟨U, hU⟩ := (eventually_atTop.1 ((S.tp_inf hτ).eventually_gt_atTop (‖x‖ + 1)))
  have hK : IsCompact (tp W τ '' Icc 0 U) := isCompact_Icc.image_of_continuousOn
    ((S.tp_tr hτ).2.1.mono Icc_subset_Ici_self)
  have hxK : x ∈ (tp W τ '' Icc 0 U)ᶜ := by rintro ⟨u, hu, h⟩; exact hx u hu.1 h
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl x hxK
  refine ⟨min δ 1, lt_min hδ one_pos, fun u hu h => ?_⟩
  rcases le_total u U with h1 | h1
  · exact hb (ball_subset_ball (min_le_left _ _) h) ⟨u, ⟨hu, h1⟩, rfl⟩
  · have h2 := hU u h1
    have h3 : ‖tp W τ u - x‖ < 1 := by
      have := mem_ball_iff_norm.1 h; exact this.trans_le (min_le_right _ _)
    have := norm_sub_norm_le (tp W τ u) x
    linarith

/-- The inverse map sends the points off the later trace off the whole trace. -/
theorem off_trace (hτ : 0 ≤ τ) {z : ℂ} (hz : z ∈ QuantumZipper.H) (hne : ∀ u, 0 ≤ u → tp W τ u ≠ z) :
    fwdMapInv W τ z ∈ QuantumZipper.H \ η '' Ici 0 := by
  have h1 := QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull S.c S.z hτ hz
  refine ⟨h1.1, ?_⟩
  rintro ⟨s, hs, he⟩
  rcases le_or_gt s τ with h | h
  · refine h1.2 ?_
    rw [S.tr.2.2 τ hτ, ← he]
    exact ⟨he ▸ h1.1, Or.inl (subset_closure ⟨s, ⟨hs, h⟩, rfl⟩)⟩
  · have hu : 0 ≤ s - τ := by linarith
    have h2 := S.tp_eq hτ hu
    rw [add_sub_cancel, he] at h2
    have h3 : tp W τ (s - τ) ∈ QuantumZipper.H := by
      by_contra hn
      have := Theorem14.GW2TipSystem.Gm.notMem_diff_of_shiftTip_notMem_H S.tr S.c S.z hτ hu hn
      rw [add_sub_cancel, he] at this
      exact this h1
    rw [Fb_H S.c S.z hτ h3] at h2
    exact hne _ hu (QuantumZipper.RS.injOn_fwdMapInv_H S.c S.z hτ h3 hz h2)

/-- A real point other than the tip whose boundary value is in `ℍ` is off the later trace. -/
theorem tp_ne (hτ : 0 ≤ τ) {x : ℝ} (hx : x ≠ 0) (hF : 0 < (Fb W τ x).im) {u : ℝ} (hu : 0 ≤ u) :
    tp W τ u ≠ x := by
  intro h
  have h1 := S.tp_eq hτ hu
  rw [h] at h1
  rcases Theorem14.WalkNorm.extendFrom_real_cases S.tr S.c S.z hτ x with h2 | ⟨s, hs, he⟩
  · exact hF.ne' h2
  · have h3 : η s = η (τ + u) := he.trans h1
    have h4 := S.inj hs.1 (show (0 : ℝ) ≤ τ + u by linarith) h3
    have h5 : u = 0 := by linarith [hs.2]
    rw [h5, (S.tp_tr hτ).1] at h
    exact hx (by exact_mod_cast h.symm)

/-- **The half disc.** -/
theorem half_disc (hτ : 0 ≤ τ) {x : ℝ} (hx : x ≠ 0) (hF : 0 < (Fb W τ x).im) :
    ∃ δ > 0, (∀ z ∈ QuantumZipper.H ∩ ball (x : ℂ) δ, fwdMapInv W τ z ∈ QuantumZipper.H \ η '' Ici 0) ∧
      (∀ u, 0 ≤ u → tp W τ u ∉ ball (x : ℂ) δ) ∧ ∀ x' : ℝ, (x' : ℂ) ∈ ball (x : ℂ) δ → 0 < (Fb W τ x').im := by
  obtain ⟨δ, hδ, hb⟩ := S.exists_ball hτ fun u hu => S.tp_ne hτ hx hF hu
  have hc : ContinuousWithinAt (fun z => (Fb W τ z).im) Hbar x :=
    Complex.continuous_im.continuousAt.comp_continuousWithinAt (S.Fb_cont hτ _ (of_mem_Hbar x))
  obtain ⟨δ', hδ', hb'⟩ := Metric.mem_nhdsWithin_iff.1 (hc.eventually_const_lt hF)
  refine ⟨min δ δ', lt_min hδ hδ', fun z hz => S.off_trace hτ hz.1 fun u hu h => ?_, fun u hu h =>
    hb u hu (ball_subset_ball (min_le_left _ _) h), fun x' hx' =>
    hb' ⟨ball_subset_ball (min_le_right _ _) hx', of_mem_Hbar x'⟩⟩
  exact hb u hu (h ▸ ball_subset_ball (min_le_left _ _) hz.2)

end Smp

end IGBlueprint.Lib.ExtMillerWu
