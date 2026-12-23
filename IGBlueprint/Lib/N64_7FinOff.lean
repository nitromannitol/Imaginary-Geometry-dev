import IGBlueprint.Lib.N64_7FinArc
import IGBlueprint.Lib.N57_2FinSec
import InteractingSLE.Foundations.Loewner.YuanFiber

/-!
# Node 64.7: a point which is not in the past has no lift inside the joined band (deterministic)

`dn_off`. Let `z` be as in `Dn`, with the open set `U` and the half ball at `x₀`. If a lift of `z` were in a disk `C` of the joined band, then a lift of all
of `U` would be there, since `U` is connected and off the path; so also a lift of the half ball. On one side of `x₀` the boundary of this lift is a turned
copy of the path (or of the lap) by a nonzero turn, and turned points are not inside the band. So there the lift of the half ball borders the edge of `C`,
and covers one side of it. Then the path itself runs on the edge, which is a simple arc.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N64_7Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (disk_closed front_rim)
open IGBlueprint.Lib.N57_2Fin (wp lc ph liftC wp_inj wp_wc wc_wp wp_ne wp_closure wp_cont wp_half half_wc half_ne disk_open disk_conn band_closed)
open IGBlueprint.Lib.N59_2Fin (wc)
open IGBlueprint.Fusion (inclusion X old oldBanks)
open IGBlueprint.Fusion (Y)
open IGBlueprint.Lib.N66_3Fin (dk dk_half dk_ne dk_out)

variable {d : Fusion} {r' : Radial}

namespace Ctx

variable (c : Ctx d r')
include c

/-- A point over a set off the path is not on the path. -/
theorem offX {U : Set Sph} (hU : U ⊆ half) (hI : pt Complex.I ∉ U) (hoff : ∀ v, coverOut Complex.I (wp (lc r' v)) ∉ U) {p : Sph}
    (hp : p ∈ closure half) (hpU : coverOut Complex.I p ∈ U) : p ∈ half ∧ inclusion d p ∉ (X d).trace := by
  have h0 : p ≠ pt 0 := fun e => hI (by rw [← N65_2Fin.out_zero, ← e]; exact hpU)
  have hph : p ∈ half := (N65_2Fin.out_real hp h0).1 (hU hpU)
  refine ⟨hph, fun h => ?_⟩
  rw [N66_3Fin.X_trace c.base] at h
  rcases h with h | ⟨p', hp', e⟩
  · exact N64_5Fin.old_free c.good c.base.oldShape.1 (c.base.oldShape.2.2.2.mono c.base.old_closed) (Or.inr hph) h
  · have h1 := c.base.incl_inj (c.base.Y_cl hp') hp e
    subst h1
    rcases c.trace' hp' with h2 | ⟨v, h2⟩
    · exact h0 h2
    · exact hoff v (h2 ▸ hpU)

/-- A point over such a set in the closure of a disk is in the disk. -/
theorem in_disk {U : Set Sph} (hU : U ⊆ half) (hI : pt Complex.I ∉ U) (hoff : ∀ v, coverOut Complex.I (wp (lc r' v)) ∉ U) {p : Sph}
    (hp : p ∈ closure half) (hpU : coverOut Complex.I p ∈ U) {C : Chamber} (hC : C ∈ (joined d).disks) (h : inclusion d p ∈ closure C.U) :
    inclusion d p ∈ C.U := by
  by_contra hn
  exact (c.offX hU hI hoff hp hpU).2 (c.rimX (front_rim hC (by rw [(disk_open hC).frontier_eq]; exact ⟨h, hn⟩)))

/-- **A connected set off the path with one lift in a disk has all its points lifted there.** -/
theorem all_lift {U : Set Sph} (hUc : IsPreconnected U) (hU : U ⊆ half) (hI : pt Complex.I ∉ U)
    (hoff : ∀ v, coverOut Complex.I (wp (lc r' v)) ∉ U) {C : Chamber} (hC : C ∈ (joined d).disks) {q : Sph} (hq : q ∈ half)
    (hqU : coverOut Complex.I q ∈ U) (hqC : inclusion d q ∈ C.U) : ∀ x ∈ U, ∃ p ∈ half, coverOut Complex.I p = x ∧ inclusion d p ∈ C.U := by
  have hic : ContinuousOn (inclusion d) (closure half) := c.base.incl_cont
  set V := half ∩ inclusion d ⁻¹' C.U with hV
  have hVo : IsOpen V := (hic.mono subset_closure).isOpen_inter_preimage N1_1.isOpen_half (disk_open hC)
  set T := coverOut Complex.I '' V with hT
  have hTo : IsOpen T := by
    have h1 : T = exchange ⁻¹' (coverIn Complex.I '' V) := by
      ext x; constructor
      · rintro ⟨p, hp, rfl⟩; exact ⟨p, hp, (N3_2.exchange_exchange (coverIn Complex.I p)).symm⟩
      · rintro ⟨p, hp, e⟩; exact ⟨p, hp, by show exchange (coverIn Complex.I p) = x; rw [e, N3_2.exchange_exchange]⟩
    rw [h1]
    exact (N64_8Fin.P_open N65_2Fin.I_mem hVo inter_subset_left).preimage N17_2Rev.continuous_exchange
  set M := closure half ∩ inclusion d ⁻¹' closure C.U with hM
  have hMc : IsCompact M := (hic.preimage_isClosed_of_isClosed isClosed_closure isClosed_closure).isCompact
  have hMF : ContinuousOn (fun p => coverIn d.u (inclusion d p)) M :=
    c.fCont.comp (hic.mono inter_subset_left) fun p hp => disk_closed hC hp.2
  have hcl : ∀ x ∈ U, x ∈ closure T → x ∈ T := fun x hx hxT => by
    have hxh := hU hx
    have h1 : Fusion.chart d x ∈ closure (Fusion.chart d '' T) := by
      have h2 : ContinuousWithinAt (Fusion.chart d) T x := (c.chartCont x (subset_closure hxh)).mono (by
        rintro _ ⟨p, hp, rfl⟩; exact out_cl (subset_closure hp.1))
      exact h2.mem_closure_image hxT
    have h3 : Fusion.chart d '' T ⊆ (fun p => coverIn d.u (inclusion d p)) '' M := by
      rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨p, ⟨subset_closure hp.1, subset_closure hp.2⟩, c.ovr (subset_closure hp.1)⟩
    obtain ⟨p, hp, e⟩ := closure_minimal h3 (hMc.image_of_continuousOn hMF).isClosed h1
    have h4 : coverOut Complex.I p = x := c.good.inj (out_cl hp.1) (subset_closure hxh) ((c.ovr hp.1).symm.trans e)
    have h5 : coverOut Complex.I p ∈ U := h4 ▸ hx
    exact ⟨p, ⟨(c.offX hU hI hoff hp.1 h5).1, c.in_disk hU hI hoff hp.1 h5 hC hp.2⟩, h4⟩
  have hsub : U ⊆ T := hUc.subset_of_closure_inter_subset hTo ⟨_, hqU, q, ⟨hq, hqC⟩, rfl⟩ fun x hx => hcl x hx.2 hx.1
  intro x hx
  obtain ⟨p, hp, e⟩ := hsub hx
  exact ⟨p, hp.1, e, hp.2⟩

end Ctx

/-- The half ball. -/
def Hb (x₀ ε : ℝ) : Set ℂ := {y : ℂ | 0 < y.im ∧ ‖y - x₀‖ < ε}

theorem hb_conn (x₀ ε : ℝ) : IsPreconnected (Hb x₀ ε) := by
  have : Hb x₀ ε = {y : ℂ | 0 < y.im} ∩ ball (x₀ : ℂ) ε := by ext y; simp [Hb, dist_eq_norm]
  rw [this]; exact ((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected

theorem hb_open (x₀ ε : ℝ) : IsOpen (Hb x₀ ε) := by
  have : Hb x₀ ε = {y : ℂ | 0 < y.im} ∩ ball (x₀ : ℂ) ε := by ext y; simp [Hb, dist_eq_norm]
  rw [this]; exact (isOpen_lt continuous_const Complex.continuous_im).inter isOpen_ball

/-- The lift of the points near the force point, after `n` turns. -/
def Fl (d : Fusion) (r' : Radial) (t : ℝ≥0) (n : ℤ) (y : ℂ) : Sph := inclusion d (dk n (wp (ph r'.W t y)))

namespace Ctx

variable (c : Ctx d r') {t : ℝ≥0} {n : ℤ}
include c

theorem fl_arg {y : ℂ} (hy : 0 ≤ y.im) : dk n (wp (ph r'.W t y)) ∈ closure half :=
  dk_cl (wp_closure (N57_2Fin.ph_im c.gen hy)) (wp_ne _) n

theorem fl_cont : ContinuousOn (Fl d r' t n) {y | 0 ≤ y.im} := by
  refine c.base.incl_cont.comp (fun y hy => ?_) fun y hy => c.fl_arg hy
  exact ContinuousAt.comp_continuousWithinAt (g := dk n) (f := fun y => wp (ph r'.W t y)) (dk_cont n (wp_ne _))
    (wp_cont.continuousAt.comp_continuousWithinAt (N57_2Fin.ph_cont c.gen y hy))

omit c in
theorem fl_out {y : ℂ} : coverOut Complex.I (dk n (wp (ph r'.W t y))) = coverOut Complex.I (wp (ph r'.W t y)) := dk_out (wp_ne _) n

theorem fl_eq {y y' : ℂ} (hy : 0 ≤ y.im) (hy' : 0 ≤ y'.im) (e : Fl d r' t n y = Fl d r' t n y') : ph r'.W t y = ph r'.W t y' := by
  have h1 := c.base.incl_inj (c.fl_arg hy) (c.fl_arg hy') e
  rw [dk_wp, dk_wp] at h1
  exact add_right_cancel (wp_inj h1)

/-- **One lift of the half ball is in the disk.** -/
theorem half_ball {U : Set Sph} (hU : U ⊆ half) (hI : pt Complex.I ∉ U)
    (hoff : ∀ v, coverOut Complex.I (wp (lc r' v)) ∉ U) {C : Chamber} (hC : C ∈ (joined d).disks)
    (hall : ∀ x ∈ U, ∃ p ∈ half, coverOut Complex.I p = x ∧ inclusion d p ∈ C.U) {x₀ ε : ℝ} (hε : 0 < ε)
    (hB : ∀ y ∈ Hb x₀ ε, coverOut Complex.I (wp (ph r'.W t y)) ∈ U) : ∃ n, ∀ y ∈ Hb x₀ ε, Fl d r' t n y ∈ C.U := by
  have h0 : ((x₀ : ℂ) + (ε / 2 : ℝ) * Complex.I) ∈ Hb x₀ ε := by
    refine ⟨by simpa using hε, ?_⟩
    rw [add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
  obtain ⟨p, hp, e, hpC⟩ := hall _ (hB _ h0)
  obtain ⟨n, hn⟩ := N65_2Fin.fibre N65_2Fin.I_mem (half_ne hp) (wp_ne _) e
  have h1 : p = dk n (wp (ph r'.W t ((x₀ : ℂ) + (ε / 2 : ℝ) * Complex.I))) := by unfold dk; rw [← hn, wp_wc (half_ne hp)]
  have hle : Hb x₀ ε ⊆ {y | 0 ≤ y.im} := fun y hy => hy.1.le
  have hopen : IsOpen (Hb x₀ ε ∩ Fl d r' t n ⁻¹' C.U) := (c.fl_cont.mono hle).isOpen_inter_preimage (hb_open _ _) (disk_open hC)
  refine ⟨n, fun y hy => ?_⟩
  have h2 : Fl d r' t n ((x₀ : ℂ) + (ε / 2 : ℝ) * Complex.I) ∈ C.U := by unfold Fl; rw [← h1]; exact hpC
  refine ((hb_conn x₀ ε).subset_of_closure_inter_subset hopen ⟨_, h0, h0, h2⟩ ?_ hy).2
  rintro z ⟨hz, hzb⟩
  refine ⟨hzb, c.in_disk hU hI hoff (c.fl_arg hzb.1.le) (by rw [fl_out]; exact hB z hzb) hC ?_⟩
  have h2 : ContinuousWithinAt (Fl d r' t n) (Hb x₀ ε ∩ Fl d r' t n ⁻¹' C.U) z := (c.fl_cont z hzb.1.le).mono (inter_subset_left.trans hle)
  exact closure_mono (image_subset_iff.2 inter_subset_right) (h2.mem_closure_image hz)

/-- The lift of the half ball does not collapse a boundary interval. -/
theorem fl_ne {a b : ℝ} (hab : a < b) (v : Sph) : ∃ m ∈ Ioo a b, Fl d r' t n (m : ℂ) ≠ v := by
  by_contra hn
  push Not at hn
  obtain ⟨m, hm, h1⟩ := InteractingSLE.exists_ne_of_injOn (N57_2Fin.ph_diff (T := t) c.gen) (N57_2Fin.ph_cont c.gen) (N57_2Fin.ph_injOn c.gen) hab
    (ph r'.W t (((a + b) / 2 : ℝ) : ℂ))
  exact h1 (c.fl_eq (by simp) (by simp) ((hn m hm).trans (hn _ ⟨by linarith, by linarith⟩).symm))

end Ctx

end IGBlueprint.Lib.N64_7Fin
