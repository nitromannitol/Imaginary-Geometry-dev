import IGBlueprint.Lib.N18_1FinGap
import InteractingSLE.Spec.Sec4.Aux25Real
import InteractingSLE.WangWu.SideValues

/-!
# Node 18.1: the pocket in the chart of an earlier time

The image of the pocket under the centred map of a time `q < T`, its boundary, and a small harmonic
function which is at least one at the boundary points on the trace after the time `q`.
-/

set_option autoImplicit false

noncomputable section

open Complex Set Metric Filter Topology MeasureTheory
open scoped Real ENNReal
open QuantumZipper (H Hbar fwdHull fwdMap fwdMapInv IsForwardSol)
open InteractingSLE InteractingSLE.YuanCharacterisation
open IGBlueprint.Lib.N5_4Fin (Alive)

namespace IGBlueprint.Lib.N18_1Fin

/-- The pocket in the chart of the time `q`. -/
def chart (W : ℝ → ℝ) (η : ℝ → ℂ) (T : ℝ) (z : ℂ) (q : ℝ) : Set ℂ := fwdMap W q '' pkt η T z

/-- The boundary extension of the inverse map. -/
def bext (W : ℝ → ℝ) (q : ℝ) : ℂ → ℂ := extendFrom H (fwdMapInv W q)

theorem exists_alive_left {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) {q : ℝ} (hq : 0 ≤ q) :
    ∃ y : ℝ, y < 0 ∧ Alive W (y : ℂ) q := by
  obtain ⟨R, hR0, hR⟩ := (isHPHull_fwdHull hW hq).2.1.subset_closedBall_lt 0 0
  refine ⟨-(R + 1), by linarith, Alive.of_real hW (by rw [hW0]; linarith) hq fun h => ?_⟩
  have := closure_minimal hR isClosed_closedBall h
  rw [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith)] at this
  linarith

theorem exists_alive_right {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) {q : ℝ} (hq : 0 ≤ q) :
    ∃ y : ℝ, 0 < y ∧ Alive W (y : ℂ) q := by
  obtain ⟨R, hR0, hR⟩ := (isHPHull_fwdHull hW hq).2.1.subset_closedBall_lt 0 0
  refine ⟨R + 1, by linarith, Alive.of_real hW (by rw [hW0]; linarith) hq fun h => ?_⟩
  have := closure_minimal hR isClosed_closedBall h
  rw [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at this
  linarith

namespace Pkt

variable {W : ℝ → ℝ} {η : ℝ → ℂ} {T : ℝ} {z : ℂ} (P : Pkt W η T z)
include P

section
variable {q : ℝ} (hq : 0 ≤ q) (hqT : q < T)
include hq

theorem bext_eq {ζ : ℂ} (hζ : ζ ∈ H) : bext W q ζ = fwdMapInv W q ζ := by
  obtain ⟨F, hF, hFc, -⟩ := P.tr.exists_extension P.hW P.hW0 hq
  refine extendFrom_eq (by rw [closure_H]; exact QuantumZipper.H_subset_Hbar hζ) ?_
  have h1 : ContinuousWithinAt (fwdMapInv W q) H ζ := by
    refine ContinuousWithinAt.congr ((hFc ζ (QuantumZipper.H_subset_Hbar hζ)).mono QuantumZipper.H_subset_Hbar)
      (fun y hy => (hF hy).symm) (hF hζ).symm
  exact h1

theorem bext_cont : ContinuousOn (bext W q) Hbar := by
  have h := P.tr.hasBdryLimits P.hW P.hW0 hq
  have := (continuousOn_extendFrom (f := fwdMapInv W q) (A := H) (B := Hbar) (by rw [closure_H]) h)
  exact this

theorem bext_map {v : ℂ} (hv : v ∈ H \ fwdHull W q) : bext W q (fwdMap W q v) = v := by
  rw [P.bext_eq hq (QuantumZipper.FwdHolo.mapsTo_fwdMap P.hW hq hv)]
  exact QuantumZipper.RS.fwdMapInv_fwdMap P.hW P.hW0 hq hv

include hqT

theorem mem_chart {ζ : ℂ} : ζ ∈ chart W η T z q ↔ ζ ∈ H ∧ bext W q ζ ∈ pkt η T z := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    have h1 := P.out_hull hq hqT hv
    exact ⟨QuantumZipper.FwdHolo.mapsTo_fwdMap P.hW hq h1, by rwa [P.bext_map hq h1]⟩
  · rintro ⟨h1, h2⟩
    rw [P.bext_eq hq h1] at h2
    exact ⟨_, h2, QuantumZipper.RS.fwdMap_fwdMapInv P.hW P.hW0 hq h1⟩

theorem chart_sub : chart W η T z q ⊆ H := fun _ h => ((P.mem_chart hq hqT).1 h).1

theorem chart_open : IsOpen (chart W η T z q) := by
  have : chart W η T z q = H ∩ bext W q ⁻¹' pkt η T z := by ext; exact P.mem_chart hq hqT
  rw [this]
  exact ((P.bext_cont hq).mono QuantumZipper.H_subset_Hbar).isOpen_inter_preimage QuantumZipper.isOpen_H P.isOpen

theorem chart_self : fwdMap W q z ∈ chart W η T z q := mem_image_of_mem _ P.self

theorem chart_bounded : Bornology.IsBounded (chart W η T z q) := by
  obtain ⟨M, -, hM⟩ := InteractingSLE.exists_abs_le_of_continuous P.hW q
  obtain ⟨R, hR⟩ := P.bounded.subset_closedBall 0
  refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨24 * M + 8 * Real.sqrt q + R, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  have h1 := InteractingSLE.norm_fwdMap_sub_self_le P.hW P.hW0 hq hM (P.out_hull hq hqT hv) ⟨hq, le_rfl⟩
  have h2 := hR hv
  rw [mem_closedBall_zero_iff] at h2 ⊢
  have h3 := norm_sub_norm_le (fwdMap W q v) v
  linarith

theorem chart_conn : IsPreconnected (chart W η T z q) :=
  P.conn.image _ ((QuantumZipper.FwdHolo.differentiableOn_fwdMap P.hW hq).continuousOn.mono (P.out_hull hq hqT))

theorem closure_chart {p : ℂ} (hp : p ∈ closure (chart W η T z q)) : p ∈ Hbar := by
  rw [← closure_H]; exact closure_mono (P.chart_sub hq hqT) hp

theorem bext_tendsto {p : ℂ} (hp : p ∈ closure (chart W η T z q)) :
    Tendsto (bext W q) (𝓝[chart W η T z q] p) (𝓝 (bext W q p)) :=
  ((P.bext_cont hq) p (P.closure_chart hq hqT hp)).mono
    ((P.chart_sub hq hqT).trans QuantumZipper.H_subset_Hbar)

theorem chart_bdry {p : ℂ} (hp : p ∈ closure (chart W η T z q)) (hpG : p ∉ chart W η T z q) :
    bext W q p ∈ η '' Icc 0 T := by
  have hNe : (𝓝[chart W η T z q] p).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hp
  refine P.bdry ?_ ?_
  · refine mem_closure_of_tendsto (P.bext_tendsto hq hqT hp) ?_
    filter_upwards [self_mem_nhdsWithin] with v hv using ((P.mem_chart hq hqT).1 hv).2
  · intro h
    have hpi : 0 ≤ p.im := P.closure_chart hq hqT hp
    rcases hpi.eq_or_lt with h0 | h0
    · exact P.tr.extendFrom_not_mem P.hW P.hW0 hq h0.symm (P.out_hull hq hqT h)
    · exact hpG ((P.mem_chart hq hqT).2 ⟨h0, h⟩)

/-- Inside the half-plane the boundary of the pocket is on the trace after `q`. -/
theorem chart_bdry_H {p : ℂ} (hp : p ∈ closure (chart W η T z q)) (hpG : p ∉ chart W η T z q) (hpH : p ∈ H) :
    bext W q p ∈ η '' Ioc q T := by
  obtain ⟨s, hs, hsp⟩ := P.chart_bdry hq hqT hp hpG
  refine ⟨s, ⟨?_, hs.2⟩, hsp⟩
  by_contra h
  have h1 : bext W q p ∈ H \ fwdHull W q := by
    rw [P.bext_eq hq hpH]; exact QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull P.hW P.hW0 hq hpH
  refine h1.2 ?_
  rw [P.tr.2.2 q hq, ← hsp]
  exact YuanCharacterisation.mem_fillH_image ⟨hs.1, not_lt.1 h⟩ (hsp ▸ h1.1)

theorem chart_bdry_alive {x y : ℝ} (hy : Alive W (y : ℂ) q) (hxy : fwdMap W q y = x)
    (hp : (x : ℂ) ∈ closure (chart W η T z q)) : bext W q x ∈ η '' Ioc q T := by
  have hpG : (x : ℂ) ∉ chart W η T z q := fun h => by
    have : (0 : ℝ) < ((x : ℂ)).im := P.chart_sub hq hqT h
    simp at this
  obtain ⟨s, hs, hsp⟩ := P.chart_bdry hq hqT hp hpG
  refine ⟨s, ⟨?_, hs.2⟩, hsp⟩
  by_contra h
  obtain ⟨v, hv⟩ := hy
  have e : bext W q x = y := by
    rw [← hxy, InteractingSLE.fwdMap_eq_of_isForwardSol P.hW hv ⟨hq, le_rfl⟩]
    exact InteractingSLE.WangWu.extendFrom_eq_of_isForwardSol P.tr P.hW P.hW0 hq
      (InteractingSLE.mem_Hbar_of_im_eq_zero (by simp)) hv
  rw [e] at hsp
  have hLT : IsLoewnerTraceLT W T η := ⟨P.tr.1, P.tr.2.1.mono Ico_subset_Ici_self, fun t h0 _ => P.tr.2.2 t h0⟩
  exact hLT.ofReal_not_mem_image_of_isForwardSol P.hW P.hW0 hq hqT hv ⟨s, ⟨hs.1, not_lt.1 h⟩, hsp⟩

/-- A real boundary point on the trace before `q` lies between the two ends. -/
theorem chart_bdry_real {x : ℝ} (hp : (x : ℂ) ∈ closure (chart W η T z q)) :
    bext W q x ∈ η '' Ioc q T ∨ x ∈ Icc (lEnd W q) (rEnd W q) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  rw [mem_Icc, not_and_or, not_le, not_le] at h2
  rcases h2 with h2 | h2
  · obtain ⟨y₀, hy₀, hal₀⟩ := exists_alive_left P.hW P.hW0 hq
    have hne : {c : ℝ | ∃ y : ℝ, y < 0 ∧ Alive W (y : ℂ) q ∧ c = (fwdMap W q (y : ℂ)).re}.Nonempty :=
      ⟨_, y₀, hy₀, hal₀, rfl⟩
    obtain ⟨_, ⟨y, hy, ⟨u, hu⟩, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne h2
    obtain ⟨y', -, hal', he⟩ := GB7a.exists_fwdMap_real_eq_of_ge P.hW P.hW0 hq hy hu hlt.le
    exact h1 (P.chart_bdry_alive hq hqT hal' he hp)
  · obtain ⟨y₀, hy₀, hal₀⟩ := exists_alive_right P.hW P.hW0 hq
    have hne : {c : ℝ | ∃ y : ℝ, 0 < y ∧ Alive W (y : ℂ) q ∧ c = (fwdMap W q (y : ℂ)).re}.Nonempty :=
      ⟨_, y₀, hy₀, hal₀, rfl⟩
    obtain ⟨_, ⟨y, hy, ⟨u, hu⟩, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne h2
    obtain ⟨y', -, hal', he⟩ := GB7a.exists_fwdMap_real_eq_of_le P.hW P.hW0 hq hy hu hlt.le
    exact h1 (P.chart_bdry_alive hq hqT hal' he hp)

end

/-- **The gap function**: close to the closing time there is a harmonic function on the pocket, small at the
point, at least one at the boundary points on the trace after `q`. -/
theorem gap {ε : ℝ} (hε : 0 < ε) : ∃ q₀, 0 ≤ q₀ ∧ q₀ < T ∧ ∀ q, q₀ ≤ q → q < T → ∃ β : ℂ → ℝ,
    InnerProductSpace.HarmonicOnNhd β (chart W η T z q) ∧ (∀ ζ ∈ chart W η T z q, 0 ≤ β ζ) ∧
    β (fwdMap W q z) ≤ ε ∧ ∀ p ∈ closure (chart W η T z q), bext W q p ∈ η '' Ioc q T →
      ∀ᶠ ζ in 𝓝[chart W η T z q] p, 1 ≤ β ζ := by
  set c := η T with hc
  have hcU : c ∉ pkt η T z := P.after P.hT.le
  obtain ⟨R, hR0, hR⟩ := P.bounded.subset_ball_lt 0 c
  have hz0 : 0 < ‖z - c‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => hcU (h ▸ P.self))
  have hzR : ‖z - c‖ < R := by have := hR P.self; rwa [mem_ball_iff_norm] at this
  set A := Real.log (R / ‖z - c‖) with hA
  have hA0 : 0 < A := Real.log_pos ((one_lt_div hz0).2 hzR)
  set e := R * Real.exp (-(A / ε)) with he
  have he0 : 0 < e := by positivity
  have hlog : Real.log (R / e) = A / ε := by
    rw [he, div_mul_cancel_left₀ hR0.ne', Real.log_inv, Real.log_exp, neg_neg]
  have hL : 0 < A / ε := by positivity
  have hct := P.cont T P.hT.le
  rw [Metric.continuousWithinAt_iff] at hct
  obtain ⟨δ, hδ, hd⟩ := hct e he0
  refine ⟨max 0 (T - δ / 2), le_max_left _ _, max_lt P.hT (by linarith), fun q hq hqT => ?_⟩
  have hq0 : 0 ≤ q := (le_max_left _ _).trans hq
  have hqδ : T - δ / 2 ≤ q := (le_max_right _ _).trans hq
  have hin : ∀ ζ ∈ chart W η T z q, bext W q ζ ∈ pkt η T z := fun ζ h => ((P.mem_chart hq0 hqT).1 h).2
  have hpos : ∀ ζ ∈ chart W η T z q, 0 < ‖bext W q ζ - c‖ := fun ζ h =>
    norm_pos_iff.2 (sub_ne_zero.2 fun h' => hcU (h' ▸ hin ζ h))
  refine ⟨fun ζ => (Real.log R - Real.log ‖bext W q ζ - c‖) / (A / ε), ?_, ?_, ?_, ?_⟩
  · intro ζ hζ
    have hG := P.chart_open hq0 hqT
    have han : AnalyticAt ℂ (fun ζ => bext W q ζ - c) ζ := by
      have h1 : DifferentiableOn ℂ (fwdMapInv W q) H := QuantumZipper.RS.differentiableOn_fwdMapInv P.hW P.hW0 hq0
      have h2 : AnalyticAt ℂ (fwdMapInv W q) ζ :=
        h1.analyticAt (QuantumZipper.isOpen_H.mem_nhds (P.chart_sub hq0 hqT hζ))
      refine (h2.congr ?_).sub analyticAt_const
      filter_upwards [QuantumZipper.isOpen_H.mem_nhds (P.chart_sub hq0 hqT hζ)] with v hv
        using (P.bext_eq hq0 hv).symm
    have h3 := han.harmonicAt_log_norm (norm_pos_iff.1 (hpos ζ hζ))
    have h4 := ((InnerProductSpace.harmonicAt_const (Real.log R)).sub h3).const_smul (c := (A / ε)⁻¹)
    refine (InnerProductSpace.harmonicAt_congr_nhds (Eventually.of_forall fun v => ?_)).1 h4
    simp [div_eq_inv_mul]
  · intro ζ hζ
    have h1 := hR (hin ζ hζ)
    rw [mem_ball_iff_norm] at h1
    have := Real.log_le_log (hpos ζ hζ) h1.le
    exact div_nonneg (by linarith) hL.le
  · show (Real.log R - Real.log ‖bext W q (fwdMap W q z) - c‖) / (A / ε) ≤ ε
    rw [P.bext_map hq0 (P.out_hull hq0 hqT P.self), ← Real.log_div hR0.ne' hz0.ne', ← hA]
    exact le_of_eq (by field_simp)
  · rintro p hp ⟨s, hs, hsp⟩
    have h1 : ‖bext W q p - c‖ < e := by
      rw [← hsp, ← dist_eq_norm]
      refine hd (show s ∈ Ici 0 from hq0.trans hs.1.le) ?_
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [hs.2])]
      linarith [hs.1]
    have h2 := ((P.bext_tendsto hq0 hqT hp).sub_const c).norm.eventually (gt_mem_nhds h1)
    filter_upwards [h2, self_mem_nhdsWithin] with ζ h3 h4
    rw [le_div_iff₀ hL, one_mul, ← hlog, Real.log_div hR0.ne' he0.ne']
    have := Real.log_le_log (hpos ζ h4) h3.le
    linarith

end Pkt

end IGBlueprint.Lib.N18_1Fin
