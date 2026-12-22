import IGBlueprint.Lib.N27_4HeldCap
import IGBlueprint.Lib.N27_4StageRestart
import IGBlueprint.Lib.N3_2FullBranch
import IGBlueprint.Lib.N4_1ClosedCurveMap
import IGBlueprint.Lib.N6_3Nest
import IGBlueprint.Lib.N37_3Edge

/-!
# The incoming curve in the cap after the landing (node 27.4)

After the landing the incoming curve is read in the cap up to the first time `tf` at which it reaches
the unit arc. On `[t₁, tf]` its reading `z` is continuous, starts at `0`, stays in the open half disk
and ends on the unit arc (`CapChart.exit`). The lifted future of the stage, cut at the image of the
unit arc and pulled back by the reading, is the curve `z` (`CapChart.segment_eq`).
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Metric InteractingSLE
open QuantumZipper (Hbar fwdHull fwdMap fwdMapInv)
open scoped NNReal ENNReal ComplexConjugate

namespace IGBlueprint.N27_4HeldCut

open IGBlueprint.Lib

open N27_4LandingBank N27_4CapBoundary

local notation "HH" => QuantumZipper.H

/-- The inverse of a continuous injective map on a compact set is continuous on the image. -/
theorem continuousOn_invFunOn {A : Set ℂ} (hA : IsCompact A) {E : ℂ → ℂ} (hE : ContinuousOn E A)
    (hi : InjOn E A) : ContinuousOn (Function.invFunOn E A) (E '' A) := by
  rw [continuousOn_iff_isClosed]
  intro t ht
  refine ⟨E '' (A ∩ t), ((hA.inter_right ht).image_of_continuousOn
    (hE.mono inter_subset_left)).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨hy, hyA⟩
    exact ⟨⟨_, ⟨Function.invFunOn_mem hyA, hy⟩, Function.invFunOn_eq hyA⟩, hyA⟩
  · rintro ⟨⟨x, ⟨hx, hxt⟩, rfl⟩, hyA⟩
    refine ⟨?_, hyA⟩
    change Function.invFunOn E A (E x) ∈ t
    rwa [hi (Function.invFunOn_mem hyA) hx (Function.invFunOn_eq hyA)]

variable {σ : ℝ} {Q : Stage} {P f : ℂ → ℂ} {K S : Set ℂ} {a b : ℝ → ℂ} {X : ℝ → ℝ} {φ : ℝ → ℝ≥0}
  {s₀ t₀ t₁ : ℝ} {h : HeldCut σ Q P f K S a b X φ s₀ t₀ t₁} {K' : Set ℂ} {F G : ℂ → ℂ}

namespace CapChart

section

variable (c : CapChart h K' F G)
include c

/-! ### The reading is open up to the boundary -/

theorem G_conj {z : ℂ} (hz : z ∈ ball (0 : ℂ) 4) : G (conj z) = conj (G z) := by
  have hball : ∀ w ∈ ball (0 : ℂ) 4, conj w ∈ ball (0 : ℂ) 4 := fun w hw => by
    rw [mem_ball_zero_iff] at hw ⊢
    rwa [Complex.norm_conj]
  have hd : DifferentiableOn ℂ (conj ∘ G ∘ conj) (ball 0 4) := fun w hw => by
    have h1 : DifferentiableAt ℂ G (conj w) :=
      (c.G_diff _ (hball w hw)).differentiableAt (isOpen_ball.mem_nhds (hball w hw))
    have h2 := h1.conj_conj
    rw [Complex.conj_conj] at h2
    exact h2.differentiableWithinAt
  have hreal : ∀ x ∈ Ioo (-4 : ℝ) 4, G x = (conj ∘ G ∘ conj) (x : ℂ) := fun x hx => by
    change G x = conj (G (conj (x : ℂ)))
    rw [Complex.conj_ofReal, c.G_eq hx, Complex.conj_ofReal]
  have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), G w = (conj ∘ G ∘ conj) w := by
    have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).mono_left
        nhdsWithin_le_nhds, by
          filter_upwards [self_mem_nhdsWithin] with x hx
          exact Complex.ofReal_ne_zero.2 (ne_of_gt hx)⟩
    refine ht.frequently (Eventually.frequently ?_)
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 4 by norm_num)] with x hx
    exact hreal x ⟨by linarith [hx.1], hx.2⟩
  have he := (c.G_diff.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_frequently_eq
    (hd.analyticOnNhd isOpen_ball) (convex_ball _ _).isPreconnected (mem_ball_self (by norm_num)) hfreq
  have h3 : G z = conj (G (conj z)) := he hz
  rw [h3, Complex.conj_conj]

/-- `G` is open as a map of the closed half disk into the closed half plane. -/
theorem G_open {z : ℂ} (hz : z ∈ shoreDisk 4) {N : Set ℂ} (hN : N ∈ 𝓝 z) :
    G '' (N ∩ shoreDisk 4) ∈ 𝓝[Hbar] (G z) := by
  have hzb : z ∈ ball (0 : ℂ) 4 := mem_ball_zero_iff.2 hz.2
  have hconj : Tendsto conj (𝓝 (conj z)) (𝓝 z) :=
    Complex.continuous_conj.tendsto' _ _ (Complex.conj_conj z)
  have han : AnalyticAt ℂ G z := c.G_diff.analyticAt (isOpen_ball.mem_nhds hzb)
  -- the map is not constant near `z`
  have hle : 𝓝 (G z) ≤ map G (𝓝 z) := by
    refine han.eventually_constant_or_nhds_le_map_nhds.resolve_left fun hc => ?_
    have hEq : EqOn G (fun _ => G z) (ball 0 4) :=
      (c.G_diff.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
        analyticOnNhd_const (convex_ball _ _).isPreconnected hzb hc
    have h0 : (0 : ℝ) ∈ Ioo (-4 : ℝ) 4 := by constructor <;> norm_num
    have h1 : (1 : ℝ) ∈ Ioo (-4 : ℝ) 4 := by constructor <;> norm_num
    have hlt := c.G_mono h0 h1 one_pos
    simp only [hEq (mem_ball_zero_iff.2 (c.real_mem h0).2),
      hEq (mem_ball_zero_iff.2 (c.real_mem h1).2), lt_self_iff_false] at hlt
  -- points of the lower half disk go to the lower half plane
  have hlow : ∀ w ∈ ball (0 : ℂ) 4, w.im < 0 → (G w).im < 0 := by
    intro w hw him
    have hcw : conj w ∈ halfDisk 4 := ⟨by
      change 0 < (conj w).im
      rw [Complex.conj_im]
      linarith, by
      rw [mem_ball_zero_iff] at hw ⊢
      rwa [Complex.norm_conj]⟩
    have h1 : 0 < (G (conj w)).im := c.G_H hcw
    rw [c.G_conj hw, Complex.conj_im] at h1
    linarith
  have him : G '' (N ∩ ball 0 4) ∈ 𝓝 (G z) :=
    hle (image_mem_map (inter_mem hN (isOpen_ball.mem_nhds hzb)))
  filter_upwards [mem_nhdsWithin_of_mem_nhds him, self_mem_nhdsWithin] with y hy hyH
  obtain ⟨w, ⟨hwN, hwb⟩, rfl⟩ := hy
  refine ⟨w, ⟨hwN, ?_, mem_ball_zero_iff.1 hwb⟩, rfl⟩
  by_contra hneg
  exact absurd (hlow w hwb (not_le.1 hneg)) (not_lt.2 hyH)

theorem G_injOn : InjOn G (shoreDisk 4) := fun _ hz _ hw he =>
  c.G_inj (c.shore_mem hz) (c.shore_mem hw) he

theorem G_contOn : ContinuousOn G (shoreDisk 4) :=
  c.G_cont.mono fun _ hz => mem_ball_zero_iff.2 hz.2

/-! ### The exit time -/

variable {R : Stage}

/-- The incoming curve after the landing is the restarted trace read by the boundary map. -/
theorem b_eq (hRe : ∀ u, extendFrom HH (fwdMapInv Q.toDrive.realDriver (φ t₁)) (R.η u) =
      Q.η (φ t₁ + u)) {u : ℝ} (hu : u ∈ Ico t₁ 1) :
    f (b u) = h.shore (R.η (φ u - φ t₁)) := by
  have hle : φ t₁ ≤ φ u := h.φ_mono.monotoneOn h.t₁_mem ⟨h.t_mem.2.1.le.trans hu.1, hu.2⟩ hu.1
  rw [HeldCut.shore, hRe, add_tsub_cancel_of_le hle, ← h.φ_eq u ⟨h.t_mem.2.1.trans_le hu.1, hu.2⟩]

/-- If the reading of the incoming curve is `z`, then the curve is the cap value at `z`. -/
theorem ext_eq_b (hRe : ∀ u, extendFrom HH (fwdMapInv Q.toDrive.realDriver (φ t₁)) (R.η u) =
      Q.η (φ t₁ + u)) {u : ℝ} (hu : u ∈ Ico t₁ 1) {z : ℂ} (hz : z ∈ shoreDisk 4)
    (he : G z = R.η (φ u - φ t₁)) : extH F z = b u := by
  refine h.f_inj (c.ext_H hz) (h.b_H u ⟨h.t₁_pos.trans_le hu.1, hu.2⟩) ?_
  rw [(c.spec hz).2.1, he, c.b_eq hRe hu]

/-- The set of candidate exit times, with the approximation used for the measurable definition. -/
def ExitSet (t₁ : ℝ) (b : ℝ → ℂ) (inv : ℂ → ℂ) (ctr : ℂ) (rad : ℝ) : Set ℝ :=
  {β : ℝ | ∃ q_b : ℚ, t₁ < (q_b : ℝ) ∧ (q_b : ℝ) = β ∧ β < 1 ∧
    ∀ m : ℕ, ∃ q : ℚ, t₁ ≤ (q : ℝ) ∧ (q : ℝ) ≤ β ∧
      (1 - 1 / ((m : ℝ) + 1) < ‖inv (b q)‖ ∨ rad ≤ dist (b q) ctr)}

theorem exit (hRc : Continuous R.η) (hR0 : R.η 0 = 0) (hRH : ∀ u, R.η u ∈ Hbar)
    (hRe : ∀ u, extendFrom HH (fwdMapInv Q.toDrive.realDriver (φ t₁)) (R.η u) = Q.η (φ t₁ + u))
    {inv : ℂ → ℂ} (hinv : ∀ z ∈ closedHalf 1, inv (extH F z) = z) {ctr : ℂ} {rad : ℝ}
    (hK' : ∀ y ∈ K', dist y ctr < rad)
    (hlt : sInf (insert (1 : ℝ) (ExitSet t₁ b inv ctr rad)) < 1) :
    t₁ < sInf (insert (1 : ℝ) (ExitSet t₁ b inv ctr rad)) ∧
    ∃ z : ℝ → ℂ, ContinuousOn z (Icc t₁ (sInf (insert (1 : ℝ) (ExitSet t₁ b inv ctr rad)))) ∧
      z t₁ = 0 ∧
      (∀ u ∈ Ico t₁ (sInf (insert (1 : ℝ) (ExitSet t₁ b inv ctr rad))), z u ∈ shoreDisk 1) ∧
      z (sInf (insert (1 : ℝ) (ExitSet t₁ b inv ctr rad))) ∈ closedHalf 1 ∧
      ‖z (sInf (insert (1 : ℝ) (ExitSet t₁ b inv ctr rad)))‖ = 1 ∧
      ∀ u ∈ Icc t₁ (sInf (insert (1 : ℝ) (ExitSet t₁ b inv ctr rad))),
        extH F (z u) = b u ∧ G (z u) = R.η (φ u - φ t₁) := by
  set E := ExitSet t₁ b inv ctr rad with hE
  have hsub1 : closedHalf 1 ⊆ shoreDisk 4 := closedHalf_subset (by norm_num)
  have hopen1 : shoreDisk 1 ⊆ closedHalf 1 := fun z hz => ⟨hz.1, hz.2.le⟩
  -- the reading `v` of the curve in the landing chart
  set v : ℝ → ℂ := fun u => R.η (φ u - φ t₁) with hv
  have hvc : ContinuousOn v (Ico t₁ 1) := by
    refine hRc.comp_continuousOn (ContinuousOn.sub ?_ continuousOn_const)
    exact h.φ_cont.mono (Ico_subset_Ico_left h.t_mem.2.1.le)
  have hv1 : v t₁ = 0 := by simp only [hv, tsub_self, hR0]
  set Z : ℂ → ℂ := Function.invFunOn G (closedHalf 1) with hZ
  have hGc : ContinuousOn G (closedHalf 1) := c.G_contOn.mono hsub1
  have hGi : InjOn G (closedHalf 1) := c.G_injOn.mono hsub1
  have hZc : ContinuousOn Z (G '' closedHalf 1) :=
    continuousOn_invFunOn (isCompact_closedHalf 1) hGc hGi
  have hZl : ∀ z ∈ closedHalf 1, Z (G z) = z := fun z hz =>
    hGi (Function.invFunOn_mem ⟨z, hz, rfl⟩) hz (Function.invFunOn_eq ⟨z, hz, rfl⟩)
  have hZr : ∀ y ∈ G '' closedHalf 1, Z y ∈ closedHalf 1 ∧ G (Z y) = y := fun y hy =>
    ⟨Function.invFunOn_mem hy, Function.invFunOn_eq hy⟩
  have hbz : ∀ u ∈ Ico t₁ 1, v u ∈ G '' closedHalf 1 → extH F (Z (v u)) = b u := fun u hu hy =>
    c.ext_eq_b hRe hu (hsub1 (hZr _ hy).1) (hZr _ hy).2
  -- the good times are open
  have hgood : ∀ u ∈ Ico t₁ 1, v u ∈ G '' shoreDisk 1 →
      ∀ᶠ r in 𝓝[Ico t₁ 1] u, v r ∈ G '' shoreDisk 1 := by
    rintro u hu ⟨z, hz, hzu⟩
    have h1 : G '' (ball 0 1 ∩ shoreDisk 4) ∈ 𝓝[Hbar] (v u) := by
      rw [← hzu]
      exact c.G_open (hsub1 (hopen1 hz)) (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz.2))
    have h2 : Tendsto v (𝓝[Ico t₁ 1] u) (𝓝[Hbar] (v u)) :=
      tendsto_nhdsWithin_iff.2 ⟨hvc u hu, Eventually.of_forall fun r => hRH _⟩
    filter_upwards [h2 h1] with r hr
    obtain ⟨w, ⟨hw1, hw2⟩, hwe⟩ := hr
    exact ⟨w, ⟨hw2.1, mem_ball_zero_iff.1 hw1⟩, hwe⟩
  -- a time with only good times before it is not a candidate
  have hnot : ∀ q : ℚ, t₁ < (q : ℝ) → (q : ℝ) < 1 → (∀ u ∈ Icc t₁ (q : ℝ), v u ∈ G '' shoreDisk 1) →
      (q : ℝ) ∉ E := by
    rintro q hq hq1 hall ⟨q', -, hqq, -, hm⟩
    have hsubI : Icc t₁ (q : ℝ) ⊆ Ico t₁ 1 := fun u hu => ⟨hu.1, hu.2.trans_lt hq1⟩
    have hcont : ContinuousOn (fun u => ‖Z (v u)‖) (Icc t₁ (q : ℝ)) :=
      (hZc.comp (hvc.mono hsubI) fun u hu => image_mono hopen1 (hall u hu)).norm
    obtain ⟨u₀, hu₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨t₁, le_rfl, hq.le⟩ hcont
    have hlt1 : ‖Z (v u₀)‖ < 1 := by
      obtain ⟨z, hz, hzu⟩ := hall u₀ hu₀
      rw [← hzu, hZl z (hopen1 hz)]
      exact hz.2
    obtain ⟨m, hm1⟩ := exists_nat_one_div_lt (sub_pos.2 hlt1)
    obtain ⟨r, hr1, hr2, hr3⟩ := hm m
    have hrI : (r : ℝ) ∈ Icc t₁ (q : ℝ) := ⟨hr1, hr2⟩
    have hy := image_mono hopen1 (hall r hrI)
    have hbr := hbz r (hsubI hrI) hy
    rcases hr3 with hr3 | hr3
    · rw [← hbr, hinv _ (hZr _ hy).1] at hr3
      have := hmax hrI
      change ‖Z (v r)‖ ≤ ‖Z (v u₀)‖ at this
      linarith
    · rw [← hbr] at hr3
      exact absurd (hK' _ (c.spec (hsub1 (hZr _ hy).1)).1) (not_lt.2 hr3)
  -- the first bad time
  obtain ⟨β, hβ, hβ1⟩ := exists_lt_of_csInf_lt (insert_nonempty _ _) hlt
  obtain ⟨q₁, hq1, rfl, -, -⟩ : β ∈ E := hβ.resolve_left hβ1.ne
  have hβE : (q₁ : ℝ) ∈ E := hβ.resolve_left hβ1.ne
  set B : Set ℝ := {u ∈ Icc t₁ (q₁ : ℝ) | v u ∉ G '' shoreDisk 1} with hB
  have hsubI : Icc t₁ (q₁ : ℝ) ⊆ Ico t₁ 1 := fun u hu => ⟨hu.1, hu.2.trans_lt hβ1⟩
  have hBne : B.Nonempty := by
    by_contra hemp
    refine hnot q₁ hq1 hβ1 (fun u hu => ?_) hβE
    by_contra hbad
    exact hemp ⟨u, hu, hbad⟩
  have hBcl : IsClosed B := by
    refine isClosed_of_closure_subset fun u hu => ?_
    have huI : u ∈ Icc t₁ (q₁ : ℝ) :=
      isClosed_Icc.closure_subset_iff.2 (fun x hx => hx.1) hu
    refine ⟨huI, fun hg => ?_⟩
    have h1 : ∀ᶠ r in 𝓝[B] u, v r ∈ G '' shoreDisk 1 :=
      (hgood u (hsubI huI) hg).filter_mono (nhdsWithin_mono _ fun x hx => hsubI hx.1)
    haveI : (𝓝[B] u).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hu
    obtain ⟨r, hr1, hr2⟩ := (h1.and self_mem_nhdsWithin).exists
    exact hr2.2 hr1
  have hBb : BddBelow B := ⟨t₁, fun u hu => hu.1.1⟩
  set T := sInf B with hT
  have hTB : T ∈ B := hBcl.csInf_mem hBne hBb
  have hTI := hTB.1
  have hbefore : ∀ u ∈ Ico t₁ T, v u ∈ G '' shoreDisk 1 := by
    intro u hu
    by_contra hbad
    exact absurd (csInf_le hBb ⟨⟨hu.1, hu.2.le.trans hTI.2⟩, hbad⟩) (not_le.2 hu.2)
  have h0mem : v t₁ ∈ G '' shoreDisk 1 := ⟨0, ⟨by simp, by simp⟩, by rw [c.G_zero, hv1]⟩
  have hT1 : t₁ < T := lt_of_le_of_ne hTI.1 fun he => hTB.2 (he ▸ h0mem)
  -- the limit at the first bad time
  have hTcl : v T ∈ G '' closedHalf 1 := by
    have hc : IsClosed (G '' closedHalf 1) :=
      ((isCompact_closedHalf 1).image_of_continuousOn hGc).isClosed
    have hlim : Tendsto v (𝓝[<] T) (𝓝 (v T)) :=
      (hvc T (hsubI hTI)).tendsto.mono_left (nhdsWithin_le_iff.2
        (mem_of_superset (Ioo_mem_nhdsLT hT1) fun x hx =>
          ⟨hx.1.le, hx.2.trans_le (hsubI hTI).2.le⟩))
    refine hc.mem_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT hT1] with u hu
    exact image_mono hopen1 (hbefore u ⟨hu.1.le, hu.2⟩)
  have hall : ∀ u ∈ Icc t₁ T, v u ∈ G '' closedHalf 1 := by
    intro u hu
    rcases hu.2.eq_or_lt with rfl | hlt'
    · exact hTcl
    · exact image_mono hopen1 (hbefore u ⟨hu.1, hlt'⟩)
  have hTn : ‖Z (v T)‖ = 1 := by
    refine le_antisymm (hZr _ hTcl).1.2 (not_lt.1 fun hn => hTB.2 ?_)
    exact ⟨Z (v T), ⟨(hZr _ hTcl).1.1, hn⟩, (hZr _ hTcl).2⟩
  have hsubT : Icc t₁ T ⊆ Ico t₁ 1 := fun u hu => ⟨hu.1, hu.2.trans_lt (hsubI hTI).2⟩
  have hzc : ContinuousOn (fun u => Z (v u)) (Icc t₁ T) := hZc.comp (hvc.mono hsubT) hall
  -- the first bad time is the exit time
  have hbdd : BddBelow (insert (1 : ℝ) E) := by
    refine ⟨min 1 t₁, ?_⟩
    rintro x (rfl | ⟨q, hq, rfl, -, -⟩)
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans hq.le
  have htf : sInf (insert (1 : ℝ) E) = T := by
    refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun x hx => ?_)
      (le_csInf (insert_nonempty _ _) ?_)
    · obtain ⟨q, hq1', hq2⟩ := exists_rat_btwn (lt_min hx (hsubI hTI).2)
      refine (csInf_le hbdd (mem_insert_of_mem _ ?_)).trans (hq2.le.trans (min_le_left _ _))
      refine ⟨q, hT1.trans hq1', rfl, hq2.trans_le (min_le_right _ _), fun m => ?_⟩
      have hnear : ∀ᶠ u in 𝓝[<] T, 1 - 1 / ((m : ℝ) + 1) < ‖Z (v u)‖ := by
        have hc : Tendsto (fun u => ‖Z (v u)‖) (𝓝[<] T) (𝓝 ‖Z (v T)‖) :=
          ((hzc T ⟨hT1.le, le_rfl⟩).norm).tendsto.mono_left (nhdsWithin_le_iff.2
            (mem_of_superset (Ioo_mem_nhdsLT hT1) fun x hx => ⟨hx.1.le, hx.2.le⟩))
        refine hc.eventually (Ioi_mem_nhds ?_)
        rw [hTn]
        have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
        linarith
      obtain ⟨l, hl, hlT⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hT1).1 hnear
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (max_lt (show l < T from hl) hT1)
      have hr3 : t₁ ≤ (r : ℝ) := (le_max_right _ _).trans hr1.le
      refine ⟨r, hr3, hr2.le.trans hq1'.le, Or.inl ?_⟩
      have hrI : (r : ℝ) ∈ Icc t₁ T := ⟨hr3, hr2.le⟩
      rw [← hbz r (hsubT hrI) (hall r hrI), hinv _ (hZr _ (hall r hrI)).1]
      exact hlT ⟨(le_max_left _ _).trans_lt hr1, hr2⟩
    · rintro x (rfl | hx)
      · exact (hsubI hTI).2.le
      · by_contra hxT
        obtain ⟨q, hq, rfl, hq1', hm⟩ := hx
        have hxT' : (q : ℝ) < T := not_le.1 hxT
        exact hnot q hq hq1' (fun u hu => hbefore u ⟨hu.1, hu.2.trans_lt hxT'⟩)
          ⟨q, hq, rfl, hq1', hm⟩
  rw [htf]
  refine ⟨hT1, fun u => Z (v u), hzc, ?_, fun u hu => ?_, (hZr _ hTcl).1, hTn, fun u hu => ?_⟩
  · change Z (v t₁) = 0
    have hZ0 := hZl 0 ⟨by simp, by simp⟩
    rw [c.G_zero] at hZ0
    rw [hv1, hZ0]
  · obtain ⟨z, hz, hzu⟩ := hbefore u hu
    change Z (v u) ∈ shoreDisk 1
    rw [← hzu, hZl z (hopen1 hz)]
    exact hz
  · exact ⟨hbz u (hsubT hu) (hall u hu), (hZr _ (hall u hu)).2⟩

/-! ### The segment of the lifted future -/

/-- The restarted path, stopped at the image of the unit arc and read in the cap, is the reading of
the incoming curve. -/
theorem segment_eq (hRg : R.generated) (hRc : Continuous R.η) {tf : ℝ} (htf : t₁ < tf) (htf1 : tf < 1)
    {z : ℝ → ℂ} (hzc : ContinuousOn z (Icc t₁ tf)) (hzin : ∀ u ∈ Ico t₁ tf, z u ∈ shoreDisk 1)
    (hzf : z tf ∈ closedHalf 1) (hzn : ‖z tf‖ = 1)
    (hzG : ∀ u ∈ Icc t₁ tf, G (z u) = R.η (φ u - φ t₁)) :
    (R.path.through ((pt ∘ G ∘ value) '' (N6_3Nest.arc 1).trace)).map
        (InverseOn (pt ∘ G ∘ value) (closure (onSphere (N6_3Nest.semiCap 3).inside))) =
      Curve.ofFun fun s => pt (z (t₁ + s * (tf - t₁))) := by
  set g : SphereMap := pt ∘ G ∘ value with hg
  set K₃ : Set Sph := closure (onSphere (N6_3Nest.semiCap 3).inside) with hK₃
  have hKeq : K₃ = pt '' N6_3Nest.cdisk 3 := by
    change closure (onSphere (hCap 3)) = _
    rw [N6_3Nest.onSphere_hCap, N6_3Nest.closure_semi (by norm_num)]
  have hsub3 : N6_3Nest.cdisk 3 ⊆ shoreDisk 4 := fun w hw => ⟨hw.1, hw.2.trans_lt (by norm_num)⟩
  have hsub1 : closedHalf 1 ⊆ N6_3Nest.cdisk 3 := fun w hw => ⟨hw.1, hw.2.trans (by norm_num)⟩
  have hgpt : ∀ w : ℂ, g (pt w) = pt (G w) := fun _ => rfl
  have hKc : IsCompact K₃ := isClosed_closure.isCompact
  have hgi : InjOn g K₃ := by
    rw [hKeq]
    rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩ he
    rw [hgpt, hgpt] at he
    exact congrArg pt (c.G_injOn (hsub3 hw) (hsub3 hw') (OnePoint.coe_injective he))
  have hgc : ContinuousOn g K₃ := by
    rw [hKeq]
    rintro _ ⟨w, hw, rfl⟩
    have h1 : ContinuousWithinAt (fun w' : ℂ => pt (G w')) (N6_3Nest.cdisk 3) w :=
      (OnePoint.continuous_coe.tendsto _).comp (c.G_contOn.mono hsub3 w hw)
    have h2 : 𝓝[pt '' N6_3Nest.cdisk 3] (pt w) = map pt (𝓝[N6_3Nest.cdisk 3] w) :=
      (OnePoint.isOpenEmbedding_coe (X := ℂ)).isEmbedding.map_nhdsWithin_eq _ _ |>.symm
    change Tendsto g (𝓝[pt '' N6_3Nest.cdisk 3] (pt w)) (𝓝 (g (pt w)))
    rw [h2, tendsto_map'_iff]
    exact h1
  have hinvc : ContinuousOn (InverseOn g K₃) (g '' K₃) := N14_1.continuousOn_inverseOn hKc hgc hgi
  have hinv : ∀ w ∈ closedHalf 1, InverseOn g K₃ (pt (G w)) = pt w := by
    intro w hw
    have hwK : pt w ∈ K₃ := hKeq ▸ mem_image_of_mem pt (hsub1 hw)
    have hs := N14_1.inverseOn_spec (f := g) (K := K₃) (y := pt (G w)) ⟨pt w, hwK, rfl⟩
    exact hgi hs.1 hwK hs.2
  have hzI : ∀ u ∈ Icc t₁ tf, z u ∈ closedHalf 1 := by
    intro u hu
    rcases hu.2.eq_or_lt with rfl | hlt
    · exact hzf
    · exact ⟨(hzin u ⟨hu.1, hlt⟩).1, (hzin u ⟨hu.1, hlt⟩).2.le⟩
  -- the clock after the landing
  have hdom : Icc t₁ tf ⊆ Ico t₀ 1 := fun u hu =>
    ⟨h.t_mem.2.1.le.trans hu.1, hu.2.trans_lt htf1⟩
  have hmono : StrictMonoOn φ (Icc t₁ tf) := h.φ_mono.mono hdom
  have hφc : ContinuousOn φ (Icc t₁ tf) := h.φ_cont.mono hdom
  have hL : t₁ ∈ Icc t₁ tf := ⟨le_rfl, htf.le⟩
  have hR : tf ∈ Icc t₁ tf := ⟨htf.le, le_rfl⟩
  set s : ℝ≥0 := φ tf - φ t₁ with hs
  have hs0 : 0 < s := tsub_pos_of_lt (hmono hL hR htf)
  -- the first hit of the arc
  have hthrough : R.path.through (g '' (N6_3Nest.arc 1).trace) = R.segment s := by
    refine N37_3Ed.through_eq_segment (PathMeasurable.good_of_generated hRg) ?_ ?_
    · exact ⟨pt (z tf), N6_3Nest.pt_mem_arc_trace hzn hzf.1, by rw [hgpt, hzG tf hR]⟩
    · rintro r hr ⟨x, hx, hxe⟩
      obtain ⟨u, hu, hur⟩ := intermediate_value_Icc htf.le (hφc.sub continuousOn_const)
        (show r ∈ Icc (φ t₁ - φ t₁) (φ tf - φ t₁) from ⟨by rw [tsub_self]; exact zero_le, hr.le⟩)
      change φ u - φ t₁ = r at hur
      have hut : u < tf := by
        refine lt_of_le_of_ne hu.2 ?_
        rintro rfl
        exact hr.ne hur.symm
      obtain ⟨θ, hθ, rfl⟩ := N6_3Nest.mem_arc_trace hx
      have hw : N6_3Nest.arcF 1 θ ∈ closedHalf 1 :=
        ⟨N6_3Nest.arcF_im_nonneg zero_le_one hθ, (N6_3Nest.norm_arcF zero_le_one θ).le⟩
      rw [hgpt] at hxe
      have he : G (N6_3Nest.arcF 1 θ) = G (z u) := by
        rw [hzG u hu, hur]
        exact OnePoint.coe_injective hxe
      have := c.G_injOn (hsub3 (hsub1 hw)) (hsub3 (hsub1 (hzI u hu))) he
      have hlt := (hzin u ⟨hu.1, hut⟩).2
      rw [← this, N6_3Nest.norm_arcF zero_le_one] at hlt
      exact lt_irrefl _ hlt
  rw [hthrough]
  -- the two parametrizations
  have hpt : Continuous (pt : ℂ → Sph) := OnePoint.continuous_coe
  set γ : ℝ → Sph := fun u => pt (R.η ((s : ℝ) * u).toNNReal) with hγ
  have hγc : Continuous γ := hpt.comp (hRc.comp
    (continuous_real_toNNReal.comp (continuous_const.mul continuous_id)))
  have hγK : MapsTo γ unitInterval (g '' K₃) := by
    intro x hx
    have hle : ((s : ℝ) * x).toNNReal ≤ s :=
      Real.toNNReal_le_iff_le_coe.2 (mul_le_of_le_one_right s.coe_nonneg hx.2)
    obtain ⟨u, hu, hur⟩ := intermediate_value_Icc htf.le (hφc.sub continuousOn_const)
      (show ((s : ℝ) * x).toNNReal ∈ Icc (φ t₁ - φ t₁) (φ tf - φ t₁) from
        ⟨by rw [tsub_self]; exact zero_le, hle⟩)
    change φ u - φ t₁ = _ at hur
    refine ⟨pt (z u), hKeq ▸ mem_image_of_mem pt (hsub1 (hzI u hu)), ?_⟩
    rw [hgpt, hzG u hu, hur]
  have hseg : R.segment s = Curve.ofFun γ := rfl
  rw [hseg, N4_1.map_ofFun_closed (hKc.image_of_continuousOn hgc) hinvc hγc.continuousOn
    hγK]
  -- the change of clock
  set l : ℝ → ℝ := fun x => t₁ + x * (tf - t₁) with hl
  have hlI : ∀ x ∈ unitInterval, l x ∈ Icc t₁ tf := fun x hx =>
    ⟨by have := mul_nonneg hx.1 (sub_nonneg.2 htf.le); simp only [hl]; linarith,
      by have := mul_le_of_le_one_left (sub_nonneg.2 htf.le) hx.2; simp only [hl]; linarith⟩
  have hlc : Continuous l := by fun_prop
  have hlm : Monotone l := fun x y hxy => by
    have := mul_le_mul_of_nonneg_right hxy (sub_nonneg.2 htf.le)
    simp only [hl]
    linarith
  have hs0' : (0 : ℝ) < s := NNReal.coe_pos.2 hs0
  have hψI : ∀ x ∈ unitInterval, ((φ (l x) - φ t₁ : ℝ≥0) : ℝ) / s ∈ unitInterval := fun x hx =>
    ⟨div_nonneg (NNReal.coe_nonneg _) hs0'.le, (div_le_one hs0').2 (NNReal.coe_le_coe.2
      (tsub_le_tsub_right (hmono.monotoneOn (hlI x hx) hR (hlI x hx).2) _))⟩
  let ψ : unitInterval → unitInterval := fun x => ⟨_, hψI x x.2⟩
  have hc1 : ContinuousOn (fun x => InverseOn g K₃ (γ x)) unitInterval :=
    hinvc.comp hγc.continuousOn hγK
  have hc2 : ContinuousOn (fun x => pt (z (l x))) unitInterval :=
    hpt.comp_continuousOn (hzc.comp hlc.continuousOn hlI)
  let p : RawCurve := ⟨fun x => pt (z (l x)), hc2.comp_continuous continuous_subtype_val Subtype.prop⟩
  let q : RawCurve :=
    ⟨fun x => InverseOn g K₃ (γ x), hc1.comp_continuous continuous_subtype_val Subtype.prop⟩
  have hp : Curve.ofFun (fun x => pt (z (l x))) = Curve.ofRaw p := N1_2.ofFun_eq_ofRaw fun _ => rfl
  have hq : Curve.ofFun (InverseOn g K₃ ∘ γ) = Curve.ofRaw q := N1_2.ofFun_eq_ofRaw fun _ => rfl
  change _ = Curve.ofFun fun x => pt (z (l x))
  rw [hp, hq]
  symm
  have hψc : Continuous ψ := by
    refine Continuous.subtype_mk ?_ _
    refine Continuous.div_const (NNReal.continuous_coe.comp ?_) _
    exact ((hφc.comp hlc.continuousOn hlI).sub continuousOn_const).comp_continuous
      continuous_subtype_val Subtype.prop
  refine N6_3.ofRaw_comp_mono (ψ := ψ) hψc ?_ ?_ ?_ ?_
  · intro x y hxy
    refine Subtype.coe_le_coe.1 ?_
    exact div_le_div_of_nonneg_right (NNReal.coe_le_coe.2 (tsub_le_tsub_right
      (hmono.monotoneOn (hlI x x.2) (hlI y y.2) (hlm hxy)) _)) hs0'.le
  · refine Subtype.ext ?_
    have : l ((0 : unitInterval) : ℝ) = t₁ := by simp [hl]
    change ((φ (l ((0 : unitInterval) : ℝ)) - φ t₁ : ℝ≥0) : ℝ) / s = 0
    rw [this, tsub_self, NNReal.coe_zero, zero_div]
  · refine Subtype.ext ?_
    have : l ((1 : unitInterval) : ℝ) = tf := by simp [hl]
    change ((φ (l ((1 : unitInterval) : ℝ)) - φ t₁ : ℝ≥0) : ℝ) / s = 1
    rw [this]
    exact div_self hs0'.ne'
  · intro x
    have hx := hlI x x.2
    change pt (z (l x)) = InverseOn g K₃ (pt (R.η ((s : ℝ) *
      (((φ (l x) - φ t₁ : ℝ≥0) : ℝ) / s)).toNNReal))
    rw [mul_div_cancel₀ _ hs0'.ne', Real.toNNReal_coe, ← hzG _ hx, hinv _ (hzI _ hx)]

end

end CapChart

end IGBlueprint.N27_4HeldCut
