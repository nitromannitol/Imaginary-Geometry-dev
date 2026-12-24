import IGBlueprint.Lib.N80_3FinGrwKey
import IGBlueprint.Lib.N23_1FinFlow
import IGBlueprint.Lib.N60_4FinSuf

/-!
# Node 80.3, `GrowStep`: a piece of a line and the radial path of the ray

`Piece I e C σ`: the curve `C` in the strip runs along the ray after the stub, with the clock `σ`.
`tips_eq`: the interior tips of the radial path up to `σ s` are the disk coordinates of `C` up to `s`.
`strict`: the clock is strictly increasing. `lift_eq`: the lifted radial tip at `σ s` is `Θ` of the point of `C`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real Classical NNReal

namespace IGBlueprint.Lib.N80_3Fin.Grw

open IGBlueprint IGBlueprint.Lib
open Clk Edg

/-- `C` is a piece of a line from the driver. It continues the stub along the ray `e`, with the clock `σ`. -/
structure Piece (I : AnnularCut) (e : PlaneRay) (C : Curve) (σ : ℝ → ℝ) : Prop where
  simple : C.Simple
  sub : C.trace ⊆ I.strip ∪ I.base
  start : C.start = I.start false
  mono : MonotoneOn σ (Icc 0 1)
  cont : ContinuousOn σ (Icc 0 1)
  zero : σ 0 = 0
  on : ∀ s ∈ Icc (0 : ℝ) 1, pt (e.η (I.time + σ s)) = I.logPoint (value (C.run s))

variable {I : AnnularCut} {e : PlaneRay} {Θ : ℂ → ℂ} {θ : ℝ → ℝ} {C : Curve} {σ : ℝ → ℝ}

theorem left_point {x : Sph} (hm : 0 < I.modulus) (hx : x ∈ I.strip ∪ I.base) : (value x).re ∈ Ico 0 I.modulus ∧ pt (value x) = x := by
  rcases hx with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
  · exact ⟨Ioo_subset_Ico_self hw, rfl⟩
  · have h0 : w.re = 0 := hw
    exact ⟨⟨h0.ge, by show w.re < _; rw [h0]; exact hm⟩, rfl⟩

namespace Piece

theorem mem (P : Piece I e C σ) (hm : 0 < I.modulus) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (value (C.run s)).re ∈ Ico 0 I.modulus ∧ pt (value (C.run s)) = C.run s := left_point hm (P.sub ⟨s, hs, rfl⟩)

theorem cont_c (P : Piece I e C σ) (hm : 0 < I.modulus) : ContinuousOn (fun s => value (C.run s)) (Icc 0 1) := fun s hs => by
  have h1 : ContinuousAt value (C.run s) := by rw [← (P.mem hm hs).2]; exact N74_1Full.continuousAt_value' _
  exact ContinuousAt.comp_continuousWithinAt (g := value) (f := C.run) h1 (N60_4Fin.run_cont C).continuousWithinAt

theorem inj_c (P : Piece I e C σ) (hm : 0 < I.modulus) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (h : value (C.run s) = value (C.run t)) : s = t :=
  P.simple hs ht (by rw [← (P.mem hm hs).2, ← (P.mem hm ht).2, h])

theorem c0 (P : Piece I e C σ) : value (C.run 0) = (I.driver : ℂ) * Complex.I := by
  have h : C.run 0 = I.start false := P.start
  rw [h]; simp only [AnnularCut.start]; rfl

theorem nonneg (P : Piece I e C σ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 ≤ σ s := by
  rw [← P.zero]; exact P.mono ⟨le_rfl, zero_le_one⟩ hs hs.1

variable (hI : I.marked) (he : e.generated) (hst : I.stub = e.prefixTo I.time) (S : StripC I e Θ θ)
include hI he

theorem same (P : Piece I e C σ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Same I e (radialTip (e.inward I.time).W (σ s).toNNReal) (value (C.run s)) := by
  have hA := N28_1Fin.inward_allGen he I.time
  refine ⟨tip_closure hA.cont (hA.gen0 _), (P.mem hI.2.2.2.1 hs).1, ?_⟩
  have h := ((he (I.time + (σ s).toNNReal)).2.2.2 I.time (by simp)).2.2.2 (σ s).toNNReal le_rfl
  refine h.2.1.trans ?_
  rw [Real.coe_toNNReal _ (P.nonneg hs)]
  exact P.on s hs

include hst S

theorem tips_eq (P : Piece I e C σ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    radialTip (e.inward I.time).W '' Icc 0 (σ s).toNNReal ∩ D = (fun u => E Θ (value (C.run u))) '' Icc 0 s ∩ D := by
  have hsub : Icc 0 s ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl hs.2
  refine same_sets hI he hst S (T := radialTip (e.inward I.time).W) (c := fun u => value (C.run u)) (fun a ha => ?_) fun u hu => ?_
  · have h1 : (a : ℝ) ∈ Icc (σ 0) (σ s) := by
      rw [P.zero]
      exact ⟨a.2, by have := NNReal.coe_le_coe.2 ha.2; rwa [Real.coe_toNNReal _ (P.nonneg hs)] at this⟩
    obtain ⟨u, hu, hua⟩ := intermediate_value_Icc hs.1 (P.cont.mono hsub) h1
    refine ⟨u, hu, ?_⟩
    have := P.same hI he (hsub hu)
    rwa [hua, Real.toNNReal_coe] at this
  · exact ⟨_, ⟨bot_le, Real.toNNReal_le_toNNReal (P.mono (hsub hu) hs hu.2)⟩, P.same hI he (hsub hu)⟩

/-- **The clock is strictly increasing.** -/
theorem strict (P : Piece I e C σ) : StrictMonoOn σ (Icc 0 1) := by
  have hm := hI.2.2.2.1
  intro a ha b hb hab
  refine lt_of_le_of_ne (P.mono ha hb hab.le) fun hσ => ?_
  have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha.1 hb.2
  have hc : ∀ s ∈ Icc a b, I.logPoint (value (C.run s)) = I.logPoint (value (C.run a)) := fun s hs => by
    have h1 : σ s = σ a := le_antisymm (hσ ▸ P.mono (hsub hs) hb hs.2) (P.mono ha (hsub hs) hs.1)
    rw [← P.on s (hsub hs), h1, P.on a ha]
  have hΘc : ContinuousOn (fun s => Θ (value (C.run s))) (Icc a b) :=
    S.cont.comp ((P.cont_c hm).mono hsub) fun s hs => (P.mem hm (hsub hs)).1
  have hne : Θ (value (C.run a)) ≠ Θ (value (C.run b)) := fun h =>
    hab.ne (P.inj_c hm ha hb (S.inj (P.mem hm ha).1 (P.mem hm hb).1 h))
  have hself : ∀ s ∈ Icc a b, ∀ s' ∈ Icc a b, Same I e (E Θ (value (C.run s))) (value (C.run s')) := fun s hs s' hs' =>
    ⟨E_closure S (P.mem hm (hsub hs)).1, (P.mem hm (hsub hs')).1, (S.read _ (P.mem hm (hsub hs)).1).trans ((hc s hs).trans (hc s' hs').symm)⟩
  by_cases hin : ∃ s ∈ Icc a b, 0 < (value (C.run s)).re
  · obtain ⟨s, hs, hs0⟩ := hin
    have h1 : E Θ (value (C.run s)) ∈ D := (E_mem S (P.mem hm (hsub hs)).1).2 hs0
    have h2 : ∀ s' ∈ Icc a b, E Θ (value (C.run s)) = E Θ (value (C.run s')) := fun s' hs' => (key hI he hst S (hself s hs s' hs')).2 h1
    have h3 : ∀ s' ∈ Icc a b, ∃ n : ℤ, Θ (value (C.run s')) = Θ (value (C.run a)) + n * (2 * π) := fun s' hs' => by
      have h4 := (h2 s' hs').symm.trans (h2 a ⟨le_rfl, hab.le⟩)
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h4
      refine ⟨n, mul_left_cancel₀ Complex.I_ne_zero ?_⟩
      rw [hn]; ring
    have h5 := N79_Arms.const_turns (f := fun s => (Θ (value (C.run s)) - Θ (value (C.run a))).re) isPreconnected_Icc
      (Complex.continuous_re.comp_continuousOn (hΘc.sub continuousOn_const)) (fun s' hs' => by
        obtain ⟨n, hn⟩ := h3 s' hs'
        refine ⟨n, ?_⟩
        rw [hn, add_sub_cancel_left, show ((n : ℂ) * (2 * π)) = ((n * (2 * π) : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re])
      (a := a) (b := b) ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩
    obtain ⟨n, hn⟩ := h3 b ⟨hab.le, le_rfl⟩
    apply hne
    simp only [sub_self, Complex.zero_re] at h5
    rw [hn, add_sub_cancel_left, show ((n : ℂ) * (2 * π)) = ((n * (2 * π) : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re] at h5
    rw [hn, show ((n : ℂ) * (2 * π)) = ((n * (2 * π) : ℝ) : ℂ) by push_cast; ring, ← h5]; simp
  · push Not at hin
    have him : ∀ s ∈ Icc a b, Θ (value (C.run s)) = ((Θ (value (C.run s))).re : ℂ) := fun s hs => by
      have h0 : (value (C.run s)).re = 0 := le_antisymm (hin s hs) (P.mem hm (hsub hs)).1.1
      have h1 : value (C.run s) = ((value (C.run s)).im : ℂ) * Complex.I := by apply Complex.ext <;> simp [h0]
      rw [h1, S.edge, Complex.ofReal_re]
    have hre : (Θ (value (C.run a))).re ≠ (Θ (value (C.run b))).re := fun h => hne (by
      rw [him a ⟨le_rfl, hab.le⟩, him b ⟨hab.le, le_rfl⟩, h])
    refine ArcNonconstancy.not_const_on_arc (rec_disk he I.time).1 (min_lt_max.2 hre) (I.logPoint (value (C.run a))) fun β hβ => ?_
    have hiv := intermediate_value_uIcc (a := a) (b := b) (f := fun s => (Θ (value (C.run s))).re)
      (by rw [uIcc_of_le hab.le]; exact Complex.continuous_re.comp_continuousOn hΘc)
    obtain ⟨s, hs, hsβ⟩ := hiv (Ioo_subset_Icc_self hβ)
    rw [uIcc_of_le hab.le] at hs
    have h1 := (S.read _ (P.mem hm (hsub hs)).1).trans (hc s hs)
    rw [him s hs, show (Θ (value (C.run s))).re = β from hsβ] at h1
    rw [← h1]; unfold cpt cis; rw [mul_comm]

/-- The radial tip at the clock is the disk coordinate, also on the edge. -/
theorem tip_all (P : Piece I e C σ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    radialTip (e.inward I.time).W (σ s).toNNReal = E Θ (value (C.run s)) := by
  have hm := hI.2.2.2.1
  have hA := N28_1Fin.inward_allGen he I.time
  by_contra hne
  have c1 : ContinuousOn (fun s => radialTip (e.inward I.time).W (σ s).toNNReal) (Icc 0 1) :=
    (hA.tip0).comp_continuousOn (continuous_real_toNNReal.comp_continuousOn P.cont)
  have c2 : ContinuousOn (fun s => E Θ (value (C.run s))) (Icc 0 1) := by
    refine Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul ?_)
    exact S.cont.comp (P.cont_c hm) fun s hs => (P.mem hm hs).1
  have h1 : ∀ᶠ u in 𝓝[Icc 0 1] s, radialTip (e.inward I.time).W (σ u).toNNReal ≠ E Θ (value (C.run u)) :=
    ((c1 s hs).prodMk (c2 s hs)).eventually ((isClosed_diagonal.isOpen_compl).mem_nhds (show ((_, _) : ℂ × ℂ) ∈ _ from hne))
  obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
  -- an interval on which the two readings differ
  obtain ⟨a, b, ha, hab, hb, hball⟩ : ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ ∀ u ∈ Icc a b, dist u s < δ := by
    rcases lt_or_ge s 1 with h | h
    · refine ⟨s, min 1 (s + δ / 2), hs.1, lt_min h (by linarith), min_le_left _ _, fun u hu => ?_⟩
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hu.1])]
      linarith [hu.2.trans (min_le_right _ _)]
    · have hs1 : s = 1 := le_antisymm hs.2 h
      refine ⟨max 0 (s - δ / 2), s, le_max_left _ _, max_lt (by linarith) (by linarith), hs.2, fun u hu => ?_⟩
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [hu.2])]
      linarith [(le_max_right _ _).trans hu.1]
  have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha hb
  have h3 : ∀ u ∈ Icc a b, radialTip (e.inward I.time).W (σ u).toNNReal ∉ D := fun u hu hD =>
    h2 ⟨hball u hu, hsub hu⟩ ((key hI he hst S (P.same hI he (hsub hu))).2 hD)
  have haI := hsub ⟨le_rfl, hab.le⟩
  have hbI := hsub ⟨hab.le, le_rfl⟩
  have h4 : radialTip (e.inward I.time).W '' Icc 0 (σ a).toNNReal ∩ D = radialTip (e.inward I.time).W '' Icc 0 (σ b).toNNReal ∩ D := by
    rw [P.tips_eq hI he hst S haI, P.tips_eq hI he hst S hbI]
    ext z
    refine ⟨fun ⟨⟨u, hu, hz⟩, hD⟩ => ⟨⟨u, ⟨hu.1, hu.2.trans hab.le⟩, hz⟩, hD⟩, fun ⟨⟨u, hu, hz⟩, hD⟩ => ?_⟩
    rcases le_or_gt u a with h | h
    · exact ⟨⟨u, ⟨hu.1, h⟩, hz⟩, hD⟩
    · exfalso
      have huI : u ∈ Icc a b := ⟨h.le, hu.2⟩
      have h5 := P.same hI he (hsub huI)
      exact h3 u huI ((key hI he hst S h5).1.2 ((E_mem S h5.2.1).1 (by rw [← hz] at hD; exact hD)))
  have h6 := (N24_2.clock hA.cont hA.cont (hA.gen0 _) (hA.gen0 _) (dom_eq (hA.gen0 _) (hA.gen0 _) h4)).1
  have h7 := P.strict hI he hst S haI hbI hab
  have h8 := congrArg NNReal.toReal h6
  rw [Real.coe_toNNReal _ (P.nonneg haI), Real.coe_toNNReal _ (P.nonneg hbI)] at h8
  exact h7.ne h8

/-- **The lifted tip.** -/
theorem lift_eq (P : Piece I e C σ) (hθ : θ I.driver = e.w I.time) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    N23_1.radialCoverTip (e.inward I.time).W (σ s).toNNReal = Θ (value (C.run s)) := by
  have hm := hI.2.2.2.1
  have hA := N28_1Fin.inward_allGen he I.time
  set f : ℝ → ℂ := fun s => N23_1.radialCoverTip (e.inward I.time).W (σ s).toNNReal - Θ (value (C.run s)) with hf
  have hfc : ContinuousOn f (Icc 0 1) := ((N23_1Fin.continuous_coverTip hA).comp_continuousOn (continuous_real_toNNReal.comp_continuousOn P.cont)).sub
    (S.cont.comp (P.cont_c hm) fun s hs => (P.mem hm hs).1)
  have hn : ∀ u ∈ Icc (0 : ℝ) 1, ∃ n : ℤ, f u = ((n * (2 * π) : ℝ) : ℂ) := fun u hu => by
    have h1 : Complex.exp (Complex.I * N23_1.radialCoverTip (e.inward I.time).W (σ u).toNNReal) = Complex.exp (Complex.I * Θ (value (C.run u))) :=
      (N23_1.radialCoverTip_exp hA.cont (hA.gen0 _)).trans (P.tip_all hI he hst S hu)
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
    refine ⟨n, mul_left_cancel₀ Complex.I_ne_zero ?_⟩
    rw [hf, mul_sub, hn]; push_cast; ring
  have h0 : f 0 = 0 := by
    show N23_1.radialCoverTip _ (σ 0).toNNReal - Θ (value (C.run 0)) = 0
    rw [P.zero, Real.toNNReal_zero, N23_1.radialCoverTip_zero hA.cont (hA.gen0 _), P.c0, S.edge, hθ, N28_1Fin.inward_W0, sub_self]
  have h1 := N79_Arms.const_turns (f := fun s => (f s).re) isPreconnected_Icc (Complex.continuous_re.comp_continuousOn hfc)
    (fun u hu => by obtain ⟨n, hn⟩ := hn u hu; exact ⟨n, by rw [hn, Complex.ofReal_re]⟩) hs (b := 0) ⟨le_rfl, zero_le_one⟩
  obtain ⟨n, hn'⟩ := hn s hs
  simp only [h0, Complex.zero_re] at h1
  rw [hn', Complex.ofReal_re] at h1
  rw [h1, Complex.ofReal_zero] at hn'
  exact sub_eq_zero.1 hn'

end Piece

end IGBlueprint.Lib.N80_3Fin.Grw
