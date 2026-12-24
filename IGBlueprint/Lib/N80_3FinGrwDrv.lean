import IGBlueprint.Lib.N80_3FinGrwPce
import IGBlueprint.Lib.N80_3FinGrwRay
import IGBlueprint.Lib.N78_CurveArcs

/-!
# Node 80.3, `GrowStep`: the driver of the ray is the driver of the given path

`cut_or`: of the lift `P` up to a time and a piece `C` of the line, one is an initial part of the other (as sets with their order).
`driver`: the driver of the ray after the stub is `r.W`, up to the end of the piece.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real Classical NNReal

namespace IGBlueprint.Lib.N80_3Fin.Grw

open IGBlueprint IGBlueprint.Lib
open Clk Edg Col

variable {I : AnnularCut} {e : PlaneRay} {Θ : ℂ → ℂ} {θ : ℝ → ℝ} {C : Curve} {σ : ℝ → ℝ} {r : Radial} {P : ℝ≥0 → ℂ}

/-- The lift up to the time `v`, as a curve. -/
def liftCurve (P : ℝ≥0 → ℂ) (v : ℝ≥0) : Curve := Curve.ofFun fun s => pt (P (s.toNNReal*v))

/-- Initial images of a nested pair. -/
theorem run_nest {Q B : Curve} (h : Q.Prefix B) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : ∃ s ∈ Icc (0 : ℝ) 1, Q.run '' Icc 0 u = B.run '' Icc 0 s := by
  obtain ⟨a, ha, rfl⟩ := h
  refine ⟨a * u, unitInterval.mul_mem ha hu, ?_⟩
  rw [← N60_4Fin.part_tr _ le_rfl hu.1 hu.2, N1_1.part_part B ha hu, N60_4Fin.part_tr _ le_rfl (unitInterval.mul_mem ha hu).1 (unitInterval.mul_mem ha hu).2]

theorem lift_images (hP : LiftsTip I e r P) {v : ℝ≥0} (hv0 : 0 < v) (hv : v ≤ 1) :
    ∃ τ : ℝ → ℝ, (∀ t ∈ Icc (0 : ℝ) 1, ∃ u ∈ Icc (0 : ℝ) 1, τ u = t) ∧ (∀ u ∈ Icc (0 : ℝ) 1, τ u ∈ Icc (0 : ℝ) 1) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, (liftCurve P v).run '' Icc 0 (τ u) = (fun x => pt (P x)) '' Icc 0 (u.toNNReal * v) := by
  set F : ℝ → Sph := fun s => pt (P (s.toNNReal*v)) with hF
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, s.toNNReal * v ∈ Icc (0 : ℝ≥0) 1 := fun s hs =>
    ⟨bot_le, mul_le_one' (Real.toNNReal_le_one.2 hs.2) hv⟩
  have hA : N78_Arc.Arc F := ⟨OnePoint.continuous_coe.comp_continuousOn (hP.1.comp (by fun_prop) hmem), fun a ha b hb h => by
    have h1 := hP.2.1 (hmem a ha) (hmem b hb) (OnePoint.coe_injective h)
    have h2 := mul_right_cancel₀ hv0.ne' h1
    exact (Real.toNNReal_eq_toNNReal_iff ha.1 hb.1).1 h2⟩
  obtain ⟨τ, hτ⟩ := hA.clock
  refine ⟨τ, fun t ht => hτ.surj ht, fun u hu => hτ.mem hu, fun u hu => ?_⟩
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨u', hu', rfl⟩ := hτ.surj ⟨ht.1, ht.2.trans (hτ.mem hu).2⟩
    have h1 : u' ≤ u := (hτ.mono.le_iff_le hu' hu).1 ht.2
    exact ⟨u'.toNNReal * v, ⟨bot_le, mul_le_mul_left (Real.toNNReal_le_toNNReal h1) v⟩, (hτ.run u' hu').symm⟩
  · rintro ⟨x, hx, rfl⟩
    have h1 : (x : ℝ) ≤ u * v := by
      have := NNReal.coe_le_coe.2 hx.2
      rwa [NNReal.coe_mul, Real.coe_toNNReal _ hu.1] at this
    have hv0' : (0 : ℝ) < v := hv0
    have h2 : (x : ℝ) / v ≤ u := (div_le_iff₀ hv0').2 h1
    have h3 : (x : ℝ) / v ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg x.2 hv0'.le, h2.trans hu.2⟩
    refine ⟨τ (x / v), ⟨(hτ.mem h3).1, hτ.mono.monotoneOn h3 hu h2⟩, ?_⟩
    show (Curve.ofFun F).run _ = _
    rw [hτ.run _ h3, hF]
    have h4 : ((x : ℝ) / v).toNNReal * v = x := by
      apply NNReal.coe_injective
      rw [NNReal.coe_mul, Real.coe_toNNReal _ h3.1, div_mul_cancel₀ _ hv0'.ne']
    simp only [h4]

/-- **The lift and the piece are nested.** -/
theorem cut_or (hP : LiftsTip I e r P) {v : ℝ≥0} (hv0 : 0 < v) (hv : v ≤ 1) (hn : C.Prefix (liftCurve P v) ∨ (liftCurve P v).Prefix C) :
    (∃ w ≤ v, C.run '' Icc 0 1 = (fun x => pt (P x)) '' Icc 0 w) ∨
      ∀ w ≤ v, ∃ s ∈ Icc (0 : ℝ) 1, (fun x => pt (P x)) '' Icc 0 w = C.run '' Icc 0 s := by
  obtain ⟨τ, h1, h2, h3⟩ := lift_images hP hv0 hv
  rcases hn with h | h
  · left
    obtain ⟨s, hs, hs'⟩ := run_nest h ⟨zero_le_one, le_rfl⟩
    obtain ⟨u, hu, rfl⟩ := h1 s hs
    exact ⟨_, mul_le_of_le_one_left' (Real.toNNReal_le_one.2 hu.2), hs'.trans (h3 u hu)⟩
  · right
    intro w hw
    have hv0' : (0 : ℝ) < v := hv0
    have hu : (w : ℝ) / v ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg w.2 hv0'.le, (div_le_one hv0').2 hw⟩
    obtain ⟨s, hs, hs'⟩ := run_nest h (h2 _ hu)
    refine ⟨s, hs, ?_⟩
    rw [← hs', h3 _ hu]
    congr 2
    apply NNReal.coe_injective
    rw [NNReal.coe_mul, Real.coe_toNNReal _ hu.1, div_mul_cancel₀ _ hv0'.ne']

section
variable (hI : I.marked) (he : e.generated) (hst : I.stub = e.prefixTo I.time) (S : StripC I e Θ θ)
include hI he hst S

/-- The hull of the given path and the hull of the ray over one part of the line. -/
theorem same_hulls (hW : Continuous r.W) (hg : ∀ u ≤ 1, diskGenerated r.W u) (hP : LiftsTip I e r P) (hC : Piece I e C σ)
    {w : ℝ≥0} (hw : w ≤ 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (h : (fun x => pt (P x)) '' Icc 0 w = C.run '' Icc 0 s) :
    w = (σ s).toNNReal ∧ EqOn (radialInv r.W w) (radialInv (e.inward I.time).W w) D := by
  have hm := hI.2.2.2.1
  have hA := N28_1Fin.inward_allGen he I.time
  have hsame : ∀ u ≤ (1 : ℝ≥0), Same I e (radialTip r.W u) (P u) := fun u hu =>
    ⟨tip_closure hW (hg u hu), (hP.2.2.2.1 u hu).1, (hP.2.2.2.1 u hu).2.symm⟩
  have h1 : radialTip r.W '' Icc 0 w ∩ D = radialTip (e.inward I.time).W '' Icc 0 (σ s).toNNReal ∩ D := by
    rw [hC.tips_eq hI he hst S hs, same_sets hI he hst S (T := radialTip r.W) (c := P) (A := Icc 0 w) (B := Icc 0 w)
      (fun a ha => ⟨a, ha, hsame a (ha.2.trans hw)⟩) fun a ha => ⟨a, ha, hsame a (ha.2.trans hw)⟩]
    congr 1
    have h2 := congrArg (fun A => (fun x => E Θ (value x)) '' A) h
    simp only [image_image] at h2
    exact h2
  obtain ⟨h2, h3⟩ := N24_2.clock hW hA.cont (hg w hw) (hA.gen0 _) (dom_eq (hg w hw) (hA.gen0 _) h1)
  exact ⟨h2, by rw [← h2] at h3; exact h3⟩

/-- **The driver.** -/
theorem driver (hW : Continuous r.W) (h0 : r.W 0 = e.w I.time) (hg : ∀ u ≤ 1, diskGenerated r.W u) (hP : LiftsTip I e r P)
    (hC : Piece I e C σ) (hn : ∀ v ∈ Ioc (0 : ℝ≥0) 1, 0 < (P v).re → C.Prefix (liftCurve P v) ∨ (liftCurve P v).Prefix C)
    (h1 : σ 1 ≤ 1) {v : ℝ≥0} (hv : (v : ℝ) ≤ σ 1) : (e.inward I.time).W v = r.W v := by
  have hA := N28_1Fin.inward_allGen he I.time
  have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hpos : 0 < σ 1 := by
    have := hC.strict hI he hst S ⟨le_rfl, zero_le_one⟩ h01 zero_lt_one
    rwa [hC.zero] at this
  set t := (σ 1).toNNReal with ht
  have htc : (t : ℝ) = σ 1 := Real.coe_toNNReal _ hpos.le
  have ht1 : t ≤ 1 := Real.toNNReal_le_one.2 h1
  have ht0 : 0 < t := Real.toNNReal_pos.2 hpos
  -- equal maps before the end
  have key : ∀ w < t, EqOn (radialInv r.W w) (radialInv (e.inward I.time).W w) D := by
    intro w hw
    obtain ⟨v', hv', hv're⟩ := hP.2.2.2.2 w t hw ht1
    have hv'0 : 0 < v' := bot_le.trans_lt hv'.1
    have hv'1 : v' ≤ 1 := hv'.2.le.trans ht1
    rcases cut_or hP hv'0 hv'1 (hn v' ⟨hv'0, hv'1⟩ hv're) with ⟨w', hw', h⟩ | h
    · have h2 := (same_hulls hI he hst S hW hg hP hC (hw'.trans hv'1) h01 h.symm).1
      exact absurd (hw'.trans_lt hv'.2) (by rw [h2]; exact lt_irrefl _)
    · obtain ⟨s, hs, h⟩ := h w hv'.1.le
      exact (same_hulls hI he hst S hW hg hP hC (hw.le.trans ht1) hs h).2
  have hlt : ∀ w < t, r.W w = (e.inward I.time).W w := by
    intro w hw
    obtain ⟨T, hT1, hT2⟩ := exists_between hw
    exact N24_2Fin.driver_eq hW hA.cont (bot_le.trans_lt hT1) (fun u hu => hg u (hu.trans (hT2.le.trans ht1))) (fun u _ => hA.gen0 u)
      (fun u hu => key u (hu.trans_lt hT2)) (h0.trans (N28_1Fin.inward_W0 e I.time).symm) hT1.le
  have hvt : v ≤ t := by rw [← NNReal.coe_le_coe, htc]; exact hv
  rcases hvt.lt_or_eq with h | h
  · exact (hlt v h).symm
  · rw [h]
    have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht0⟩
    refine (tendsto_nhds_unique (l := 𝓝[<] t) (((hW.tendsto t).mono_left nhdsWithin_le_nhds).congr' ?_) ((hA.cont.tendsto t).mono_left nhdsWithin_le_nhds)).symm
    exact eventually_nhdsWithin_of_forall fun w hw => hlt w hw

end

end IGBlueprint.Lib.N80_3Fin.Grw
