import IGBlueprint.Lib.N43_1FinRep
import IGBlueprint.Lib.N43_3FinSliCrv
import IGBlueprint.Lib.N62_4CorSame
import IGBlueprint.Lib.N60_4FinCvr
import IGBlueprint.Lib.N28_2FinCo

/-!
# Node 48.2: parts of curves and maps

`raw_part`: a part of a curve is an arc of each of its parametrizations. `prefix_part`: a part of a prefix is a part. `line_part`: the parts of
the image of a piece of the real line. `arc_time`: an arc after a change of time. `part_of_map`: an arc of a mapped curve is the image of a part.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function
open scoped Real

namespace IGBlueprint.Lib.N48_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.CurveMeas IGBlueprint.Lib.StrongMarkov
open IGBlueprint.Lib.N28_2Fin (arc)
open IGBlueprint.Lib.N43_1Fin (Trk ex)

local notation "I" => unitInterval

theorem ofRaw_partOf (p : RawCurve) (s t : ℝ) : Curve.ofRaw (partOf p s t) = Curve.ofFun fun u => ex p (s + (t - s) * u) := by
  symm; exact N17_2Chart.ofFun_eq fun u => rfl

/-- A part of a curve, in a given parametrization. -/
theorem raw_part {p : RawCurve} (hL : 0 < Curve.clock p 1) {P Q : ℝ} (hP : P ∈ I) (hQ : Q ∈ I) (hPQ : P < Q) :
    ∃ s ∈ I, ∃ t ∈ I, s < t ∧ phr p s = P ∧ phr p t = Q ∧ (Curve.ofRaw p).part P Q = Curve.ofFun fun u => ex p (s + (t - s) * u) := by
  have h0 := phr_zero hL
  have h1 := phr_one hL
  obtain ⟨s, hs, hs'⟩ := N43_1Fin.exists_phr hL (zero_le_one' ℝ) (y := P) (by rw [h0, h1]; exact hP)
  obtain ⟨t, ht, ht'⟩ := N43_1Fin.exists_phr hL (zero_le_one' ℝ) (y := Q) (by rw [h0, h1]; exact hQ)
  have hst : s < t := by
    by_contra hn
    exact absurd (monotone_phr p (not_lt.1 hn)) (by rw [hs', ht']; exact not_le.2 hPQ)
  exact ⟨s, hs, t, ht, hst, hs', ht', by rw [← hs', ← ht', part_ofRaw hL hs ht hst.le]; rfl⟩

/-- A part of a prefix is a part. -/
theorem prefix_part {a b : Curve} (h : a.Prefix b) : ∃ T ∈ I, ∀ s ∈ I, ∀ t ∈ I, a.part s t = b.part (T * s) (T * t) := by
  obtain ⟨T, hT, rfl⟩ := h
  refine ⟨T, hT, fun s hs t ht => N1_2.ofFun_congr fun u hu => ?_⟩
  have hv : s + (t - s) * u ∈ I := ⟨by nlinarith [hs.1, ht.1, hu.1, hu.2], by nlinarith [hs.2, ht.2, hu.1, hu.2]⟩
  rw [N1_1.part_run b hT hv]
  congr 1; ring

/-- A change of time. -/
theorem arc_time {e : ℝ → ℂ} {κ : ℝ → ℝ} {x₁ x₂ : ℝ} (he : Continuous e) (hc : ContinuousOn κ (uIcc x₁ x₂)) (h12 : κ x₁ < κ x₂)
    (hm : ∀ u ∈ I, ∀ v ∈ I, u ≤ v → κ (x₁ + (x₂ - x₁) * u) ≤ κ (x₁ + (x₂ - x₁) * v)) :
    arc (e ∘ κ) x₁ x₂ = arc e (κ x₁) (κ x₂) := by
  set d := κ x₂ - κ x₁ with hd
  have hd0 : 0 < d := sub_pos.2 h12
  set φ : ℝ → ℝ := fun u => (κ (x₁ + (x₂ - x₁) * u) - κ x₁) / d with hφ
  have e0 : φ 0 = 0 := by simp only [hφ, mul_zero, add_zero, sub_self, zero_div]
  have e1 : φ 1 = 1 := by simp only [hφ, mul_one, add_sub_cancel]; exact div_self hd0.ne'
  have hmem : ∀ u ∈ I, x₁ + (x₂ - x₁) * u ∈ uIcc x₁ x₂ := fun u hu => by
    rcases le_total x₁ x₂ with h | h
    · rw [uIcc_of_le h]; exact ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
    · rw [uIcc_of_ge h]; exact ⟨by nlinarith [hu.2], by nlinarith [hu.1]⟩
  have hφm : MonotoneOn φ I := fun u hu v hv huv => div_le_div_of_nonneg_right (sub_le_sub_right (hm u hu v hv huv) _) hd0.le
  have hφc : ContinuousOn φ I := by
    refine ContinuousOn.div_const (ContinuousOn.sub (hc.comp (Continuous.continuousOn (by fun_prop)) hmem) continuousOn_const) _
  have hmap : ∀ u ∈ I, φ u ∈ I := fun u hu =>
    ⟨by rw [← e0]; exact hφm ⟨le_rfl, zero_le_one⟩ hu hu.1, by rw [← e1]; exact hφm hu ⟨zero_le_one, le_rfl⟩ hu.2⟩
  have hF : ContinuousOn (fun r : ℝ => pt (e (κ x₁ + (κ x₂ - κ x₁) * r))) I := by
    refine Continuous.continuousOn (OnePoint.continuous_coe.comp (he.comp ?_))
    fun_prop
  have h1 := ofFun_comp' hF hmap hφc hφm e0 e1
  show Curve.ofFun _ = Curve.ofFun _
  rw [← h1]
  refine N1_2.ofFun_congr fun u _ => ?_
  show pt (e (κ (x₁ + (x₂ - x₁) * u))) = pt (e (κ x₁ + d * φ u))
  simp only [hφ]
  rw [mul_div_cancel₀ _ hd0.ne', add_sub_cancel]

/-- The image of an arc. -/
theorem arc_map {A : ℝ → ℂ} {x₁ x₂ : ℝ} (hA : Continuous A) {f : SphereMap} (hf : ContinuousOn f (arc A x₁ x₂).trace) {B : ℝ → ℂ}
    (h : ∀ x ∈ uIcc x₁ x₂, f (pt (A x)) = pt (B x)) : (arc A x₁ x₂).map f = arc B x₁ x₂ := by
  have hmem : ∀ u ∈ I, x₁ + (x₂ - x₁) * u ∈ uIcc x₁ x₂ := fun u hu => by
    rcases le_total x₁ x₂ with h | h
    · rw [uIcc_of_le h]; exact ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
    · rw [uIcc_of_ge h]; exact ⟨by nlinarith [hu.2], by nlinarith [hu.1]⟩
  let R : RawCurve := ⟨fun u => pt (A (x₁ + (x₂ - x₁) * u)), OnePoint.continuous_coe.comp (hA.comp (by fun_prop))⟩
  have hR : arc A x₁ x₂ = Curve.ofRaw R := N17_2Chart.ofFun_eq fun _ => rfl
  have hin : ∀ u, R u ∈ (arc A x₁ x₂).trace := fun u => by rw [hR, N19_2.trace_ofRaw]; exact mem_range_self u
  rw [hR] at hf hin ⊢
  rw [N17_2Chart.map_ofRaw (N37_3.isCompact_trace _) hin hf]
  symm
  exact N17_2Chart.ofFun_eq fun u => h _ (hmem u u.2)

theorem uIcc_img (x₁ x₂ : ℝ) : uIcc x₁ x₂ = (fun u : ℝ => x₁ + (x₂ - x₁) * u) '' I := by
  ext y
  constructor
  · intro hy
    rcases eq_or_ne x₁ x₂ with h | h
    · subst h; rw [uIcc_self] at hy; exact ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [mem_singleton_iff.1 hy]; ring⟩
    · have h0 : x₂ - x₁ ≠ 0 := sub_ne_zero.2 h.symm
      refine ⟨(y - x₁) / (x₂ - x₁), ?_, by show x₁ + (x₂ - x₁) * ((y - x₁) / (x₂ - x₁)) = y; rw [mul_div_cancel₀ _ h0]; ring⟩
      rcases h.lt_or_gt with h1 | h1
      · rw [uIcc_of_le h1.le] at hy
        exact ⟨div_nonneg (by linarith [hy.1]) (by linarith), (div_le_one (by linarith)).2 (by linarith [hy.2])⟩
      · rw [uIcc_of_ge h1.le] at hy
        exact ⟨div_nonneg_of_nonpos (by linarith [hy.2]) (by linarith), (div_le_one_of_neg (by linarith)).2 (by linarith [hy.1])⟩
  · rintro ⟨u, hu, rfl⟩
    rcases le_total x₁ x₂ with h | h
    · rw [uIcc_of_le h]; exact ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
    · rw [uIcc_of_ge h]; exact ⟨by nlinarith [hu.2], by nlinarith [hu.1]⟩

theorem trace_arc' {A : ℝ → ℂ} {x₁ x₂ : ℝ} (hA : Continuous A) : (arc A x₁ x₂).trace = (fun x => pt (A x)) '' uIcc x₁ x₂ := by
  let R : RawCurve := ⟨fun u => pt (A (x₁ + (x₂ - x₁) * u)), OnePoint.continuous_coe.comp (hA.comp (by fun_prop))⟩
  have hR : arc A x₁ x₂ = Curve.ofRaw R := N17_2Chart.ofFun_eq fun _ => rfl
  rw [hR, N19_2.trace_ofRaw]
  rw [uIcc_img, image_image]
  ext y
  constructor
  · rintro ⟨u, rfl⟩; exact ⟨u, u.2, rfl⟩
  · rintro ⟨u, hu, rfl⟩; exact ⟨⟨u, hu⟩, rfl⟩

/-- **The parts of the image of a piece of the real line.** -/
theorem line_part {f : SphereMap} (hf : ContinuousOn f (closure half)) {A : ℝ → ℂ} (h : ∀ x : ℝ, f (realPt x) = pt (A x)) {x y : ℝ}
    (hn : ∃ v ∈ uIcc x y, A v ≠ A x) {p q : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hq : q ∈ Ioo p 1) :
    ∃ s t : ℝ, 0 < s ∧ s < t ∧ t < 1 ∧ ((linePiece x y).map f).part p q = arc A (x + (y - x) * s) (x + (y - x) * t) := by
  obtain ⟨l, hl, hlu⟩ := N43_3Fin.line_eq x y
  have hin : ∀ u, l u ∈ closure half := fun u => by rw [hlu]; exact N4_5.pt_mem_closure_half (by simp)
  have h1 := N17_2Chart.map_ofRaw (p := l) isClosed_closure.isCompact hin hf
  set R : RawCurve := N17_2Chart.comp f l hf hin with hR
  have hRu : ∀ u : I, R u = pt (A (x + (y - x) * u)) := fun u => by
    show f (l u) = _
    rw [hlu, h]; congr 3; ring
  have hL : 0 < Curve.clock R 1 := by
    obtain ⟨v, hv, hne⟩ := hn
    rw [uIcc_img] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    refine N43_1Fin.clock_pos_of_ne (p := R) (x := u) (y := 0) fun e => hne ?_
    have e1 : R ⟨u, hu⟩ = R ⟨0, le_rfl, zero_le_one⟩ := by
      have h3 : R (projIcc 0 1 zero_le_one u) = R (projIcc 0 1 zero_le_one 0) := e
      rwa [projIcc_of_mem zero_le_one hu, projIcc_of_mem zero_le_one ⟨le_rfl, zero_le_one⟩] at h3
    rw [hRu, hRu] at e1
    have e2 := OnePoint.coe_injective e1
    rwa [show x + (y - x) * ((⟨0, le_rfl, zero_le_one⟩ : I) : ℝ) = x by show x + (y - x) * 0 = x; ring] at e2
  have hpI : p ∈ I := ⟨hp.1.le, hp.2.le⟩
  have hqI : q ∈ I := ⟨(hp.1.trans hq.1).le, hq.2.le⟩
  obtain ⟨s, hs, t, ht, hst, hs', ht', e⟩ := raw_part hL hpI hqI hq.1
  refine ⟨s, t, hs.1.lt_of_ne fun h0 => ?_, hst, ht.2.lt_of_ne fun h0 => ?_, ?_⟩
  · rw [← h0, phr_zero hL] at hs'; exact hp.1.ne hs'
  · rw [h0, phr_one hL] at ht'; exact hq.2.ne ht'.symm
  · rw [hl, h1, e]
    refine N1_2.ofFun_congr fun u hu => ?_
    have hv : s + (t - s) * u ∈ I := ⟨by nlinarith [hs.1, ht.1, hu.1, hu.2], by nlinarith [hs.2, ht.2, hu.1, hu.2]⟩
    show R (projIcc 0 1 zero_le_one (s + (t - s) * u)) = _
    rw [projIcc_of_mem zero_le_one hv, hRu]
    show pt (A (x + (y - x) * (s + (t - s) * u))) = pt (A (x + (y - x) * s + (x + (y - x) * t - (x + (y - x) * s)) * u))
    congr 2; ring

/-- A continuous map with a continuous inverse is injective on curves. -/
theorem map_cancel {X Y : Curve} {f g : SphereMap} {S : Set Sph} (hX : X.trace ⊆ S) (hY : Y.trace ⊆ S) (hf : ContinuousOn f S)
    (hg : ContinuousOn g (f '' S)) (hgf : ∀ x ∈ S, g (f x) = x) (h : X.map f = Y.map f) : X = Y := by
  have key : ∀ Z : Curve, Z.trace ⊆ S → (Z.map f).map g = Z := fun Z hZ => by
    rw [N60_4Fin.map_comp (hf.mono hZ) (hg.mono (image_mono hZ))]
    exact N60_4Fin.map_self fun x hx => hgf x (hZ hx)
  rw [← key X hX, ← key Y hY, h]

/-- **An arc of the image of a prefix is the image of a part.** -/
theorem part_of_map {β : ℝ → ℂ} {z : ℂ} {T σ₁ σ₂ : ℝ} (h : Trk β z T) (h12 : σ₁ < σ₂) (h2 : σ₂ ≤ T) (hne : β σ₁ ≠ β σ₂) {c b Y : Curve} {f g : SphereMap}
    {S : Set Sph} (hc : c.trace ⊆ S) (hY : Y.trace ⊆ S) (hf : ContinuousOn f S) (hg : ContinuousOn g (f '' S)) (hgf : ∀ x ∈ S, g (f x) = x)
    (hcf : c.map f = h.crv) (hYf : Y.map f = arc β σ₁ σ₂) (hb : c.Prefix b) :
    ∃ r ∈ Ico (0 : ℝ) 1, ∃ t ∈ Ioc r 1, b.part r t = Y := by
  have hLr : 0 < Curve.clock h.raw 1 := N43_1Fin.clock_pos_of_ne (x := Trk.ti T σ₁) (y := Trk.ti T σ₂) fun e => by
    rw [h.at_ti (h12.le.trans h2), h.at_ti h2] at e
    exact hne (OnePoint.coe_injective e)
  have mI₁ := Trk.ti_mem (h12.le.trans h2)
  have mI₂ := Trk.ti_mem h2
  have hti : Trk.ti T σ₁ < Trk.ti T σ₂ := Trk.ti_lt h12
  have e1 : h.crv.part (phr h.raw (Trk.ti T σ₁)) (phr h.raw (Trk.ti T σ₂)) = arc β σ₁ σ₂ := by
    rw [← h.ofRaw_arc h12 h2, ofRaw_partOf]
    exact part_ofRaw hLr mI₁ mI₂ hti.le
  set P := phr h.raw (Trk.ti T σ₁) with hP
  set Q := phr h.raw (Trk.ti T σ₂) with hQ
  have hPQ : P < Q := by
    refine lt_of_le_of_ne (monotone_phr _ hti.le) fun e => hne ?_
    have h3 := run_phr hLr (Trk.ti T σ₁)
    have h4 := run_phr hLr (Trk.ti T σ₂)
    rw [← hP, e, h4] at h3
    have h5 : ex h.raw (Trk.ti T σ₂) = ex h.raw (Trk.ti T σ₁) := h3
    rw [h.at_ti (h12.le.trans h2), h.at_ti h2] at h5
    exact (OnePoint.coe_injective h5).symm
  -- the curve `c`
  have hcr : ∀ u, c.rep u ∈ c.trace := fun u => N17_2Chart.rep_mem_trace c u
  have hcm : c.map f = Curve.ofRaw (N17_2Chart.comp f c.rep (hf.mono hc) hcr) :=
    N17_2Chart.map_eq (N37_3.isCompact_trace c) Subset.rfl (hf.mono hc)
  set R : RawCurve := N17_2Chart.comp f c.rep (hf.mono hc) hcr with hR
  have hLR : 0 < Curve.clock R 1 := by
    refine N4_6Lifted.clock_pos_of_nonsingleton fun hs => hne ?_
    rw [← hcm, hcf, Trk.trace_crv] at hs
    exact OnePoint.coe_injective (hs ⟨_, Or.inr ⟨σ₁, h12.le.trans h2, rfl⟩, rfl⟩ ⟨_, Or.inr ⟨σ₂, h2, rfl⟩, rfl⟩)
  obtain ⟨s, hs, t, ht, hst, -, -, e⟩ := raw_part hLR (phr_mem _ _) (phr_mem _ _) hPQ
  have hsub : ∀ u ∈ I, s + (t - s) * u ∈ I := fun u hu => ⟨by nlinarith [hs.1, ht.1, hu.1, hu.2], by nlinarith [hs.2, ht.2, hu.1, hu.2]⟩
  have h6 : (c.part s t).trace ⊆ c.trace := N30_1Subparts.trace_part_subset hs.1 hst.le ht.2
  have h7 : (c.part s t).map f = Y.map f := by
    rw [hYf, ← e1, ← hcf, hcm, e, part_eq_partOf]
    have hin : ∀ u, partOf c.rep s t u ∈ c.trace := fun u => hcr _
    rw [N17_2Chart.map_ofRaw (N37_3.isCompact_trace c) hin (hf.mono hc)]
    symm
    exact N17_2Chart.ofFun_eq fun u => rfl
  have h8 := map_cancel (h6.trans hc) hY hf hg hgf h7
  obtain ⟨T', hT', h9⟩ := prefix_part hb
  rw [h9 s hs t ht] at h8
  have hT0 : 0 < T' := hT'.1.lt_of_ne fun h0 => hPQ.ne (by
    exfalso
    rw [← h0, zero_mul, zero_mul] at h8
    have h10 : (arc β σ₁ σ₂).trace.Subsingleton := by
      rw [← hYf, ← h8]
      have h11 : b.part 0 0 = Curve.ofFun fun _ => b.run 0 := N1_2.ofFun_congr fun u _ => by simp
      have h12 : (b.part 0 0).trace ⊆ {b.run 0} := by
        rw [h11, N17_2Chart.ofFun_eq (p := ContinuousMap.const _ (b.run 0)) fun _ => rfl, N19_2.trace_ofRaw]
        rintro _ ⟨u, rfl⟩; rfl
      have h13 : ((b.part 0 0).map f).trace ⊆ {f (b.run 0)} := by
        have h14 : (b.part 0 0).trace ⊆ S := by rw [h8]; exact hY
        rw [N17_2Chart.map_eq (N37_3.isCompact_trace _) Subset.rfl (hf.mono h14), N19_2.trace_ofRaw]
        rintro _ ⟨u, rfl⟩
        exact congrArg f (h12 (N17_2Chart.rep_mem_trace _ u))
      exact subsingleton_singleton.anti h13
    have h15 : ContinuousOn β (Icc σ₁ σ₂) := h.cont.mono fun x hx => hx.2.trans h2
    rw [N43_1Fin.trace_arc h12.le h15] at h10
    exact hne (OnePoint.coe_injective (h10 ⟨_, ⟨σ₁, left_mem_Icc.2 h12.le, rfl⟩, rfl⟩ ⟨_, ⟨σ₂, right_mem_Icc.2 h12.le, rfl⟩, rfl⟩)))
  have hlt : T' * s < T' * t := mul_lt_mul_of_pos_left hst hT0
  have hle : T' * t ≤ 1 := by nlinarith [hT'.1, hT'.2, ht.1, ht.2]
  exact ⟨T' * s, ⟨mul_nonneg hT'.1 hs.1, hlt.trans_le hle⟩, T' * t, ⟨hlt, hle⟩, h8⟩

end IGBlueprint.Lib.N48_2Fin
