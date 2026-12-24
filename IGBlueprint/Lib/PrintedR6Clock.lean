import IGBlueprint.GateLines
import IGBlueprint.Meetings
import IGBlueprint.Lib.N1_2Mark
import IGBlueprint.Lib.N5_2FinU
import IGBlueprint.Lib.CurvePartClock
import IGBlueprint.Lib.N22_1CurveParts
import IGBlueprint.Lib.N11_3FinStp

/-!
# Two lines from the real axis: the clock of a completed line

The passage of a completed line reads the constant speed representative of the curve, not the
clock of the flow line. Here the two clocks are compared: there is a continuous nondecreasing map
`σ` from flow times to passage times with `pos (σ t) = η (min ζ t)`, onto `[0, 1)`. Local arcs
of the passage come from flow times strictly before `ζ`, and a piece of the passage is the
corresponding piece of the flow line as a curve.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.PrintedR6

open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.N4_3Rep
open IGBlueprint.Lib.N5_2 (Regular ctFun completedTrace_eq continuousOn_ctFun)

local notation "I" => unitInterval

/-- The flow time `t` stopped at `ζ`. -/
def clip (ζ : ℝ≥0∞) (t : ℝ≥0) : ℝ≥0 := (min ζ (t : ℝ≥0∞)).toNNReal

theorem coe_clip (ζ : ℝ≥0∞) (t : ℝ≥0) : (clip ζ t : ℝ≥0∞) = min ζ t :=
  ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _))

theorem clip_of_le {ζ : ℝ≥0∞} {t : ℝ≥0} (h : (t : ℝ≥0∞) ≤ ζ) : clip ζ t = t := by
  rw [← ENNReal.coe_inj, coe_clip, min_eq_right h]

theorem monotone_clip (ζ : ℝ≥0∞) : Monotone (clip ζ) := fun a b hab => by
  rw [← ENNReal.coe_le_coe, coe_clip, coe_clip]
  exact min_le_min_left _ (ENNReal.coe_le_coe.2 hab)

theorem clip_le (ζ : ℝ≥0∞) (t : ℝ≥0) : clip ζ t ≤ t := by
  rw [← ENNReal.coe_le_coe, coe_clip]; exact min_le_right _ _

theorem clip_le_life (ζ : ℝ≥0∞) (t : ℝ≥0) : (clip ζ t : ℝ≥0∞) ≤ ζ := by
  rw [coe_clip]; exact min_le_left _ _

theorem continuous_clip (ζ : ℝ≥0∞) : Continuous (clip ζ) := by
  rcases eq_or_ne ζ ⊤ with rfl | hζ
  · have : clip ⊤ = id := funext fun t => clip_of_le le_top
    rw [this]; exact continuous_id
  · lift ζ to ℝ≥0 using hζ
    have : clip (ζ : ℝ≥0∞) = fun t => min ζ t := funext fun t => by
      rw [← ENNReal.coe_inj, coe_clip, ENNReal.coe_min]
    rw [this]; exact continuous_const.min continuous_id

/-- A passage read against a flow line: the two clocks. -/
structure Clocked (a : Passage) (η : ℝ≥0 → ℂ) (ζ : ℝ≥0∞) where
  σ : ℝ≥0 → ℝ
  cont : Continuous σ
  mono : Monotone σ
  zero : σ 0 = 0
  surj : ∀ s : ℝ, 0 ≤ s → s < 1 → ∃ t, σ t = s
  pos : ∀ t, a.pos (σ t) = η (clip ζ t)
  posc : ContinuousOn (fun s => pt (a.pos s)) (Ico 0 1)
  I_eq : a.I = Ioo 0 1

/-- The passage of a completed line is constant, or it carries a clock. -/
theorem clocked_or_const (k θ : ℝ) {η : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} (hr : Regular η ζ) :
    (∀ x y : ℝ, (boundaryPassage k θ (completedTrace η ζ)).pos x =
        (boundaryPassage k θ (completedTrace η ζ)).pos y) ∨
      Nonempty (Clocked (boundaryPassage k θ (completedTrace η ζ)) η ζ) := by
  have hF := continuousOn_ctFun hr
  have hpos : ∀ x, (boundaryPassage k θ (completedTrace η ζ)).pos x
      = value ((completedTrace η ζ).run x) := fun _ => rfl
  rcases (clock_nonneg (N5_2.rawOf (ctFun η ζ)) 1).lt_or_eq with hL | hL
  swap
  · left
    have hraw : ∀ u : I, N5_2.rawOf (ctFun η ζ) u = ctFun η ζ u :=
      Classical.epsilon_spec (p := fun p : RawCurve => ∀ u : I, p u = ctFun η ζ u)
        ⟨⟨fun u => ctFun η ζ u, hF.comp_continuous continuous_subtype_val Subtype.prop⟩,
          fun _ => rfl⟩
    have hconst : ∀ u : I, ctFun η ζ u = ctFun η ζ 0 := by
      intro u
      have h0u : (0 : I) ≤ u := u.2.1
      have h1 : Curve.clock (N5_2.rawOf (ctFun η ζ)) 0
          = Curve.clock (N5_2.rawOf (ctFun η ζ)) u := by
        refine le_antisymm (clock_mono _ h0u) ?_
        rw [clock_zero]
        exact (clock_mono _ (show u ≤ 1 from u.2.2)).trans hL.symm.le
      have h2 := eq_of_clock_eq _ h0u h1
      rw [hraw, hraw] at h2
      exact h2.symm
    have hc : completedTrace η ζ = Curve.ofFun (fun _ => ctFun η ζ 0) := by
      rw [completedTrace_eq]
      exact IGBlueprint.Lib.N1_2.ofFun_congr fun u hu => hconst ⟨u, hu⟩
    have hrun : ∀ t ∈ I, (completedTrace η ζ).run t = ctFun η ζ 0 := by
      intro t ht
      rw [hc]
      exact IGBlueprint.Lib.N5_2Fin.run_const (fun _ => rfl) t ht
    have hall : ∀ x : ℝ, (completedTrace η ζ).run x = ctFun η ζ 0 := by
      intro x
      by_cases hx : x ∈ I
      · exact hrun x hx
      · have h0 := hrun 0 ⟨le_rfl, zero_le_one⟩
        have h1 := hrun 1 ⟨zero_le_one, le_rfl⟩
        have h00 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
        have h11 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
        unfold Curve.run at h0 h1 ⊢
        rw [dite_eq_left h00] at h0
        rw [dite_eq_left h11] at h1
        rw [dite_eq_right hx]
        split_ifs
        · exact h0
        · exact h1
    intro x y
    rw [hpos, hpos, hall, hall]
  · right
    set p := N5_2.rawOf (ctFun η ζ) with hp
    set σ : ℝ≥0 → ℝ := fun t => IGBlueprint.Lib.StrongMarkov.phr p ((t : ℝ) / (1 + t)) with hσ
    have hmem : ∀ t : ℝ≥0, (t : ℝ) / (1 + t) ∈ Ico (0 : ℝ) 1 := fun t => by
      have ht : (0 : ℝ) ≤ t := t.2
      refine ⟨div_nonneg ht (by linarith), ?_⟩
      rw [div_lt_one (by linarith)]; linarith
    have hrunσ : ∀ t, (completedTrace η ζ).run (σ t) = pt (η (clip ζ t)) := by
      intro t
      have hu : (t : ℝ) / (1 + t) ∈ I := ⟨(hmem t).1, (hmem t).2.le⟩
      have h1 := N5_2.run_Phi hF hL ⟨_, hu⟩
      have h2 : σ t = (Phi p ⟨_, hu⟩ : ℝ) := by
        simp only [hσ, IGBlueprint.Lib.StrongMarkov.phr]
        rw [projIcc_of_mem zero_le_one hu]
      rw [completedTrace_eq, h2, hp, h1]
      have ht : (0 : ℝ) ≤ t := t.2
      have h3 : (t : ℝ) / (1 + t) / (1 - t / (1 + t)) = t := by
        have : (1 : ℝ) + t ≠ 0 := by positivity
        field_simp
        ring
      show ctFun η ζ ((t : ℝ) / (1 + t)) = _
      simp only [N5_2.ctFun, ite_eq_left (hmem t).2, h3, Real.toNNReal_coe]
      rfl
    have hcont : Continuous σ :=
      (IGBlueprint.Lib.StrongMarkov.continuous_phr p).comp
        (NNReal.continuous_coe.div (continuous_const.add NNReal.continuous_coe)
          fun t => by positivity)
    have hmono : Monotone σ := fun a b hab => by
      refine IGBlueprint.Lib.StrongMarkov.monotone_phr p ?_
      have ha : (0 : ℝ) ≤ a := a.2
      have hb : (0 : ℝ) ≤ b := b.2
      have h : (a : ℝ) ≤ b := hab
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have hsurj : ∀ s : ℝ, 0 ≤ s → s < 1 → ∃ t, σ t = s := by
      intro s hs0 hs1
      obtain ⟨u, hu⟩ := Phi_surj p hL ⟨s, hs0, hs1.le⟩
      have hu1 : (u : ℝ) < 1 := by
        refine lt_of_le_of_ne u.2.2 fun h => ?_
        have h1 : u = 1 := Subtype.ext h
        rw [h1, Phi_one _ hL] at hu
        have h2 : ((1 : I) : ℝ) = s := congrArg Subtype.val hu
        rw [Set.Icc.coe_one] at h2
        linarith
      have hu0 : (0 : ℝ) ≤ u := u.2.1
      have hq : (0 : ℝ) ≤ u / (1 - u) := div_nonneg hu0 (by linarith)
      refine ⟨(u / (1 - u) : ℝ).toNNReal, ?_⟩
      have h3 : ((u : ℝ) / (1 - u)) / (1 + u / (1 - u)) = u := by
        have : (1 : ℝ) - u ≠ 0 := by linarith
        field_simp
        ring
      simp only [hσ, IGBlueprint.Lib.StrongMarkov.phr, Real.coe_toNNReal _ hq, h3]
      rw [projIcc_of_mem zero_le_one u.2]
      exact congrArg Subtype.val hu
    have hz : σ 0 = 0 := by
      have h := IGBlueprint.Lib.StrongMarkov.phr_zero hL
      simpa [hσ] using h
    refine ⟨⟨σ, hcont, hmono, hz, hsurj, fun t => ?_, ?_, rfl⟩⟩
    · rw [hpos, hrunσ]; rfl
    · have hne : ∀ s ∈ Ico (0 : ℝ) 1, pt ((boundaryPassage k θ (completedTrace η ζ)).pos s)
          = (completedTrace η ζ).run s := by
        intro s hs
        obtain ⟨t, ht⟩ := hsurj s hs.1 hs.2
        rw [hpos, ← ht, hrunσ]; rfl
      refine ContinuousOn.congr ?_ hne
      exact (IGBlueprint.Lib.N1_2.continuousOn_run _).mono fun s hs => ⟨hs.1, hs.2.le⟩

namespace Clocked

variable {a : Passage} {η : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} (C : Clocked a η ζ)
include C

/-- The passage is continuous at interior times. -/
theorem continuousAt_pos {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : ContinuousAt a.pos s := by
  have h := (C.posc.mono Ioo_subset_Ico_self).continuousAt (isOpen_Ioo.mem_nhds hs)
  have he : IsEmbedding pt := OnePoint.isOpenEmbedding_coe.isEmbedding
  exact he.continuousAt_iff.2 h

/-- Flow times of a point followed by a different point are strictly before the lifetime. -/
theorem lt_life {r r' : ℝ} {t : ℝ≥0} (ht : C.σ t = r) (hr : r < r') (hr' : r' < 1)
    (hne : a.pos r ≠ a.pos r') : (t : ℝ≥0∞) < ζ := by
  by_contra h
  push Not at h
  obtain ⟨t', ht'⟩ := C.surj r' (ht ▸ (C.zero ▸ C.mono zero_le : (0 : ℝ) ≤ C.σ t)
    |>.trans hr.le) hr'
  have htt : t ≤ t' := le_of_lt (C.mono.reflect_lt (by rw [ht, ht']; exact hr))
  have h1 : clip ζ t' = clip ζ t := by
    rw [← ENNReal.coe_inj, coe_clip, coe_clip, min_eq_left h,
      min_eq_left (h.trans (ENNReal.coe_le_coe.2 htt))]
  exact hne (by rw [← ht, ← ht', C.pos, C.pos, h1])

/-- A local arc of the passage: every flow time of its centre is strictly before the lifetime,
and nearby passage times come from nearby flow times. -/
theorem of_localArc {s : ℝ} (hs : a.localArc s) :
    s ∈ Ioo (0 : ℝ) 1 ∧ ∀ t, C.σ t = s → (t : ℝ≥0∞) < ζ := by
  obtain ⟨d, hd, hsub, -, hinj, -⟩ := hs
  rw [C.I_eq] at hsub
  have hs1 : s + d < 1 := (hsub ⟨by linarith, le_rfl⟩).2
  have hs0 : 0 < s - d := (hsub ⟨le_rfl, by linarith⟩).1
  refine ⟨⟨by linarith, by linarith⟩, fun t ht => ?_⟩
  refine C.lt_life ht (show s < s + d by linarith) hs1 fun h => ?_
  have := hinj ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ h
  linarith

end Clocked

/-! ### Pieces -/

/-- The part of a flow line between the flow times `s` and `t`, as a curve. -/
def seg (η : ℝ≥0 → ℂ) (s t : ℝ≥0) : Curve :=
  Curve.ofFun fun w => pt (η ((s : ℝ) + ((t : ℝ) - s) * w).toNNReal)

private theorem affine_mem {s t : ℝ≥0} (hst : s ≤ t) {w : ℝ} (hw : w ∈ I) :
    ((s : ℝ) + ((t : ℝ) - s) * w).toNNReal ∈ Icc s t := by
  have h : (s : ℝ) ≤ t := hst
  have h0 : (0 : ℝ) ≤ s := s.2
  have h1 : (s : ℝ) ≤ (s : ℝ) + ((t : ℝ) - s) * w := by nlinarith [hw.1]
  have h2 : (s : ℝ) + ((t : ℝ) - s) * w ≤ t := by nlinarith [hw.2]
  constructor
  · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (h0.trans h1)]; exact h1
  · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (h0.trans h1)]; exact h2

theorem continuousOn_segFun {η : ℝ≥0 → ℂ} {s t : ℝ≥0} (hst : s ≤ t)
    (hc : ContinuousOn η (Icc s t)) :
    ContinuousOn (fun w : ℝ => pt (η ((s : ℝ) + ((t : ℝ) - s) * w).toNNReal)) I := by
  refine OnePoint.continuous_coe.comp_continuousOn (hc.comp ?_ fun w hw => affine_mem hst hw)
  exact (continuous_real_toNNReal.comp (by fun_prop)).continuousOn

/-- Equal parts have equal ends. -/
theorem seg_ends {η η' : ℝ≥0 → ℂ} {s t s' t' : ℝ≥0} (hst : s ≤ t) (hst' : s' ≤ t')
    (hc : ContinuousOn η (Icc s t)) (hc' : ContinuousOn η' (Icc s' t'))
    (h : seg η s t = seg η' s' t') : η s = η' s' ∧ η t = η' t' := by
  have e1 := IGBlueprint.Lib.N11_3Fin.ends_ofFun (continuousOn_segFun hst hc)
  have e2 := IGBlueprint.Lib.N11_3Fin.ends_ofFun (continuousOn_segFun hst' hc')
  unfold seg at h
  rw [h] at e1
  have a0 := e1.1.symm.trans e2.1
  have a1 := e1.2.symm.trans e2.2
  simp only [mul_zero, add_zero, Real.toNNReal_coe] at a0
  simp only [mul_one, add_sub_cancel, Real.toNNReal_coe] at a1
  exact ⟨OnePoint.coe_injective a0, OnePoint.coe_injective a1⟩

/-- Parts that differ by an increasing change of flow time are the same curve. -/
theorem seg_eq_of_mono {η η' : ℝ≥0 → ℂ} {s t s' t' : ℝ≥0} (hst : s ≤ t) (hst' : s' ≤ t')
    (hc' : ContinuousOn η' (Icc s' t'))
    (e : {u : ℝ≥0 // s ≤ u ∧ u ≤ t} → ℝ≥0) (he : Monotone e) (hec : Continuous e)
    (h0 : e ⟨s, le_rfl, hst⟩ = s') (h1 : e ⟨t, hst, le_rfl⟩ = t')
    (heq : ∀ u : {u : ℝ≥0 // s ≤ u ∧ u ≤ t}, η u = η' (e u)) :
    seg η s t = seg η' s' t' := by
  have hmem : ∀ w : ℝ, s ≤ ((s : ℝ) + ((t : ℝ) - s) * (projIcc 0 1 zero_le_one w : ℝ)).toNNReal
      ∧ ((s : ℝ) + ((t : ℝ) - s) * (projIcc 0 1 zero_le_one w : ℝ)).toNNReal ≤ t :=
    fun w => affine_mem hst (projIcc 0 1 zero_le_one w).2
  set A : ℝ → {u : ℝ≥0 // s ≤ u ∧ u ≤ t} := fun w => ⟨_, hmem w⟩ with hA
  have hAc : Continuous A := by
    refine Continuous.subtype_mk (continuous_real_toNNReal.comp ?_) _
    exact continuous_const.add (continuous_const.mul
      (continuous_subtype_val.comp continuous_projIcc))
  have hAm : Monotone A := fun x y hxy => by
    refine Real.toNNReal_le_toNNReal ?_
    have h : (s : ℝ) ≤ t := hst
    have := monotone_projIcc (zero_le_one (α := ℝ)) hxy
    have : ((projIcc 0 1 zero_le_one x : I) : ℝ) ≤ (projIcc 0 1 zero_le_one y : I) := this
    nlinarith
  have hA0 : A 0 = ⟨s, le_rfl, hst⟩ := by
    apply Subtype.ext
    simp [hA, projIcc_left]
  have hA1 : A 1 = ⟨t, hst, le_rfl⟩ := by
    apply Subtype.ext
    simp [hA, projIcc_right]
  have hGval : ∀ w ∈ I, η ((s : ℝ) + ((t : ℝ) - s) * w).toNNReal = η' (e (A w)) := by
    intro w hw
    rw [← heq]
    congr 1
    simp [hA, projIcc_of_mem zero_le_one hw]
  have hF := continuousOn_segFun hst' hc'
  rcases hst'.lt_or_eq with hlt | heq'
  swap
  · have hconst : ∀ w, e (A w) = s' := by
      intro w
      have hA' : ⟨s, le_rfl, hst⟩ ≤ A w := (hmem w).1
      have hB' : A w ≤ ⟨t, hst, le_rfl⟩ := (hmem w).2
      exact le_antisymm ((he hB').trans (h1.trans heq'.symm).le) (h0 ▸ he hA')
    refine IGBlueprint.Lib.N1_2.ofFun_congr fun w hw => ?_
    rw [hGval w hw, hconst]
    simp [heq', Real.toNNReal_coe]
  have hd : (0 : ℝ) < t' - s' := by
    have : (s' : ℝ) < t' := hlt
    linarith
  set ψ : ℝ → ℝ := fun w => ((e (A w) : ℝ) - s') / ((t' : ℝ) - s') with hψ
  have hrange : ∀ w, s' ≤ e (A w) ∧ e (A w) ≤ t' := fun w =>
    ⟨h0 ▸ he (show ⟨s, le_rfl, hst⟩ ≤ A w from (hmem w).1),
      h1 ▸ he (show A w ≤ ⟨t, hst, le_rfl⟩ from (hmem w).2)⟩
  have hψI : ∀ w ∈ I, ψ w ∈ I := by
    intro w _
    have h2 : (s' : ℝ) ≤ e (A w) := (hrange w).1
    have h3 : (e (A w) : ℝ) ≤ t' := (hrange w).2
    refine ⟨div_nonneg (by linarith) hd.le, ?_⟩
    rw [hψ]
    simp only
    rw [div_le_one hd]; linarith
  have hψc : Continuous ψ :=
    ((NNReal.continuous_coe.comp (hec.comp hAc)).sub continuous_const).div_const _
  have hψm : Monotone ψ := fun x y hxy => by
    refine div_le_div_of_nonneg_right (sub_le_sub_right ?_ _) hd.le
    exact_mod_cast he (hAm hxy)
  have h := IGBlueprint.Lib.StrongMarkov.ofFun_comp' hF hψI hψc.continuousOn
    (hψm.monotoneOn _) (by simp [hψ, hA0, h0]) (by
      simp only [hψ, hA1, h1]; exact div_self hd.ne')
  unfold seg
  rw [← h]
  refine IGBlueprint.Lib.N1_2.ofFun_congr fun w hw => ?_
  simp only [Function.comp_apply]
  rw [hGval w hw]
  have h4 : (s' : ℝ) + ((t' : ℝ) - s') * ψ w = e (A w) := by
    rw [hψ]
    field_simp
    ring
  rw [h4, Real.toNNReal_coe]

/-- A piece of the passage is a part of the flow line. -/
theorem Clocked.piece_eq {a : Passage} {η : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} (C : Clocked a η ζ)
    (hr : Regular η ζ) {s s' : ℝ≥0} (hss : s ≤ s') (h1 : C.σ s' < 1) :
    a.piece (C.σ s) (C.σ s') = seg η (clip ζ s) (clip ζ s') := by
  set u := C.σ s with hu
  set U := C.σ s' with hU
  have huU : u ≤ U := C.mono hss
  have hu0 : 0 ≤ u := by
    rw [hu, ← C.zero]; exact C.mono zero_le
  have hcl : clip ζ s ≤ clip ζ s' := monotone_clip ζ hss
  have hηc : ContinuousOn η (Icc (clip ζ s) (clip ζ s')) :=
    hr.1.mono fun t ht => (ENNReal.coe_le_coe.2 ht.2).trans (clip_le_life _ _)
  have hF : ContinuousOn (fun w : ℝ => pt (a.pos (u + (U - u) * w))) I := by
    refine C.posc.comp (by fun_prop) fun w hw => ?_
    constructor
    · nlinarith [hw.1]
    · nlinarith [hw.2]
  have hG : seg (η ∘ clip ζ) s s' = a.piece u U := by
    unfold seg Passage.piece
    have hmem : ∀ w ∈ I, C.σ ((s : ℝ) + ((s' : ℝ) - s) * w).toNNReal ∈ Icc u U := by
      intro w hw
      have h := affine_mem hss hw
      exact ⟨C.mono h.1, C.mono h.2⟩
    have hGF : ∀ w ∈ I, (η ∘ clip ζ) ((s : ℝ) + ((s' : ℝ) - s) * w).toNNReal
        = a.pos (C.σ ((s : ℝ) + ((s' : ℝ) - s) * w).toNNReal) := fun w _ => (C.pos _).symm
    rcases huU.lt_or_eq with hlt | heq
    swap
    · refine IGBlueprint.Lib.N1_2.ofFun_congr fun w hw => ?_
      have h := hmem w hw
      rw [← heq] at h
      rw [hGF w hw, le_antisymm h.2 h.1, ← heq]
      simp
    have hd : 0 < U - u := by linarith
    set φ : ℝ → ℝ := fun w => (C.σ ((s : ℝ) + ((s' : ℝ) - s) * w).toNNReal - u) / (U - u) with hφ
    have hφI : ∀ w ∈ I, φ w ∈ I := by
      intro w hw
      have h := hmem w hw
      refine ⟨div_nonneg (by linarith [h.1]) hd.le, ?_⟩
      rw [hφ]
      simp only
      rw [div_le_one hd]; linarith [h.2]
    have hφc : Continuous φ :=
      ((C.cont.comp (continuous_real_toNNReal.comp (by fun_prop))).sub continuous_const).div_const _
    have hφm : Monotone φ := fun x y hxy => by
      refine div_le_div_of_nonneg_right (sub_le_sub_right (C.mono ?_) _) hd.le
      refine Real.toNNReal_le_toNNReal ?_
      have h : (s : ℝ) ≤ s' := hss
      nlinarith
    have h := IGBlueprint.Lib.StrongMarkov.ofFun_comp' hF hφI hφc.continuousOn (hφm.monotoneOn _)
      (by simp [hφ, ← hu]) (by simp only [hφ, mul_one, add_sub_cancel, Real.toNNReal_coe, ← hU]
                               exact div_self hd.ne')
    rw [← h]
    refine IGBlueprint.Lib.N1_2.ofFun_congr fun w hw => ?_
    simp only [Function.comp_apply]
    have h4 : u + (U - u) * φ w = C.σ ((s : ℝ) + ((s' : ℝ) - s) * w).toNNReal := by
      rw [hφ]
      field_simp
      ring
    rw [h4, ← hGF w hw]
    rfl
  have hH : seg (η ∘ clip ζ) s s' = seg η (clip ζ s) (clip ζ s') :=
    seg_eq_of_mono hss hcl hηc (fun v => clip ζ v.1) (fun x y h => monotone_clip ζ h)
      ((continuous_clip ζ).comp continuous_subtype_val) rfl rfl fun _ => rfl
  rw [← hG, hH]

end IGBlueprint.Lib.PrintedR6
