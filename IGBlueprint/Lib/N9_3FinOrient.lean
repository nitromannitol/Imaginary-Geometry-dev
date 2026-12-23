import IGBlueprint.Lib.N29_5FinOrient
import IGBlueprint.Lib.N23_1RadialCover
import IGBlueprint.Lib.N14_1Right
import IGBlueprint.Lib.N3_2FullBranch
import IGBlueprint.Lib.N7_3FinTrav

/-!
# Node 9.3: the region between two shields is unique

Two strip charts from `pt 0` to `pole` with the same left bank and the same right bank have the same
region (`region_unique`). If the regions were disjoint, the common boundary curve would turn once about
a point of the first region and not at all about it: the angles of the two boundary parametrizations in
the disk coordinate add up to a constant, but both increase by `2π`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open QuantumZipper.CA (cayley cayleyInv)

namespace IGBlueprint.Lib.N9_3Fin

open IGBlueprint
open IGBlueprint.Lib.N29_5Fin (ang cayley_ang ang_mem)

/-- The finite reading of a chart at a point of the closed disk. -/
def rd (f : SphereMap) (w : ℂ) : ℂ := localCoord f (cayleyInv w)

section Log

variable {f : SphereMap} {U : Region} (hf : StripChart f U (pt 0) pole)

include hf in
theorem ne_pole {z : ℂ} (hz : 0 ≤ z.im) : f (pt z) ≠ pole := fun h =>
  OnePoint.coe_ne_infty z (hf.2 (N14_1.mem_closure_half_of_im hz) N17_2Chart.pole_mem
    (h.trans hf.1.2.2.symm))

theorem im_inv {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) 1) : 0 ≤ (cayleyInv w).im :=
  QuantumZipper.CA.cayleyInv_mem_Hbar hw

include hf in
theorem pt_rd {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) 1) : pt (rd f w) = f (pt (cayleyInv w)) :=
  N17_2Chart.pt_value (ne_pole hf (im_inv hw))

include hf in
theorem rd_cont : ContinuousOn (rd f) (closedBall 0 1 \ {1}) := by
  intro w hw
  have h1 := N14_1.continuousWithinAt_localCoord hf (im_inv hw.1) (ne_pole hf (im_inv hw.1))
  exact h1.comp (QuantumZipper.CA.differentiableAt_cayleyInv hw.2).continuousAt.continuousWithinAt
    fun v hv => im_inv hv.1

include hf in
theorem rd_inj : InjOn (rd f) (closedBall 0 1 \ {1}) := by
  intro w hw v hv e
  have h1 : f (pt (cayleyInv w)) = f (pt (cayleyInv v)) := by
    rw [← pt_rd hf hw.1, ← pt_rd hf hv.1, e]
  have h2 := OnePoint.coe_injective (hf.2 (N14_1.mem_closure_half_of_im (im_inv hw.1))
    (N14_1.mem_closure_half_of_im (im_inv hv.1)) h1)
  have h3 := congrArg QuantumZipper.CA.cayley h2
  rwa [QuantumZipper.CA.cayley_cayleyInv hw.2, QuantumZipper.CA.cayley_cayleyInv hv.2] at h3

theorem ne_one {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : w ≠ 1 := by
  rintro rfl
  simp at hw

include hf in
theorem rd_diff : DifferentiableOn ℂ (rd f) (ball 0 1) := by
  intro w hw
  have h1 : 0 < (cayleyInv w).im := QuantumZipper.CA.cayleyInv_mem_H hw
  have h2 : DifferentiableAt ℂ (localCoord f) (cayleyInv w) :=
    hf.1.1.1.2.2.2.2 _ (N17_2Chart.mem_half.2 h1) (ne_pole hf h1.le)
  exact (h2.comp w (QuantumZipper.CA.differentiableAt_cayleyInv (ne_one hw))).differentiableWithinAt

theorem tendsto_coe_cobounded {α : Type*} {l : Filter α} {F : α → ℂ}
    (h : Tendsto (fun x => pt (F x)) l (𝓝 pole)) : Tendsto F l (cobounded ℂ) := by
  have h1 : comap ((↑) : ℂ → Sph) (𝓝 (OnePoint.infty : Sph)) = coclosedCompact ℂ :=
    OnePoint.comap_coe_nhds_infty
  rw [Metric.cobounded_eq_cocompact, ← Filter.coclosedCompact_eq_cocompact, ← h1]
  exact tendsto_comap_iff.2 h

theorem tendsto_pt_pole : Tendsto pt (cobounded ℂ) (𝓝 pole) := by
  have h := OnePoint.tendsto_coe_infty (X := ℂ)
  rwa [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact] at h

include hf in
theorem rd_one : Tendsto (rd f) (𝓝[closedBall 0 1 \ {1}] 1) (cobounded ℂ) := by
  refine tendsto_coe_cobounded ?_
  have h1 : Tendsto cayleyInv (𝓝[closedBall 0 1 \ {1}] 1) (cobounded ℂ) :=
    QuantumZipper.CA.tendsto_cayleyInv_nhdsNE_one.mono_left (nhdsWithin_mono _ fun w hw => hw.2)
  have h2 : Tendsto (fun w => pt (cayleyInv w)) (𝓝[closedBall 0 1 \ {1}] 1) (𝓝[closure half] pole) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_pt_pole.comp h1, by
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact N14_1.mem_closure_half_of_im (im_inv hw.1)⟩
  have h3 := (hf.1.1.2 pole N17_2Chart.pole_mem).tendsto.comp h2
  rw [hf.1.2.2] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact (pt_rd hf hw.1).symm

include hf in
/-- **The continuous logarithm of the quotient with one zero.** -/
theorem exists_ratio_log {b : ℂ} (hb : pt b ∉ f '' closure half) :
    ∃ m : ℂ → ℂ, ContinuousOn m (closedBall 0 1) ∧ ∀ w ∈ closedBall (0 : ℂ) 1, w ≠ 1 →
      Complex.exp (m w) * w = (rd f w - rd f 0) / (rd f w - b) := by
  set F := rd f with hF
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hbne : ∀ w ∈ closedBall (0 : ℂ) 1, F w - b ≠ 0 := fun w hw e => hb (by
    rw [← sub_eq_zero.1 e, hF, pt_rd hf hw]
    exact ⟨_, N14_1.mem_closure_half_of_im (im_inv hw), rfl⟩)
  have hd0 : DifferentiableAt ℂ F 0 := (rd_diff hf).differentiableAt (isOpen_ball.mem_nhds h0)
  let E : ℂ → ℂ := fun w => if w = 1 then 1 else dslope F 0 w / (F w - b)
  have hE1 : ∀ w, w ≠ 1 → E w = dslope F 0 w / (F w - b) := fun w hw => ite_eq_right hw
  have hE0 : ∀ w ∈ closedBall (0 : ℂ) 1, w ≠ 1 → w ≠ 0 →
      E w = (F w - F 0) / (F w - b) * w⁻¹ := fun w hw h1 h2 => by
    rw [hE1 w h1, dslope_of_ne _ h2, slope_def_field, sub_zero]
    have := hbne w hw
    field_simp
  have hEc : ContinuousOn E (closedBall 0 1) := by
    intro w hw
    by_cases h1 : w = 1
    · subst h1
      have h3 : Tendsto (fun w => (F w - F 0) / (F w - b) * w⁻¹) (𝓝[closedBall 0 1 \ {1}] 1)
          (𝓝 1) := by
        have h4 := rd_one hf
        have h5 : Tendsto (fun w => (F w - b)⁻¹) (𝓝[closedBall 0 1 \ {1}] 1) (𝓝 0) := by
          refine tendsto_inv₀_cobounded.comp ?_
          exact (tendsto_sub_const_cobounded b).comp h4
        have h6 : Tendsto (fun w => (1 + (b - F 0) * (F w - b)⁻¹) * w⁻¹)
            (𝓝[closedBall 0 1 \ {1}] 1) (𝓝 ((1 + (b - F 0) * 0) * 1⁻¹)) :=
          ((h5.const_mul _).const_add 1).mul
            ((continuousAt_inv₀ one_ne_zero).tendsto.mono_left nhdsWithin_le_nhds)
        rw [mul_zero, add_zero, one_mul, inv_one] at h6
        refine h6.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with w hw
        have := hbne w hw.1
        congr 1
        field_simp
        ring
      have h7 : E 1 = 1 := ite_eq_left rfl
      have h8 : ContinuousWithinAt E (closedBall 0 1 \ {1}) 1 := by
        show Tendsto E _ (𝓝 (E 1))
        rw [h7]
        refine h3.congr' ?_
        have h9 : ∀ᶠ w : ℂ in 𝓝[closedBall 0 1 \ {1}] 1, w ≠ 0 :=
          nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds one_ne_zero)
        filter_upwards [self_mem_nhdsWithin, h9] with w h10 h11
        exact (hE0 w h10.1 h10.2 h11).symm
      have h9 := continuousWithinAt_insert_self.2 h8
      exact h9.mono fun v hv => by
        by_cases h : v = 1
        · exact Or.inl h
        · exact Or.inr ⟨hv, h⟩
    · have h2 : ContinuousWithinAt F (closedBall 0 1) w := by
        have h3 := rd_cont hf w ⟨hw, h1⟩
        refine (continuousWithinAt_inter (isOpen_compl_singleton.mem_nhds h1)).1 ?_
        exact h3
      have h4 : ContinuousWithinAt (dslope F 0) (closedBall 0 1) w := by
        by_cases h5 : w = 0
        · subst h5
          exact (continuousAt_dslope_same.2 hd0).continuousWithinAt
        · exact (continuousWithinAt_dslope_of_ne h5).2 h2
      have h5 : ContinuousWithinAt (fun w => dslope F 0 w / (F w - b)) (closedBall 0 1) w :=
        h4.div (h2.sub continuousWithinAt_const) (hbne w hw)
      refine h5.congr_of_eventuallyEq ?_ (hE1 w h1)
      have h6 : ∀ᶠ v : ℂ in 𝓝[closedBall 0 1] w, v ≠ 1 :=
        nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds h1)
      filter_upwards [h6] with v hv using hE1 v hv
  have hinj := rd_inj hf
  have hEn : ∀ w ∈ closedBall (0 : ℂ) 1, E w ≠ 0 := by
    intro w hw
    by_cases h1 : w = 1
    · rw [show E w = 1 from ite_eq_left h1]
      exact one_ne_zero
    by_cases h2 : w = 0
    · rw [hE1 w h1]
      refine div_ne_zero ?_ (hbne w hw)
      rw [h2, dslope_same]
      exact QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball (rd_diff hf)
        (hinj.mono fun v hv => (⟨ball_subset_closedBall hv, ne_one hv⟩ :
          v ∈ closedBall (0 : ℂ) 1 \ {1})) h0
    · rw [hE0 w hw h1 h2]
      refine mul_ne_zero (div_ne_zero (sub_ne_zero.2 fun e => h2 ?_) (hbne w hw)) (inv_ne_zero h2)
      exact hinj ⟨hw, h1⟩ ⟨ball_subset_closedBall h0, ne_one h0⟩ e
  have hcl : closure D = closedBall (0 : ℂ) 1 := closure_ball _ one_ne_zero
  obtain ⟨m, hm, -, hme⟩ := N23_1.exists_log_closedDisk (F := E) (by rw [hcl]; exact hEc)
    (by rw [hcl]; exact hEn) (c := Complex.log (E 0))
    (Complex.exp_log (hEn 0 (ball_subset_closedBall h0)))
  rw [hcl] at hm hme
  refine ⟨m, hm, fun w hw h1 => ?_⟩
  rw [hme w hw]
  by_cases h2 : w = 0
  · rw [h2, mul_zero, sub_self, zero_div]
  · rw [hE0 w hw h1 h2, inv_mul_cancel_right₀ h2]

end Log

/-! ### The change of parameter -/

theorem sign_pos_or {x : ℝ} (hx : x ≠ 0) : ∃ s : Side, 0 < s.sign * x := by
  rcases lt_or_gt_of_ne hx with h | h
  · exact ⟨.left, by simpa [Side.sign] using h⟩
  · exact ⟨.right, by simpa [Side.sign] using h⟩

theorem tendsto_realPt {l : Filter ℝ} (h : Tendsto (fun x : ℝ => |x|) l atTop) :
    Tendsto realPt l (𝓝 pole) := by
  refine tendsto_pt_pole.comp (tendsto_norm_atTop_iff_cobounded.1 ?_)
  simpa using h

theorem exists_sigma {f g : SphereMap} {U V : Region} (hf : StripChart f U (pt 0) pole)
    (hg : StripChart g V (pt 0) pole) (hb : ∀ s, bank f s = bank g s) :
    ∃ σ : ℝ → ℝ, Continuous σ ∧ Tendsto σ atBot atBot ∧ Tendsto σ atTop atTop ∧
      ∀ x, g (realPt (σ x)) = f (realPt x) := by
  have key : ∀ x : ℝ, ∃ y : ℝ, g (realPt y) = f (realPt x) ∧ (∀ s : Side, 0 < s.sign * x →
      0 < s.sign * y) := by
    intro x
    by_cases hx : x = 0
    · subst hx
      refine ⟨0, ?_, fun s hs => by simp at hs⟩
      rw [N7_3Fin.realPt_zero, hf.1.2.1, hg.1.2.1]
    · obtain ⟨s, hs⟩ := sign_pos_or hx
      have h1 : f (realPt x) ∈ bank g s := by
        rw [← hb s]
        exact ⟨_, ⟨x, hs, rfl⟩, rfl⟩
      obtain ⟨_, ⟨y, hy, rfl⟩, e⟩ := h1
      refine ⟨y, e, fun s' hs' => ?_⟩
      have : s' = s := by
        cases s <;> cases s' <;> first | rfl | (simp only [Side.sign] at hs hs'; linarith)
      rw [this]
      exact hy
  choose σ hσ hs using key
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hinv : ContinuousOn (InverseOn g (closure half)) (g '' closure half) :=
    N14_1.continuousOn_inverseOn hK hg.1.1.2 hg.2
  have hin : ∀ p ∈ closure half, InverseOn g (closure half) (g p) = p := fun p hp => by
    obtain ⟨h1, h2⟩ := N14_1.inverseOn_spec (f := g) (K := closure half) ⟨p, hp, rfl⟩
    exact hg.2 h1 hp h2
  have he : ∀ x, realPt (σ x) = InverseOn g (closure half) (f (realPt x)) := fun x => by
    rw [← hσ x, hin _ (N7_3Fin.realPt_mem _)]
  have hm : ∀ x, f (realPt x) ∈ g '' closure half := fun x =>
    ⟨_, N7_3Fin.realPt_mem _, hσ x⟩
  have hfc : Continuous fun x : ℝ => f (realPt x) :=
    hf.1.1.2.comp_continuous N14_1.isEmbedding_realPt.continuous fun x => N7_3Fin.realPt_mem x
  have hc : Continuous fun x => realPt (σ x) := by
    simp only [he]
    exact hinv.comp_continuous hfc hm
  have hlim : ∀ l : Filter ℝ, Tendsto (fun x : ℝ => |x|) l atTop → Tendsto (fun x => |σ x|) l atTop := by
    intro l hl
    have h1 : Tendsto (fun x => f (realPt x)) l (𝓝[g '' closure half] (g pole)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall hm⟩
      have h2 : Tendsto realPt l (𝓝[closure half] pole) :=
        tendsto_nhdsWithin_iff.2 ⟨tendsto_realPt hl, .of_forall fun x => N7_3Fin.realPt_mem x⟩
      have h3 := (hf.1.1.2 pole N17_2Chart.pole_mem).tendsto.comp h2
      rwa [hf.1.2.2, ← hg.1.2.2] at h3
    have h2 := (hinv _ ⟨pole, N17_2Chart.pole_mem, rfl⟩).tendsto.comp h1
    rw [hin _ N17_2Chart.pole_mem] at h2
    have h3 : Tendsto (fun x => pt (σ x : ℂ)) l (𝓝 pole) := h2.congr fun x => (he x).symm
    have h4 := tendsto_norm_cobounded_atTop.comp (tendsto_coe_cobounded h3)
    simpa [Function.comp_def] using h4
  refine ⟨σ, N14_1.isEmbedding_realPt.continuous_iff.2 hc, ?_, ?_, hσ⟩
  · have h1 := tendsto_neg_atTop_atBot.comp (hlim atBot tendsto_abs_atBot_atTop)
    refine h1.congr' ?_
    filter_upwards [eventually_lt_atBot 0] with x hx
    have h2 := hs x .left (by simpa [Side.sign] using hx)
    have h3 : σ x < 0 := by simpa [Side.sign] using h2
    show -|σ x| = σ x
    rw [abs_of_neg h3, neg_neg]
  · refine (hlim atTop tendsto_abs_atTop_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    have h2 := hs x .right (by simpa [Side.sign] using hx)
    have h3 : 0 < σ x := by simpa [Side.sign] using h2
    exact abs_of_pos h3

theorem ang_cont : Continuous ang := (Real.continuous_arctan.const_mul 2).sub continuous_const

theorem ang_top : Tendsto ang atTop (𝓝 0) := by
  have h := ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).const_mul 2).sub_const
    Real.pi
  rwa [show 2 * (Real.pi / 2) - Real.pi = 0 by ring] at h

theorem ang_bot : Tendsto ang atBot (𝓝 (-(2 * Real.pi))) := by
  have h := ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot).const_mul 2).sub_const
    Real.pi
  rwa [show 2 * -(Real.pi / 2) - Real.pi = -(2 * Real.pi) by ring] at h

theorem cay_tendsto {l : Filter ℝ} (h : Tendsto (fun x : ℝ => |x|) l atTop) :
    Tendsto (fun x : ℝ => QuantumZipper.CA.cayley x) l (𝓝[closedBall 0 1] 1) := by
  refine tendsto_nhdsWithin_iff.2 ⟨QuantumZipper.CA.tendsto_cayley_cobounded.comp
    (tendsto_norm_atTop_iff_cobounded.1 (by simpa using h)), .of_forall fun x => ?_⟩
  exact QuantumZipper.CA.cayley_mem_closedBall (show 0 ≤ (x : ℂ).im by simp)

/-- The regions of two charts with the same banks meet. -/
theorem regions_meet {f g : SphereMap} {U V : Region} (hf : StripChart f U (pt 0) pole)
    (hg : StripChart g V (pt 0) pole) (hb : ∀ s, bank f s = bank g s) : (U ∩ V).Nonempty := by
  by_contra hn
  have hd : Disjoint U V := disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hn)
  have hval : ∀ {f : SphereMap} {U : Region}, StripChart f U (pt 0) pole →
      pt (rd f 0) ∈ U ∧ f '' closure half ⊆ closure U := fun {f U} hf => by
    refine ⟨?_, ?_⟩
    · rw [pt_rd hf (by simp)]
      exact hf.1.1.1.2.2.1.mapsTo (N17_2Chart.mem_half.2 (QuantumZipper.CA.cayleyInv_mem_H (by simp)))
    · refine (hf.1.1.2.image_closure).trans (closure_mono ?_)
      exact hf.1.1.1.2.2.1.image_eq.subset
  obtain ⟨hfa, hfc⟩ := hval hf
  obtain ⟨hga, hgc⟩ := hval hg
  have h1 : pt (rd g 0) ∉ f '' closure half := fun h =>
    disjoint_left.1 (hd.closure_left hg.1.1.1.2.1.1) (hfc h) hga
  have h2 : pt (rd f 0) ∉ g '' closure half := fun h =>
    disjoint_left.1 (hd.closure_right hf.1.1.1.2.1.1) hfa (hgc h)
  obtain ⟨m, hm, hme⟩ := exists_ratio_log hf h1
  obtain ⟨m', hm', hme'⟩ := exists_ratio_log hg h2
  obtain ⟨σ, hσ, hσb, hσt, hσe⟩ := exists_sigma hf hg hb
  have hcay : ∀ x : ℝ, QuantumZipper.CA.cayley x ∈ closedBall (0 : ℂ) 1 ∧
      QuantumZipper.CA.cayley x ≠ 1 ∧ ∀ f, rd f (QuantumZipper.CA.cayley x) = localCoord f x :=
    fun x => by
      have hx : (x : ℂ) + Complex.I ≠ 0 := QuantumZipper.CA.add_I_ne_zero_of_im_nonneg (by simp)
      refine ⟨QuantumZipper.CA.cayley_mem_closedBall (show 0 ≤ (x : ℂ).im by simp),
        QuantumZipper.CA.cayley_ne_one hx, fun f => ?_⟩
      unfold rd
      rw [QuantumZipper.CA.cayleyInv_cayley hx]
  have hcc : Continuous fun x : ℝ => QuantumZipper.CA.cayley x :=
    QuantumZipper.CA.continuousOn_cayley.comp_continuous Complex.continuous_ofReal fun x h => by
      have := congrArg Complex.im h
      simp at this
  let T : ℝ → ℂ := fun x => (m (QuantumZipper.CA.cayley x) + m' (QuantumZipper.CA.cayley (σ x))) +
    ((ang x + ang (σ x) : ℝ) : ℂ) * Complex.I
  have hTc : Continuous T := by
    refine ((hm.comp_continuous hcc fun x => (hcay x).1).add
      (hm'.comp_continuous (hcc.comp hσ) fun x => (hcay _).1)).add ?_
    exact (Complex.continuous_ofReal.comp (ang_cont.add (ang_cont.comp hσ))).mul continuous_const
  have hTe : ∀ x, Complex.exp (T x) = 1 := by
    intro x
    obtain ⟨a1, a2, a3⟩ := hcay x
    obtain ⟨b1, b2, b3⟩ := hcay (σ x)
    have e1 := hme _ a1 a2
    have e2 := hme' _ b1 b2
    have e3 : rd g (QuantumZipper.CA.cayley (σ x)) = rd f (QuantumZipper.CA.cayley x) := by
      rw [a3, b3]
      show value (g (realPt (σ x))) = value (f (realPt x))
      rw [hσe]
    rw [e3] at e2
    have e4 : rd f (QuantumZipper.CA.cayley x) - rd g 0 ≠ 0 := fun h => h1 (by
      rw [← sub_eq_zero.1 h, pt_rd hf a1]
      exact ⟨_, N14_1.mem_closure_half_of_im (im_inv a1), rfl⟩)
    have e5 : rd f (QuantumZipper.CA.cayley x) - rd f 0 ≠ 0 := fun h => h2 (by
      rw [← sub_eq_zero.1 h, ← e3, pt_rd hg b1]
      exact ⟨_, N14_1.mem_closure_half_of_im (im_inv b1), rfl⟩)
    have e6 : Complex.exp (T x) = (Complex.exp (m (QuantumZipper.CA.cayley x)) *
        QuantumZipper.CA.cayley x) * (Complex.exp (m' (QuantumZipper.CA.cayley (σ x))) *
          QuantumZipper.CA.cayley (σ x)) := by
      show Complex.exp (_ + _ + _) = _
      rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_add, Complex.exp_add,
        ← cayley_ang x, ← cayley_ang (σ x)]
      ring
    rw [e6, e1, e2]
    field_simp
  obtain ⟨c, hc⟩ : ∃ c, ∀ x, T x = c := by
    refine ⟨T 0, fun x => ?_⟩
    exact congrFun (Complex.isCoveringMap_exp.eq_of_comp_eq hTc continuous_const
      (funext fun y => Subtype.ext ((hTe y).trans (hTe 0).symm)) 0 rfl) x
  have hlim : ∀ (l : Filter ℝ) (a : ℝ), l.NeBot → Tendsto (fun x : ℝ => |x|) l atTop →
      Tendsto (fun x => |σ x|) l atTop → Tendsto ang l (𝓝 a) → Tendsto (fun x => ang (σ x)) l (𝓝 a) →
      c = (m 1 + m' 1) + ((a + a : ℝ) : ℂ) * Complex.I := by
    intro l a _ h3 h4 h5 h6
    have h7 : Tendsto T l (𝓝 ((m 1 + m' 1) + ((a + a : ℝ) : ℂ) * Complex.I)) := by
      refine (((hm 1 (by simp)).tendsto.comp (cay_tendsto h3)).add
        ((hm' 1 (by simp)).tendsto.comp ?_)).add ?_
      · exact (cay_tendsto (l := map σ l) (tendsto_map'_iff.2 h4)).comp tendsto_map
      · exact ((Complex.continuous_ofReal.tendsto _).comp (h5.add h6)).mul_const _
    exact tendsto_nhds_unique (tendsto_const_nhds.congr fun x => (hc x).symm) h7
  have g1 := hlim atTop 0 inferInstance tendsto_abs_atTop_atTop
    (tendsto_abs_atTop_atTop.comp hσt) ang_top (ang_top.comp hσt)
  have g2 := hlim atBot _ inferInstance tendsto_abs_atBot_atTop
    (tendsto_abs_atBot_atTop.comp hσb) ang_bot (ang_bot.comp hσb)
  rw [g1] at g2
  have g3 := congrArg Complex.im (add_left_cancel g2)
  simp at g3
  linarith [Real.pi_pos]

/-- **The region is determined by the two banks.** -/
theorem region_unique {f g : SphereMap} {U V : Region} (hf : StripChart f U (pt 0) pole)
    (hg : StripChart g V (pt 0) pole) (hb : ∀ s, bank f s = bank g s) : U = V := by
  have key : ∀ {f g : SphereMap} {U V : Region}, StripChart f U (pt 0) pole →
      StripChart g V (pt 0) pole → (∀ s, bank f s = bank g s) → U ⊆ V := by
    intro f g U V hf hg hb
    refine N14_1.subset_of_frontier hf.1.1.1.2.1.2.isPreconnected hg.1.1.1.2.1.1 ?_
      (regions_meet hf hg hb)
    intro u hu hfr
    rw [← hf.1.1.1.2.2.1.image_eq] at hu
    obtain ⟨q, hq, rfl⟩ := hu
    have hne : ∀ p ∈ closure half, p ∉ half → f p ≠ f q := fun p hp hp' h =>
      hp' ((hf.2 hp (subset_closure hq) h) ▸ hq)
    obtain ⟨r, hr, e⟩ := N17_2Far.frontier_subset_image hg hfr
    rcases N17_2Far.frontier_half_cases hr with rfl | ⟨t, rfl⟩
    · refine hne pole N17_2Chart.pole_mem N17_2Comp.pole_not_mem_half ?_
      rw [hf.1.2.2, ← e, hg.1.2.2]
    · by_cases ht : t = 0
      · subst ht
        refine hne (pt 0) N17_2Chart.pt_zero_mem ?_ ?_
        · rw [← N7_3Fin.realPt_zero]
          exact N7_3Fin.realPt_not_half 0
        · rw [hf.1.2.1, ← e]
          show pt 0 = g (realPt 0)
          rw [N7_3Fin.realPt_zero, hg.1.2.1]
      · obtain ⟨s, hs⟩ := sign_pos_or ht
        have h1 : f q ∈ bank f s := by
          rw [hb s, ← e]
          exact ⟨_, ⟨t, hs, rfl⟩, rfl⟩
        obtain ⟨_, ⟨y, -, rfl⟩, h2⟩ := h1
        exact hne _ (N7_3Fin.realPt_mem y) (N7_3Fin.realPt_not_half y) h2
  exact Subset.antisymm (key hf hg hb) (key hg hf fun s => (hb s).symm)

end IGBlueprint.Lib.N9_3Fin
