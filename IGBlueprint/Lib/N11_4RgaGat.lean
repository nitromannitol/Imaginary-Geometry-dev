import IGBlueprint.Lib.N11_4RgaDsk
import IGBlueprint.Lib.N11_4Transfer

/-!
# Node 11.4, the uniform gate: the gate of a disc chart is a gate of a chord

`clear_of`: the clause `clearW` for `lgate L ρ a`, for every `δ` below `a` and below the logarithmic derivative of the
chart of the chord at the centre `L (ρ i)`, times `|L' (ρ i)| π ρ`. `gate_of`: the whole partition.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric SupercriticalConformalCovariance

namespace IGBlueprint.Lib.N11_4Rga

open Lib.N11_4 Lib.N11_4FrG

variable {L : ℂ → ℂ} {ρ a r δ : ℝ} {d : ChordData}

theorem mem_ball_I (hρ : 0 < ρ) (h1 : ρ < 1) : (ρ : ℂ) * I ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg hρ.le]
  exact h1

theorem semi_center : ((0 : ℝ) : ℂ) + ((1 * ρ : ℝ) : ℂ) * Complex.exp (((1 * Real.pi : ℝ) : ℂ) * rCenter) = ρ * I := by
  have e : ((1 * Real.pi : ℝ) : ℂ) * rCenter = (Real.pi / 2 : ℂ) * I := by rw [rCenter]; push_cast; ring
  rw [e, exp_pi_div_two_mul_I]
  push_cast
  ring

theorem semi_center' : semiPt 0 ρ 1 a rCenter = ρ * I := by
  have e1 : rCenter.re = 0 := by simp [rCenter]
  have e2 : ((rCenter.im : ℝ) : ℂ) = 1 / 2 := by simp [rCenter]
  rw [semiPt, e1, e2]
  have e : ((1 * Real.pi : ℝ) : ℂ) * (((a * 0 : ℝ) : ℂ) + 1 / 2 * I) = (Real.pi / 2 : ℂ) * I := by push_cast; ring
  rw [e, exp_pi_div_two_mul_I]
  push_cast
  ring

theorem clear_of (h : Dsk L) (hρ : 0 < ρ) (h1 : ρ < 1) (ha : 0 < a) (ha1 : a ≤ 1)
    (hout : ρ * Real.exp (4 * Real.pi * a) < 1) (hd : d.good)
    (hm : ∀ x : ℝ, x ≠ 0 → realPt x ∈ lsph L '' ball 0 1 → x ∉ d.w.marks) (hδ : min δ 1 ≤ a)
    (hδ' : δ ≤ ‖deriv (localCoord d.f) (L (ρ * I))‖ * (‖deriv L (ρ * I)‖ * (ρ * Real.pi)) / ‖localCoord d.f (L (ρ * I))‖) :
    clearW (lgate L ρ a) d δ := by
  have hn : ∀ z ∈ withRails, ‖semiPt 0 ρ 1 a z‖ < 1 := fun z hz => (norm_gpt_mem hρ ha hz).2.trans hout
  have hcs : Continuous (semiPt 0 ρ 1 a) := by
    unfold semiPt
    fun_prop
  have hinj : InjOn (lgate L ρ a) withRails := fun z hz w hw e =>
    injOn_semiGate (p := 0) (Or.inl rfl) hρ ha hz hw (congrArg pt (lsph_inj h (hn z hz) (hn w hw) e))
  have hrw : rect ⊆ withRails := fun z hz => ⟨hz.1, hz.2.1.le, hz.2.2.le⟩
  have hUr : ∀ z ∈ {z : ℂ | |z.re| < 4 * a ∧ z.im ∈ Ioo 0 1}, N11_4.stretch a z ∈ rect := by
    intro z hz
    refine ⟨?_, hz.2⟩
    show |z.re / a| < 4
    rw [abs_div, abs_of_pos ha, div_lt_iff₀ ha]
    exact hz.1
  set E : ℂ → ℂ := fun z => ((0 : ℝ) : ℂ) + ((1 * ρ : ℝ) : ℂ) * Complex.exp (((1 * Real.pi : ℝ) : ℂ) * z) with hE
  have e : (value ∘ lgate L ρ a ∘ N11_4.stretch a) = L ∘ E := funext fun z => congrArg L (semiPt_stretch ha z)
  refine ⟨?_, hinj, ?_, ?_, a, ⟨hδ, ha1⟩, ?_, ?_⟩
  · exact (lsph_cont h).comp hcs.continuousOn fun z hz => mem_ball_zero_iff.2 (hn z hz)
  · exact fun z hz => (lsph_mem_half h (hn z (hrw hz))).2 (im_gpt_pos hρ hz)
  · intro z hz
    have hb := mem_ball_zero_iff.2 (hn z hz.1)
    have h2 := h.lin hb (im_gpt_rail hz)
    set x := (L (semiPt 0 ρ 1 a z)).re with hx
    have e : L (semiPt 0 ρ 1 a z) = (x : ℂ) := Complex.ext rfl (by rw [h2, ofReal_im])
    have hx0 : x ≠ 0 := by
      intro h0
      rw [h0, ofReal_zero, ← h.zero] at e
      have h4 := h.inj hb (mem_ball_self one_pos) e
      have h5 := (norm_gpt_mem hρ ha hz.1).1
      rw [h4, norm_zero] at h5
      exact absurd h5 (not_lt.2 (mul_pos hρ (Real.exp_pos _)).le)
    have e' : lgate L ρ a z = realPt x := congrArg pt e
    obtain ⟨s, hs⟩ : ∃ s : Side, x ∈ s.ray := by
      rcases lt_or_gt_of_ne hx0 with h | h
      · refine ⟨Side.left, ?_⟩
        show 0 < (-1 : ℝ) * x
        linarith
      · refine ⟨Side.right, ?_⟩
        show 0 < (1 : ℝ) * x
        linarith
    exact ⟨s, x, hs, e', hm x hx0 (e' ▸ mem_image_of_mem _ hb)⟩
  · rw [e]
    intro z hz
    have h2 : ‖E z‖ < 1 := (congrArg norm (semiPt_stretch ha z)).symm.trans_lt (hn _ (hrw (hUr z hz)))
    exact ((h.diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h2))).comp z (by fun_prop)).differentiableWithinAt
  · have hw := mem_ball_I hρ h1
    have ew : E rCenter = ρ * I := semi_center
    have d1 : HasDerivAt E (((1 * ρ : ℝ) : ℂ) * (Complex.exp (((1 * Real.pi : ℝ) : ℂ) * rCenter) * (((1 * Real.pi : ℝ) : ℂ) * 1))) rCenter :=
      ((((hasDerivAt_id rCenter).const_mul _).cexp).const_mul _).const_add _
    have n1 : ‖((1 * ρ : ℝ) : ℂ) * (Complex.exp (((1 * Real.pi : ℝ) : ℂ) * rCenter) * (((1 * Real.pi : ℝ) : ℂ) * 1))‖ = ρ * Real.pi := by
      have e0 : ((1 * Real.pi : ℝ) : ℂ) * rCenter = (Real.pi / 2 : ℂ) * I := by rw [rCenter]; push_cast; ring
      rw [e0, exp_pi_div_two_mul_I]
      simp [abs_of_pos hρ, abs_of_pos Real.pi_pos]
    have d2 : HasDerivAt L (deriv L (ρ * I)) (E rCenter) := by
      rw [ew]; exact (h.diff.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
    have hLi : 0 < (L (ρ * I)).im := (h.up _ hw).2 (by simpa using hρ)
    have d3 : HasDerivAt (localCoord d.f) (deriv (localCoord d.f) (L (ρ * I))) (L (E rCenter)) := by
      rw [ew]
      exact ((good_conf hd).1.differentiableAt ((isOpen_lt continuous_const continuous_im).mem_nhds hLi)).hasDerivAt
    have hF : (value ∘ d.f ∘ lgate L ρ a ∘ N11_4.stretch a) = localCoord d.f ∘ (L ∘ E) := by rw [← e]; rfl
    show δ ≤ ‖deriv (value ∘ d.f ∘ lgate L ρ a ∘ N11_4.stretch a) rCenter‖ / ‖(value ∘ d.f ∘ lgate L ρ a ∘ N11_4.stretch a) rCenter‖
    rw [hF, (d3.comp rCenter (d2.comp rCenter d1)).deriv, norm_mul, norm_mul, n1]
    show δ ≤ _ / ‖localCoord d.f (L (E rCenter))‖
    rw [ew]
    exact hδ'

/-- **The partition of a disc chart.** -/
theorem gate_of (h : Dsk L) (hρ : 0 < ρ) (h1 : ρ < 1) (ha : 0 < a) (ha1 : a ≤ 1)
    (hout : ρ * Real.exp (4 * Real.pi * a) < 1) (hin : r < ρ * Real.exp (-(4 * Real.pi * a))) (hr : r < ρ) (hd : d.good)
    (hm : ∀ x : ℝ, x ≠ 0 → realPt x ∈ lsph L '' ball 0 1 → x ∉ d.w.marks) (hδ : min δ 1 ≤ a)
    (hδ' : δ ≤ ‖deriv (localCoord d.f) (L (ρ * I))‖ * (‖deriv L (ρ * I)‖ * (ρ * Real.pi)) / ‖localCoord d.f (L (ρ * I))‖)
    {C : Set Sph} (hC : IsPreconnected C) (hCp : pole ∈ C) (hCh : C ⊆ closure half)
    (hCw : Disjoint C (lsph L '' {w | 0 ≤ w.im ∧ ‖w‖ = ρ})) (hCs : lsph L '' sec ρ 1 ⊆ C) :
    let Q : Partition 1 := ⟨d, lcore L ρ, fun _ => lgate L ρ a⟩
    (∀ N B, d.bounded N B → Partition.validW Q N B δ) ∧ fitDom Q ⊆ lsph L '' {w | 0 ≤ w.im ∧ ‖w‖ < 1} ∧
      pole ∉ closure Q.common ∧ Q.inCap 0 pole ∧
      ∀ w : ℂ, 0 ≤ w.im → ‖w‖ ≤ r → lsph L w ∈ closure Q.common ∧ lsph L w ∉ Q.excluded := by
  intro Q
  have hn : ∀ z ∈ withRails, ‖semiPt 0 ρ 1 a z‖ < 1 := fun z hz => (norm_gpt_mem hρ ha hz).2.trans hout
  have hchart := strip_lcore h hρ h1
  have hcom : Q.common = lsph L '' upd ρ := hchart.1.1.1.2.2.1.image_eq
  have hwall : Q.wall = lgate L ρ a '' transverse := by
    show (⋃ _ : Fin 1, lgate L ρ a '' transverse) = _
    exact iUnion_const _
  have hexc : Q.excluded = lgate L ρ a '' withRails := by
    show (⋃ _ : Fin 1, lgate L ρ a '' withRails) = _
    exact iUnion_const _
  refine ⟨fun N B hb => ⟨hd, hb, fun _ => clear_of h hρ h1 ha ha1 hout hd hm hδ hδ',
    fun i j k => absurd (Subsingleton.elim i j) k, ?_, ?_, fun i z hz => ?_⟩, ?_, ?_, ?_, fun w hi hw => ⟨?_, ?_⟩⟩
  · rw [hcom]; exact hchart
  · rw [hcom, hwall]; exact isComp_lsph h hρ h1
  · rw [hcom]; exact lside h hρ h1 ha hout hz
  · refine union_subset ?_ (iUnion_subset fun i => ?_)
    · rw [hcom]
      exact (lclosure h h1).trans (image_mono fun w hw => ⟨hw.1, hw.2.trans_lt h1⟩)
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨_, ⟨im_gpt_nonneg hρ hz, hn z hz⟩, rfl⟩
  · rw [hcom]
    intro k
    obtain ⟨w, -, e⟩ := lclosure h h1 k
    exact OnePoint.coe_ne_infty _ e
  · have h1r : (1 + rCenter) ∈ rect := by
      have e1 : (1 + rCenter).re = 1 := by simp [rCenter]
      have e2 : (1 + rCenter).im = 1 / 2 := by simp [rCenter]
      exact ⟨by rw [e1]; norm_num, by rw [e2]; norm_num, by rw [e2]; norm_num⟩
    have hCg : lgate L ρ a (1 + rCenter) ∈ C := by
      refine hCs ⟨_, ⟨im_gpt_pos hρ h1r, ?_, hn _ ⟨h1r.1, h1r.2.1.le, h1r.2.2.le⟩⟩, rfl⟩
      have e1 : (1 + rCenter).re = 1 := by simp [rCenter]
      rw [norm_gpt hρ, e1, mul_one]
      exact lt_mul_of_one_lt_right hρ (Real.one_lt_exp_iff.2 (mul_pos Real.pi_pos ha))
    have hsub : C ⊆ closure half \ lgate L ρ a '' transverse := fun x hx => by
      refine ⟨hCh hx, fun k => ?_⟩
      rw [lwall_eq hρ] at k
      exact disjoint_left.1 hCw hx k
    exact hC.subset_connectedComponentIn hCg hsub hCp
  · rw [hcom]
    have hw1 : ‖w‖ < 1 := (hw.trans_lt hr).trans h1
    have hw2 : w ∈ closure (sec 0 ρ) := mem_closure_sec le_rfl hρ hi ⟨norm_nonneg w, (hw.trans_lt hr).le⟩
    have hw3 : w ∈ closure (upd ρ) := closure_mono sec_sub_upd hw2
    exact ((lsph_cont h).continuousAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hw1))).continuousWithinAt.mem_closure_image hw3
  · rw [hexc]
    rintro ⟨z, hz, e⟩
    have := lsph_inj h (hn z hz) ((hw.trans_lt hr).trans h1) e
    rw [← this] at hw
    exact lt_irrefl _ ((hw.trans_lt hin).trans (norm_gpt_mem hρ ha hz).1)

end IGBlueprint.Lib.N11_4Rga
