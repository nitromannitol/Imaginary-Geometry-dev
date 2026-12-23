import IGBlueprint.Lib.N47_2FinCov

/-!
# Node 47.4: a branch of the logarithm on a path which ends at zero

`γ` is a path in the closed unit disc which ends at zero and is not zero before. The complement of its range is connected and zero is in its closure.

* `exists_tail_branch`: the logarithm has a continuous branch on the range without zero.
* `tail_conn`: the complement (in the plane) of the image of this branch is connected.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (Branch exists_branch)

/-- A path to zero whose range does not separate zero from infinity. -/
structure Down (γ : ℝ → ℂ) : Prop where
  cont : ContinuousOn γ (Icc 0 1)
  one : γ 1 = 0
  ne : ∀ t ∈ Ico (0 : ℝ) 1, γ t ≠ 0
  conn : IsPreconnected (pt '' (γ '' Icc 0 1))ᶜ
  near : pt 0 ∈ closure (pt '' (γ '' Icc 0 1))ᶜ
  disc : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ ≤ 1

namespace Down

variable {γ : ℝ → ℂ} (h : Down γ)
include h

omit h in
theorem sub {T : ℝ} (hT : T ∈ Ico (0 : ℝ) 1) : Icc 0 T ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl hT.2.le

theorem branch {T : ℝ} (hT : T ∈ Ico (0 : ℝ) 1) : ∃ L, Branch L (γ '' Icc 0 T) := by
  refine exists_branch (isCompact_Icc.image_of_continuousOn (h.cont.mono (sub hT))) ?_
  set S : Set Sph := insert (pt 0) (pt '' (γ '' Icc 0 1))ᶜ with hS
  have h1 : IsPreconnected S := h.conn.subset_closure (subset_insert _ _) (insert_subset h.near subset_closure)
  have h2 : S ⊆ (pt '' (γ '' Icc 0 T))ᶜ := by
    refine insert_subset ?_ (compl_subset_compl.2 (image_mono (image_mono (sub hT))))
    rintro ⟨_, ⟨t, ht, rfl⟩, e⟩
    exact h.ne t ⟨ht.1, ht.2.trans_lt hT.2⟩ (OnePoint.coe_injective e)
  have h3 : pole ∈ S := Or.inr (by rintro ⟨z, -, e⟩; exact OnePoint.coe_ne_infty z e)
  exact fun h4 => h4 (h1.subset_connectedComponentIn h3 h2 (mem_insert _ _))

/-- Two branches which agree at the beginning agree. -/
theorem uniq {L L' : ℂ → ℂ} {T : ℝ} (hT : T ∈ Ico (0 : ℝ) 1) (hL : Branch L (γ '' Icc 0 T)) (hL' : Branch L' (γ '' Icc 0 T))
    (h0 : L (γ 0) = L' (γ 0)) : EqOn L L' (γ '' Icc 0 T) := by
  have h2pi : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hc := h.cont.mono (sub hT)
  have hm : ∀ t ∈ Icc 0 T, γ t ∈ γ '' Icc 0 T := fun t ht => mem_image_of_mem _ ht
  rintro _ ⟨t, ht, rfl⟩
  have hconst : (L (γ t) - L' (γ t)) / (2 * π * Complex.I) = (L (γ 0) - L' (γ 0)) / (2 * π * Complex.I) := by
    refine isPreconnected_Icc.constant_of_mapsTo (f := fun v => (L (γ v) - L' (γ v)) / (2 * π * Complex.I))
      Complex.isClosedEmbedding_intCast.isInducing.isDiscrete_range ?_ (fun v hv => ?_) ht ⟨le_rfl, hT.1⟩
    · exact ((hL.cont.comp hc hm).sub (hL'.cont.comp hc hm)).div_const _
    · obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (show Complex.exp (L (γ v) - L' (γ v)) = 1 by
        rw [Complex.exp_sub, hL.exp _ (hm v hv), hL'.exp _ (hm v hv), div_self (h.ne v ⟨hv.1, hv.2.trans_lt hT.2⟩)])
      exact ⟨n, by simp only [hn, mul_div_cancel_right₀ _ h2pi]⟩
  rw [h0, sub_self, zero_div, div_eq_zero_iff, or_iff_left h2pi, sub_eq_zero] at hconst
  exact hconst

/-- Late times are near zero, and only these. -/
theorem early {ε : ℝ} (hε : 0 < ε) : ∃ T ∈ Ico (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ε ≤ ‖γ t‖ → t ≤ T := by
  have h1 := Metric.continuousOn_iff.1 h.cont 1 ⟨zero_le_one, le_rfl⟩ ε hε
  obtain ⟨δ, hδ, h2⟩ := h1
  refine ⟨max 0 (1 - δ), ⟨le_max_left _ _, max_lt one_pos (by linarith)⟩, fun t ht hn => ?_⟩
  by_contra hc
  have h3 := (max_lt_iff.1 (not_le.1 hc)).2
  have h4 := h2 t ht (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith [ht.2]⟩)
  rw [h.one, dist_zero_right] at h4
  linarith

/-- **A branch of the logarithm on the range without zero.** -/
theorem exists_tail_branch {w₀ : ℂ} (hw : Complex.exp w₀ = γ 0) :
    ∃ L : ℂ → ℂ, ContinuousOn L (γ '' Icc 0 1 \ {0}) ∧ (∀ z ∈ γ '' Icc 0 1 \ {0}, Complex.exp (L z) = z) ∧ L (γ 0) = w₀ := by
  have key : ∀ T : Ico (0 : ℝ) 1, ∃ L, Branch L (γ '' Icc 0 T.1) ∧ L (γ 0) = w₀ := fun T => by
    obtain ⟨L, hL⟩ := h.branch T.2
    have h0 : γ 0 ∈ γ '' Icc 0 T.1 := mem_image_of_mem _ ⟨le_rfl, T.2.1⟩
    refine ⟨_, hL.shift (c := w₀ - L (γ 0)) ?_, by ring⟩
    rw [Complex.exp_sub, hw, hL.exp _ h0, div_self (hL.ne _ h0)]
  choose B hB hB0 using key
  have hmono : ∀ S T : Ico (0 : ℝ) 1, S.1 ≤ T.1 → EqOn (B S) (B T) (γ '' Icc 0 S.1) := fun S T hST =>
    h.uniq S.2 (hB S) ⟨isCompact_Icc.image_of_continuousOn (h.cont.mono (sub S.2)),
      (hB T).cont.mono (image_mono (Icc_subset_Icc le_rfl hST)), fun z hz => (hB T).exp z (image_mono (Icc_subset_Icc le_rfl hST) hz)⟩
      ((hB0 S).trans (hB0 T).symm)
  have hex : ∀ z ∈ γ '' Icc 0 1 \ {0}, ∃ T : Ico (0 : ℝ) 1, z ∈ γ '' Icc 0 T.1 := by
    rintro _ ⟨⟨t, ht, rfl⟩, hz⟩
    have h1 : t < 1 := lt_of_le_of_ne ht.2 fun e => hz (by rw [e]; exact h.one)
    exact ⟨⟨t, ht.1, h1⟩, mem_image_of_mem _ ⟨ht.1, le_rfl⟩⟩
  classical
  let L : ℂ → ℂ := fun z => if hz : ∃ T : Ico (0 : ℝ) 1, z ∈ γ '' Icc 0 T.1 then B hz.choose z else 0
  have hL : ∀ T : Ico (0 : ℝ) 1, EqOn L (B T) (γ '' Icc 0 T.1) := fun T z hz => by
    have hz' : ∃ T : Ico (0 : ℝ) 1, z ∈ γ '' Icc 0 T.1 := ⟨T, hz⟩
    have e : L z = B hz'.choose z := dite_eq_left hz'
    rw [e]
    rcases le_total hz'.choose.1 T.1 with h1 | h1
    · exact hmono _ _ h1 hz'.choose_spec
    · exact (hmono _ _ h1 hz).symm
  refine ⟨L, fun z hz => ?_, fun z hz => ?_, ?_⟩
  · have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz.2
    obtain ⟨T, hT, h1⟩ := h.early (half_pos hz0)
    have h2 : ∀ᶠ y in 𝓝[γ '' Icc 0 1 \ {0}] z, y ∈ γ '' Icc 0 T := by
      have h3 : ∀ᶠ y in 𝓝 z, ‖z‖ / 2 < ‖y‖ := continuous_norm.continuousAt.eventually (lt_mem_nhds (half_lt_self hz0))
      filter_upwards [mem_nhdsWithin_of_mem_nhds h3, self_mem_nhdsWithin] with y hy hy'
      obtain ⟨⟨t, ht, rfl⟩, -⟩ := hy'
      exact ⟨t, ⟨ht.1, h1 t ht (le_of_lt hy)⟩, rfl⟩
    have hzT : z ∈ γ '' Icc 0 T := h2.self_of_nhdsWithin hz
    have h4 : ContinuousWithinAt (B ⟨T, hT⟩) (γ '' Icc 0 1 \ {0}) z := ((hB ⟨T, hT⟩).cont z hzT).mono_of_mem_nhdsWithin h2
    exact h4.congr_of_eventuallyEq (h2.mono fun y hy => hL ⟨T, hT⟩ hy) (hL ⟨T, hT⟩ hzT)
  · obtain ⟨T, hT⟩ := hex z hz
    rw [hL T hT, (hB T).exp z hT]
  · have h0 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
    rw [hL ⟨0, h0⟩ (mem_image_of_mem _ ⟨le_rfl, le_rfl⟩), hB0]

/-- The plane without the image of the branch. -/
def Free (γ : ℝ → ℂ) (L : ℂ → ℂ) : Set ℂ := (L '' (γ '' Icc 0 1 \ {0}))ᶜ

variable {L : ℂ → ℂ} (hc : ContinuousOn L (γ '' Icc 0 1 \ {0})) (he : ∀ z ∈ γ '' Icc 0 1 \ {0}, Complex.exp (L z) = z)
include hc he

/-- The image of the branch is closed in the plane. -/
theorem closed_img : IsClosed (L '' (γ '' Icc 0 1 \ {0})) := by
  rw [← isSeqClosed_iff_isClosed]
  intro y w hy hw
  have hE : IsCompact (γ '' Icc 0 1) := isCompact_Icc.image_of_continuousOn h.cont
  have h1 : Tendsto (fun n => Complex.exp (y n)) atTop (𝓝 (Complex.exp w)) := (Complex.continuous_exp.tendsto w).comp hw
  have h2 : ∀ n, Complex.exp (y n) ∈ γ '' Icc 0 1 \ {0} ∧ L (Complex.exp (y n)) = y n := fun n => by
    obtain ⟨z, hz, e⟩ := hy n
    rw [← e, he z hz]; exact ⟨hz, rfl⟩
  have h3 : Complex.exp w ∈ γ '' Icc 0 1 \ {0} := ⟨hE.isClosed.mem_of_tendsto h1 (Eventually.of_forall fun n => (h2 n).1.1), Complex.exp_ne_zero w⟩
  refine ⟨_, h3, tendsto_nhds_unique ((hc _ h3).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h1, Eventually.of_forall fun n => (h2 n).1⟩)) ?_⟩
  exact hw.congr fun n => (h2 n).2.symm

/-- **The complement of the image of the branch is connected.** -/
theorem tail_conn : IsConnected (Free γ L) := by
  have hF := h.closed_img hc he
  have hO : IsOpen (Free γ L) := hF.isOpen_compl
  have hneg : ∀ w ∈ L '' (γ '' Icc 0 1 \ {0}), w.re ≤ 0 := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨t, ht, e⟩ := hz.1
    have h1 : ‖Complex.exp (L z)‖ ≤ 1 := by rw [he z hz, ← e]; exact h.disc t ht
    rw [Complex.norm_exp] at h1
    exact Real.exp_le_one_iff.1 h1
  have hR : IsPreconnected {w : ℂ | 0 < w.re} := (convex_halfSpace_re_gt 0).isPreconnected
  have hRF : {w : ℂ | 0 < w.re} ⊆ Free γ L := fun w hw h1 => (hneg w h1).not_gt hw
  have h1R : (1 : ℂ) ∈ {w : ℂ | 0 < w.re} := by simp
  suffices key : ∀ w ∈ Free γ L, w ∈ connectedComponentIn (Free γ L) 1 by
    have e : Free γ L = connectedComponentIn (Free γ L) 1 := Subset.antisymm key (connectedComponentIn_subset _ _)
    rw [e]; exact isConnected_connectedComponentIn_iff.2 (hRF h1R)
  intro w hw
  by_contra hn
  set V := connectedComponentIn (Free γ L) w with hV
  have hwV : w ∈ V := mem_connectedComponentIn hw
  have hVo : IsOpen V := hO.connectedComponentIn
  have hVre : ∀ v ∈ V, v.re ≤ 0 := fun v hv => by
    by_contra h1
    have h2 : v ∈ connectedComponentIn (Free γ L) 1 := hR.subset_connectedComponentIn h1R hRF (not_le.1 h1)
    rw [connectedComponentIn_eq h2, ← connectedComponentIn_eq hv] at hn
    exact hn hwV
  have hfr : ∀ v ∈ closure V, v ∉ V → v ∈ L '' (γ '' Icc 0 1 \ {0}) := fun v hv hv' => by
    by_contra h1
    obtain ⟨y, h2, h3⟩ := _root_.mem_closure_iff.1 hv _ (hO.connectedComponentIn (x := v)) (mem_connectedComponentIn h1)
    apply hv'
    rw [hV, connectedComponentIn_eq h3, ← connectedComponentIn_eq h2]
    exact mem_connectedComponentIn h1
  have hEc : IsClosed (pt '' (γ '' Icc 0 1)) := ((isCompact_Icc.image_of_continuousOn h.cont).image OnePoint.continuous_coe).isClosed
  -- the exponential maps the component into the path
  have hsub : ∀ v ∈ V, Complex.exp v ∈ γ '' Icc 0 1 := by
    by_contra hnn
    push Not at hnn
    obtain ⟨v, hv, hvE⟩ := hnn
    set T : Set Sph := pt '' (Complex.exp '' V) with hT
    have hTo : IsOpen T := OnePoint.isOpenEmbedding_coe.isOpenMap _ (Complex.isOpenMap_exp _ hVo)
    have h1 : (pt '' (γ '' Icc 0 1))ᶜ ⊆ T := by
      refine N14_1.subset_of_frontier h.conn hTo (fun x hx hxf => ?_) ⟨pt (Complex.exp v), ?_, ⟨_, ⟨v, hv, rfl⟩, rfl⟩⟩
      · rw [hTo.frontier_eq] at hxf
        have hTc : T ⊆ pt '' closedBall 0 1 := by
          rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
          refine ⟨_, ?_, rfl⟩
          rw [mem_closedBall_zero_iff, Complex.norm_exp]; exact Real.exp_le_one_iff.2 (hVre q hq)
        obtain ⟨q, -, rfl⟩ := closure_minimal hTc ((isCompact_closedBall (0 : ℂ) 1).image OnePoint.continuous_coe).isClosed hxf.1
        have hq0 : q ≠ 0 := fun e => hx ⟨γ 1, ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, by rw [h.one, e]⟩
        have hqo : IsOpen (pt ⁻¹' (pt '' (γ '' Icc 0 1))ᶜ) := hEc.isOpen_compl.preimage OnePoint.continuous_coe
        -- a small disc about a logarithm of the point
        set a := Complex.log q with ha
        have hea : Complex.exp a = q := Complex.exp_log hq0
        obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hqo.preimage Complex.continuous_exp) a (by
          show pt (Complex.exp a) ∈ (pt '' (γ '' Icc 0 1))ᶜ; rw [hea]; exact hx)
        have hnb : pt '' (Complex.exp '' ball a δ) ∈ 𝓝 (pt q) :=
          (OnePoint.isOpenEmbedding_coe.isOpenMap _ (Complex.isOpenMap_exp _ isOpen_ball)).mem_nhds ⟨q, ⟨a, mem_ball_self hδ, hea⟩, rfl⟩
        obtain ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, ⟨_, ⟨v', hv', rfl⟩, h2⟩⟩ := mem_closure_iff_nhds.1 hxf.1 _ hnb
        obtain ⟨n, hn'⟩ := Complex.exp_eq_exp_iff_exists_int.1 (OnePoint.coe_injective h2)
        have h3 : IsPreconnected (ball (a + n * (2 * π * Complex.I)) δ) := (convex_ball _ _).isPreconnected
        have hexpn : ∀ y : ℂ, Complex.exp (y - n * (2 * π * Complex.I)) = Complex.exp y := fun y => by
          rw [Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]
        have h4 : ball (a + n * (2 * π * Complex.I)) δ ⊆ Free γ L := by
          rintro y hy ⟨z, hz, rfl⟩
          have h5 : L z - n * (2 * π * Complex.I) ∈ ball a δ := by
            rw [mem_ball, dist_eq_norm] at hy ⊢; convert hy using 2; ring
          have h6 := hball h5
          refine h6 ⟨z, hz.1, ?_⟩
          rw [hexpn, he z hz]
        have h5 : v' ∈ ball (a + n * (2 * π * Complex.I)) δ := by
          rw [hn', mem_ball, dist_eq_norm] at *; convert hp using 2; ring
        have h6 : ball (a + n * (2 * π * Complex.I)) δ ⊆ V := by
          rw [hV, connectedComponentIn_eq hv']; exact h3.subset_connectedComponentIn h5 h4
        refine hxf.2 ⟨q, ⟨_, h6 (mem_ball_self hδ), ?_⟩, rfl⟩
        rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, hea]
      · rintro ⟨z, hz, e⟩; exact hvE (OnePoint.coe_injective e ▸ hz)
    obtain ⟨z, -, e⟩ := h1 (show pole ∈ (pt '' (γ '' Icc 0 1))ᶜ from by rintro ⟨z, -, e⟩; exact OnePoint.coe_ne_infty z e)
    exact OnePoint.coe_ne_infty z e
  have hsub' : ∀ v ∈ closure V, Complex.exp v ∈ γ '' Icc 0 1 \ {0} := fun v hv => by
    by_cases h1 : v ∈ V
    · exact ⟨hsub v h1, Complex.exp_ne_zero v⟩
    · obtain ⟨z, hz, rfl⟩ := hfr v hv h1; rw [he z hz]; exact hz
  obtain ⟨v₀, hv₀, hv₀'⟩ : ∃ v ∈ closure V, v ∉ V := by
    by_contra h1
    push Not at h1
    rcases isClopen_iff.1 ⟨isClosed_of_closure_subset h1, hVo⟩ with h3 | h3
    · rw [h3] at hwV; exact hwV
    · have := hVre 1 (h3 ▸ mem_univ _); simp at this; linarith
  have h2pi : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hconst : (w - L (Complex.exp w)) / (2 * π * Complex.I) = (v₀ - L (Complex.exp v₀)) / (2 * π * Complex.I) := by
    have hpre : IsPreconnected (closure V) := isPreconnected_connectedComponentIn.closure
    refine hpre.constant_of_mapsTo (f := fun v => (v - L (Complex.exp v)) / (2 * π * Complex.I))
      Complex.isClosedEmbedding_intCast.isInducing.isDiscrete_range ?_ (fun v hv => ?_) (subset_closure hwV) hv₀
    · exact (continuousOn_id.sub (hc.comp Complex.continuous_exp.continuousOn hsub')).div_const _
    · obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (show Complex.exp (v - L (Complex.exp v)) = 1 by
        rw [Complex.exp_sub, he _ (hsub' v hv), div_self (Complex.exp_ne_zero _)])
      exact ⟨n, by simp only [hn, mul_div_cancel_right₀ _ h2pi]⟩
  have hv0 : v₀ - L (Complex.exp v₀) = 0 := by
    obtain ⟨z, hz, rfl⟩ := hfr v₀ hv₀ hv₀'; rw [he z hz, sub_self]
  rw [hv0, zero_div, div_eq_zero_iff, or_iff_left h2pi, sub_eq_zero] at hconst
  exact hw ⟨_, hsub' w (subset_closure hwV), hconst.symm⟩

end Down

end IGBlueprint.Lib.N47_4Fin
