import IGBlueprint.Lib.N36_3Disk
import IGBlueprint.Lib.N28_2AccessBoundary
import IGBlueprint.Lib.N21_3ModeRad
import IGBlueprint.Lib.N31_6

/-!
# Node 36.3: completions from one chord

The arcs of turns of a valid branch are nontrivial, by capacity (`arc_nontrivial`). So if all arcs
of the same birth are prefixes of one chord, and arcs end arbitrarily close to the birth point,
their least common extension completes the turn (`completes_of_chord`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Function
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N36_3

open IGBlueprint IGBlueprint.Lib

local notation "I" => unitInterval

/-- Capacity strictly grows, so the domain strictly shrinks. -/
theorem radialDomain_ne {W : Angle} {s t : ℝ≥0} (hs : diskGenerated W s) (ht : diskGenerated W t)
    (hst : s < t) : radialDomain W t ≠ radialDomain W s := by
  intro e
  obtain ⟨-, hfs, hbs, his, hds, hUs⟩ := hs
  obtain ⟨-, hft, hbt, hit, hdt, -⟩ := ht
  rw [e] at hbt hit
  set U := radialDomain W s with hU
  set f := radialInv W s with hf
  set g := radialInv W t with hg
  have hD : D = ball (0 : ℂ) 1 := rfl
  have h0D : (0 : ℂ) ∈ D := mem_ball_self one_pos
  have h0U : (0 : ℂ) ∈ U := by
    have hx : f 0 ∈ connectedComponentIn (D \ radialTip W '' Icc 0 s) 0 := hUs ▸ hbs.mapsTo h0D
    have h1 := connectedComponentIn_nonempty_iff.1 ⟨_, hx⟩
    exact hUs.symm ▸ mem_connectedComponentIn h1
  have hf0 : f 0 = 0 := by
    have h1 := his.2 h0U
    rwa [N21_3.radialMap_zero] at h1
  have hg0 : radialMap W t 0 = 0 := N21_3.radialMap_zero W t
  have hinv : EqOn (radialMap W t) (invFunOn g D) U := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hbt.surjOn hy
    have h1 : radialMap W t (g x) = x := hit.1 hx
    rw [h1]
    exact (hbt.injOn.leftInvOn_invFunOn hx).symm
  have hgU : DifferentiableOn ℂ (radialMap W t) U := by
    have h1 := N28_2.differentiableOn_invFunOn_ball hft hbt.injOn
    rw [← hD, hbt.image_eq] at h1
    exact h1.congr hinv
  set ψ := radialMap W t ∘ f with hψ
  have hψd : DifferentiableOn ℂ ψ D := hgU.comp hfs hbs.mapsTo
  have hψm : MapsTo ψ D D := fun x hx => by
    obtain ⟨y, hy, he⟩ := hbt.surjOn (hbs.mapsTo hx)
    have h1 : radialMap W t (g y) = y := hit.1 hy
    show radialMap W t (f x) ∈ D
    rw [← he, h1]
    exact hy
  have hψ0 : ψ 0 = 0 := by
    show radialMap W t (f 0) = 0
    rw [hf0, hg0]
  have hle : ‖deriv ψ 0‖ ≤ 1 := by
    refine Complex.norm_deriv_le_one_of_mapsTo_ball hψd (fun x hx => ?_) one_pos
    rw [hψ0]
    exact ball_subset_closedBall (hψm hx)
  have hne : ∀ r : ℝ, (Real.exp r : ℂ) ≠ 0 := fun r =>
    Complex.ofReal_ne_zero.2 (Real.exp_pos r).ne'
  have hfd : HasDerivAt f (deriv f 0) 0 :=
    (hfs.differentiableAt (isOpen_ball.mem_nhds h0D)).hasDerivAt
  have hsd : HasDerivAt (radialMap W s) (Real.exp s : ℂ) (f 0) := by
    rw [hf0, ← hds]
    exact (differentiableAt_of_deriv_ne_zero (hds ▸ hne s)).hasDerivAt
  have htd : HasDerivAt (radialMap W t) (Real.exp t : ℂ) (f 0) := by
    rw [hf0, ← hdt]
    exact (differentiableAt_of_deriv_ne_zero (hdt ▸ hne t)).hasDerivAt
  have h1 : (Real.exp s : ℂ) * deriv f 0 = 1 := by
    refine (hsd.comp 0 hfd).unique ((hasDerivAt_id (0 : ℂ)).congr_of_eventuallyEq ?_)
    filter_upwards [isOpen_ball.mem_nhds h0D] with x hx
    exact his.1 hx
  have h2 : deriv ψ 0 = (Real.exp t : ℂ) * deriv f 0 := (htd.comp 0 hfd).deriv
  have h3 : ‖deriv f 0‖ = (Real.exp s)⁻¹ := by
    have h4 := congrArg norm h1
    rw [norm_mul, norm_one, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at h4
    exact eq_inv_of_mul_eq_one_right h4
  rw [h2, norm_mul, h3, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    ← div_eq_mul_inv, div_le_one (Real.exp_pos _), Real.exp_le_exp] at hle
  exact (NNReal.coe_lt_coe.2 hst).not_ge hle

theorem tip_not_const {r : Radial} (hl : r.life = ⊤) (hv : r.valid) {s t : ℝ≥0} (hst : s < t) :
    ∃ u ∈ Icc s t, r.tip u ≠ r.tip s := by
  by_contra h
  push Not at h
  have hg : ∀ x : ℝ≥0, diskGenerated r.W x := fun x =>
    hv.2 x (by rw [hl]; exact ENNReal.coe_lt_top)
  have himg : radialTip r.W '' Icc 0 t = radialTip r.W '' Icc 0 s := by
    refine Subset.antisymm ?_ (image_mono (Icc_subset_Icc le_rfl hst.le))
    rintro _ ⟨x, hx, rfl⟩
    rcases le_total x s with hxs | hxs
    · exact ⟨x, ⟨hx.1, hxs⟩, rfl⟩
    · exact ⟨s, ⟨bot_le, le_rfl⟩, (h x ⟨hxs, hx.2⟩).symm⟩
  refine radialDomain_ne (hg s) (hg t) hst ?_
  rw [(hg t).2.2.2.2.2, (hg s).2.2.2.2.2, himg]

theorem diskToHalf_pt_injective {u : ℂ} (hu : u ∈ H) :
    Injective fun v => diskToHalf u (pt v) := by
  have key : ∀ v : ℂ, diskToHalf u (pt v) =
      if v = 1 then pole else pt ((u - v*star u)/(1-v)) := fun v => rfl
  intro a b h
  simp only [key] at h
  split_ifs at h with ha hb hb
  · rw [ha, hb]
  · exact absurd h.symm (OnePoint.coe_ne_infty _)
  · exact absurd h (OnePoint.coe_ne_infty _)
  · have h1 := OnePoint.coe_injective h
    rw [div_eq_div_iff (sub_ne_zero.2 (Ne.symm ha)) (sub_ne_zero.2 (Ne.symm hb))] at h1
    have h2 : (u - star u) * (a - b) = 0 := by linear_combination h1
    rcases mul_eq_zero.1 h2 with h3 | h3
    · have h4 := congrArg Complex.im (sub_eq_zero.1 h3)
      rw [Complex.star_def, Complex.conj_im] at h4
      have h5 : (0 : ℝ) < u.im := hu
      linarith
    · exact sub_eq_zero.1 h3

variable (K : ℝ) (w : Word) (i : ℕ) (z : SeedList) (h : HField)

theorem arc_nontrivial (a : Excursion) (hz : inHalf z)
    (hr : (radialTarget K w (z a.index) h).life = ⊤ ∧ (radialTarget K w (z a.index) h).valid)
    (hst : a.s < a.t) : (arcAt K w z h a).Nontrivial := by
  have hu : z a.index ∈ H := hz.1.1 (mem_range_self _)
  set r := radialTarget K w (z a.index) h with hr'
  set u := z a.index with hu'
  have hc : Continuous fun x : ℝ => diskToHalf u (pt (r.tip (a.s+(a.t-a.s)*x.toNNReal))) :=
    (continuous_branch hu hr.1 hr.2).comp
      (continuous_const.add (continuous_const.mul continuous_real_toNNReal))
  have htr : (arcAt K w z h a).trace =
      (fun x : ℝ => diskToHalf u (pt (r.tip (a.s+(a.t-a.s)*x.toNNReal)))) '' I :=
    N5_2.trace_ofFun hc.continuousOn
  have hmem : ∀ v ∈ Icc a.s a.t, diskToHalf u (pt (r.tip v)) ∈ (arcAt K w z h a).trace := by
    intro v hv
    rw [htr]
    have hd : 0 < a.t - a.s := tsub_pos_of_lt hst
    refine ⟨(((v - a.s)/(a.t - a.s) : ℝ≥0) : ℝ), ⟨NNReal.coe_nonneg _, ?_⟩, ?_⟩
    · exact_mod_cast (div_le_one hd).2 (tsub_le_tsub_right hv.2 _)
    · show diskToHalf u (pt (r.tip (a.s + (a.t-a.s) * (((v - a.s)/(a.t - a.s) : ℝ≥0) : ℝ).toNNReal))) = _
      rw [Real.toNNReal_coe, mul_div_cancel₀ _ hd.ne', add_tsub_cancel_of_le hv.1]
  obtain ⟨v, hv, hne⟩ := tip_not_const hr.1 hr.2 hst
  exact ⟨_, hmem v hv, _, hmem a.s ⟨le_rfl, hst.le⟩,
    fun e => hne (diskToHalf_pt_injective hu e)⟩

/-- All arcs of one birth lie on one chord: the content of target invariance. -/
def CommonChord : Prop :=
  ∀ a, occursAt K w i z h a →
    ∃ c : Curve, ∀ b, occursAt K w i z h b → sameBirthAt K w z h a b → (arcAt K w z h b).Prefix c

/-- Arcs of one birth extend each other to ends arbitrarily close to the birth point. -/
def ChordCloses : Prop :=
  ∀ a b, occursAt K w i z h a → occursAt K w i z h b → sameBirthAt K w z h a b →
    ∀ O : Set Sph, IsOpen O → (arcAt K w z h a).start ∈ O →
      ∃ b', occursAt K w i z h b' ∧ sameBirthAt K w z h a b' ∧
        (arcAt K w z h b).Prefix (arcAt K w z h b') ∧ (arcAt K w z h b').finish ∈ O

theorem completes_of_chord (hz : inHalf z)
    (hr : ∀ q, (radialTarget K w (z q) h).life = ⊤ ∧ (radialTarget K w (z q) h).valid)
    (hc : CommonChord K w i z h) (hcl : ChordCloses K w i z h) : Completed K w i z h := by
  intro a ha
  obtain ⟨c, hc⟩ := hc a ha
  have hnt := arc_nontrivial K w z h a hz (hr a.index) ha.1
  have href : (arcAt K w z h a).Prefix (arcAt K w z h a) :=
    ⟨1, ⟨zero_le_one, le_rfl⟩, StrongMarkov.part_zero_one' _⟩
  have haa : sameBirthAt K w z h a a :=
    ⟨rfl, _, hnt, href, href⟩
  set S := {p : Curve | ∃ b, occursAt K w i z h b ∧ sameBirthAt K w z h a b ∧
    p = arcAt K w z h b} with hS
  have haS : arcAt K w z h a ∈ S := ⟨a, ha, haa, rfl⟩
  obtain ⟨l, -, hlnt, hsub, hcov⟩ := sup_prefix c S
    (by rintro p ⟨b, hb, hs, rfl⟩; exact hc b hb hs) ⟨_, haS, hnt⟩
  have hpstart : ∀ p d : Curve, p.Prefix d → p.start = d.start := by
    rintro p d ⟨t, -, rfl⟩
    rw [N31_6.start_part]
    rfl
  have hstart : l.start = (arcAt K w z h a).start := (hpstart _ _ (hsub _ haS)).symm
  refine ⟨l, ?_, hlnt, fun b hb hs => hsub _ ⟨b, hb, hs, rfl⟩, fun p hp => ?_⟩
  swap
  · obtain ⟨q, ⟨b, hb, hs, rfl⟩, hpq⟩ := hcov p hp
    exact ⟨b, hb, hs, hpq⟩
  by_contra hne
  obtain ⟨V, O, hV, hO, hfV, hsO, hdisj⟩ := t2_separation (Ne.symm hne)
  have hL : 0 < N1_1.Lc l := Lc_pos_of_nontrivial hlnt
  have hnhd : ∀ᶠ x in 𝓝[I] (1 : ℝ), l.run x ∈ V :=
    ((N1_2.continuousOn_run l) 1 ⟨zero_le_one, le_rfl⟩).eventually (hV.mem_nhds hfV)
  obtain ⟨ε, hε, hsubV⟩ := Metric.mem_nhdsWithin_iff.1 hnhd
  set x := max (0 : ℝ) (1 - ε/2) with hx
  have hxI : x ∈ I := ⟨le_max_left _ _, max_le zero_le_one (by linarith)⟩
  have hx1 : x < 1 := max_lt one_pos (by linarith)
  have hstrict : Curve.StrictPrefix (l.part 0 x) l := by
    refine ⟨StrongMarkov.prefix_self_part hxI, fun e => ?_⟩
    have := congrArg N1_1.Lc e
    rw [N1_1.Lc_part l hxI] at this
    exact hx1.ne (mul_right_cancel₀ hL.ne' (this.trans (one_mul _).symm))
  obtain ⟨_, ⟨b, hb, hs, rfl⟩, hpq⟩ := hcov _ hstrict
  obtain ⟨b', hb', hs', hbb', hfin⟩ := hcl a b ha hb hs O hO (hstart ▸ hsO)
  obtain ⟨u, hu, e⟩ := hsub _ ⟨b', hb', hs', rfl⟩
  obtain ⟨v, hv, e'⟩ := StrongMarkov.prefix_trans hpq hbb'
  rw [← e, N1_1.part_part l hu hv] at e'
  have hlen := congrArg N1_1.Lc e'
  rw [N1_1.Lc_part l (unitInterval.mul_mem hu hv), N1_1.Lc_part l hxI] at hlen
  have huv : u * v = x := mul_right_cancel₀ hL.ne' hlen
  have hxu : x ≤ u := huv ▸ mul_le_of_le_one_right hu.1 hv.2
  have hmem : l.run u ∈ V := by
    refine hsubV ⟨?_, hu⟩
    have h1 : 1 - ε/2 ≤ u := (le_max_right _ _).trans hxu
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hu.2]
  rw [← e, N31_6.finish_part] at hfin
  exact disjoint_left.1 hdisj hmem hfin

end IGBlueprint.Lib.N36_3
