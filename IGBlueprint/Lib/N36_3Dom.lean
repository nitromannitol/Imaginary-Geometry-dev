import IGBlueprint.Lib.N36_3Chord
import IGBlueprint.Lib.N36_3Fill
import IGBlueprint.Lib.N36_3Prefix
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N1_1Link
import IGBlueprint.Lib.N1_1Access
import IGBlueprint.Lib.N27_5TravelRuns
import IGBlueprint.Lib.SphereTopology
import IGBlueprint.Lib.N4_6Lifted

/-!
# Node 36.3: birth domains

For valid branches, each completed loop lies in the closure of the component of the complement of
its stem that holds the probe (`trace_subset_birthDom`), and that component is a branch domain
(`isBranchDom_birthDom`). So `TreeStructure` follows from the reading of the other probes
(`treeStructure_of_reading`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Function
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N36_3

open IGBlueprint IGBlueprint.Lib

local notation "I" => unitInterval

variable (K : ℝ) (w : Word) (i : ℕ) (z : SeedList) (h : HField)

theorem zero_mem_radialDomain {W : Angle} {s : ℝ≥0} (hg : diskGenerated W s) :
    (0 : ℂ) ∈ radialDomain W s := by
  obtain ⟨-, -, hbs, -, -, hUs⟩ := hg
  have hx : radialInv W s 0 ∈ connectedComponentIn (D \ radialTip W '' Icc 0 s) 0 :=
    hUs ▸ hbs.mapsTo (mem_ball_self one_pos)
  exact hUs.symm ▸ mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, hx⟩)

/-- The component of the complement of the stem that holds the probe. -/
def birthDom (a : Excursion) : Set Sph :=
  connectedComponentIn (half \ (stemAt K w z h a).trace) (pt (z a.index))

theorem pieceAt_trace (hz : inHalf z) (a : Excursion)
    (hr : (radialTarget K w (z a.index) h).life = ⊤ ∧ (radialTarget K w (z a.index) h).valid)
    {s t : ℝ≥0} (hst : s ≤ t) :
    (pieceAt K w z h a s t).trace =
      (fun v => diskToHalf (z a.index) (pt ((radialTarget K w (z a.index) h).tip v))) '' Icc s t := by
  have hu : z a.index ∈ H := hz.1.1 (mem_range_self _)
  set r := radialTarget K w (z a.index) h with hr'
  set u := z a.index with hu'
  have hc : Continuous fun x : ℝ => diskToHalf u (pt (r.tip (s+(t-s)*x.toNNReal))) :=
    (continuous_branch hu hr.1 hr.2).comp
      (continuous_const.add (continuous_const.mul continuous_real_toNNReal))
  have htr : (pieceAt K w z h a s t).trace =
      (fun x : ℝ => diskToHalf u (pt (r.tip (s+(t-s)*x.toNNReal)))) '' I :=
    N5_2.trace_ofFun hc.continuousOn
  rw [htr]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨_, ⟨le_self_add, ?_⟩, rfl⟩
    calc s + (t-s)*x.toNNReal ≤ s + (t-s)*1 := by
            gcongr
            exact Real.toNNReal_le_one.2 hx.2
      _ = t := by rw [mul_one, add_tsub_cancel_of_le hst]
  · rintro _ ⟨v, hv, rfl⟩
    have hle : v - s ≤ t - s := tsub_le_tsub_right hv.2 _
    refine ⟨(((v - s)/(t - s) : ℝ≥0) : ℝ), ⟨NNReal.coe_nonneg _, ?_⟩, ?_⟩
    · exact_mod_cast div_le_one_of_le₀ hle zero_le'
    · show diskToHalf u (pt (r.tip (s + (t-s) * (((v - s)/(t - s) : ℝ≥0) : ℝ).toNNReal))) = _
      have e : (t-s) * ((v - s)/(t - s)) = v - s := by
        rcases eq_or_ne (t-s) 0 with h0 | h0
        · rw [h0, zero_mul]
          rw [h0] at hle
          exact (le_antisymm hle bot_le).symm
        · exact mul_div_cancel₀ _ h0
      rw [Real.toNNReal_coe, e, add_tsub_cancel_of_le hv.1]

theorem diskToHalf_mem_half {u y : ℂ} (hu : u ∈ H) (hn : ‖y‖ < 1) :
    diskToHalf u (pt y) ∈ half := by
  have h1 : y ≠ 1 := fun e => by
    rw [e, norm_one] at hn
    exact lt_irrefl _ hn
  show (if y = 1 then pole else pt ((u - y*star u)/(1-y))) ∈ half
  rw [if_neg h1]
  refine mem_image_of_mem _ ?_
  have h2 : 1 - y ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  have e : ((u - y*star u)/(1-y)).im = u.im * (1 - Complex.normSq y) / Complex.normSq (1-y) := by
    simp only [Complex.div_im, Complex.star_def, Complex.sub_im, Complex.sub_re,
      Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.one_re,
      Complex.one_im, Complex.normSq_apply]
    ring
  show 0 < ((u - y*star u)/(1-y)).im
  rw [e]
  have h3 : Complex.normSq y < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg y]
  exact div_pos (mul_pos hu (by linarith)) (Complex.normSq_pos.2 h2)

theorem tip_mem_birthDom (hz : inHalf z) (a : Excursion)
    (hr : (radialTarget K w (z a.index) h).life = ⊤ ∧ (radialTarget K w (z a.index) h).valid)
    {v : ℝ≥0} (hv : a.s ≤ v) :
    diskToHalf (z a.index) (pt ((radialTarget K w (z a.index) h).tip v)) ∈
      closure (birthDom K w z h a) := by
  have hu : z a.index ∈ H := hz.1.1 (mem_range_self _)
  set r := radialTarget K w (z a.index) h with hr'
  set u := z a.index with hu'
  have hg : ∀ x : ℝ≥0, diskGenerated r.W x := fun x =>
    hr.2.2 x (by rw [hr.1]; exact ENNReal.coe_lt_top)
  set φ : ℂ → Sph := fun y => diskToHalf u (pt y) with hφ
  have hφc : Continuous φ :=
    (N59_2.diskToHalf_continuous hu).comp OnePoint.continuous_coe
  have hφi : Injective φ := diskToHalf_pt_injective hu
  have hstem : (stemAt K w z h a).trace = φ '' (r.tip '' Icc 0 a.s) := by
    rw [image_image]
    exact pieceAt_trace K w z h hz a hr bot_le
  have hUs : radialDomain r.W a.s =
      connectedComponentIn (D \ radialTip r.W '' Icc 0 a.s) 0 := (hg a.s).2.2.2.2.2
  have h0 := zero_mem_radialDomain (hg a.s)
  have hsub : φ '' radialDomain r.W a.s ⊆ birthDom K w z h a := by
    refine IsPreconnected.subset_connectedComponentIn ?_ ?_ ?_
    · rw [hUs]
      exact isPreconnected_connectedComponentIn.image _ hφc.continuousOn
    · refine ⟨0, h0, ?_⟩
      show diskToHalf u (pt 0) = pt u
      show (if (0 : ℂ) = 1 then pole else pt ((u - 0*star u)/(1-0))) = pt u
      simp
    · rintro _ ⟨y, hy, rfl⟩
      rw [hUs] at hy
      have hy' := connectedComponentIn_subset _ _ hy
      refine ⟨diskToHalf_mem_half hu (mem_ball_zero_iff.1 hy'.1), ?_⟩
      rw [hstem]
      intro hm
      exact hy'.2 (hφi.mem_set_image.1 hm)
  have h1 : r.tip v ∈ closure (radialDomain r.W a.s) :=
    closure_mono (N20_2.radialDomain_anti hv) (N20_2.radialTip_mem_closure (hg v))
  exact closure_mono hsub (image_closure_subset_closure_image hφc (mem_image_of_mem φ h1))

theorem arc_subset_birthDom (hz : inHalf z) (a : Excursion)
    (hr : (radialTarget K w (z a.index) h).life = ⊤ ∧ (radialTarget K w (z a.index) h).valid)
    (hst : a.s ≤ a.t) : (arcAt K w z h a).trace ⊆ closure (birthDom K w z h a) := by
  show (pieceAt K w z h a a.s a.t).trace ⊆ _
  rw [pieceAt_trace K w z h hz a hr hst]
  rintro _ ⟨v, hv, rfl⟩
  exact tip_mem_birthDom K w z h hz a hr hv.1

/-- A point of a component of an open set's closure that lies in the set lies in the component. -/
theorem component_eq_of_mem_closure {F : Set Sph} (hF : IsOpen F) {x y : Sph} (hx : x ∈ F)
    (hc : x ∈ closure (connectedComponentIn F y)) :
    connectedComponentIn F y = connectedComponentIn F x := by
  obtain ⟨c, hcx, hcy⟩ := mem_closure_iff.1 hc _ hF.connectedComponentIn
    (mem_connectedComponentIn hx)
  rw [connectedComponentIn_eq hcy, ← connectedComponentIn_eq hcx]

theorem trace_nontrivial_prefix {p c : Curve} (hp : p.Prefix c) :
    ∀ x ∈ p.trace, ∃ y ∈ I, c.run y = x := by
  obtain ⟨t, ht, rfl⟩ := hp
  rintro x ⟨y, hy, rfl⟩
  refine ⟨t*y, unitInterval.mul_mem ht hy, ?_⟩
  have e := N1_1.part_part c ht hy
  have := congrArg Curve.finish e
  rw [N31_6.finish_part, N31_6.finish_part] at this
  exact this.symm

theorem birthDom_eq (hz : inHalf z)
    (hr : ∀ q, (radialTarget K w (z q) h).life = ⊤ ∧ (radialTarget K w (z q) h).valid)
    (a b : Excursion) (ha : a.s < a.t) (hb : b.s ≤ b.t) (hs : sameBirthAt K w z h a b) :
    birthDom K w z h a = birthDom K w z h b := by
  obtain ⟨hstem, p, hpn, hpa, hpb⟩ := hs
  have hu : z a.index ∈ H := hz.1.1 (mem_range_self _)
  set r := radialTarget K w (z a.index) h with hr'
  set u := z a.index with hu'
  have hra := hr a.index
  have hg : ∀ x : ℝ≥0, diskGenerated r.W x := fun x =>
    hra.2.2 x (by rw [hra.1]; exact ENNReal.coe_lt_top)
  set φ : ℂ → Sph := fun y => diskToHalf u (pt y) with hφ
  have hφi : Injective φ := diskToHalf_pt_injective hu
  have hφc : Continuous φ :=
    (N59_2.diskToHalf_continuous hu).comp OnePoint.continuous_coe
  set g : ℝ → Sph := fun x => φ (r.tip (a.s+(a.t-a.s)*x.toNNReal)) with hgdef
  have hgc : Continuous g :=
    (continuous_branch hu hra.1 hra.2).comp
      (continuous_const.add (continuous_const.mul continuous_real_toNNReal))
  have harc : arcAt K w z h a = Curve.ofFun g := rfl
  set P : RawCurve := ⟨fun t => g t, hgc.comp continuous_subtype_val⟩ with hP
  have hcp : Curve.ofFun g = Curve.ofRaw P := N1_2.ofFun_eq_ofRaw fun _ => rfl
  have hL : 0 < Curve.clock P 1 := by
    refine N4_6Lifted.clock_pos_of_nonsingleton (P := P) ?_
    have h1 := (arc_nontrivial K w z h a hz hra ha).not_subsingleton
    rwa [harc, hcp] at h1
  obtain ⟨τ, hτ, hτe⟩ := hpa
  obtain ⟨s0, hs0⟩ := N4_3Rep.Phi_surj P hL ⟨τ, hτ⟩
  have hptr : p.trace = (fun t : I => P t) '' Iic s0 := by
    rw [← N1_1.image_run_ofRaw hL s0, hs0, ← hτe, harc, hcp]
    exact N15_1.trace_part _ le_rfl hτ.1 hτ.2
  have hs00 : (0 : ℝ) < s0 := by
    refine lt_of_le_of_ne s0.2.1 fun e => ?_
    have h0 : s0 = 0 := Subtype.ext e.symm
    obtain ⟨x, hx, y, hy, hxy⟩ := hpn
    rw [hptr, h0] at hx hy
    obtain ⟨x1, hx1, rfl⟩ := hx
    obtain ⟨y1, hy1, rfl⟩ := hy
    have e1 : x1 = 0 := le_antisymm hx1 x1.2.1
    have e2 : y1 = 0 := le_antisymm hy1 y1.2.1
    exact hxy (by rw [e1, e2])
  set v := a.s + (a.t-a.s)*(s0 : ℝ).toNNReal with hv
  have hsv : a.s < v :=
    lt_add_of_pos_right _ (mul_pos (tsub_pos_of_lt ha) (Real.toNNReal_pos.2 hs00))
  have htipP : ∀ x ∈ Icc a.s v, φ (r.tip x) ∈ p.trace := by
    intro x hx
    have hd : 0 < a.t - a.s := tsub_pos_of_lt ha
    set y : ℝ≥0 := (x - a.s)/(a.t - a.s) with hy
    have hys : y ≤ (s0 : ℝ).toNNReal := by
      rw [hy, div_le_iff₀ hd, mul_comm]
      exact tsub_le_iff_left.2 hx.2
    have hys' : (y : ℝ) ≤ s0 := by
      have := NNReal.coe_le_coe.2 hys
      rwa [Real.coe_toNNReal _ s0.2.1] at this
    rw [hptr]
    refine ⟨⟨y, y.2, hys'.trans s0.2.2⟩, hys', ?_⟩
    show φ (r.tip (a.s+(a.t-a.s)*(y : ℝ).toNNReal)) = φ (r.tip x)
    rw [Real.toNNReal_coe, hy, mul_div_cancel₀ _ hd.ne', add_tsub_cancel_of_le hx.1]
  have hw : ∃ x ∈ Icc a.s v, r.tip x ∈ D \ r.tip '' Icc 0 a.s := by
    by_contra hne
    push Not at hne
    refine radialDomain_ne (hg a.s) (hg v) hsv ?_
    rw [(hg v).2.2.2.2.2, (hg a.s).2.2.2.2.2]
    congr 1
    refine Subset.antisymm (diff_subset_diff_right (image_mono (Icc_subset_Icc le_rfl hsv.le))) ?_
    rintro y ⟨hy, hyn⟩
    refine ⟨hy, ?_⟩
    rintro ⟨x, hx, rfl⟩
    rcases le_total x a.s with hxs | hxs
    · exact hyn ⟨x, ⟨hx.1, hxs⟩, rfl⟩
    · refine hyn ?_
      by_contra hn
      exact hne x ⟨hxs, hx.2⟩ ⟨hy, hn⟩
  obtain ⟨x, hx, hxD, hxn⟩ := hw
  have hxp := htipP x hx
  have hstemtr : (stemAt K w z h a).trace = φ '' (r.tip '' Icc 0 a.s) := by
    rw [image_image]
    exact pieceAt_trace K w z h hz a hra bot_le
  set F := half \ (stemAt K w z h a).trace with hF
  have hFo : IsOpen F := by
    refine N1_1.isOpen_half.sdiff ?_
    rw [hstemtr]
    exact ((isCompact_Icc.image (continuous_tip hra.1 hra.2)).image hφc).isClosed
  have hxF : φ (r.tip x) ∈ F := by
    refine ⟨?_, fun hm => ?_⟩
    · exact diskToHalf_mem_half hu (mem_ball_zero_iff.1 hxD)
    · rw [hstemtr] at hm
      exact hxn (hφi.mem_set_image.1 hm)
  have hca : φ (r.tip x) ∈ closure (birthDom K w z h a) :=
    tip_mem_birthDom K w z h hz a hra hx.1
  have hcb : φ (r.tip x) ∈ closure (birthDom K w z h b) := by
    obtain ⟨y, hy, e⟩ := trace_nontrivial_prefix hpb _ hxp
    exact arc_subset_birthDom K w z h hz b (hr b.index) hb (e ▸ mem_image_of_mem _ hy)
  have e2 : birthDom K w z h b = connectedComponentIn F (pt (z b.index)) := by
    rw [birthDom, ← hstem]
  rw [e2] at hcb ⊢
  change φ (r.tip x) ∈ closure (connectedComponentIn F (pt u)) at hca
  show connectedComponentIn F (pt u) = _
  rw [component_eq_of_mem_closure hFo hxF hca, component_eq_of_mem_closure hFo hxF hcb]

theorem trace_subset_birthDom (hz : inHalf z)
    (hr : ∀ q, (radialTarget K w (z q) h).life = ⊤ ∧ (radialTarget K w (z q) h).valid)
    (a : Excursion) (ha : occursAt K w i z h a) (l : Curve) (hl : completesAt K w i z h a l) :
    l.trace ⊆ closure (birthDom K w z h a) := by
  obtain ⟨-, hlnt, -, hcov⟩ := hl
  have hL : 0 < N1_1.Lc l := Lc_pos_of_nontrivial hlnt
  have key : MapsTo l.run (Ico (0 : ℝ) 1) (closure (birthDom K w z h a)) := by
    intro x hx
    have hxI : x ∈ I := ⟨hx.1, hx.2.le⟩
    have hstrict : Curve.StrictPrefix (l.part 0 x) l := by
      refine ⟨StrongMarkov.prefix_self_part hxI, fun e => ?_⟩
      have := congrArg N1_1.Lc e
      rw [N1_1.Lc_part l hxI] at this
      exact hx.2.ne (mul_right_cancel₀ hL.ne' (this.trans (one_mul _).symm))
    obtain ⟨b, hb, hs, hp⟩ := hcov _ hstrict
    have hfin : (l.part 0 x).finish ∈ (l.part 0 x).trace :=
      ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    obtain ⟨y, hy, e⟩ := trace_nontrivial_prefix hp _ hfin
    rw [N31_6.finish_part] at e
    rw [birthDom_eq K w z h hz hr a b ha.1 hb.1.le hs, ← e]
    exact arc_subset_birthDom K w z h hz b (hr b.index) hb.1.le (mem_image_of_mem _ hy)
  rintro _ ⟨x, hx, rfl⟩
  have hcl : closure (Ico (0 : ℝ) 1) = I := closure_Ico zero_ne_one
  have h1 : ContinuousOn l.run (closure (Ico (0 : ℝ) 1)) := hcl ▸ N1_2.continuousOn_run l
  have h2 := h1.image_closure (mem_image_of_mem _ (hcl.symm ▸ hx))
  exact closure_minimal (image_subset_iff.2 key) isClosed_closure h2

theorem isBranchDom_birthDom (hz : inHalf z) (a : Excursion)
    (hr : (radialTarget K w (z a.index) h).life = ⊤ ∧ (radialTarget K w (z a.index) h).valid)
    (htend : Tendsto (radialTarget K w (z a.index) h).tip atTop (𝓝 0)) :
    IsBranchDom K w z h (birthDom K w z h a) := by
  have hu : z a.index ∈ H := hz.1.1 (mem_range_self _)
  set r := radialTarget K w (z a.index) h with hr'
  set u := z a.index with hu'
  have htip : Continuous r.tip := continuous_tip hr.1 hr.2
  set f : ℝ → Sph := fun x => if x < 1 then pt (r.tip (x/(1-x)).toNNReal) else pt 0 with hf
  have hfc : ContinuousOn f I := by
    intro x hx
    rcases lt_or_eq_of_le hx.2 with h1 | h1
    · have e : f =ᶠ[𝓝 x] fun y => pt (r.tip (y/(1-y)).toNNReal) := by
        filter_upwards [Iio_mem_nhds h1] with y hy
        exact if_pos hy
      refine (ContinuousAt.congr ?_ e.symm).continuousWithinAt
      exact OnePoint.continuous_coe.continuousAt.comp (htip.continuousAt.comp
        (continuous_real_toNNReal.continuousAt.comp
          (continuousAt_id.div (continuousAt_const.sub continuousAt_id)
            (sub_ne_zero.2 (Ne.symm h1.ne)))))
    · subst h1
      have hlt : ContinuousWithinAt f (Iio 1) 1 := by
        have h2 : Tendsto (fun y : ℝ => pt (r.tip (y/(1-y)).toNNReal)) (𝓝[<] 1) (𝓝 (pt 0)) :=
          (OnePoint.continuous_coe.tendsto 0).comp (htend.comp N1_2.tendsto_clock)
        have h3 : f 1 = pt 0 := if_neg (lt_irrefl _)
        unfold ContinuousWithinAt
        rw [h3]
        refine h2.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y hy
        exact (if_pos hy).symm
      exact (continuousWithinAt_Iio_iff_Iic.1 hlt).mono fun y hy => hy.2
  have hgc : Continuous (diskToHalf u) := N59_2.diskToHalf_continuous hu
  have hint : interiorTarget K w u h = Curve.ofFun (diskToHalf u ∘ f) := by
    show (Curve.ofFun f).map (diskToHalf u) = _
    exact N27_5.map_ofFun_on hfc isCompact_univ hgc.continuousOn (mapsTo_univ _ _)
  have h1s : (0 : ℝ) < 1 + a.s := by positivity
  set u0 : ℝ := a.s/(1+a.s) with hu0
  have hu0I : u0 ∈ I := ⟨div_nonneg a.s.2 h1s.le, (div_le_one h1s).2 (by linarith)⟩
  have hu01 : u0 < 1 := (div_lt_one h1s).2 (by linarith)
  have hpre := prefix_ofFun (F := diskToHalf u ∘ f) (hgc.comp_continuousOn hfc) hu0I
  rw [← hint] at hpre
  obtain ⟨t, ht, e⟩ := hpre
  have hc2 : ContinuousOn (fun x => (diskToHalf u ∘ f) (u0*x)) I :=
    (hgc.comp_continuousOn hfc).comp (continuous_const.mul continuous_id).continuousOn
      fun x hx => unitInterval.mul_mem hu0I hx
  have htr : ((interiorTarget K w u h).part 0 t).trace = (stemAt K w z h a).trace := by
    have hstem : (stemAt K w z h a).trace =
        (fun v => diskToHalf u (pt (r.tip v))) '' Icc 0 a.s :=
      pieceAt_trace K w z h hz a hr bot_le
    rw [e, hstem, N5_2.trace_ofFun hc2]
    have hval : ∀ y : ℝ, y < 1 →
        (diskToHalf u ∘ f) y = diskToHalf u (pt (r.tip (y/(1-y)).toNNReal)) := fun y hy => by
      show diskToHalf u (f y) = _
      rw [hf]
      simp only [if_pos hy]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      have hle : u0*x ≤ u0 := mul_le_of_le_one_right hu0I.1 hx.2
      have hlt : u0*x < 1 := hle.trans_lt hu01
      refine ⟨(u0*x/(1-u0*x)).toNNReal, ⟨bot_le, ?_⟩, (hval _ hlt).symm⟩
      refine Real.toNNReal_le_iff_le_coe.2 ?_
      rw [div_le_iff₀ (by linarith)]
      have h2 : u0*x*(1+a.s) ≤ a.s :=
        (mul_le_mul_of_nonneg_right hle h1s.le).trans (div_mul_cancel₀ _ h1s.ne').le
      linarith
    · rintro _ ⟨v, hv, rfl⟩
      have h1v : (0 : ℝ) < 1 + v := by positivity
      set y : ℝ := v/(1+v) with hy
      have hy0 : 0 ≤ y := div_nonneg v.2 h1v.le
      have hy1 : y < 1 := (div_lt_one h1v).2 (by linarith)
      have hyu : y ≤ u0 := by
        rw [hy, hu0, div_le_div_iff₀ h1v h1s]
        have : (v : ℝ) ≤ a.s := NNReal.coe_le_coe.2 hv.2
        nlinarith
      have hmul : u0*(y/u0) = y := by
        rcases eq_or_ne u0 0 with h0 | h0
        · rw [h0, zero_mul]
          exact (le_antisymm (h0 ▸ hyu) hy0).symm
        · exact mul_div_cancel₀ _ h0
      refine ⟨y/u0, ⟨div_nonneg hy0 hu0I.1, div_le_one_of_le₀ hyu hu0I.1⟩, ?_⟩
      show (diskToHalf u ∘ f) (u0*(y/u0)) = _
      rw [hmul, hval y hy1]
      have e2 : y/(1-y) = v := by
        rw [hy]
        field_simp
        ring
      rw [e2, Real.toNNReal_coe]
  refine ⟨a.index, t, ht, ?_, ?_⟩
  · rw [htr]
    have hstem : (stemAt K w z h a).trace =
        (fun v => diskToHalf u (pt (r.tip v))) '' Icc 0 a.s :=
      pieceAt_trace K w z h hz a hr bot_le
    rw [hstem]
    rintro ⟨v, hv, e0⟩
    have e3 : diskToHalf u (pt 0) = pt u := by
      show (if (0 : ℂ) = 1 then pole else pt ((u - 0*star u)/(1-0))) = pt u
      simp
    have h0 := diskToHalf_pt_injective hu (e0.trans e3.symm)
    have hg : diskGenerated r.W a.s := hr.2.2 _ (by rw [hr.1]; exact ENNReal.coe_lt_top)
    have h1 := zero_mem_radialDomain hg
    rw [hg.2.2.2.2.2] at h1
    exact (connectedComponentIn_subset _ _ h1).2 ⟨v, hv, h0⟩
  · rw [htr]
    rfl

/-- The domain of a loop: the birth domain of one of its turns. -/
def domOf (l : Curve) : Set Sph :=
  if e : ∃ a, occursAt K w i z h a ∧ completesAt K w i z h a l then
    birthDom K w z h e.choose else ∅

/-- What is read off the other probes of a birth domain. -/
def ProbeReading : Prop :=
  ∃ (birth stop : Curve → ℕ → ℝ≥0) (far : Curve → ℕ → Set Sph),
    (∀ l ∈ loopsAt K w i z h, ∀ q, pt (z q) ∈ domOf K w i z h l →
      excur (radialTarget K w (z q) h) i (birth l q) (stop l q) ∧
      (far l q = ∅ ∨ IsBranchDom K w z h (far l q)) ∧
      Metric.diam (toDisk '' l.trace) ≤
        Metric.diam (diskPath K w z h q '' Icc (birth l q) (stop l q)) +
          Metric.diam (toDisk '' far l q)) ∧
    ∀ l ∈ loopsAt K w i z h, ∀ l' ∈ loopsAt K w i z h, l ≠ l' →
      ∀ q, pt (z q) ∈ domOf K w i z h l → pt (z q) ∈ domOf K w i z h l' →
        birth l q ≠ birth l' q ∧ Disjoint (far l q) (far l' q)

theorem treeStructure_of_reading (hz : inHalf z)
    (hr : ∀ q, (radialTarget K w (z q) h).life = ⊤ ∧ (radialTarget K w (z q) h).valid ∧
      Tendsto (radialTarget K w (z q) h).tip atTop (𝓝 0))
    (hp : ProbeReading K w i z h) : TreeStructure K w i z h := by
  obtain ⟨birth, stop, far, h2, h3⟩ := hp
  refine ⟨domOf K w i z h, birth, stop, far, fun l hl => ?_, h2, h3⟩
  have e : ∃ a, occursAt K w i z h a ∧ completesAt K w i z h a l := hl
  have hd : domOf K w i z h l = birthDom K w z h e.choose := dif_pos e
  rw [hd]
  obtain ⟨ha, hc⟩ := e.choose_spec
  refine ⟨isBranchDom_birthDom K w z h hz _ ⟨(hr _).1, (hr _).2.1⟩ (hr _).2.2, ?_⟩
  exact trace_subset_birthDom K w i z h hz (fun q => ⟨(hr q).1, (hr q).2.1⟩) _ ha l hc

end IGBlueprint.Lib.N36_3
