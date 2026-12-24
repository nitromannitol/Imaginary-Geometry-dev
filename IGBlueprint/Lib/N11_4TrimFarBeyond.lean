import IGBlueprint.Lib.N11_4TrimFarSideParts
import IGBlueprint.Lib.N11_4TrimCross
import IGBlueprint.Lib.N11_4TrimFlankDisj
import IGBlueprint.Lib.N11_4TrimBeyondC
import IGBlueprint.Lib.N11_4TrimFarY

/-!
# The side of the alternative chord stays in the far window after `re` (node 11.4)

Suppose a point after `re` is out of the far window. The point at `re` is joined to the far end by a
continuum of the cut set (`far_beyond_C`), the later point to the tip by another one (`far_tip_side`), and
the two are disjoint since the flanks share no point near the far end. The two continua would
alternate along the line of the chart of the alternative chord.
-/

namespace IGBlueprint.Lib.N11_4

open MeasureTheory Set Filter Topology Complex Metric
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg

/-- A point of the line in the closed plane is not mapped by a chart into its region. -/
theorem chart_line_off {a : SphereMap} {V : Region} (ha : Extended a half V) {z : Sph}
    (hz : z ∈ closure half) (hzh : z ∉ half) : a z ∉ V := by
  intro hV
  obtain ⟨h, hh, e⟩ := ha.1.2.2.1.surjOn hV
  have hne : z ≠ h := fun k => hzh (k ▸ hh)
  obtain ⟨O1, O2, o1, o2, z1, h2, hd⟩ := t2_separation hne
  have ho : IsOpen (a '' (O2 ∩ half)) :=
    chart_isOpen_image ha.1.2.2.2.1 ha.1.2.2.1.injOn (o2.inter isOpen_half') inter_subset_right
  have hmem : a z ∈ a '' (O2 ∩ half) := ⟨h, ⟨h2, hh⟩, e⟩
  have : (𝓝[half] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hz
  have h1 : ∀ᶠ w in 𝓝[half] z, a w ∈ a '' (O2 ∩ half) ∧ w ∈ O1 ∧ w ∈ half := by
    have t : Tendsto a (𝓝[half] z) (𝓝 (a z)) := (ha.2 z hz).mono_left (nhdsWithin_mono _ subset_closure)
    exact (t.eventually (ho.mem_nhds hmem)).and
      ((show ∀ᶠ w in 𝓝[half] z, w ∈ O1 from mem_nhdsWithin_of_mem_nhds (o1.mem_nhds z1)).and
        (show ∀ᶠ w in 𝓝[half] z, w ∈ half from self_mem_nhdsWithin))
  obtain ⟨w, ⟨w', ⟨hw'2, hw'h⟩, hww⟩, hw1, hwh⟩ := h1.exists
  have := ha.1.2.2.1.injOn hw'h hwh hww
  exact disjoint_left.1 hd hw1 (this ▸ hw'2)

theorem farBeyondStep : FarBeyondStep := by
  intro J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W x₀ x R Φ s rg E hκ₀ hroom h ok hs G r hr
  by_contra hfar
  -- the chart of the alternative chord and its region
  set z := trim J₀ J₁ κ x with hz
  set a := midF J₁ κ Φ z with ha
  have hn := h.normal x ok hs
  have hU := trimU_subset J₀ J₁ κ x₀ (R z) z
  set V := dilation (Real.exp (-midS J₁ κ z)) '' trimU J₀ J₁ κ x₀ (R z) z with hV
  have hE : Extended a half V :=
    extended_dilation (Real.exp_pos _) hU hn.1 (isRegion_dilation (Real.exp_pos _) hn.1.1.2.1)
  set K := regionCut J₀ J₁ κ x₀ R x with hK
  obtain ⟨cut1, cut2⟩ := trimAlt_cut J₀ J₁ κ x₀ (R z) x
  have eG : dilation (Real.exp (-midS J₁ κ z)) '' trimK J₀ J₁ κ x₀ (R z) z = K := cut2
  have hVc : V = connectedComponentIn (half \ K)
      (dilation (Real.exp (-midS J₁ κ z)) (pt (midBasePoint J₁ κ))) := by
    rw [hV, ← eG]; exact cut1
  have hKc : IsClosed K := by
    rw [← eG]
    exact (N14_2.dilationHomeo (Real.exp_pos _)).isClosedMap _
      (isClosed_trimK (flankBoxes E.ok₀ κ) (flankBoxes E.ok₁ κ) (box_facts E.ok₀ hκ₀).2.2.2.2.2.1.1 x₀ (R z) z)
  have hKh : halfᶜ ⊆ K := fun q hq => Or.inl (Or.inl (Or.inl hq))
  have hVh : V ⊆ half := by
    rw [hVc]; exact (connectedComponentIn_subset _ _).trans diff_subset
  have hVK : Disjoint K V := by
    rw [hVc]
    exact disjoint_right.2 fun q hq => (connectedComponentIn_subset _ _ hq).2
  have hcont : ContinuousOn a (closure half) := hE.2
  have hcl : ∀ t : ℝ, realPt (s.sign * t) ∈ closure half := fun t => N2_9.pt_mem_closure_half (by simp)
  have rc : Continuous (fun t : ℝ => realPt (s.sign * t)) :=
    OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))
  have pc : Continuous (fun t : ℝ => a (realPt (s.sign * t))) := hcont.comp_continuous rc hcl
  have pcl : ∀ t : ℝ, a (realPt (s.sign * t)) ∈ closure half := fun t =>
    closure_mono hVh (by
      have h1 := hcont.image_closure ⟨_, hcl t, rfl⟩
      rwa [hE.1.2.2.1.image_eq] at h1)
  -- the line goes to the cut set
  have pK : ∀ t : ℝ, a (realPt (s.sign * t)) ∈ K := by
    intro t
    by_contra hk
    have hph : a (realPt (s.sign * t)) ∈ half := by
      by_contra k; exact hk (hKh k)
    have hline : realPt (s.sign * t) ∉ half := by
      rintro ⟨w, hw, e⟩
      have : w = ((s.sign * t : ℝ) : ℂ) := OnePoint.coe_injective e
      have h2 : (0 : ℝ) < w.im := hw
      rw [this, Complex.ofReal_im] at h2
      exact lt_irrefl _ h2
    refine chart_line_off hE (hcl t) hline ?_
    have hop : IsOpen (half \ K) := isOpen_half'.sdiff hKc
    have hcv : a (realPt (s.sign * t)) ∈ closure V := by
      have h1 := hcont.image_closure ⟨_, hcl t, rfl⟩
      rwa [hE.1.2.2.1.image_eq] at h1
    have hmem : a (realPt (s.sign * t)) ∈ half \ K := ⟨hph, hk⟩
    have : LocallyConnectedSpace Sph := inferInstance
    obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 hcv _ (hop.connectedComponentIn (x := a (realPt (s.sign * t))))
      (mem_connectedComponentIn hmem)
    rw [hVc] at hy2 ⊢
    rw [connectedComponentIn_eq hy2, ← connectedComponentIn_eq hy1]
    exact mem_connectedComponentIn hmem
  -- `re`
  set re := farRe J₀ J₁ κ Φ x s rg with hre
  have hre0 : 0 < re := G.pos.trans_le (far_le E hκ₀ hroom h ok hs s rg)
  have hcap : a (realPt (s.sign * re)) ∈ farCap J₁ x := by
    obtain ⟨b, hb⟩ := eventually_atTop.1 (far_reach E hκ₀ hroom h ok hs s)
    have hS : IsClosed {t : ℝ | rg ≤ t ∧ a (realPt (s.sign * t)) ∈ farCap J₁ x} :=
      isClosed_Ici.inter (isClosed_closure.preimage pc)
    have := hS.csInf_mem ⟨max b rg, le_max_right _ _, hb _ (le_max_left _ _)⟩ ⟨rg, fun t ht => ht.1⟩
    exact this.2
  obtain ⟨C, Cc, Cp, CKh, Cre, Cend, Cw⟩ := far_beyond_C E hκ₀ h ok hs (pK re) (pcl re) hcap
  have CK := CKh.trans inter_subset_left
  have Ch := CKh.trans inter_subset_right
  obtain ⟨Y, Yc, Yp, YK, Yr, Yl, Yw⟩ := far_tip_side E hκ₀ h ok hs (pK r) (pcl r) hfar
  -- the two continua are disjoint
  have CY : Disjoint C Y := by
    refine disjoint_left.2 fun w hwC hwY => ?_
    obtain ⟨hncap, hflank⟩ := Yw w hwY
    obtain ⟨t, htT, htM⟩ := (Cw w hwC).resolve_left hncap
    have h8 := (connectedComponentIn_subset _ _ htM).2
    obtain ⟨t', ht', hnM⟩ := hflank h8
    have htt : t' ≠ t := fun k => hnM (k ▸ htM)
    have htc : w ∈ (x.c t).trace := trim_flank_subset (J₀ := J₀) (J₁ := J₁) (κ := κ) (x := x) t htT
    refine flank_disjoint E hκ₀ ok hs (q := w) (fun u => ?_) h8 fun k => hncap ?_
    · have : u = t ∨ u = t' := by
        revert htt
        cases u <;> cases t <;> cases t' <;> simp
      rcases this with rfl | rfl
      · exact htc
      · exact ht'
    · rw [k]
      exact subset_closure (Or.inl (turn_turn_zero J₁.e))
  -- they alternate along the line
  have goal : a pole = J₁.e.turn (pt 0) :=
    (farAlt_start_goal (J₀ := J₀) (J₁ := J₁) (κ := κ) (ρ := ρ) (q₀ := r₀) (r₁ := r₁) (N := 0) (x₀ := x₀) (R := R z)
      (Φ := Φ) ok hn).2
  have start : a (pt 0) = x.d.launch :=
    (farAlt_start_goal (J₀ := J₀) (J₁ := J₁) (κ := κ) (ρ := ρ) (q₀ := r₀) (r₁ := r₁) (N := 0) (x₀ := x₀) (R := R z)
      (Φ := Φ) ok hn).1
  have h0 : a (realPt 0) ∈ Y := by
    have : realPt 0 = pt 0 := by simp [realPt]
    rw [this, start]; exact Yl
  -- a point of the far cap below the line is off all three
  have hu : ∃ u : Sph, u ∉ closure V ∧ u ∉ C ∧ u ∉ Y := by
    set w : ℂ := -I * (Real.exp (J₁.e.sign * (x.D₁ + 1)) : ℂ) with hw
    have him : w.im < 0 := by
      rw [hw, neg_mul, Complex.neg_im, Complex.im_mul_ofReal, Complex.I_im, one_mul, neg_lt_zero]
      exact Real.exp_pos _
    have hl : pt w ∉ closure half := by
      have hlowo : IsOpen (pt '' {z : ℂ | z.im < 0}) :=
        OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt Complex.continuous_im continuous_const)
      have hd : Disjoint (pt '' {z : ℂ | z.im < 0}) half := by
        refine disjoint_left.2 ?_
        rintro _ ⟨y, hy, rfl⟩ ⟨v, hv, e⟩
        have : v = y := OnePoint.coe_injective e
        subst this
        exact lt_asymm (show 0 < v.im from hv) hy
      exact disjoint_left.1 (Disjoint.closure_right hd hlowo) ⟨w, him, rfl⟩
    have hcapw : pt w ∈ farCap J₁ x := by
      refine subset_closure ((mem_near_pt J₁.e _ (fun k => by rw [k] at him; simp at him)).2 ?_)
      have hn1 : ‖w‖ = Real.exp (J₁.e.sign * (x.D₁ + 1)) := by
        rw [hw, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le]
      have hsq : J₁.e.sign * J₁.e.sign = 1 := by cases J₁.e <;> norm_num [End.sign]
      rw [hn1, Real.log_exp, ← mul_assoc, hsq, one_mul]
      have := E.ok₁.pos
      linarith
    exact ⟨_, fun k => hl (closure_mono hVh k), fun k => hl (Ch k), fun k => (Yw _ k).1 hcapw⟩
  have hp : (pole : Sph) ∉ V := fun k => pole_off (hVh k)
  have YV : Disjoint Y V := hVK.mono_left YK
  have CV : Disjoint C V := hVK.mono_left CK
  have h4 : a pole ∈ C := by rw [goal]; exact Cend
  have h0r : 0 < r := hre0.trans hr
  cases s
  · have e : ∀ t : ℝ, Side.left.sign * t = -t := fun t => by simp [Side.sign]
    rw [e] at Cre Yr
    exact N11_4Cross.cross_continua hE (x1 := -r) (x2 := -re) (x3 := 0) (neg_lt_neg hr) (neg_lt_zero.2 hre0)
      Cc Yc Cp Yp CV YV CY hu hp Yr Cre h0 h4
  · have e : ∀ t : ℝ, Side.right.sign * t = t := fun t => by simp [Side.sign]
    rw [e] at Cre Yr
    exact N11_4Cross.cross_continua hE (x1 := 0) (x2 := re) (x3 := r) hre0 hr
      Cc Yc Cp Yp CV YV CY hu hp h0 Cre Yr h4

end IGBlueprint.Lib.N11_4
