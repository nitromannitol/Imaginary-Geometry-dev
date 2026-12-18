import IGBlueprint.Lib.N29_1LineArgSide
import IGBlueprint.Lib.N29_1LineArgCompare
import IGBlueprint.Lib.N29_1ProjectTurn
import IGBlueprint.Lib.N29_1Contact

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N29_1
open IGBlueprint

/-- On a real straightened subarc, the divided-difference lift accounts for exactly the
change of arguments between the original arc and its image in the chart. -/
theorem chart_arg_increment {f : ℝ → ℂ} (hf : Continuous f) {φ : ℂ → ℂ} (hφ : Continuous φ)
    {V : Set ℂ} {K : ℂ → ℂ → ℝ}
    (hKc : ContinuousOn (Function.uncurry K) {z | z.1 ∈ V ∧ z.2 ∈ V ∧ z.1 ≠ z.2})
    (hK : ∀ u ∈ V, ∀ v ∈ V, u ≠ v → ArgOf (K u v) ((φ v-φ u)/(v-u)))
    {l r : ℝ} (hlr : l ≤ r) (hV : MapsTo f (Icc l r) V)
    (hreal : ∀ t ∈ Icc l r, (φ (f t)).im = 0)
    {z : ℂ} (hzV : z ∈ V) (hz : (φ z).im ≠ 0) {a : ℝ → ℝ}
    (ha : Continuous a) (hA : ∀ t, ArgOf (a t) (z-f t)) :
    a r-a l = (φ z-φ (f r)).arg-(φ z-φ (f l)).arg-(K (f r) z-K (f l) z) := by
  let A := fun t => a t+K (f t) z
  let B := fun t => (φ z-φ (f t)).arg
  have hAc : ContinuousOn A (Icc l r) := ha.continuousOn.add (hKc.comp
    (hf.prodMk continuous_const).continuousOn fun t ht => ⟨hV ht,hzV,fun he => (hA t).1 (sub_eq_zero.2 he.symm)⟩)
  have hslit (t : ℝ) (ht : t ∈ Icc l r) : φ z-φ (f t) ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.2 (Or.inr ?_)
    simpa only [Complex.sub_im,hreal t ht,sub_zero] using hz
  have hBc : ContinuousOn B (Icc l r) := Complex.continuousOn_arg.comp
    (continuous_const.sub (hφ.comp hf)).continuousOn hslit
  have hAA (t : ℝ) (ht : t ∈ Icc l r) : ArgOf (A t) (φ z-φ (f t)) := by
    have he : φ z-φ (f t) = (z-f t)*((φ z-φ (f t))/(z-f t)) := by field_simp [(hA t).1]
    rw [he]
    exact argOf_product (hA t) (hK _ (hV ht) _ hzV (fun h => (hA t).1 (sub_eq_zero.2 h.symm)))
  have hBB (t : ℝ) (ht : t ∈ Icc l r) : ArgOf (B t) (φ z-φ (f t)) :=
    ⟨by intro he; exact hz (by simpa [Complex.sub_im,hreal t ht] using congrArg Complex.im he),
      (Complex.norm_mul_exp_arg_mul_I _).symm⟩
  have he := arg_lifts_sub_const isPreconnected_Icc hAc hBc (fun t ht => ⟨hAA t ht,hBB t ht⟩)
    (left_mem_Icc.2 hlr) (right_mem_Icc.2 hlr)
  dsimp [A,B] at he
  linarith

/-- A positive local straightening respects the upper side of a line directed from
left infinity to right infinity. The integer branch change at near points on opposite
sides is compared at two separated cuts of the line. -/
theorem oriented_sides_of_turn {f : ℝ → ℂ} (hf : ProperLine f) {s : ℝ} {φ : ℂ → ℂ}
    (hchart : StraightChart f s φ) (hφ : Continuous φ) {V : Set ℂ} (hVo : IsOpen V) (hVs : f s ∈ V)
    {K : ℂ → ℂ → ℝ}
    (hKc : ContinuousOn (Function.uncurry K) {z | z.1 ∈ V ∧ z.2 ∈ V ∧ z.1 ≠ z.2})
    (hK : ∀ u ∈ V, ∀ v ∈ V, u ≠ v → ArgOf (K u v) ((φ v-φ u)/(v-u))) :
    ∃ W ∈ 𝓝 (f s), ∀ z ∈ W,
      (0 < (φ z).im ↔ z ∈ upSet f) ∧ ((φ z).im < 0 ↔ z ∈ downSet f) := by
  obtain ⟨W,hW,S,T,hST,hSign⟩ := two_sided hf hchart
  obtain ⟨hS,hT,hdis,hcov⟩ := hST.props hf
  have hsides : ∀ z ∈ W, (0 < (φ z).im ↔ z ∈ S) ∧ ((φ z).im < 0 ↔ z ∈ T) := by
    intro z hz
    obtain ⟨hpos,hneg,hzero⟩ := hSign z hz
    refine ⟨⟨hpos,?_⟩,⟨hneg,?_⟩⟩
    · intro h
      rcases lt_trichotomy (φ z).im 0 with hn | he | hp
      · exact (Set.disjoint_left.1 hdis h (hneg hn)).elim
      · have hn : z ∈ (range f)ᶜ := by rw [← hcov]; exact Or.inl h
        exact (hn (hzero he)).elim
      · exact hp
    · intro h
      rcases lt_trichotomy (φ z).im 0 with hn | he | hp
      · exact hn
      · have hn : z ∈ (range f)ᶜ := by rw [← hcov]; exact Or.inr h
        exact (hn (hzero he)).elim
      · exact (Set.disjoint_left.1 hdis (hpos hp) h).elim
  rcases hST with ⟨rfl,rfl⟩ | ⟨hSD,hTU⟩
  · exact ⟨W,hW,hsides⟩
  exfalso
  obtain ⟨-, -, -, -, -, -,hφs,N,hN,hmono,hreal⟩ := hchart
  obtain ⟨d,hd,hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hN (hf.cont.continuousAt.preimage_mem_nhds (hVo.mem_nhds hVs)))
  let l := s-d/2
  let r := s+d/2
  have hls : l < s := by dsimp [l]; linarith
  have hrs : s < r := by dsimp [r]; linarith
  have hlr : l < r := hls.trans hrs
  have hI (t : ℝ) (ht : t ∈ Icc l r) : t ∈ N ∩ f ⁻¹' V := by
    apply hball
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> dsimp [l,r] at ht <;> linarith [ht.1,ht.2]
  have hfl : f l ∈ V := (hI _ (left_mem_Icc.2 hlr.le)).2
  have hfr : f r ∈ V := (hI _ (right_mem_Icc.2 hlr.le)).2
  have hsl : (φ (f l)).re < 0 := by
    have h := hmono (hI _ (left_mem_Icc.2 hlr.le)).1 (mem_of_mem_nhds hN) hls
    change (φ (f l)).re < (φ (f s)).re at h
    rw [hφs,Complex.zero_re] at h; exact h
  have hsr : 0 < (φ (f r)).re := by
    have h := hmono (mem_of_mem_nhds hN) (hI _ (right_mem_Icc.2 hlr.le)).1 hrs
    change (φ (f s)).re < (φ (f r)).re at h
    rw [hφs,Complex.zero_re] at h; exact h
  obtain ⟨δ,hδ,hsep⟩ := hf.exists_sep s (show 0 < d/2 by positivity)
  let ε := π/16
  have hε : 0 < ε := by positivity
  have hnear (u v : ℂ) (hu : ‖u-f s‖ < δ/4) (hv : ‖v-f s‖ < δ/4)
      (t : ℝ) (ht : t ≤ l ∨ r ≤ t) : ‖u-v‖ < ‖v-f t‖ := by
    have hfar : δ ≤ ‖f t-f s‖ := hsep t (by
      rcases ht with h | h
      · rw [abs_of_nonpos (by dsimp [l] at h; linarith)]
        dsimp [l] at h; linarith
      · rw [abs_of_nonneg (by dsimp [r] at h; linarith)]
        dsimp [r] at h; linarith)
    have h1 := dist_triangle u (f s) v
    have h2 := dist_triangle (f t) v (f s)
    rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,norm_sub_rev (f s) v] at h1
    rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,norm_sub_rev (f t) v] at h2
    linarith
  have hKdom : IsOpen {z : ℂ × ℂ | z.1 ∈ V ∧ z.2 ∈ V ∧ z.1 ≠ z.2} := by
    have he : {z : ℂ × ℂ | z.1 ∈ V ∧ z.2 ∈ V ∧ z.1 ≠ z.2} = V ×ˢ V ∩ {z | z.1 = z.2}ᶜ := by
      ext z; simp [and_assoc]
    rw [he]
    exact (hVo.prod hVo).inter (isClosed_eq (continuous_fst : Continuous (Prod.fst : ℂ × ℂ → ℂ)) continuous_snd).isOpen_compl
  have hKnear (u : ℝ) (huV : f u ∈ V) (hu : u ≠ s) :
      ∀ᶠ z in 𝓝 (f s), |K (f u) z-K (f u) (f s)| < ε := by
    have hc : ContinuousAt (K (f u)) (f s) := (hKc.continuousAt
      (hKdom.mem_nhds ⟨huV,hVs,hf.inj.ne hu⟩)).comp ((continuous_const.prodMk continuous_id).continuousAt)
    obtain ⟨a,ha,hsub⟩ := Metric.continuousAt_iff.1 hc ε hε
    filter_upwards [Metric.ball_mem_nhds (f s) ha] with z hz
    simpa only [Real.dist_eq] using hsub (Metric.mem_ball.1 hz)
  have hargnear (g : ℂ → ℂ) (hg : Continuous g) (hgp : 0 < (g (f s)).re) (hgi : (g (f s)).im = 0) :
      ∀ᶠ z in 𝓝 (f s), |(g z).arg| < ε := by
    have hc := (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl hgp))).comp hg.continuousAt
    have he : (g (f s)).arg = 0 := Complex.arg_eq_zero_iff.2 ⟨hgp.le,hgi⟩
    have hn := (Metric.continuousAt_iff.1 hc ε hε)
    obtain ⟨a,ha,hsub⟩ := hn
    filter_upwards [Metric.ball_mem_nhds (f s) ha] with z hz
    have h := hsub (Metric.mem_ball.1 hz)
    simpa only [Function.comp_apply,Real.dist_eq,he,sub_zero] using h
  have hargl := hargnear (fun z => φ z-φ (f l)) (hφ.sub continuous_const)
    (by rw [hφs,Complex.sub_re,Complex.zero_re]; linarith) (by rw [hφs,Complex.sub_im,Complex.zero_im,hreal _ (hI _ (left_mem_Icc.2 hlr.le)).1,sub_zero])
  have hargr := hargnear (fun z => φ (f r)-φ z) (continuous_const.sub hφ)
    (by rw [hφs,Complex.sub_re,Complex.zero_re,sub_zero]; exact hsr) (by rw [hφs,Complex.sub_im,Complex.zero_im,hreal _ (hI _ (right_mem_Icc.2 hlr.le)).1,sub_zero])
  have hRatio (u : ℝ) (hu : u ≠ s) : ∀ᶠ z : ℂ × ℂ in 𝓝 (f s,f s),
      |((z.1-f u)/(z.2-f u)).arg| < ε := by
    let g := fun z : ℂ × ℂ => (z.1-f u)/(z.2-f u)
    have hn : f s-f u ≠ 0 := sub_ne_zero.2 (hf.inj.ne hu.symm)
    have hg : g (f s,f s) = 1 := div_self hn
    have hc : ContinuousAt g (f s,f s) := ((continuous_fst.sub continuous_const).continuousAt).div
      ((continuous_snd.sub continuous_const).continuousAt) hn
    have hgc : ContinuousAt (fun z => (g z).arg) (f s,f s) :=
      (Complex.continuousAt_arg (by rw [hg]; exact Complex.mem_slitPlane_iff.2 (Or.inl (by simp)))).comp hc
    obtain ⟨a,ha,hsub⟩ := Metric.continuousAt_iff.1 hgc ε hε
    filter_upwards [Metric.ball_mem_nhds (f s,f s) ha] with z hz
    have h := hsub (Metric.mem_ball.1 hz)
    simpa [Real.dist_eq,hg,g] using h
  have hRat := (hRatio l hls.ne).and (hRatio r hrs.ne')
  rw [nhds_prod_eq] at hRat
  obtain ⟨P,hP,Q,hQ,hPQ⟩ := eventually_prod_iff.1 hRat
  let W' : Set ℂ := {z | z ∈ W ∧ z ∈ V ∧ P z ∧ Q z ∧ ‖z-f s‖ < δ/4 ∧
    |K (f l) z-K (f l) (f s)| < ε ∧ |K (f r) z-K (f r) (f s)| < ε ∧
      |(φ z-φ (f l)).arg| < ε ∧ |(φ (f r)-φ z).arg| < ε}
  have hW' : W' ∈ 𝓝 (f s) := by
    have hNδ : ∀ᶠ z in 𝓝 (f s), ‖z-f s‖ < δ/4 := by
      filter_upwards [Metric.ball_mem_nhds (f s) (show 0 < δ/4 by positivity)] with z hz
      simpa only [dist_eq_norm] using Metric.mem_ball.1 hz
    filter_upwards [hW,hVo.mem_nhds hVs,hP,hQ,hNδ,hKnear l hfl hls.ne,hKnear r hfr hrs.ne',hargl,hargr]
      with z hzW hzV hzP hzQ hzδ hzl hzr hla hra
    exact ⟨hzW,hzV,hzP,hzQ,hzδ,hzl,hzr,hla,hra⟩
  have hs := hf.subset_closure_sides (mem_range_self s)
  obtain ⟨w,hw,hwD⟩ := mem_closure_iff_nhds.1 hs.2 W' hW'
  obtain ⟨z,hz,hzU⟩ := mem_closure_iff_nhds.1 hs.1 W' hW'
  have hwpos : 0 < (φ w).im := (hsides w hw.1).1.2 (hSD.symm ▸ hwD)
  have hzneg : (φ z).im < 0 := (hsides z hz.1).2.2 (hTU.symm ▸ hzU)
  obtain ⟨a,ha,hA,hal,har⟩ := (lineArg_sides hf).1 z hzU
  obtain ⟨b,hb,hB,hbl,hbr⟩ := (lineArg_sides hf).2 w hwD
  have hcut := lineArg_compare_cuts (l := l) (r := r) hf ha hb hA hB hal hbl har hbr
    (fun t ht => hnear w z hw.2.2.2.2.1 hz.2.2.2.2.1 t (Or.inl ht))
    (fun t ht => hnear w z hw.2.2.2.2.1 hz.2.2.2.2.1 t (Or.inr ht))
  have hchartA := chart_arg_increment hf.cont hφ hKc hK hlr.le (fun t ht => (hI t ht).2)
    (fun t ht => hreal t (hI t ht).1) hz.2.1 hzneg.ne ha hA
  have hchartB := chart_arg_increment hf.cont hφ hKc hK hlr.le (fun t ht => (hI t ht).2)
    (fun t ht => hreal t (hI t ht).1) hw.2.1 hwpos.ne' hb hB
  have hneg := Complex.arg_neg_eq_arg_add_pi_of_im_neg (x := φ z-φ (f r))
    (by rw [Complex.sub_im,hreal _ (hI _ (right_mem_Icc.2 hlr.le)).1,sub_zero]; exact hzneg)
  have hpos := Complex.arg_neg_eq_arg_sub_pi_of_im_pos (x := φ w-φ (f r))
    (by rw [Complex.sub_im,hreal _ (hI _ (right_mem_Icc.2 hlr.le)).1,sub_zero]; exact hwpos)
  rw [neg_sub] at hneg hpos
  obtain ⟨hql,hqr⟩ := hPQ hw.2.2.1 hz.2.2.2.1
  obtain ⟨-, -, -, -, -, hkl,hkr,hal',har'⟩ := hw
  obtain ⟨-, -, -, -, -, hzl,hzr,hzleft,hzright⟩ := hz
  rw [abs_lt] at hql hqr hkl hkr hal' har' hzl hzr hzleft hzright
  simp only [Int.cast_sub,Int.cast_neg,Int.cast_one,Int.cast_zero,sub_zero,neg_one_mul,fullTurn] at hcut
  dsimp [ε] at *
  linarith [hql.1,hql.2,hqr.1,hqr.2,hkl.1,hkl.2,hkr.1,hkr.2,hal'.1,hal'.2,har'.1,har'.2,
    hzl.1,hzl.2,hzr.1,hzr.2,hzleft.1,hzleft.2,hzright.1,hzright.2,Real.pi_pos]

/-- The two sides detected by a projected positive flattening have the canonical orientation. -/
theorem oriented_projected_sides {a : Passage} {z : ℂ} {s : ℝ} {F : Flattening}
    (ha : ProperLine a.pos) (hF : F.straight (a.project z) s) :
    ∃ W ∈ 𝓝 (a.pos s), ∀ w ∈ W,
      (0 < (F.F (Complex.exp w+z)).im ↔ w ∈ upSet a.pos) ∧
      ((F.F (Complex.exp w+z)).im < 0 ↔ w ∈ downSet a.pos) := by
  obtain ⟨V,hVo,hVs,K,hKc,hK⟩ := projected_flattening_turn (p := a.pos s) (c := z) hF.1
  exact oriented_sides_of_turn ha (projectStraightChart hF) (F.F.continuous.comp (Complex.continuous_exp.add continuous_const))
    hVo hVs hKc hK

end IGBlueprint.Lib.N29_1
