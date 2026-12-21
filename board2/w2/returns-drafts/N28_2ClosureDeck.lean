import IGBlueprint.Lib.N28_2OldCircleClock
import IGBlueprint.Lib.N29_1T
import IGBlueprint.Lib.N29_1LineArg

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N29_1

/-- The closed reciprocal chart of a genuine Jordan return has an
actual continuous logarithmic lift along its entire angular circle.
The normalized disk logarithm is periodic, so one full physical
circuit changes this logarithm by exactly one turn. -/
theorem closure_circle_log_spec {a : PlaneRay} {u s : ℝ}
    (hg : a.geometricTo s) (hc : a.closes u s) :
    let g := fun t : ℝ=>(s:ℂ)+bdLog s (a.inv s) (cis t)-(t:ℂ)*Complex.I
    Continuous g ∧
      (∀ t,Complex.exp (g t)=value (a.inv s (pt (cis t)))) ∧
      ∀ t,g (t+fullTurn)=g t-(fullTurn:ℂ)*Complex.I := by
  let B := bdLog s (a.inv s)
  have hf := ((hg.2.2.2 s le_rfl).2.1).1
  have hC : ContinuousOn B circle := by
    intro q hq
    have hqcl : q∈closure D := by rw [closure_D_eq];exact sphere_subset_closedBall hq
    have hqim : a.inv s (pt q)∈pt '' (a.η '' Icc u s) :=
      by rw [←closure_chart_circle hg hc];exact mem_image_of_mem _ (mem_image_of_mem _ hq)
    obtain ⟨w,hw,he⟩ := hqim
    have hw0 : w≠0 := fun h=>hc.2.2.2.1 (h ▸ hw)
    exact ((bdLog_props hf (mem_insert _ _) hqcl hw0 he.symm).1).mono
      (fun z hz=>by rw [closure_D_eq];exact sphere_subset_closedBall hz)
  have hE (q : ℂ) (hq : q∈circle) : Complex.exp (B q) = extB s (a.inv s) q := by
    have hqcl : q∈closure D := by rw [closure_D_eq];exact sphere_subset_closedBall hq
    have hqim : a.inv s (pt q)∈pt '' (a.η '' Icc u s) :=
      by rw [←closure_chart_circle hg hc];exact mem_image_of_mem _ (mem_image_of_mem _ hq)
    obtain ⟨w,hw,he⟩ := hqim
    exact (bdLog_props hf (mem_insert _ _) hqcl (fun h=>hc.2.2.2.1 (h ▸ hw)) he.symm).2.1
  let g := fun t : ℝ=>(s:ℂ)+B (cis t)-(t:ℂ)*Complex.I
  have hcis : Continuous cis := Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
  have hBC := continuousOn_univ.1 (hC.comp hcis.continuousOn (fun t _=>SectorSeparation.cis_mem_circle t))
  refine ⟨(continuous_const.add hBC).sub (Complex.continuous_ofReal.mul continuous_const),?_,?_⟩
  · intro t
    have hExp : Complex.exp ((s:ℂ))*((Real.exp (-s)):ℂ)=1 := by
      rw [Complex.ofReal_exp,Complex.ofReal_exp,←Complex.exp_add];push_cast;simp
    rw [g,Complex.exp_sub,Complex.exp_add,hE _ (SectorSeparation.cis_mem_circle t),extB]
    rw [←mul_assoc,←mul_assoc,hExp,one_mul,show Complex.exp ((t:ℂ)*Complex.I)=cis t from rfl]
    field_simp [show cis t≠0 from Complex.exp_ne_zero _]
  · intro t
    have hc : cis (t+fullTurn)=cis t := by unfold fullTurn;exact N74_1Full.cis_add_two_pi t
    simp only [g,hc,Complex.ofReal_add]
    ring

/-- Retain the original existential interface for the actual boundary log. -/
theorem closure_circle_log {a : PlaneRay} {u s : ℝ}
    (hg : a.geometricTo s) (hc : a.closes u s) :
    ∃ g : ℝ→ℂ,Continuous g ∧
      (∀ t,Complex.exp (g t)=value (a.inv s (pt (cis t)))) ∧
      ∀ t,g (t+fullTurn)=g t-(fullTurn:ℂ)*Complex.I := by
  exact ⟨_,closure_circle_log_spec hg hc⟩

/-- The increasing charged-side clock on the old circle has
endpoint limits zero and one full turn. -/
theorem old_clock_endpoint_limits {u s : ℝ} (hus : u<s) {x : ℝ→ℝ}
    (hX : BijOn x (Ioo u s) (Ioo 0 fullTurn)) (hM : StrictMonoOn x (Ioo u s)) :
    Tendsto x (𝓝[>] u) (𝓝 0) ∧ Tendsto x (𝓝[<] s) (𝓝 fullTurn) := by
  have hπ : 0<fullTurn := by unfold fullTurn;positivity
  constructor
  · apply Metric.tendsto_nhds.2
    intro ε hε
    let c := min (ε/2) (fullTurn/2)
    have hc : c∈Ioo 0 fullTurn := ⟨lt_min (half_pos hε) (half_pos hπ),
      (min_le_right _ _).trans_lt (half_lt_self hπ)⟩
    obtain ⟨v,hv,he⟩ := hX.surjOn hc
    filter_upwards [Ioo_mem_nhdsGT hv.1] with w hw
    have hw' : w∈Ioo u s := ⟨hw.1,hw.2.trans hv.2⟩
    have hLt := hM hw' hv hw.2
    rw [he] at hLt
    rw [Real.dist_eq,sub_zero,abs_of_pos (hX.mapsTo hw').1]
    exact hLt.trans_le ((min_le_left _ _).trans (half_le_self hε.le))
  · apply Metric.tendsto_nhds.2
    intro ε hε
    let c := fullTurn-min (ε/2) (fullTurn/2)
    have hc : c∈Ioo 0 fullTurn := by
      dsimp [c]
      exact ⟨by linarith [min_le_right (ε/2) (fullTurn/2)],sub_lt_self _ (lt_min (half_pos hε) (half_pos hπ))⟩
    obtain ⟨v,hv,he⟩ := hX.surjOn hc
    filter_upwards [Ioo_mem_nhdsLT hv.2] with w hw
    have hw' : w∈Ioo u s := ⟨hv.1.trans hw.1,hw.2⟩
    have hLt := hM hv hw' hw.1
    rw [he] at hLt
    rw [Real.dist_eq,abs_of_neg (sub_neg.2 (hX.mapsTo hw').2)]
    dsimp [c] at hLt
    linarith [min_le_left (ε/2) (fullTurn/2)]

/-- For the genuine increasing charged-side old circle clock,
any actual continuous lift of the complete Jordan traversal has
the exact signed one-turn increment. In particular the two
physical visits use different deck indices in a common sheet. -/
theorem closure_log_increment {a : PlaneRay} {u s : ℝ}
    (hg : a.geometricTo s) (hc : a.closes u s) (e : Side)
    {x : ℝ→ℝ} (hX : BijOn x (Ioo u s) (Ioo 0 fullTurn))
    (hM : StrictMonoOn x (Ioo u s)) (hxc : ContinuousOn x (Ioo u s))
    (hRead : ∀ v∈Ioo u s,pt (a.η v)=a.inv s (pt (cis (a.w s+e.sign*x v))))
    {ell : ℝ→ℂ} (hell : ContinuousOn ell (Icc u s))
    (hExp : ∀ v∈Icc u s,Complex.exp (ell v)=a.η v) :
    ell s-ell u=-(e.sign*fullTurn:ℝ)*Complex.I := by
  obtain ⟨g,hgC,hgE,hgStep⟩ := closure_circle_log hg hc
  let J := Ioo u s
  let θ := fun v=>a.w s+e.sign*x v
  let f := g∘θ
  have hθc : ContinuousOn θ J := continuousOn_const.add (hxc.const_mul _)
  have hf : ContinuousOn f J := hgC.comp_continuousOn hθc
  have hEq (v : ℝ) (hv : v∈J) : Complex.exp (ell v)=Complex.exp (f v) := by
    rw [hExp v (Ioo_subset_Icc_self hv)]
    change _=Complex.exp (g (θ v))
    rw [hgE,←hRead v hv]
    rfl
  obtain ⟨v₀,hv₀⟩ := nonempty_Ioo.2 hc.1
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (hEq v₀ hv₀)
  let c : ℂ := (n:ℂ)*(2*Real.pi*Complex.I)
  let F := fun v=>f v+c
  have hFc : ContinuousOn F J := hf.add continuousOn_const
  have hCexp : Complex.exp c=1 := Complex.exp_int_mul_two_pi_mul_I n
  have hEF (v : ℝ) (hv : v∈J) : Complex.exp (ell v)=Complex.exp (F v) := by
    rw [F,Complex.exp_add,hCexp,mul_one];exact hEq v hv
  letI : PreconnectedSpace J := Subtype.preconnectedSpace isPreconnected_Ioo
  have hConst := Complex.isCoveringMap_exp.eq_of_comp_eq
    (continuousOn_iff_continuous_restrict.1 (hell.mono Ioo_subset_Icc_self))
    (continuousOn_iff_continuous_restrict.1 hFc)
    (funext fun v=>Subtype.ext (hEF v v.2)) ⟨v₀,hv₀⟩ hn
  have hReadF (v : ℝ) (hv : v∈J) : ell v=F v := congrFun hConst ⟨v,hv⟩
  obtain ⟨hLeft,hRight⟩ := old_clock_endpoint_limits hc.1 hX hM
  have hL : Tendsto F (𝓝[>] u) (𝓝 (g (a.w s)+c)) := by
    have h := hgC.continuousAt.tendsto.comp (hLeft.const_mul e.sign |>.const_add (a.w s))
    simpa [F,f,θ] using h.add_const c
  have hR : Tendsto F (𝓝[<] s) (𝓝 (g (a.w s+e.sign*fullTurn)+c)) := by
    have h := hgC.continuousAt.tendsto.comp (hRight.const_mul e.sign |>.const_add (a.w s))
    exact h.add_const c
  have hLJ : ∀ᶠ v in 𝓝[>] u,v∈J := Ioo_mem_nhdsGT hc.1
  have hRJ : ∀ᶠ v in 𝓝[<] s,v∈J := Ioo_mem_nhdsLT hc.1
  have hellL := (hell u ⟨le_rfl,hc.1.le⟩).tendsto.mono_left
    (nhdsWithin_le_iff.2 (hLJ.mono fun _ hv=>Ioo_subset_Icc_self hv))
  have hellR := (hell s ⟨hc.1.le,le_rfl⟩).tendsto.mono_left
    (nhdsWithin_le_iff.2 (hRJ.mono fun _ hv=>Ioo_subset_Icc_self hv))
  have hu : ell u=g (a.w s)+c := tendsto_nhds_unique hellL
    (hL.congr' (hLJ.mono fun v hv=>(hReadF v hv).symm))
  have hs : ell s=g (a.w s+e.sign*fullTurn)+c := tendsto_nhds_unique hellR
    (hR.congr' (hRJ.mono fun v hv=>(hReadF v hv).symm))
  rw [hs,hu]
  cases e
  · simp only [Side.sign,neg_one_mul,neg_neg]
    have h := hgStep (a.w s-fullTurn)
    rw [sub_add_cancel] at h
    rw [show a.w s + -fullTurn=a.w s-fullTurn by ring]
    linear_combination -h
  · simp only [Side.sign,one_mul,Complex.ofReal_neg]
    rw [hgStep]
    ring

end IGBlueprint.Lib.N28_2
