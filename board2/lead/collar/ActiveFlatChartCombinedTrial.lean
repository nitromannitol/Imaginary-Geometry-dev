import IGBlueprint.Lib.N4_1Flat
import IGBlueprint.Lib.N4_1BVReflect
import InteractingSLE.Spec.Sec7.R5LiftOrder
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.OpenMapping

/-! The transition between the two active post-Loewner coordinates
is flat once its imaginary component tends to zero at the buffered banks. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped ComplexConjugate
open QuantumZipper (H Hbar)
open InteractingSLE.Analysis.SchwarzHarmonic
namespace IGBlueprint.Lib.N4_1

theorem real_extension_of_im_limit {f : ℂ → ℂ} {x r : ℝ} (hr : 0<r)
    (hd : DifferentiableOn ℂ f (ball (x:ℂ) r∩H))
    (hlim : ∀ t : ℝ, (t:ℂ)∈ball (x:ℂ) r → Tendsto (fun z => (f z).im) (𝓝[H] (t:ℂ)) (𝓝 0)) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball (x:ℂ) r) ∧ EqOn G f (ball (x:ℂ) r∩H) ∧
      ∀ z∈ball (x:ℂ) r, z.im=0 → (G z).im=0 := by
  let B := ball (x:ℂ) r
  let D := B∩H
  have hDo : IsOpen D := isOpen_ball.inter QuantumZipper.isOpen_H
  have hDc : Convex ℝ D := (convex_ball _ _).inter (convex_halfSpace_im_gt 0)
  let u := fun z => (f z).im
  have hu : InnerProductSpace.HarmonicOnNhd u D := fun z hz => (hd.analyticAt (hDo.mem_nhds hz)).harmonicAt_im
  have hconj (z : ℂ) (hz : z∈B) : conj z∈B := by rw [mem_ball,←conj_ofReal x,dist_conj_conj]; exact hz
  have huL (t : ℝ) (ht : (t:ℂ)∈B) : Tendsto u (𝓝[D] (t:ℂ)) (𝓝 0) :=
    (hlim t ht).mono_left (nhdsWithin_mono _ inter_subset_right)
  have ho := harmonicOnNhd_oddExtension isOpen_ball hconj hu huL
  obtain ⟨A,hA,hRe⟩ := ho.exists_analyticOnNhd_ball_re_eq
  let q := fun z => f z-I*A z
  have hqd : DifferentiableOn ℂ q D := hd.sub ((hA.differentiableOn.mono inter_subset_left).const_mul I)
  have hqr (z : ℂ) (hz : z∈D) : (q z).im=0 := by
    have he := (hRe hz.1).trans (oddExtension_of_pos hz.2)
    change (A z).re=(f z).im at he
    simp [q,Complex.mul_im,he]
  let z₀ : ℂ := (x:ℂ)+((r/2:ℝ):ℂ)*I
  have hz₀ : z₀∈D := by
    refine ⟨?_,?_⟩
    · change dist ((x:ℂ)+((r/2:ℝ):ℂ)*I) (x:ℂ)<r
      rw [dist_eq_norm,add_sub_cancel_left,norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0<r/2)]
      linarith
    · change 0<z₀.im; simp [z₀,show 0<r/2 by linarith]
  obtain hconst|hopen := (hqd.analyticOnNhd hDo).is_constant_or_isOpen hDc.isPreconnected
  · obtain ⟨c,hc⟩ := hconst
    have hcim : c.im=0 := hc z₀ hz₀ ▸ hqr z₀ hz₀
    let G := fun z => I*A z+c
    refine ⟨G,(hA.differentiableOn.const_mul I).add_const _,?_,?_⟩
    · intro z hz
      have he := hc z hz
      change f z-I*A z=c at he
      change I*A z+c=f z
      rw [←he]; ring
    · intro z hz hzi
      have he := (hRe hz).trans (oddExtension_of_im_eq_zero hzi)
      change (A z).re=0 at he
      simp [G,Complex.mul_im,he,hcim]
  · have hqopen := hopen D subset_rfl hDo
    have hmem : q z₀∈q '' D := ⟨z₀,hz₀,rfl⟩
    obtain ⟨δ,hδ,hδq⟩ := isOpen_iff.1 hqopen (q z₀) hmem
    let y := q z₀+((δ/2:ℝ):ℂ)*I
    have hy : y∈ball (q z₀) δ := by
      change dist (q z₀+((δ/2:ℝ):ℂ)*I) (q z₀)<δ
      rw [dist_eq_norm,add_sub_cancel_left,norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0<δ/2)]
      linarith
    obtain ⟨v,hv,hvy⟩ := hδq hy
    have hvim : y.im=0 := hvy ▸ hqr v hv
    have hpos : 0<y.im := by simp [y,Complex.mul_im,hqr z₀ hz₀,show 0<δ/2 by linarith]
    exact (hpos.ne' hvim).elim

end IGBlueprint.Lib.N4_1
#print axioms IGBlueprint.Lib.N4_1.real_extension_of_im_limit


set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open QuantumZipper (H Hbar)
namespace IGBlueprint.Lib.N4_1
open IGBlueprint

/-- A transition mapping into H that has vanishing imaginary part on
a buffered real interval has a locally injective flat extension. -/
theorem flat_transition_of_im_limits {O Ob : IGBlueprint.Window} {f : ℂ → ℂ}
    (hOH : points O⊆H) (hd : DifferentiableOn ℂ f (points O)) (hmap : MapsTo f (points O) H)
    (hlim : ∀ x : ℝ, (x:ℂ)∈closure (points Ob) → ∃ r>0, ball (x:ℂ) r∩H⊆points O ∧
      ∀ t : ℝ, (t:ℂ)∈ball (x:ℂ) r → Tendsto (fun z => (f z).im) (𝓝[H] (t:ℂ)) (𝓝 0)) :
    let F := extendFrom (points O) f
    EqOn F f (points O) ∧ FlatAt O Ob F := by
  intro F
  have hF : EqOn F f (points O) := extendFrom_extends hd.continuousOn
  refine ⟨hF,?_⟩
  intro x hx
  obtain ⟨r,hr,hsub,hL⟩ := hlim x hx
  obtain ⟨G,hG,hGf,hGr⟩ := real_extension_of_im_limit hr (hd.mono hsub) hL
  have hGupper : ∀ z∈H∩ball (x:ℂ) r, 0<(G z).im := by
    intro z hz
    rw [hGf ⟨hz.2,hz.1⟩]
    exact hmap (hsub ⟨hz.2,hz.1⟩)
  have hxB : (x:ℂ)∈ball (x:ℂ) r := mem_ball_self hr
  have hnc : ¬ ∀ᶠ z in 𝓝 (x:ℂ), G z=G x := by
    intro h
    have hxcl : (x:ℂ)∈closure H := by
      change (x:ℂ)∈closure QuantumZipper.H
      rw [InteractingSLE.closure_H]; simp [QuantumZipper.Hbar]
    haveI : NeBot (𝓝[H] (x:ℂ)) := mem_closure_iff_nhdsWithin_neBot.1 hxcl
    have hHmem : ∀ᶠ z in 𝓝[H] (x:ℂ), z∈H := self_mem_nhdsWithin
    have hBmem : ∀ᶠ z in 𝓝[H] (x:ℂ), z∈ball (x:ℂ) r := nhdsWithin_le_nhds (ball_mem_nhds _ hr)
    obtain ⟨z,hz,hzH,hzB⟩ := ((h.filter_mono nhdsWithin_le_nhds).and (hHmem.and hBmem)).exists
    have hp := hGupper z ⟨hzH,hzB⟩
    rw [hz,hGr _ hxB (ofReal_im x)] at hp
    exact (lt_irrefl _ hp)
  have hder := InteractingSLE.Sec7.R5Lift.deriv_ne_zero_of_real_of_im_pos hr hG hGr hGupper hnc
  have hs : HasStrictDerivAt G (deriv G x) x :=
    ((hG.analyticAt (isOpen_ball.mem_nhds hxB)).contDiffAt (n:=1)).hasStrictDerivAt one_ne_zero
  obtain ⟨ε,hε,hleft⟩ := Metric.eventually_nhds_iff.1 (hs.eventually_left_inverse hder)
  let δ := min r ε / 2
  have hδ : 0<δ := by positivity
  have hδr : δ<r := by dsimp [δ]; linarith [min_le_left r ε]
  have hδε : δ<ε := by dsimp [δ]; linarith [min_le_right r ε]
  have hδsub : ball (x:ℂ) δ⊆ball (x:ℂ) r := ball_subset_ball hδr.le
  have hi : InjOn G (ball (x:ℂ) δ) := by
    intro z hz y hy he
    have hz' := hleft (ball_subset_ball hδε.le hz)
    have hy' := hleft (ball_subset_ball hδε.le hy)
    rw [he] at hz'
    exact hz'.symm.trans hy'
  have hEq : EqOn F G (ball (x:ℂ) δ∩Hbar) := by
    intro z hz
    have hzB := hδsub hz.1
    have hzcl : z∈closure H := InteractingSLE.closure_H.symm ▸ hz.2
    have hloc : points O∈𝓝[H] z := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds hzB),self_mem_nhdsWithin] with y hy hH
      exact hsub ⟨hy,hH⟩
    have hzcl' : z∈closure (points O) := by
      haveI : NeBot (𝓝[H] z) := mem_closure_iff_nhdsWithin_neBot.1 hzcl
      exact mem_closure_of_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[H] z) (𝓝 z)) hloc
    have hlimG : Tendsto G (𝓝[points O] z) (𝓝 (G z)) :=
      ((hG.differentiableAt (isOpen_ball.mem_nhds hzB)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    have he : G=ᶠ[𝓝[points O] z] f := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds hzB),self_mem_nhdsWithin] with y hy hOy
      exact hGf ⟨hy,hOH hOy⟩
    exact extendFrom_eq hzcl' (hlimG.congr' he)
  refine ⟨δ,hδ,fun z hz => hsub ⟨hδsub hz.1,hz.2⟩,
    (hG.continuousOn.mono fun z hz => hδsub hz.1).congr hEq,?_,?_⟩
  · intro z hz hzero
    rw [hEq ⟨hz,show z∈Hbar from hzero.ge⟩]
    exact hGr z (hδsub hz) hzero
  · intro z hz y hy he
    apply hi hz.1 hy.1
    rw [←hEq hz,←hEq hy,he]

end IGBlueprint.Lib.N4_1
#print axioms IGBlueprint.Lib.N4_1.flat_transition_of_im_limits
