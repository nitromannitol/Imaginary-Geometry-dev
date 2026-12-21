import IGBlueprint.Lib.N27_5CollarProfiles
import IGBlueprint.Lib.N28_3MobiusRescaled
import IGBlueprint.Lib.N59_2ThinTest
import IGBlueprint.Lib.N59_2TestMassBound
import IGBlueprint.Lib.N59_2BoundaryCorrection
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N25_2FieldBasics

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric Complex
namespace IGBlueprint.Lib.N27_5BankMeanRead
open N28_3 N59_2 N27_5CollarProfiles

theorem localThin_support_compact {K : Set ℂ} (hK : IsCompact K)
    {Φ : PlaneTest} (hΦ : tsupport Φ⊆K) (n : ℕ) :
    tsupport (localThin Φ n)⊆(fun z => restoreHeight (((2:ℝ)^n)⁻¹,z)) '' K := by
  let d := (2:ℝ)^n
  have hd : 0<d := by dsimp [d]; positivity
  let A := verticalScale d hd.ne'
  let T := fun z : ℂ => restoreHeight (d⁻¹,z)
  have hT : Continuous T := contDiff_restoreHeight.continuous.comp (continuous_const.prodMk continuous_id)
  apply closure_minimal _ (hK.image hT).isClosed
  intro z hz
  have he : localThin Φ n z=d*Φ (A z) := by
    change d*Φ ((z.re:ℂ)+(d*z.im:ℝ)*I)=_
    have hEq : (z.re:ℂ)+(d*z.im:ℝ)*I=A z := by
      apply Complex.ext <;> simp [A]
    rw [hEq]
  have hΦ' : Φ (A z)≠0 := fun h => hz (by rw [he,h,mul_zero])
  refine ⟨A z,hΦ (subset_tsupport _ hΦ'),?_⟩
  apply Complex.ext <;> simp [A,T,←mul_assoc,hd.ne']

/-- A continuous correction with literal real boundary limit c contributes
exactly c times the test mass to a frozen boundary read, uniformly over
every compactly supported H³-bounded test family. -/
theorem local_correction_limit {V : Window} {a : ℂ→ℝ} {J : Set ℝ} {c : ℝ}
    (ha : ContinuousOn a (points V))
    (hlim : ∀ y∈J,Tendsto a (𝓝[H] (y:ℂ)) (𝓝 c))
    {K : Set ℂ} (hK : IsCompact K) (hKH : K⊆H) (hKJ : Complex.re '' K⊆J)
    (Φ : ℕ→PlaneTest) (hΦ : ∀ n,tsupport (Φ n)⊆K)
    (hB : ∃ B,∀ n,sobolevSq 3 (Φ n)≤B)
    (hthin : ∀ᶠ n in atTop,tsupport (localThin (Φ n) n)⊆points V) :
    Tendsto (fun n => (∫ z,a z*asTest V (localThin (Φ n) n) z)-c*∫ z : ℂ,Φ n z) atTop (𝓝 0) := by
  obtain ⟨B,hB⟩ := hB
  let R := max 0 ((volume K).toReal+B)
  have hR : 0≤R := le_max_left _ _
  obtain ⟨N,hN⟩ := eventually_atTop.1 hthin
  let φ (n : ℕ) : Test V := if N≤n then asTest V (localThin (Φ n) n) else 0
  let L (n : ℕ) := (fun z => restoreHeight (((2:ℝ)^n)⁻¹,z)) '' K
  have hS : ∀ n,Function.support (φ n : ℂ→ℝ)⊆L n := by
    intro n
    by_cases hn : N≤n
    · have hEq : (φ n : ℂ→ℝ)=localThin (Φ n) n := by
        funext z
        simp only [φ,if_pos hn]
        exact thin_asTest_apply (Φ n) (d:=(2:ℝ)^n) (by positivity) (hN n hn) z
      rw [hEq]
      exact (subset_tsupport _).trans (localThin_support_compact hK (hΦ n) n)
    · simp [φ,hn]
  have hm : ∀ n,(∫ z : ℂ,|φ n z|)≤R := by
    intro n
    by_cases hn : N≤n
    · have he : (∫ z : ℂ,|φ n z|)=∫ z : ℂ,|Φ n z| := by
        have hφc : HasCompactSupport (fun z : ℂ => |Φ n z|) := by
          apply (Φ n).hasCompactSupport.of_isClosed_subset isClosed_closure
          apply closure_minimal _ isClosed_closure
          intro z hz
          exact subset_tsupport _ (fun h => hz (by simp [h]))
        rw [←thin_mass_continuous (fun z => |Φ n z|) ((Φ n).contDiff.continuous.abs) hφc
          (d:=(2:ℝ)^n) (by positivity)]
        apply integral_congr_ae (ae_of_all _ fun z => ?_)
        simp only [φ,if_pos hn]
        change |(asTest V (fun w : ℂ => (2:ℝ)^n*(Φ n) (w.re+((2:ℝ)^n*w.im:ℝ)*I))) z|=
          (2:ℝ)^n*|(Φ n) (z.re+((2:ℝ)^n*z.im:ℝ)*I)|
        rw [thin_asTest_apply (Φ n) (d:=(2:ℝ)^n) (by positivity) (hN n hn),abs_mul,abs_of_pos (by positivity : 0<(2:ℝ)^n)]
      rw [he]
      have h := test_abs_mass_le hK (hΦ n)
      exact (h.trans (by linarith [hB n])).trans (le_max_right _ _)
    · simpa [φ,hn] using hR
  have hsmall : ∀ η>0,∀ᶠ n in atTop,∀ z∈L n,|a z-c|≤η := by
    intro η hη
    let W : Set ℂ := ⋃ (y : ℝ) (r : ℝ) (_ : y∈J) (_ : 0<r)
      (_ : ∀ z∈ball (y:ℂ) r∩H,|a z-c|≤η),ball (y:ℂ) r
    have hW : IsOpen W := isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
      isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball
    have hWJ (y : ℝ) (hy : y∈J) : (y:ℂ)∈W := by
      have h := (hlim y hy).eventually (ball_mem_nhds c hη)
      obtain ⟨r,hr,hs⟩ := Metric.mem_nhdsWithin_iff.1 h
      refine mem_iUnion.2 ⟨y,mem_iUnion.2 ⟨r,mem_iUnion.2 ⟨hy,mem_iUnion.2 ⟨hr,mem_iUnion.2 ⟨?_,mem_ball_self hr⟩⟩⟩⟩⟩
      intro z hz
      have he := hs hz
      change a z∈ball c η at he
      rw [mem_ball,Real.dist_eq] at he
      exact he.le
    let O := restoreHeight ⁻¹' W
    have hO : IsOpen O := hW.preimage contDiff_restoreHeight.continuous
    have h0 : ({0}:Set ℝ)×ˢ K⊆O := by
      rintro ⟨t,z⟩ ⟨ht,hz⟩
      have he : t=0 := ht
      subst t
      change restoreHeight (0,z)∈W
      have h : restoreHeight (0,z)=(z.re:ℂ) := by apply Complex.ext <;> simp
      rw [h]
      exact hWJ _ (hKJ (mem_image_of_mem _ hz))
    obtain ⟨S,T,hS',hT,hS0,hTK,hST⟩ := generalized_tube_lemma isCompact_singleton hK hO h0
    have hdecay : Tendsto (fun n : ℕ => ((2:ℝ)^n)⁻¹) atTop (𝓝 0) := by
      simpa only [inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0≤(2:ℝ)⁻¹) (by norm_num : (2:ℝ)⁻¹<1)
    filter_upwards [hdecay.eventually (hS'.mem_nhds (hS0 (mem_singleton 0)))] with n hn z hz
    obtain ⟨v,hv,rfl⟩ := hz
    have hW' : restoreHeight (((2:ℝ)^n)⁻¹,v)∈W := hST ⟨hn,hTK hv⟩
    obtain ⟨y,r,hy,hr,hgood,hm⟩ := by simpa only [W,mem_iUnion] using hW'
    have hzH : restoreHeight (((2:ℝ)^n)⁻¹,v)∈H := by
      change 0<(restoreHeight (((2:ℝ)^n)⁻¹,v)).im
      rw [restoreHeight_im]
      exact mul_pos (by positivity) (hKH hv)
    exact hgood _ ⟨hm,hzH⟩
  have hcorr := boundary_correction_zero (μ:=volume) hR
    (fun n => (φ n).contDiff.continuous.integrable_of_hasCompactSupport (φ n).hasCompactSupport) hS hm
    (fun n => N4_6FieldCompose.integrable_mul_test (ha.sub continuousOn_const) (φ n)) hsmall
  refine hcorr.congr' ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  have hmass := thin_asTest_mass (Φ n) (d:=(2:ℝ)^n) (by positivity) (hN n hn)
  change (∫ z : ℂ,asTest V (localThin (Φ n) n) z)=∫ z : ℂ,Φ n z at hmass
  simp only [φ,if_pos hn]
  change (∫ z : ℂ,(a z-c)*asTest V (localThin (Φ n) n) z)=_
  calc
    _ = (∫ z,a z*asTest V (localThin (Φ n) n) z)-(∫ z,c*asTest V (localThin (Φ n) n) z) := by
      simp only [sub_mul]
      rw [integral_sub (N4_6FieldCompose.integrable_mul_test ha _) (N4_6FieldCompose.integrable_mul_test continuousOn_const _)]
    _ = _ := by rw [integral_const_mul,hmass]

/-- Add the actual continuous chart mean to the pushed local noise
reading. The same Jacobian push is used in both terms, and the entire
regular-field pullback is evaluated on its original sample. -/
theorem chart_bank_read {U V : Window} {F : ℂ→ℂ} {m a : ℂ→ℝ}
    (hm : ContinuousOn m (points U)) (hF : ContinuousOn F (points V))
    (hFV : MapsTo F (points V) (points U)) (ha : ContinuousOn a (points V))
    {h g : Fld U} (hh : h=g+regular U m) (P : Test V→Test U)
    (hP : ∀ φ,pullAdd V F a h φ=h (P φ)+∫ z,a z*φ z)
    (hPi : ∀ φ,(∫ z,m z*P φ z)=∫ z,m (F z)*φ z)
    {J : Set ℝ} {c : ℝ}
    (hlim : ∀ y∈J,Tendsto (fun z=>m (F z)+a z) (𝓝[H] (y:ℂ)) (𝓝 c))
    {K : Set ℂ} (hK : IsCompact K) (hKH : K⊆H) (hKJ : Complex.re '' K⊆J)
    (Φ : ℕ→PlaneTest) (hΦ : ∀ n,tsupport (Φ n)⊆K)
    (hB : ∃ B,∀ n,IGBlueprint.sobolevSq 3 (Φ n)≤B)
    (hthin : ∀ᶠ n in atTop,tsupport (localThin (Φ n) n)⊆points V)
    (hzero : Tendsto (fun n=>g (P (asTest V (localThin (Φ n) n)))) atTop (𝓝 0)) :
    Tendsto (fun n=>pullAdd V F a h (asTest V (localThin (Φ n) n))-
      c*∫ z : ℂ,Φ n z) atTop (𝓝 0) := by
  have hmF := hm.comp hF hFV
  have hcorr := local_correction_limit (hmF.add ha) hlim hK hKH hKJ Φ hΦ hB hthin
  have hl := hzero.add hcorr
  simp only [add_zero] at hl
  refine hl.congr fun n=>?_
  let φ := asTest V (localThin (Φ n) n)
  change g (P φ)+((∫ z,(m (F z)+a z)*φ z)-c*∫ z : ℂ,Φ n z)=_
  rw [hP,hh]
  change _=g (P φ)+regular U m (P φ)+(∫ z,a z*φ z)-c*∫ z : ℂ,Φ n z
  rw [N25_2.regular_apply (hm.locallyIntegrableOn U.isOpen.measurableSet),hPi]
  simp only [add_mul]
  rw [integral_add (N4_6FieldCompose.integrable_mul_test hmF _) (N4_6FieldCompose.integrable_mul_test ha _)]
  ring

end IGBlueprint.Lib.N27_5BankMeanRead

#print axioms IGBlueprint.Lib.N27_5BankMeanRead.localThin_support_compact
#print axioms IGBlueprint.Lib.N27_5BankMeanRead.local_correction_limit
#print axioms IGBlueprint.Lib.N27_5BankMeanRead.chart_bank_read
