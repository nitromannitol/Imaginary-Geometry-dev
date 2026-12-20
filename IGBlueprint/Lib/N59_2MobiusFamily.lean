import IGBlueprint.Lib.N59_2MobiusProfileBound
import IGBlueprint.Lib.N59_2ThinSupport

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open QuantumZipper.CA
namespace IGBlueprint.Lib.N59_2
open N28_3

/-- The exact Jacobian-pushed profiles of any frozen literal-test family
remain on one compact interior set with a uniform H³ bound. -/
theorem mobius_profile_family {a b c d : ℝ} (hdet : 0<a*d-b*c)
    {U V : Window} {x ε : ℝ} (hε : 0<ε)
    (hV : points V=ball (x:ℂ) ε∩H)
    {I J : Set ℝ} (hI : IsOpen I) (hJ : J⊆Ioo (x-ε) (x+ε))
    (hclear : ∀ y∈J,-c*y+a≠0)
    (hIJ : ∀ y∈J,(d*y-b)/(-c*y+a)∈I)
    {P : Test V→Test U}
    (hPs : ∀ φ,tsupport (P φ : ℂ→ℝ)⊆realMobius d (-b) (-c) a '' points V)
    (hPj : ∀ (φ : Test V) z,z∈points V →
      P φ (realMobius d (-b) (-c) a z)*‖deriv (realMobius d (-b) (-c) a) z‖^2=φ z)
    {K : Set ℂ} (hK : IsCompact K) (hKH : K⊆H) (hKJ : Complex.re '' K⊆J)
    (Φ : ℕ→PlaneTest) (hΦ : ∀ n,tsupport (Φ n)⊆K)
    (hB : ∃ B,∀ n,sobolevSq 3 (Φ n)≤B) :
    (∀ᶠ n in atTop,tsupport (thinTest (Φ n) n)⊆points V) ∧
    ∃ L : Set ℂ,IsCompact L ∧ L⊆H ∧ Complex.re '' L⊆I ∧
      ∃ B : ℝ,∀ᶠ n in atTop,
        tsupport (rescaleTest (P (asTest V (thinTest (Φ n) n))) (by positivity : 0<(2:ℝ)^n))⊆L ∧
        sobolevSq 3 (rescaleTest (P (asTest V (thinTest (Φ n) n))) (by positivity : 0<(2:ℝ)^n))≤B := by
  have hVH : points V⊆H := by rw [hV]; exact inter_subset_right
  have hthin : ∀ᶠ n in atTop,tsupport (thinTest (Φ n) n)⊆points V := by
    rw [hV]
    exact thinTest_eventually_halfDisk hK hKH hε (hKJ.trans hJ) Φ hΦ
  refine ⟨hthin,?_⟩
  let O : Set ℂ := H∩Complex.re ⁻¹' I∩{z | c*z.re+d≠0}
  have hO : IsOpen O := (QuantumZipper.isOpen_H.inter (hI.preimage Complex.continuous_re)).inter
    (isOpen_ne_fun ((continuous_const.mul Complex.continuous_re).add continuous_const) continuous_const)
  have hden (z : ℂ) (hz : z∈K) : (-c)*z.re+a≠0 := hclear _ (hKJ (mem_image_of_mem _ hz))
  have hzero (z : ℂ) (hz : z∈K) : rescaledMobius d (-b) (-c) a (0,z)∈O := by
    let v := rescaledMobius d (-b) (-c) a (0,z)
    have hr : restoreHeight (0,z)=(z.re:ℂ) := by apply Complex.ext <;> simp
    have hdet' : 0<d*a-(-b)*(-c) := by nlinarith
    refine ⟨⟨?_,?_⟩,?_⟩
    · change 0<v.im
      rw [rescaledMobius_im,hr]
      have hc : ((-c:ℝ):ℂ)*(z.re:ℂ)+a≠0 := by exact_mod_cast hden z hz
      exact div_pos (mul_pos hdet' (hKH hz)) (Complex.normSq_pos.2 hc)
    · change v.re∈I
      rw [rescaledMobius_re,hr]
      have he : realMobius d (-b) (-c) a (z.re:ℂ)=(((d*z.re-b)/(-c*z.re+a):ℝ):ℂ) := by
        unfold realMobius
        push_cast
        ring
      rw [he,Complex.ofReal_re]
      exact hIJ _ (hKJ (mem_image_of_mem _ hz))
    · change c*v.re+d≠0
      intro h
      have h' := rescaledMobius_denom_after_inverse hdet (t:=0) (z:=z) (hden z hz)
      apply h'
      change (c:ℂ)*restoreHeight (0,v)+d=0
      apply Complex.ext
      · simpa using h
      · simp
  obtain ⟨δ,hδ,L,hL,hLO,hmap⟩ := rescaled_mobius_compact_image
      (a:=d) (b:=-b) (c:=-c) (d:=a) hK hO hden hzero
  have hLH : L⊆H := fun z hz => (hLO hz).1.1
  have hLI : Complex.re '' L⊆I := by rintro _ ⟨z,hz,rfl⟩; exact (hLO hz).1.2
  have hLden : ∀ z∈L,c*z.re+d≠0 := fun z hz => (hLO hz).2
  have hlim : Tendsto (fun n : ℕ => ((2:ℝ)^n)⁻¹) atTop (𝓝 0) := by
    simpa only [inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0≤(2:ℝ)⁻¹) (by norm_num : (2:ℝ)⁻¹<1)
  have hsmall := hlim.eventually (Iio_mem_nhds hδ)
  have hS : ∀ᶠ n in atTop, tsupport (thinTest (Φ n) n)⊆points V ∧
      tsupport (rescaleTest (P (asTest V (thinTest (Φ n) n))) (by positivity : 0<(2:ℝ)^n))⊆L := by
    filter_upwards [hthin,hsmall] with n hn hδn
    exact ⟨hn,rescaled_mobius_push_support hdet hVH hPs hPj (Φ n) n hn (hΦ n) hL
      (hmap _ ⟨by positivity,le_of_lt hδn⟩)⟩
  obtain ⟨B,hB⟩ := hB
  obtain ⟨C,hC⟩ := mobius_profile_norm_uniform hdet hVH hPs hPj hL hLH hLden Φ hB hS
  exact ⟨L,hL,hLH,hLI,C,(hS.and hC).mono (fun n hn => ⟨hn.1.2,hn.2⟩)⟩

end IGBlueprint.Lib.N59_2
