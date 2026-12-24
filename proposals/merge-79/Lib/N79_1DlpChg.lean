import IGBlueprint.Lib.N79_1DlpInv
import IGBlueprint.Lib.N15_4ChartReflection
import IGBlueprint.Lib.N14_1LocalCalibration

/-!
# Node 79.1, change of coordinates in a pocket: the transition map and its argument

`transition`: from the inverse of the reading map in the pocket chart (`N79_1DlpInv.inverse`) the change of coordinates `T` between the pocket and the
half-plane at the force mark: a reflected conformal map which fixes the root. The difference of the argument of the pocket chart and of the turn of the
reading map is the lift of the argument of `T'`; it tends to 0 at the points of the diameter on the old edge (`N79_1DlpTrn.turn_zero`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real ComplexConjugate ComplexOrder

namespace IGBlueprint.Lib.N79_1Dlp

open IGBlueprint
open IGBlueprint.Lib.N47_2FinLaw (argMul argInv argDiv)
open QuantumZipper.CA (schwarzReflect)
open InteractingSLE.R16

variable {m M : ℝ} {f fc : ℂ → ℂ} {Z : Set ℂ}

theorem transition (h : Rdg m M f fc Z) {α : ℂ → ℝ} (hα : Lift (Sr m) f α) (h1 : Tendsto f (𝓝[Sr m] (m:ℂ)) (𝓝 (M:ℂ)))
    (h1' : Tendsto α (𝓝[Sr m] (m:ℂ)) (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) {ψ θ : ℂ → ℂ} {F : ℝ}
    (θc : ContinuousOn θ (QuantumZipper.Hbar ∩ ball (0:ℂ) δ)) (θd : DifferentiableOn ℂ θ (halfDisk δ)) (θi : InjOn θ (halfDisk δ))
    (θm : MapsTo θ (halfDisk δ) (Sr m)) (θe : ∀ ζ ∈ QuantumZipper.Hbar ∩ ball (0:ℂ) δ, fc (θ ζ) = ψ ζ)
    (θr : ∀ ζ ∈ ball (0:ℂ) δ, ζ.im = 0 → (θ ζ).re = 0) (θ0 : θ 0 = F * Complex.I)
    {aP : ℂ → ℝ} (hP : Lift (halfDisk δ) (fun ζ => Complex.I * ψ ζ) aP) {S : Set ℝ} (hS : ∀ ε > (0:ℝ), ∃ x ∈ S, |x| < ε)
    (hS1 : ∀ x ∈ S, |x| < δ → Tendsto aP (𝓝[halfDisk δ] (x:ℂ)) (𝓝 0) ∧ (ψ x).re = 0) :
    ∃ T : ℂ → ℂ, ∃ ρ > 0, ρ ≤ δ ∧ DifferentiableOn ℂ T (ball 0 ρ) ∧ InjOn T (ball 0 ρ) ∧ T 0 = 0 ∧ 0 < deriv T 0 ∧
      (∀ z ∈ ball (0:ℂ) ρ, T (conj z) = conj (T z)) ∧ MapsTo T (halfDisk ρ) QuantumZipper.H ∧
      (∀ z ∈ QuantumZipper.Hbar ∩ ball (0:ℂ) ρ, T z = Complex.I * θ z + F) ∧
      Lift (halfDisk ρ) T (fun ζ => aP ζ - α (θ ζ)) ∧
      ∀ x ∈ S, |x| < ρ → Tendsto (fun ζ => aP ζ - α (θ ζ)) (𝓝[halfDisk ρ] (x:ℂ)) (𝓝 0) := by
  set T₀ : ℂ → ℂ := fun z => Complex.I * θ z + F with hT₀
  have im0 : ∀ z, (T₀ z).im = (θ z).re := fun z => by simp [hT₀]
  have hRB : IsRealBoundaryConformal T₀ 0 δ := by
    rw [IsRealBoundaryConformal, Complex.ofReal_zero]
    refine ⟨(θd.const_mul _).add_const _, (continuousOn_const.mul θc).add continuousOn_const, fun z hz hz0 => by rw [im0]; exact θr z hz hz0,
      fun z hz => ?_, fun a ha b hb e => θi ha hb ?_⟩
    · show 0 < (T₀ z).im; rw [im0]; exact (θm hz).1
    · exact mul_left_cancel₀ Complex.I_ne_zero (add_right_cancel e)
  have hTd := hRB.differentiableOn_schwarzReflect
  have hTi := hRB.injOn_schwarzReflect
  have hTs := fun {z : ℂ} (hz : z ∈ ball ((0:ℝ):ℂ) δ) => hRB.im_schwarzReflect hz
  have hTp := fun {y : ℝ} (hy : (y:ℂ) ∈ ball ((0:ℝ):ℂ) δ) => hRB.deriv_schwarzReflect_pos hy
  rw [Complex.ofReal_zero] at hTd hTi
  simp only [Complex.ofReal_zero] at hTs hTp
  set T := schwarzReflect T₀ with hT
  have hTe : ∀ z : ℂ, 0 ≤ z.im → T z = T₀ z := fun z hz => by rw [hT]; unfold schwarzReflect; exact ite_eq_left hz
  have hT0 : T 0 = 0 := by
    rw [hTe 0 (by simp)]
    show Complex.I * θ 0 + F = 0
    rw [θ0, mul_left_comm, Complex.I_mul_I]; ring
  have h0δ : (0:ℂ) ∈ ball (0:ℂ) δ := mem_ball_self hδ
  have hconj : ∀ z ∈ ball (0:ℂ) δ, T (conj z) = conj (T z) := by
    intro z hz
    rcases lt_trichotomy z.im 0 with h0 | h0 | h0
    · have e1 : T z = conj (T₀ (conj z)) := by rw [hT]; unfold schwarzReflect; exact ite_eq_right (not_le.2 h0)
      rw [e1, hTe _ (by simp; exact h0.le), Complex.conj_conj]
    · have e1 : conj z = z := Complex.conj_eq_iff_im.2 h0
      rw [e1]; exact (Complex.conj_eq_iff_im.2 ((hTs hz).2.1 h0)).symm
    · have e1 : T (conj z) = conj (T₀ (conj (conj z))) := by
        rw [hT]; unfold schwarzReflect; exact ite_eq_right (not_le.2 (by simpa using h0))
      rw [e1, Complex.conj_conj, hTe z h0.le]
  have hD : ∀ {ρ : ℝ}, halfDisk ρ = {z : ℂ | 0 < z.im} ∩ ball (0:ℂ) ρ := rfl
  have hDo : ∀ ρ : ℝ, IsOpen (halfDisk ρ) := fun ρ => (isOpen_lt continuous_const Complex.continuous_im).inter isOpen_ball
  have hTT : EqOn T T₀ (halfDisk δ) := fun z hz => hTe z (show 0 < z.im from hz.1).le
  have hderT : ∀ z ∈ halfDisk δ, deriv T z = Complex.I * deriv θ z := fun z hz => by
    have e1 : deriv T z = deriv T₀ z := (hTT.eventuallyEq_of_mem ((hDo δ).mem_nhds hz)).deriv_eq
    rw [e1, hT₀, deriv_add_const, deriv_const_mul _ (θd.differentiableAt ((hDo δ).mem_nhds hz))]
  -- the lift
  set μ : ℂ → ℝ := fun ζ => aP ζ - α (θ ζ) with hμ
  have hμL : Lift (halfDisk δ) T μ := by
    refine ⟨hP.1.sub (hα.1.comp θd.continuousOn θm), fun z hz => ?_⟩
    have e2 : (fun ζ => Complex.I * ψ ζ) =ᶠ[𝓝 z] fun ζ => Complex.I * f (θ ζ) := by
      filter_upwards [(hDo δ).mem_nhds hz] with ζ hζ
      rw [← θe ζ ⟨show 0 ≤ ζ.im from (show 0 < ζ.im from hζ.1).le, hζ.2⟩, h.eq (θm hζ)]
    have hdf := (h.diff.differentiableAt ((isOpen_Sr m).mem_nhds (θm hz))).hasDerivAt
    have hdθ := (θd.differentiableAt ((hDo δ).mem_nhds hz)).hasDerivAt
    have e3 : deriv (fun ζ => Complex.I * ψ ζ) z = Complex.I * (deriv f (θ z) * deriv θ z) := by
      rw [e2.deriv_eq]; exact ((hdf.comp z hdθ).const_mul Complex.I).deriv
    have a1 := hP.2 z hz
    have a2 := hα.2 _ (θm hz)
    rw [e3] at a1
    have := argDiv a1 a2
    rwa [show Complex.I * (deriv f (θ z) * deriv θ z) / deriv f (θ z) = Complex.I * deriv θ z by
      field_simp [a2.1], ← hderT z hz] at this
  -- the calibrated lift near the root
  have hm' : MapsTo T (halfDisk δ) IGBlueprint.H := fun z hz => (hTs hz.2).1 hz.1
  obtain ⟨ρ, hρ, hρδ, a, haL, ha0⟩ := N14_1.exists_calibrated_halfDisk hδ (hTd.mono fun z hz => hz.2) hm'
    (hTd.continuousOn.mono inter_subset_right) (hTi.mono inter_subset_right) fun z hz hz0 => (hTs hz).2.1 hz0
  have hsub : halfDisk ρ ⊆ halfDisk δ := fun z hz => ⟨hz.1, ball_subset_ball hρδ.le hz.2⟩
  have hDconn : IsPreconnected (halfDisk ρ) := by
    rw [hD]; exact (((convex_Ioi (0:ℝ)).linear_preimage Complex.imLm).inter (convex_ball _ _)).isPreconnected
  have hint : ∀ z ∈ halfDisk ρ, ∃ n : ℤ, a z - μ z = n * fullTurn := fun z hz => N27_1Fin.argOf_diff (haL.2 z hz) (hμL.2 z (hsub hz))
  have hne : (halfDisk ρ).Nonempty := ⟨((ρ/2 : ℝ) : ℂ) * Complex.I, by
    refine ⟨show 0 < (((ρ/2 : ℝ) : ℂ) * Complex.I).im by simp; linarith, ?_⟩
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith⟩
  obtain ⟨z₁, hz₁⟩ := hne
  obtain ⟨n, hn⟩ := hint z₁ hz₁
  have hconst : ∀ z ∈ halfDisk ρ, a z - μ z = n * fullTurn := fun z hz => by
    rw [← hn]; exact N29_1.connected_turn_constant hDconn (haL.1.sub (hμL.1.mono hsub)) hint hz hz₁
  -- the constant is 0
  have hn0 : n = 0 := by
    obtain ⟨x, hxS, hxρ⟩ := hS ρ hρ
    have hxδ : |x| < δ := hxρ.trans hρδ
    obtain ⟨b1, b2⟩ := hS1 x hxS hxδ
    have xb : ∀ {r : ℝ}, |x| < r → (x:ℂ) ∈ ball (0:ℂ) r := fun hr => by rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    have hxH : (x:ℂ) ∈ QuantumZipper.Hbar ∩ ball (0:ℂ) δ := ⟨show 0 ≤ ((x:ℂ)).im by simp, xb hxδ⟩
    set w₀ := θ x with hw₀
    have w0 : w₀.re = 0 := θr _ (xb hxδ) (by simp)
    -- the turn of the reading map at the point of the diameter
    have c1 : Tendsto (fun ζ => α (θ ζ)) (𝓝[halfDisk ρ] (x:ℂ)) (𝓝 (n * fullTurn)) := by
      have c2 := (b1.mono_left (nhdsWithin_mono _ hsub)).sub ((ha0 x ⟨(abs_lt.1 hxρ).1, (abs_lt.1 hxρ).2⟩).sub_const (n * fullTurn))
      have c3 : Tendsto (fun ζ => aP ζ - (a ζ - n * fullTurn)) (𝓝[halfDisk ρ] (x:ℂ)) (𝓝 (n * fullTurn)) := by simpa using c2
      refine c3.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ζ hζ
      have := hconst ζ hζ
      have e : μ ζ = aP ζ - α (θ ζ) := rfl
      linarith
    have hTx : T x = Complex.I * w₀ + F := hTe _ (by simp)
    -- points of the strip near `w₀` come from points near `x`
    have hopen : map T (𝓝 (x:ℂ)) = 𝓝 (T x) :=
      ((hTd.analyticAt (isOpen_ball.mem_nhds (xb hxδ))).hasStrictDerivAt.map_nhds_eq
        (QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball hTd hTi (xb hxδ)))
    have c4 : Tendsto α (𝓝[Sr m] w₀) (𝓝 (n * fullTurn)) := by
      intro N hN
      obtain ⟨r, hr, hb⟩ := Metric.mem_nhdsWithin_iff.1 (c1 hN)
      have hV : T '' (ball (x:ℂ) r ∩ ball (0:ℂ) ρ) ∈ 𝓝 (T x) := by
        rw [← hopen]; exact image_mem_map (inter_mem (ball_mem_nhds _ hr) (isOpen_ball.mem_nhds (xb hxρ)))
      have hcont : Tendsto (fun w : ℂ => Complex.I * w + F) (𝓝[Sr m] w₀) (𝓝 (T x)) := by
        rw [hTx]
        exact ((continuous_const.mul continuous_id).add continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      show ∀ᶠ w in 𝓝[Sr m] w₀, α w ∈ N
      filter_upwards [hcont hV, self_mem_nhdsWithin] with w hw hwS
      obtain ⟨ζ, ⟨z1, z2⟩, e⟩ := hw
      have z3 := ball_subset_ball hρδ.le z2
      have him : 0 < (T ζ).im := by rw [e]; simpa using hwS.1
      have hζ : 0 < ζ.im := by
        rcases lt_trichotomy ζ.im 0 with h0 | h0 | h0
        · exact absurd ((hTs z3).2.2 h0) (not_lt.2 him.le)
        · exact absurd ((hTs z3).2.1 h0) him.ne'
        · exact h0
      rw [hTe ζ hζ.le] at e
      have e4 : θ ζ = w := mul_left_cancel₀ Complex.I_ne_zero (add_right_cancel e)
      rw [← e4]
      exact hb ⟨z1, hζ, z2⟩
    have w0c : w₀ ∈ {w : ℂ | w.re ∈ Icc 0 m} := show w₀.re ∈ Icc 0 m by rw [w0]; exact ⟨le_rfl, h.pos.le⟩
    have c5 : Tendsto (fun w => (f w).re) (𝓝[Sr m] w₀) (𝓝 0) := by
      have c6 : Tendsto fc (𝓝[Sr m] w₀) (𝓝 (ψ x)) := by
        rw [← θe _ hxH]; exact (h.cont w₀ w0c).mono_left (nhdsWithin_mono _ (Sr_sub m))
      have c7 := (Complex.continuous_re.tendsto _).comp c6
      rw [b2] at c7
      refine c7.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      show (fc w).re = (f w).re; rw [h.eq hw]
    exact turn_zero h.pos h.diff h.inj h.maps hα h1 h1' w0 c5 c4
  subst hn0
  have hsubB : ball (0:ℂ) ρ ⊆ ball 0 δ := ball_subset_ball hρδ.le
  have hp0 := hTp (y := 0) (by simpa using hδ)
  rw [Complex.ofReal_zero] at hp0
  refine ⟨T, ρ, hρ, hρδ.le, hTd.mono hsubB, hTi.mono hsubB, hT0, ?_, fun z hz => hconj z (hsubB hz), fun z hz => hm' (hsub hz),
    fun z hz => hTe z hz.1, ⟨hμL.1.mono hsub, fun z hz => hμL.2 z (hsub hz)⟩, fun x hx hxρ => ?_⟩
  · rw [Complex.lt_def]; exact ⟨hp0.2, hp0.1.symm⟩
  · refine (ha0 x ⟨(abs_lt.1 hxρ).1, (abs_lt.1 hxρ).2⟩).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ζ hζ
    have := hconst ζ hζ
    simp only [Int.cast_zero, zero_mul] at this
    linarith

end IGBlueprint.Lib.N79_1Dlp
