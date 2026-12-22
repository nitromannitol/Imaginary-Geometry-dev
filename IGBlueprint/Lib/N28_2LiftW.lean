import IGBlueprint.Lib.N27_5BankCross
import IGBlueprint.Lib.N25_6PhysicalPhaseTransport

/-!
The lift of the boundary angle in lemma W of node 28.2.

The face of an opening reads the boundary angle `c + Re (G x0)` in the sector of its side
(`inSector`), while the transport of old anchors takes the angle plus driver in `(0, 2 pi)`.
The two agree on the right side and differ by one full turn on the left side. In the lift of
the sector the boundary value of the exterior phase minus the angle is then the same at the
time of the face and at any later time at which the anchor survives.
-/

open Set Filter Topology Metric Complex
open scoped Real NNReal Classical

namespace IGBlueprint.Lib.N28_2

open IGBlueprint IGBlueprint.Lib N27_1 N27_1.Q025 N27_1.Q025.Items N21_3 N29_1 N25_6 N27_5

/-- The face map read in the exterior coordinate of its own time. -/
theorem jCoord_face {U : Window} {b : PlaneRay} {T s q : ℝ} {e : Side} {c r : ℚ}
    {g : ℂ → ℂ} {p : ℝ → ℝ} (hf : FaceData U b T s q e c r g p)
    (hrec : reciprocalDisk (b.trace q) q (b.inv q)) {v : ℂ} (hv : v ∈ halfDisk r) :
    b.jCoord q (g v) = Complex.exp (Complex.I * ((c:ℂ) + v)) := by
  obtain ⟨-, -, heq, -⟩ := hf
  have hvH : v ∈ IGBlueprint.H := hv.1
  have hmem : Complex.exp (Complex.I * ((c:ℂ) + v)) ∈ (puncDisc : Set ℂ) := by
    have hv' : 0 < v.im := hvH
    refine ⟨?_, fun h0 => Complex.exp_ne_zero _ h0⟩
    rw [mem_ball_zero_iff, Complex.norm_exp, Real.exp_lt_one_iff]
    have h1 : (Complex.I * ((c:ℂ) + v)).re = -v.im := by simp
    rw [h1]
    linarith
  have hsh : shore b q c v = chart (b.inv q) (Complex.exp (Complex.I * ((c:ℂ) + v))) := by
    unfold shore
    rw [if_pos hvH]
    rfl
  rw [heq hv, hsh]
  exact jCoord_chart hrec hmem

/-- The boundary angle of an old anchor, with angle plus driver in `(0, 2 pi)`, against the
boundary angle `c + Re (G x0)` of the face, in the sector of its side. -/
theorem theta_eq_shore {U : Window} {b : PlaneRay} {T s q : ℝ} {e : Side} {c r : ℚ}
    {g : ℂ → ℂ} {p : ℝ → ℝ} (hf : FaceData U b T s q e c r g p)
    (hX : b.X q ∈ Icc 0 fullTurn) (hrec : reciprocalDisk (b.trace q) q (b.inv q))
    {f G : ℂ → ℂ} {z0 : ℂ} {x0 δ θ : ℝ} (hx0 : x0 ∈ Ioo (-1 : ℝ) 1) (hδ : 0 < δ)
    (hG : DifferentiableOn ℂ G (ball (x0 : ℂ) δ))
    (hup : ∀ w ∈ ball (x0 : ℂ) δ ∩ IGBlueprint.H, G w ∈ halfDisk r ∧ f w = g (G w) + z0)
    (hreal : (G x0).im = 0 ∧ (G x0).re ∈ Ioo (-(r:ℝ)) r)
    (hθ : θ + b.U q ∈ Ioo 0 fullTurn)
    (hJ : Tendsto (fun w => b.jCoord q (f w - z0)) (𝓝[halfDisk 1] (x0 : ℂ)) (𝓝[D] (cis θ))) :
    θ = (c:ℝ) + (G x0).re + e.select fullTurn 0 := by
  set y : ℝ := (G x0).re with hy
  have hGx : G x0 = (y:ℂ) := Complex.ext (by simp [hy]) (by simp [hreal.1])
  have hsec : inSector b q e ((c:ℝ) + y) := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hedge, -⟩ := hf
    exact (hedge y hreal.2).2.1
  have := neBot_halfDisk_one hx0
  have hGc : ContinuousAt G (x0 : ℂ) :=
    (hG.differentiableAt (ball_mem_nhds _ hδ)).continuousAt
  have h1 : Tendsto (fun w => Complex.exp (Complex.I * ((c:ℂ) + G w)))
      (𝓝[halfDisk 1] (x0 : ℂ)) (𝓝 (cis ((c:ℝ) + y))) := by
    have h2 : Continuous fun v : ℂ => Complex.exp (Complex.I * ((c:ℂ) + v)) := by fun_prop
    have h3 : cis ((c:ℝ) + y) = Complex.exp (Complex.I * ((c:ℂ) + G x0)) := by
      rw [hGx]
      show Complex.exp ((((c:ℝ) + y : ℝ) : ℂ) * Complex.I) = _
      congr 1
      push_cast
      ring
    rw [h3]
    exact ((h2.continuousAt.comp hGc).tendsto).mono_left nhdsWithin_le_nhds
  have h4 : Tendsto (fun w => b.jCoord q (f w - z0)) (𝓝[halfDisk 1] (x0 : ℂ))
      (𝓝 (cis ((c:ℝ) + y))) := by
    refine h1.congr' ?_
    rw [nhds_halfDisk_one hx0]
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (x0 : ℂ) hδ)] with w hwH hwB
    obtain ⟨hGw, hfw⟩ := hup w ⟨hwB, hwH⟩
    rw [hfw, add_sub_cancel_right]
    exact (jCoord_face hf hrec hGw).symm
  have hcis : cis θ = cis ((c:ℝ) + y) :=
    tendsto_nhds_unique (hJ.mono_right nhdsWithin_le_nhds) h4
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hcis
  have hθn : θ = (c:ℝ) + y + n * (2 * π) := by
    have h := congrArg Complex.im hn
    simpa using h
  have hft : fullTurn = 2 * π := rfl
  have hπ := Real.pi_pos
  rcases hX with ⟨hX0, hX1⟩
  cases e
  · have hs : (c:ℝ) + y + b.U q ∈ Ioo (-(b.X q)) 0 := hsec
    have h1' : (0:ℝ) < n := by
      by_contra h
      have : (n:ℝ) * (2 * π) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h) (by positivity)
      linarith [hθ.1, hs.2]
    have h2' : (n:ℝ) < 2 := by
      by_contra h
      have : 2 * (2 * π) ≤ (n:ℝ) * (2 * π) :=
        mul_le_mul_of_nonneg_right (not_lt.mp h) (by positivity)
      linarith [hθ.2, hs.1]
    have : n = 1 := by
      have a : (0:ℤ) < n := by exact_mod_cast h1'
      have b : n < 2 := by exact_mod_cast h2'
      omega
    rw [hθn, this]
    show _ = (c:ℝ) + y + fullTurn
    rw [hft]
    push_cast
    ring
  · have hs : (c:ℝ) + y + b.U q ∈ Ioo 0 (fullTurn - b.X q) := hsec
    have h1' : (-1:ℝ) < n := by
      by_contra h
      have : (n:ℝ) * (2 * π) ≤ (-1) * (2 * π) :=
        mul_le_mul_of_nonneg_right (not_lt.mp h) (by positivity)
      linarith [hθ.1, hs.2]
    have h2' : (n:ℝ) < 1 := by
      by_contra h
      have : 1 * (2 * π) ≤ (n:ℝ) * (2 * π) :=
        mul_le_mul_of_nonneg_right (not_lt.mp h) (by positivity)
      linarith [hθ.2, hs.1]
    have : n = 0 := by
      have a : (-1:ℤ) < n := by exact_mod_cast h1'
      have b : n < 1 := by exact_mod_cast h2'
      omega
    rw [hθn, this]
    show _ = (c:ℝ) + y + 0
    push_cast
    ring

/-- In the lift of the sector the exterior phase minus the boundary angle has the same
boundary value at the time `q` of the face and at a later time `j`. -/
theorem face_phase_transport {U : Window} {b : PlaneRay} (he : b.generated) {T s q j : ℝ}
    (hqj : q < j) {e : Side} {c r : ℚ} {g : ℂ → ℂ} {p : ℝ → ℝ}
    (hf : FaceData U b T s q e c r g p) (hX : b.X q ∈ Icc 0 fullTurn)
    {f G : ℂ → ℂ} {z0 : ℂ} (hfd : DifferentiableOn ℂ f (halfDisk 1))
    (hfm : ∀ w ∈ halfDisk 1, f w - z0 ∈ b.exterior j)
    {x0 δ : ℝ} (hδ : 0 < δ) (hsub : ball (x0 : ℂ) δ ∩ IGBlueprint.H ⊆ halfDisk 1)
    (hI : Ioo (x0 - δ) (x0 + δ) ⊆ Ioo (-1 : ℝ) 1) {τ : ℝ → ℝ}
    (hτ : ∀ x ∈ Ioo (x0 - δ) (x0 + δ), τ x ≤ q)
    (hlim : ∀ x ∈ Ioo (x0 - δ) (x0 + δ),
      Tendsto (fun w => f w - z0) (𝓝[halfDisk 1] (x : ℂ)) (𝓝 (b.η (τ x))))
    (hne : ∀ u ∈ Icc q j, b.η (τ x0) ≠ b.η u)
    (hG : DifferentiableOn ℂ G (ball (x0 : ℂ) δ))
    (hup : ∀ w ∈ ball (x0 : ℂ) δ ∩ IGBlueprint.H, G w ∈ halfDisk r ∧ f w = g (G w) + z0)
    (hreal : (G x0).im = 0 ∧ (G x0).re ∈ Ioo (-(r:ℝ)) r) :
    ∃ θ : ℝ → ℝ,
      (∀ u ∈ Icc q j,
        θ u + b.U u ∈ e.select (Ioo (-fullTurn) 0) (Ioo 0 fullTurn)) ∧
      θ q = (c:ℝ) + (G x0).re ∧
      (∀ u ∈ Icc q j, Tendsto (fun w => b.jCoord u (f w - z0))
        (𝓝[halfDisk 1] (x0 : ℂ)) (𝓝[D] (cis (θ u)))) ∧
      Tendsto (fun w => (exteriorPhase b j (f w - z0) - θ j + π / 2) - bankF b q c g (G w))
        (𝓝[halfDisk 1] (x0 : ℂ)) (𝓝 0) := by
  have hx0 : x0 ∈ Ioo (-1 : ℝ) 1 := hI ⟨by linarith, by linarith⟩
  have := neBot_halfDisk_one hx0
  obtain ⟨θ, hrange, hco, -⟩ := old_coord he hqj hfd hfm hδ hsub hI hτ hlim hne
  have hq : q ∈ Icc q j := ⟨le_rfl, hqj.le⟩
  have hj : j ∈ Icc q j := ⟨hqj.le, le_rfl⟩
  have hrec := (N24_5Ray.atTip_of_generated he q).1
  have hE : ∀ u ∈ Icc q j, ∀ᶠ w in 𝓝[halfDisk 1] (x0 : ℂ), f w - z0 ∈ b.exterior u := by
    intro u hu
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact N21_2.plane_exterior_antitone b hu.2 (hfm w hw)
  have hphase := physical_phase_transport he hqj hrange
    (f := fun w => f w - z0) hE (fun u hu => (hco u hu).2)
  have hθq := theta_eq_shore hf hX hrec hx0 hδ hG hup hreal (hrange q hq) (hco q hq).2
  set t : ℝ := e.select fullTurn 0 with ht
  have hcis : ∀ u : ℝ, cis (θ u - t) = cis (θ u) := by
    intro u
    cases e
    · have h : t = 2 * π := rfl
      unfold cis
      rw [h]
      push_cast
      rw [sub_mul, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
    · have h : t = 0 := rfl
      rw [h, sub_zero]
  refine ⟨fun u => θ u - t, ?_, ?_, ?_, ?_⟩
  · intro u hu
    have h := hrange u hu
    dsimp only
    cases e
    · have h' : t = fullTurn := rfl
      show θ u - t + b.U u ∈ Ioo (-fullTurn) 0
      rw [h']
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
    · have h' : t = 0 := rfl
      show θ u - t + b.U u ∈ Ioo 0 fullTurn
      rw [h', sub_zero]
      exact h
  · dsimp only
    rw [hθq]
    ring
  · intro u hu
    simp only [hcis]
    exact (hco u hu).2
  · have hGc : ContinuousAt G (x0 : ℂ) :=
      (hG.differentiableAt (ball_mem_nhds _ hδ)).continuousAt
    have hre : Tendsto (fun w => (c:ℝ) + (G w).re) (𝓝[halfDisk 1] (x0 : ℂ))
        (𝓝 ((c:ℝ) + (G x0).re)) :=
      ((continuous_const.add Complex.continuous_re).continuousAt.comp hGc).tendsto.mono_left
        nhdsWithin_le_nhds
    have h := (hphase.add hre).sub_const (θ j - t)
    have h0 : θ j - θ q + ((c:ℝ) + (G x0).re) - (θ j - t) = 0 := by
      rw [hθq]
      ring
    rw [h0] at h
    refine h.congr' ?_
    rw [nhds_halfDisk_one hx0]
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (x0 : ℂ) hδ)] with w hwH hwB
    have hfw := (hup w ⟨hwB, hwH⟩).2
    have hg : g (G w) = f w - z0 := by rw [hfw, add_sub_cancel_right]
    unfold bankF
    rw [hg]
    ring

end IGBlueprint.Lib.N28_2
