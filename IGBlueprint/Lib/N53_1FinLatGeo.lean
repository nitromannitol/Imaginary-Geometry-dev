import IGBlueprint.Lib.N53_1FinFloFol
import IGBlueprint.Lib.N63_3FinBGrm

/-!
# Node 53.1: two caps at one landing differ by a real germ

`Hcap f s B`: a conformal half disk, one flat side on the line, the other one on the set `B`. **`half_germ`**: two such half disks with the same root and the same `B`
are, near the root, the same up to a real germ. Everything here is deterministic.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N63_3Fin (Gm)

/-- A conformal half disk with one flat side on the line and the other one on `B`. -/
structure Hcap (f : ℂ → ℂ) (s : Side) (B : Set ℂ) : Prop where
  cont : ContinuousOn f (closure (halfDisk 2))
  inj : InjOn f (closure (halfDisk 2))
  diff : DifferentiableOn ℂ f (halfDisk 2)
  up : MapsTo f (halfDisk 2) H
  root : (f 0).im = 0
  free : ∀ x ∈ s.ray, |x| ≤ 2 → (f x).im = 0
  back : ∀ x ∈ s.opp.ray, |x| ≤ 2 → f x ∈ B
  off : Disjoint (f '' halfDisk 2) B

theorem hd_open (r : ℝ) : IsOpen (halfDisk r) := N62_8Fin.half_open r

theorem cl_hfd {r : ℝ} {z : ℂ} (h : z ∈ closure (halfDisk r)) : 0 ≤ z.im ∧ ‖z‖ ≤ r := by
  have h1 : IsClosed {z : ℂ | 0 ≤ z.im ∧ ‖z‖ ≤ r} := (isClosed_le continuous_const Complex.continuous_im).inter (isClosed_le continuous_norm continuous_const)
  have h2 : halfDisk r ⊆ {z : ℂ | 0 ≤ z.im ∧ ‖z‖ ≤ r} := fun z hz => ⟨le_of_lt hz.1, (mem_ball_zero_iff.1 hz.2).le⟩
  exact closure_minimal h2 h1 h

theorem mem_chd {r : ℝ} {z : ℂ} (h : 0 ≤ z.im) (hr : ‖z‖ < r) : z ∈ closure (halfDisk r) := by
  have h1 := isOpen_ball.inter_closure (s := ball (0 : ℂ) r) (t := H) ⟨mem_ball_zero_iff.2 hr, N59_2Fin.mem_closure_uh h⟩
  rwa [inter_comm] at h1

/-- **The reflected map.** -/
theorem gm_of {Φ : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hc : ContinuousOn Φ (ball 0 r ∩ {z | 0 ≤ z.im})) (hd : DifferentiableOn ℂ Φ (halfDisk r)) (hi : InjOn Φ (halfDisk r))
    (hu : MapsTo Φ (halfDisk r) H) (hre : ∀ z ∈ ball (0 : ℂ) r, z.im = 0 → (Φ z).im = 0) (h0 : Φ 0 = 0) :
    ∃ G δ, δ ≤ r ∧ Gm G δ ∧ ∀ z ∈ ball (0 : ℂ) δ, 0 ≤ z.im → G z = Φ z := by
  have hz : ((0 : ℝ) : ℂ) = 0 := Complex.ofReal_zero
  obtain ⟨G, hGd, hGu, hGl⟩ := N4_1.reflection_conj Φ 0 r hr (by rwa [hz]) (by rw [hz]; exact hd.mono fun z h => ⟨h.2, h.1⟩) (by rwa [hz])
  rw [hz] at hGd hGu hGl
  have hm : ∀ z ∈ ball (0 : ℂ) r, 0 < z.im → z ∈ halfDisk r := fun z h h' => ⟨h', h⟩
  have hGr : ∀ z ∈ ball (0 : ℂ) r, z.im = 0 → (G z).im = 0 := fun z h h' => by rw [hGu z h h'.ge]; exact hre z h h'
  have hup : ∀ z ∈ ball (0 : ℂ) r, 0 < z.im → 0 < (Φ z).im := fun z h h' => hu (hm z h h')
  have hlow : ∀ z ∈ ball (0 : ℂ) r, z.im < 0 → (G z).im < 0 := fun z h h' =>
    N4_1.im_neg_of_lower (x := 0) (δ := r) (by rwa [hz]) (by rwa [hz]) (by rwa [hz]) h'
  have key : ∀ x : ℝ, |x| < r → ∃ d : ℝ, 0 < d ∧ deriv G x = d := fun x hx => by
    have hb : ball (x : ℂ) (r - |x|) ⊆ ball 0 r := fun z h => by
      rw [mem_ball_zero_iff]
      rw [mem_ball, dist_eq_norm] at h
      calc ‖z‖ = ‖(z - x) + x‖ := by rw [sub_add_cancel]
        _ ≤ ‖z - x‖ + ‖(x : ℂ)‖ := norm_add_le _ _
        _ < r := by rw [Complex.norm_real, Real.norm_eq_abs]; linarith
    refine N4_6PositiveReal.reflected_deriv_positive (sub_pos.2 hx) (hGd.mono hb) (fun z h => hGr z (hb h)) (fun z h => ?_) fun z h w h' e => ?_
    · show 0 < (G z).im
      rw [hGu z (hb h.1) (le_of_lt h.2)]; exact hup z (hb h.1) h.2
    · rw [hGu z (hb h.1) (le_of_lt h.2), hGu w (hb h'.1) (le_of_lt h'.2)] at e
      exact hi (hm z (hb h.1) h.2) (hm w (hb h'.1) h'.2) e
  have hdc : ContinuousAt (deriv G) 0 := ((hGd.deriv isOpen_ball).continuousOn).continuousAt (ball_mem_nhds _ hr)
  obtain ⟨d, hd0, hdG⟩ := key 0 (by simpa using hr)
  rw [hz] at hdG
  obtain ⟨η, hη, hηd⟩ := Metric.eventually_nhds_iff_ball.1 ((Complex.continuous_re.continuousAt.comp hdc).eventually (Ioi_mem_nhds (by
    show 0 < (deriv G 0).re; rw [hdG]; simpa using hd0)))
  have hs : ball (0 : ℂ) (min r η) ⊆ ball 0 r := ball_subset_ball (min_le_left _ _)
  have hp : 0 < min r η := lt_min hr hη
  obtain ⟨Ψ, r', ρ, hr', hrδ, hg⟩ := N59_2Fin.exists_germ (G := G) (p := 0) hp
    ⟨by rw [hz]; exact hGd.mono hs, fun x h => hGr _ (hs (by rwa [hz] at h)) (by simp)⟩ (by rw [hz]; exact fun z h => hlow z (hs h))
    (by rw [hz]; exact fun z h => hηd z (ball_subset_ball (min_le_right _ _) h))
  have h2 : r' ≤ r := hrδ.trans (min_le_left _ _)
  have h3 := ball_subset_ball (x := (0 : ℂ)) h2
  refine ⟨G, r', h2, ⟨hr', hGd.mono h3, by have := hg.injG; rwa [hz] at this, (hGu 0 (mem_ball_self hr) le_rfl).trans h0, fun z h => ?_, fun x hx => ?_,
    fun z h => hlow z (h3 h)⟩, fun z h => hGu z (h3 h)⟩
  · show 0 < (G z).im
    rw [hGu z (h3 h.2) (le_of_lt h.1)]; exact hup z (h3 h.2) h.1
  · obtain ⟨d, h4, h5⟩ := key x (hx.trans_le h2)
    refine ⟨hGr _ (by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hx.trans_le h2) (by simp), ?_⟩
    rw [h5]; simpa using h4

variable {f f' : ℂ → ℂ} {s : Side} {B B' : Set ℂ}

theorem sg_sg (s : Side) : s.sign * s.sign = 1 := N62_8Fin.sign_sq s
theorem abs_sg (s : Side) (u : ℝ) : |s.sign * u| = |u| := by cases s <;> simp [Side.sign]

/-- The germ at a point of the free side. -/
theorem Hcap.at_free (a : Hcap f s B) {x : ℝ} (hx : x ∈ s.ray) (h2 : |x| < 2) :
    ∃ G δ, Gm G δ ∧ δ ≤ 2 - |x| ∧ δ ≤ |x| ∧ ∀ z ∈ ball (0 : ℂ) δ, 0 ≤ z.im → G z = f (x + z) - f x := by
  have hx0 : 0 < |x| := abs_pos.2 fun h => by rw [h] at hx; exact absurd hx (by show ¬ 0 < s.sign * 0; simp)
  have hr : 0 < min (2 - |x|) |x| := lt_min (sub_pos.2 h2) hx0
  have hn : ∀ z ∈ ball (0 : ℂ) (min (2 - |x|) |x|), ‖(x : ℂ) + z‖ < 2 := fun z hz => by
    rw [mem_ball_zero_iff] at hz
    calc ‖(x : ℂ) + z‖ ≤ ‖(x : ℂ)‖ + ‖z‖ := norm_add_le _ _
      _ < 2 := by rw [Complex.norm_real, Real.norm_eq_abs]; linarith [hz.trans_le (min_le_left _ _)]
  have hm : ∀ z ∈ ball (0 : ℂ) (min (2 - |x|) |x|), 0 ≤ z.im → (x : ℂ) + z ∈ closure (halfDisk 2) := fun z hz h => mem_chd (by simpa using h) (hn z hz)
  have hm' : MapsTo (fun z => (x : ℂ) + z) (halfDisk (min (2 - |x|) |x|)) (halfDisk 2) := fun z hz =>
    ⟨by show 0 < ((x : ℂ) + z).im; simpa using (show 0 < z.im from hz.1), mem_ball_zero_iff.2 (hn z hz.2)⟩
  have h0 := a.free x hx h2.le
  obtain ⟨G, δ, hδ, hG, h1⟩ := gm_of (Φ := fun z => f (x + z) - f x) hr
    ((a.cont.comp (by fun_prop) fun z hz => hm z hz.1 hz.2).sub continuousOn_const) ((a.diff.comp (by fun_prop) hm').sub_const _)
    (fun z hz w hw e => by
      have h3 := a.inj (subset_closure (hm' hz)) (subset_closure (hm' hw)) (sub_left_injective e)
      exact add_left_cancel h3)
    (fun z hz => by
      show 0 < (f (x + z) - f x).im
      rw [Complex.sub_im, h0, sub_zero]; exact a.up (hm' hz))
    (fun z hz h => by
      have e : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h])
      have h3 : |z.re| < |x| := by
        have := (mem_ball_zero_iff.1 hz).trans_le (min_le_right _ _)
        rw [e, Complex.norm_real, Real.norm_eq_abs] at this; exact this
      have h4 : x + z.re ∈ s.ray := by
        show 0 < s.sign * (x + z.re)
        have h5 : 0 < s.sign * x := hx
        have h6 : |x| = s.sign * x := by rw [← abs_sg s, abs_of_pos h5]
        rw [mul_add]
        have h7 := neg_abs_le (s.sign * z.re)
        rw [abs_sg] at h7; linarith
      have h5 := a.free _ h4 (by have := hn z hz; rw [e, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs] at this; exact this.le)
      show (f (x + z) - f x).im = 0
      rw [Complex.sub_im, h0, sub_zero, e, ← Complex.ofReal_add]; exact h5) (by simp)
  exact ⟨G, δ, hG, hδ.trans (min_le_left _ _), hδ.trans (min_le_right _ _), h1⟩

/-- The free side is monotone. -/
theorem Hcap.mono (a : Hcap f s B) : StrictMonoOn (fun u : ℝ => s.sign * (f ((s.sign * u : ℝ) : ℂ)).re) (Ico 0 2) := by
  have hcu : Continuous fun u : ℝ => ((s.sign * u : ℝ) : ℂ) := by fun_prop
  refine strictMonoOn_of_deriv_pos (convex_Ico 0 2) (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn (a.cont.comp hcu.continuousOn fun u hu =>
    mem_chd (by simp) (by rw [Complex.norm_real, Real.norm_eq_abs, abs_sg, abs_of_nonneg hu.1]; exact hu.2)))) fun u hu => ?_
  rw [interior_Ico] at hu
  have hx : s.sign * u ∈ s.ray := by show 0 < s.sign * (s.sign * u); rw [← mul_assoc, sg_sg, one_mul]; exact hu.1
  obtain ⟨G, δ, hG, -, -, h1⟩ := a.at_free hx (by rw [abs_sg, abs_of_pos hu.1]; exact hu.2)
  obtain ⟨-, -, h2⟩ := hG.real 0 (by simpa using hG.pos)
  rw [Complex.ofReal_zero] at h2
  have h3 : HasDerivAt G (deriv G 0) 0 := (hG.diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hG.pos))).hasDerivAt
  have h4 : HasDerivAt (fun v : ℝ => ((s.sign * (v - u) : ℝ) : ℂ)) (s.sign : ℂ) u := by
    have h5 : HasDerivAt (fun v : ℝ => s.sign * (v - u)) s.sign u := by simpa using ((hasDerivAt_id u).sub_const u).const_mul s.sign
    exact h5.ofReal_comp
  have h5 : HasDerivAt (fun v : ℝ => G ((s.sign * (v - u) : ℝ) : ℂ)) (deriv G 0 * s.sign) u :=
    HasDerivAt.comp (h₂ := G) (h := fun v : ℝ => ((s.sign * (v - u) : ℝ) : ℂ)) u (by simpa using h3) h4
  have h6 : HasDerivAt (fun v : ℝ => (G ((s.sign * (v - u) : ℝ) : ℂ)).re) ((deriv G 0 * s.sign).re) u :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt u h5
  have h7 : (fun v : ℝ => s.sign * (f ((s.sign * v : ℝ) : ℂ)).re) =ᶠ[𝓝 u]
      fun v : ℝ => s.sign * ((G ((s.sign * (v - u) : ℝ) : ℂ)).re + (f ((s.sign * u : ℝ) : ℂ)).re) := by
    filter_upwards [Metric.ball_mem_nhds u hG.pos] with v hv
    rw [h1 _ (by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_sg]; exact hv) (by simp), Complex.sub_re, sub_add_cancel]
    congr 4; push_cast; ring
  rw [h7.deriv_eq, ((h6.add_const _).const_mul s.sign).deriv, Complex.re_mul_ofReal, mul_left_comm, sg_sg, mul_one]
  exact h2

/-- Near a point of the free side the half-plane is in the image. -/
theorem Hcap.near (a : Hcap f s B) {x : ℝ} (hx : x ∈ s.ray) (h2 : |x| < 2) : ∀ᶠ y in 𝓝 (f x), y ∈ H → y ∈ f '' halfDisk 2 := by
  obtain ⟨G, δ, hG, hδ, -, h1⟩ := a.at_free hx h2
  have ho : IsOpen (G '' ball 0 δ) := QuantumZipper.CA.isOpen_image_of_injOn isOpen_ball hG.diff hG.inj isOpen_ball subset_rfl
  have h3 : ∀ᶠ y in 𝓝 (f x), y - f x ∈ G '' ball 0 δ :=
    (show Continuous fun y : ℂ => y - f x by fun_prop).continuousAt.eventually_mem (ho.mem_nhds (by
      rw [sub_self]; exact ⟨0, mem_ball_self hG.pos, hG.zero⟩))
  filter_upwards [h3] with y ⟨z, hz, e⟩ hy
  have h4 : 0 < (G z).im := by rw [e, Complex.sub_im, a.free x hx h2.le, sub_zero]; exact hy
  have h5 : 0 < z.im := by
    by_contra h
    rcases (not_lt.1 h).lt_or_eq with h | h
    · exact absurd (hG.low z hz h) (not_lt.2 h4.le)
    · have e1 : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h])
      rw [e1] at h4 hz
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs] at hz
      exact absurd (hG.real _ hz).1 h4.ne'
  refine ⟨x + z, ⟨by show 0 < ((x : ℂ) + z).im; simpa using h5, ?_⟩, ?_⟩
  · rw [mem_ball_zero_iff] at hz ⊢
    calc ‖(x : ℂ) + z‖ ≤ ‖(x : ℂ)‖ + ‖z‖ := norm_add_le _ _
      _ < 2 := by rw [Complex.norm_real, Real.norm_eq_abs]; linarith
  · rw [h1 z hz h5.le] at e; exact sub_left_injective e

/-- **Two half disks at one root.** -/
theorem half_germ (a : Hcap f s B) (a' : Hcap f' s B') (h0 : f' 0 = f 0) (hB : f 0 ∈ B) (hBB : ∀ᶠ y in 𝓝 (f 0), y ∈ B ↔ y ∈ B') :
    ∃ G e, e ≤ 1 ∧ Gm G e ∧ ∀ z ∈ ball (0 : ℂ) e, 0 ≤ z.im → G z ∈ closure (halfDisk 2) ∧ f (G z) = f' z := by
  have hzz : ((0 : ℝ) : ℂ) = 0 := Complex.ofReal_zero
  have hcK : IsCompact (closure (halfDisk 2)) := (isBounded_ball.subset inter_subset_right).isCompact_closure
  have h0c : (0 : ℂ) ∈ closure (halfDisk 2) := mem_chd (by simp) (by simp)
  set A := f '' halfDisk 2 with hA
  have hAo : IsOpen A := QuantumZipper.CA.isOpen_image_of_injOn (hd_open 2) a.diff (a.inj.mono subset_closure) (hd_open 2) subset_rfl
  have hAc : closure A ⊆ f '' closure (halfDisk 2) := closure_minimal (image_mono subset_closure) (hcK.image_of_continuousOn a.cont).isClosed
  -- away from the round side
  have hR : IsCompact (f '' (closure (halfDisk 2) ∩ {z | ‖z‖ = 2})) :=
    (hcK.inter_right (isClosed_eq continuous_norm continuous_const)).image_of_continuousOn (a.cont.mono inter_subset_left)
  have hRn : f 0 ∉ f '' (closure (halfDisk 2) ∩ {z | ‖z‖ = 2}) := by
    rintro ⟨z, ⟨h1, h2⟩, h3⟩
    rw [a.inj h1 h0c h3] at h2
    exact absurd h2 (by simp)
  obtain ⟨r, hr, hr1, hrR⟩ : ∃ r > 0, r ≤ 1 ∧ ∀ z ∈ ball (0 : ℂ) r, 0 ≤ z.im → f' z ∉ f '' (closure (halfDisk 2) ∩ {z | ‖z‖ = 2}) ∧ (f' z ∈ B ↔ f' z ∈ B') := by
    have h1 := ((a'.cont 0 h0c).eventually_mem (hR.isClosed.isOpen_compl.mem_nhds (h0 ▸ hRn))).and ((a'.cont 0 h0c).tendsto.eventually (h0 ▸ hBB))
    obtain ⟨r, hr, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
    refine ⟨min r 1, lt_min hr one_pos, min_le_right _ _, fun z hz h3 => h2 ⟨ball_subset_ball (min_le_left _ _) hz, mem_chd h3 ?_⟩⟩
    exact (mem_ball_zero_iff.1 hz).trans_le ((min_le_right _ _).trans one_le_two)
  have hrc : ∀ z ∈ ball (0 : ℂ) r, 0 ≤ z.im → z ∈ closure (halfDisk 2) := fun z hz h => mem_chd h ((mem_ball_zero_iff.1 hz).trans_le (hr1.trans one_le_two))
  have hrh : halfDisk r ⊆ halfDisk 2 := fun z hz => ⟨hz.1, ball_subset_ball (hr1.trans one_le_two) hz.2⟩
  set P := f' '' halfDisk r with hP
  have hPp : IsPreconnected P := (N62_8Fin.half_convex r).isPreconnected.image _ (a'.diff.continuousOn.mono hrh)
  -- a common point
  have hmeet : (P ∩ A).Nonempty := by
    set m := fun u : ℝ => s.sign * (f ((s.sign * u : ℝ) : ℂ)).re with hm
    set m' := fun u : ℝ => s.sign * (f' ((s.sign * u : ℝ) : ℂ)).re with hm'
    have e0 : m 0 = m' 0 := by simp only [hm, hm', mul_zero, hzz, h0]
    have hcu : Continuous fun u : ℝ => ((s.sign * u : ℝ) : ℂ) := by fun_prop
    have hcI : ∀ {g : ℂ → ℂ}, ContinuousOn g (closure (halfDisk 2)) → ContinuousOn (fun u : ℝ => s.sign * (g ((s.sign * u : ℝ) : ℂ)).re) (Ico 0 2) := fun hg =>
      continuousOn_const.mul (Complex.continuous_re.comp_continuousOn (hg.comp hcu.continuousOn fun u hu =>
        mem_chd (by simp) (by rw [Complex.norm_real, Real.norm_eq_abs, abs_sg, abs_of_nonneg hu.1]; exact hu.2)))
    have i0 : (0 : ℝ) ∈ Ico (0 : ℝ) 2 := ⟨le_rfl, two_pos⟩
    have i1 : (1 : ℝ) ∈ Ico (0 : ℝ) 2 := ⟨zero_le_one, one_lt_two⟩
    have h1 : m 0 < m 1 := a.mono i0 i1 one_pos
    -- a time of the second map
    obtain ⟨v, hv, hvm⟩ : ∃ v ∈ Ioo 0 r, m' v < m 1 := by
      have h2 : ∀ᶠ v in 𝓝[Ico 0 2] (0 : ℝ), m' v < m 1 := (hcI a'.cont 0 i0).eventually_lt_const (lt_of_eq_of_lt e0.symm h1)
      have h3 : ∀ᶠ v in 𝓝[>] (0 : ℝ), m' v < m 1 := h2.filter_mono (by
        rw [← nhdsWithin_Ioo_eq_nhdsGT two_pos]; exact nhdsWithin_mono _ Ioo_subset_Ico_self)
      obtain ⟨v, h4, h5⟩ := (h3.and (Ioo_mem_nhdsGT hr)).exists
      exact ⟨v, h5, h4⟩
    have hv2 : v < 2 := hv.2.trans_le (hr1.trans one_le_two)
    have h2 : m 0 < m' v := e0 ▸ a'.mono i0 ⟨hv.1.le, hv2⟩ hv.1
    obtain ⟨u, hu, e⟩ := intermediate_value_Icc zero_le_one ((hcI a.cont).mono fun u hu => ⟨hu.1, hu.2.trans_lt one_lt_two⟩) ⟨h2.le, hvm.le⟩
    have hu0 : 0 < u := hu.1.lt_of_ne fun h => by rw [← h] at e; exact h2.ne e
    have ray : ∀ {u : ℝ}, 0 < u → s.sign * u ∈ s.ray := fun h => by show 0 < s.sign * (s.sign * _); rw [← mul_assoc, sg_sg, one_mul]; exact h
    have abu : ∀ {u : ℝ}, 0 < u → |s.sign * u| = u := fun h => by rw [abs_sg, abs_of_pos h]
    have hu2 : u < 2 := hu.2.trans_lt one_lt_two
    have e1 : f ((s.sign * u : ℝ) : ℂ) = f' ((s.sign * v : ℝ) : ℂ) := by
      refine Complex.ext ?_ (by rw [a.free _ (ray hu0) (by rw [abu hu0]; exact hu2.le), a'.free _ (ray hv.1) (by rw [abu hv.1]; exact hv2.le)])
      have h3 : s.sign * (f ((s.sign * u : ℝ) : ℂ)).re = s.sign * (f' ((s.sign * v : ℝ) : ℂ)).re := e
      exact mul_left_cancel₀ (by cases s <;> simp [Side.sign]) h3
    have hvb : ((s.sign * v : ℝ) : ℂ) ∈ ball (0 : ℂ) r := by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abu hv.1]; exact hv.2
    have h3 : ((s.sign * v : ℝ) : ℂ) ∈ closure (halfDisk r) := mem_chd (by simp) (mem_ball_zero_iff.1 hvb)
    have h4 := (((a'.cont _ (hrc _ hvb (by simp))).mono (hrh.trans subset_closure)).tendsto).eventually (e1 ▸ a.near (ray hu0) (by rw [abu hu0]; exact hu2))
    have : (𝓝[halfDisk r] ((s.sign * v : ℝ) : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 h3
    obtain ⟨z, h5, h6⟩ := (h4.and self_mem_nhdsWithin).exists
    exact ⟨f' z, ⟨z, h6, rfl⟩, h5 (a'.up (hrh h6))⟩
  -- the points on the edge
  have hedge : ∀ z ∈ closure (halfDisk 2), z ∉ halfDisk 2 → ‖z‖ ≠ 2 → z.im = 0 ∧ (f z ∈ B ∨ (f z).im = 0) := fun z h1 h2 h3 => by
    obtain ⟨h4, h5⟩ := cl_hfd h1
    have h6 : z.im = 0 := by
      refine le_antisymm (not_lt.1 fun h => h2 ⟨h, mem_ball_zero_iff.2 (lt_of_le_of_ne h5 h3)⟩) h4
    have e : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h6])
    have h7 : |z.re| ≤ 2 := (Complex.abs_re_le_norm z).trans h5
    refine ⟨h6, ?_⟩
    rcases lt_trichotomy (s.sign * z.re) 0 with h | h | h
    · left; rw [e]; exact a.back _ (by show 0 < s.opp.sign * z.re; cases s <;> simp only [Side.sign, Side.opp] at h ⊢ <;> linarith) h7
    · left
      have : z.re = 0 := by cases s <;> simpa [Side.sign] using h
      rw [e, this, hzz]; exact hB
    · right; rw [e]; exact a.free _ h h7
  have hPA : P ⊆ A := by
    by_contra hn
    obtain ⟨y, hy, hyA⟩ := not_subset.1 hn
    obtain ⟨w, hw, hwf⟩ : ∃ w ∈ P, w ∈ closure A \ A := by
      by_contra h
      push Not at h
      have h1 : P ⊆ A ∪ (closure A)ᶜ := fun w hw => by
        by_cases h2 : w ∈ closure A
        · exact Or.inl (by_contra fun h3 => h w hw ⟨h2, h3⟩)
        · exact Or.inr h2
      obtain ⟨w, -, h2, h3⟩ := hPp A _ hAo isClosed_closure.isOpen_compl h1 hmeet ⟨y, hy, (h1 hy).resolve_left hyA⟩
      exact h3 (subset_closure h2)
    obtain ⟨z, hz, rfl⟩ := hAc hwf.1
    obtain ⟨y, hy, e⟩ := hw
    have h1 : z ∉ halfDisk 2 := fun h => hwf.2 ⟨z, h, rfl⟩
    have h2 : ‖z‖ ≠ 2 := fun h => (hrR y hy.2 (le_of_lt hy.1)).1 ⟨z, ⟨hz, h⟩, e.symm⟩
    rcases (hedge z hz h1 h2).2 with h | h
    · exact disjoint_left.1 a'.off ⟨y, hrh hy, rfl⟩ ((hrR y hy.2 (le_of_lt hy.1)).2.1 (e ▸ h))
    · have : 0 < (f' y).im := a'.up (hrh hy)
      rw [e, h] at this; exact lt_irrefl _ this
  -- the inverse
  set φ := Function.invFunOn f (closure (halfDisk 2)) with hφ
  have hφm : ∀ y ∈ f '' closure (halfDisk 2), φ y ∈ closure (halfDisk 2) ∧ f (φ y) = y := fun y hy => ⟨Function.invFunOn_mem hy, Function.invFunOn_eq hy⟩
  have hφl : ∀ z ∈ closure (halfDisk 2), φ (f z) = z := fun z hz => a.inj.leftInvOn_invFunOn hz
  have hφc : ContinuousOn φ (f '' closure (halfDisk 2)) := by
    rw [continuousOn_iff_isClosed]
    intro t ht
    refine ⟨f '' (closure (halfDisk 2) ∩ t), ((hcK.inter_right ht).image_of_continuousOn (a.cont.mono inter_subset_left)).isClosed, ?_⟩
    ext y; constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨φ y, ⟨(hφm y h2).1, h1⟩, (hφm y h2).2⟩, h2⟩
    · rintro ⟨⟨z, ⟨h1, h2⟩, rfl⟩, h3⟩
      exact ⟨by show φ (f z) ∈ t; rw [hφl z h1]; exact h2, h3⟩
  have hcl : ∀ z ∈ ball (0 : ℂ) r, 0 ≤ z.im → f' z ∈ f '' closure (halfDisk 2) := fun z hz h => by
    refine hAc (closure_mono hPA ?_)
    have h1 : z ∈ closure (halfDisk r) := mem_chd h (mem_ball_zero_iff.1 hz)
    exact ((a'.cont z (hrc z hz h)).mono (hrh.trans subset_closure)).mem_closure_image h1
  have hin : ∀ z ∈ halfDisk r, φ (f' z) ∈ halfDisk 2 := fun z hz => by
    obtain ⟨y, hy, e⟩ := hPA ⟨z, hz, rfl⟩
    rw [← e, hφl y (subset_closure hy)]; exact hy
  have hφd : DifferentiableOn ℂ φ A := SmallGammaGeodesics.CC.differentiableOn_leftInv (hd_open 2) a.diff (a.inj.mono subset_closure) fun z hz => hφl z (subset_closure hz)
  obtain ⟨G, e, he, hG, h1⟩ := gm_of (Φ := fun z => φ (f' z)) hr
    (hφc.comp (a'.cont.mono fun z hz => hrc z hz.1 hz.2) fun z hz => hcl z hz.1 hz.2)
    (hφd.comp (a'.diff.mono hrh) fun z hz => hPA ⟨z, hz, rfl⟩)
    (fun z hz w hw h => by
      have h2 := congrArg f h
      simp only [(hφm _ (hcl z hz.2 (le_of_lt hz.1))).2, (hφm _ (hcl w hw.2 (le_of_lt hw.1))).2] at h2
      exact a'.inj (subset_closure (hrh hz)) (subset_closure (hrh hw)) h2)
    (fun z hz => (hin z hz).1)
    (fun z hz h => by
      obtain ⟨h2, h3⟩ := hφm _ (hcl z hz h.ge)
      refine (hedge _ h2 (fun h4 => ?_) fun h4 => (hrR z hz h.ge).1 ⟨_, ⟨h2, h4⟩, h3⟩).1
      -- a real point does not come to the open half disk
      have h5 : f' z ∈ A := h3 ▸ ⟨_, h4, rfl⟩
      have h6 : z ∉ halfDisk 2 := fun h7 => absurd h (ne_of_gt h7.1)
      have ez : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h])
      have h7 : |z.re| ≤ 2 := (Complex.abs_re_le_norm z).trans (cl_hfd (hrc z hz h.ge)).2
      have h8 : 0 < (f' z).im := by obtain ⟨y, hy, e⟩ := h5; rw [← e]; exact a.up hy
      rcases lt_trichotomy (s.sign * z.re) 0 with h | h | h
      · exact disjoint_left.1 a.off h5 ((hrR z hz (by rw [ez]; simp)).2.2 <| by
          rw [ez]; exact a'.back _ (by show 0 < s.opp.sign * z.re; cases s <;> simp only [Side.sign, Side.opp] at h ⊢ <;> linarith) h7)
      · have : z.re = 0 := by cases s <;> simpa [Side.sign] using h
        rw [ez, this, hzz, a'.root] at h8; exact lt_irrefl _ h8
      · rw [ez, a'.free _ h h7] at h8; exact lt_irrefl _ h8)
    (by show φ (f' 0) = 0; rw [h0]; exact hφl 0 h0c)
  refine ⟨G, e, he.trans hr1, hG, fun z hz h => ?_⟩
  rw [h1 z hz h]
  exact hφm _ (hcl z (ball_subset_ball he hz) h)

end IGBlueprint.Lib.N53_1Fin
