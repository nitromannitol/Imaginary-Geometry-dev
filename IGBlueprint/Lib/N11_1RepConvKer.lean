import InteractingSLE.Foundations.Loewner.HullKernel
import InteractingSLE.Spec.Supplement.RetZoneKoebe

/-! # Node 11.1, `Conv`: the limit of conformal maps of decreasing domains onto the half-plane

The kernel theorem for the normalised inverse maps shows that the limit is a conformal bijection. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric Function
open scoped ComplexConjugate ComplexOrder
open SupercriticalConformalCovariance (IsConformalBijection)
open InteractingSLE.RLC.RetZone (mobH mobH_self isConformalBijection_mobH sub_conj_ne_zero)

namespace IGBlueprint.Lib.N11_1Rep

/-- The normalised map of a domain onto the disc. -/
theorem exists_norm {D : Set ℂ} {Y : ℂ → ℂ} {z₀ : ℂ} (hD : IsOpen D) (hY : IsConformalBijection Y D QuantumZipper.H)
    (hz : z₀ ∈ D) : ∃ ρ : ℂ, ‖ρ‖ = 1 ∧ ∃ f : ℂ → ℂ, IsConformalBijection f (ball 0 1) D ∧ f 0 = z₀ ∧ 0 < deriv f 0 ∧
      ∀ w ∈ ball (0 : ℂ) 1, ρ * mobH (Y z₀) (Y (f w)) = w := by
  have ha := hY.2.mapsTo hz
  have hm := isConformalBijection_mobH ha
  set T₀ : ℂ → ℂ := fun z => mobH (Y z₀) (Y z) with hT₀
  have hT₀d : DifferentiableOn ℂ T₀ D := hm.1.comp hY.1 hY.2.mapsTo
  have hT₀b : BijOn T₀ D (ball 0 1) := hm.2.comp hY.2
  have hd : deriv T₀ z₀ ≠ 0 :=
    QuantumZipper.CA.Koebe.deriv_ne_zero_of_injOn hD hT₀d hT₀b.injOn hz
  set d := deriv T₀ z₀ with hdd
  have hn : (‖d‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hd)
  set ρ : ℂ := conj d / ‖d‖ with hρ
  have hρ1 : ‖ρ‖ = 1 := by
    rw [hρ, norm_div, Complex.norm_conj, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hd)]
  have hρ0 : ρ ≠ 0 := norm_pos_iff.1 (by rw [hρ1]; exact one_pos)
  have hb : BijOn (fun z => ρ * T₀ z) D (ball 0 1) := by
    refine ⟨fun z hz => ?_, fun x hx y hy e => hT₀b.injOn hx hy (mul_left_cancel₀ hρ0 e), fun w hw => ?_⟩
    · have := hT₀b.mapsTo hz
      rw [mem_ball_zero_iff] at this ⊢
      rwa [norm_mul, hρ1, one_mul]
    · obtain ⟨z, hz, he⟩ := hT₀b.surjOn (show ρ⁻¹ * w ∈ ball (0 : ℂ) 1 by
        rw [mem_ball_zero_iff] at hw ⊢
        rwa [norm_mul, norm_inv, hρ1, inv_one, one_mul])
      exact ⟨z, hz, by show ρ * T₀ z = w; rw [he, mul_inv_cancel_left₀ hρ0]⟩
  have hT : IsConformalBijection (fun z => ρ * T₀ z) D (ball 0 1) := ⟨hT₀d.const_mul ρ, hb⟩
  have h0 : ρ * T₀ z₀ = 0 := by rw [hT₀]; simp only [mobH_self, mul_zero]
  have hd' : deriv (fun z => ρ * T₀ z) z₀ = (‖d‖ : ℂ) := by
    rw [deriv_const_mul _ (hT₀d.differentiableAt (hD.mem_nhds hz)), ← hdd, hρ, div_mul_eq_mul_div, mul_comm,
      Complex.mul_conj, Complex.normSq_eq_norm_sq, div_eq_iff hn]
    push_cast; ring
  obtain ⟨h1, h2, h3⟩ := InteractingSLE.isConformalBijection_invFunOn_ball hD hT hz h0
    (by rw [hd']; exact_mod_cast norm_pos_iff.2 hd)
  exact ⟨ρ, hρ1, _, h1, h2, h3, fun w hw => invFunOn_eq (hb.surjOn hw)⟩

/-- **The limit is a bijection onto the half-plane.** -/
theorem bij_of_lim {D : ℕ → Set ℂ} {Y : ℕ → ℂ → ℂ} {Yl : ℂ → ℂ} {z₀ : ℂ} (hanti : Antitone D)
    (hDo : ∀ n, IsOpen (D n)) (hne : D 0 ≠ univ) (hz₀ : z₀ ∈ interior (⋂ n, D n))
    (hY : ∀ n, IsConformalBijection (Y n) (D n) QuantumZipper.H)
    (hc : ContinuousOn Yl (connectedComponentIn (interior (⋂ n, D n)) z₀))
    (hlim : TendstoLocallyUniformlyOn Y Yl atTop (connectedComponentIn (interior (⋂ n, D n)) z₀))
    (h0 : Yl z₀ ∈ QuantumZipper.H) :
    BijOn Yl (connectedComponentIn (interior (⋂ n, D n)) z₀) QuantumZipper.H := by
  set O := connectedComponentIn (interior (⋂ n, D n)) z₀ with hO
  have hz₀O : z₀ ∈ O := mem_connectedComponentIn hz₀
  have hzn : ∀ n, z₀ ∈ D n := fun n => mem_iInter.1 (interior_subset hz₀) n
  choose ρ hρ f hf hf0 hf' hinv using fun n => exists_norm (hDo n) (hY n) (hzn n)
  obtain ⟨g, ⟨hg, hg0, -⟩, hfg, -⟩ := InteractingSLE.exists_tendsto_deriv_of_antitone hanti hDo hne hz₀ hf hf0 hf'
  have ha : Tendsto (fun n => Y n z₀) atTop (𝓝 (Yl z₀)) := hlim.tendsto_at hz₀O
  -- the maps read on the disc
  have hm : ∀ w ∈ ball (0 : ℂ) 1, Tendsto (fun n => Y n (f n w)) atTop (𝓝 (Yl (g w))) := fun w hw => by
    have hgw := hg.2.mapsTo hw
    have hOo : IsOpen O := isOpen_interior.connectedComponentIn
    exact hlim.tendsto_comp (hc _ hgw) hgw
      (tendsto_nhdsWithin_iff.2 ⟨hfg.tendsto_at hw, (hfg.tendsto_at hw).eventually (hOo.mem_nhds hgw)⟩)
  have him : ∀ w ∈ ball (0 : ℂ) 1, 0 ≤ (Yl (g w)).im := fun w hw =>
    ge_of_tendsto ((Complex.continuous_im.tendsto _).comp (hm w hw))
      (Eventually.of_forall fun n => le_of_lt ((hY n).2.mapsTo ((hf n).2.mapsTo hw)))
  have hmob : ∀ w ∈ ball (0 : ℂ) 1, Tendsto (fun n => mobH (Y n z₀) (Y n (f n w))) atTop
      (𝓝 (mobH (Yl z₀) (Yl (g w)))) := fun w hw =>
    ((hm w hw).sub ha).div ((hm w hw).sub ((Complex.continuous_conj.tendsto _).comp ha))
      (sub_conj_ne_zero h0 (him w hw))
  have hnorm : ∀ w ∈ ball (0 : ℂ) 1, ‖mobH (Yl z₀) (Yl (g w))‖ = ‖w‖ := fun w hw => by
    refine tendsto_nhds_unique (hmob w hw).norm (tendsto_const_nhds.congr fun n => ?_)
    have := congrArg norm (hinv n w hw)
    rw [norm_mul, hρ, one_mul] at this
    exact this.symm
  have hh : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
  set m := mobH (Yl z₀) (Yl (g (1 / 2))) with hmdef
  have hm0 : m ≠ 0 := norm_pos_iff.1 (by rw [hnorm _ hh]; norm_num)
  set ρl : ℂ := 1 / 2 / m with hρl
  have hρlim : Tendsto ρ atTop (𝓝 ρl) := by
    have h1 := (tendsto_const_nhds (x := (1 / 2 : ℂ))).div (hmob _ hh) hm0
    refine h1.congr' ?_
    filter_upwards [(hmob _ hh).eventually_ne hm0] with n hn
    exact (div_eq_iff hn).2 (hinv n _ hh).symm
  have hkey : ∀ w ∈ ball (0 : ℂ) 1, ρl * mobH (Yl z₀) (Yl (g w)) = w := fun w hw =>
    tendsto_nhds_unique (hρlim.mul (hmob w hw)) (tendsto_const_nhds.congr fun n => (hinv n w hw).symm)
  have hρl1 : ‖ρl‖ = 1 := by
    rw [hρl, norm_div, hnorm _ hh, div_self]; norm_num
  have hρl0 : ρl ≠ 0 := norm_pos_iff.1 (by rw [hρl1]; exact one_pos)
  have hmemH : ∀ w ∈ ball (0 : ℂ) 1, Yl (g w) ∈ QuantumZipper.H := fun w hw => by
    refine lt_of_le_of_ne (him w hw) fun hz => ?_
    have h1 := hnorm w hw
    have h2 : ‖Yl (g w) - Yl z₀‖ = ‖Yl (g w) - conj (Yl z₀)‖ := by
      rw [← Complex.norm_conj (Yl (g w) - Yl z₀), map_sub, Complex.conj_eq_iff_im.2 hz.symm]
    rw [mobH, norm_div, h2, div_self (norm_ne_zero_iff.2 (sub_conj_ne_zero h0 (him w hw)))] at h1
    rw [mem_ball_zero_iff] at hw
    linarith
  have hmb := isConformalBijection_mobH h0
  refine ⟨fun y hy => ?_, fun x hx y hy e => ?_, fun v hv => ?_⟩
  · obtain ⟨w, hw, rfl⟩ := hg.2.surjOn hy
    exact hmemH w hw
  · obtain ⟨w, hw, rfl⟩ := hg.2.surjOn hx
    obtain ⟨w', hw', rfl⟩ := hg.2.surjOn hy
    rw [← hkey w hw, ← hkey w' hw', e]
  · have h1 : ρl * mobH (Yl z₀) v ∈ ball (0 : ℂ) 1 := by
      have := hmb.2.mapsTo hv
      rw [mem_ball_zero_iff] at this ⊢
      rwa [norm_mul, hρl1, one_mul]
    exact ⟨_, hg.2.mapsTo h1, hmb.2.injOn (hmemH _ h1) hv (mul_left_cancel₀ hρl0 (hkey _ h1))⟩

end IGBlueprint.Lib.N11_1Rep
