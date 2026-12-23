import IGBlueprint.Lib.N77_4FinChtDsk
import IGBlueprint.Lib.N77_4FinChtEnd
import IGBlueprint.Lib.N77_4FinChtSid

/-!
# Node 77.4, chart: the map on the open strip

`Raw K L m Φ`: the clauses of the chart which concern the open strip, limits at the two sides, and that the sides
leave every compact piece of the complement of `K` (left) and of `L` (right). `exists_raw`: such a map exists.
`turn_of`: the angle, from the logarithm of `1 / (w χ(w))`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function
open scoped Real

namespace IGBlueprint.Lib.N77_4Cht

open SupercriticalConformalCovariance (IsConformalBijection)
open IGBlueprint.Lib.SphereTopology (continuous_invert invert_pt_zero invert_invert)
open IGBlueprint.Lib.SphereRiemann (pt_injective pt_ne_pole continuousAt_value)

structure Raw (K L : Region) (m : ℝ) (Φ : ℂ → Sph) : Prop where
  pos : 0 < m
  cont : ContinuousOn Φ (openStrip m)
  per : ∀ z ∈ openStrip m, Φ (z + period) = Φ z
  onto : Φ '' openStrip m = (K ∪ L)ᶜ
  deck : ∀ z ∈ openStrip m, ∀ w ∈ openStrip m, Φ z = Φ w → ∃ k : ℤ, w = z + (k : ℂ) * period
  holo : ∀ z ∈ openStrip m, DifferentiableAt ℂ (fun w => value (Φ w)) z
  turn : ∃ Θ : ℂ → ℝ, ContinuousOn Θ (openStrip m) ∧
    (∀ z ∈ openStrip m, Θ (z + period) = Θ z + fullTurn) ∧
    (∀ z ∈ openStrip m, ∀ v : ℂ, Φ z = pt v → (‖v‖ : ℂ) * Complex.exp (Θ z * Complex.I) = v)
  limL : ∀ x : ℂ, x.re = 0 → ∃ y, Tendsto Φ (𝓝[openStrip m] x) (𝓝 y)
  limR : ∀ x : ℂ, x.re = m → ∃ y, Tendsto Φ (𝓝[openStrip m] x) (𝓝 y)
  propL : ∀ N : Region, IsCompact N → N ⊆ Kᶜ → ∃ δ > 0, ∀ z ∈ openStrip m, z.re < δ → Φ z ∉ N
  propR : ∀ N : Region, IsCompact N → N ⊆ Lᶜ → ∃ δ > 0, ∀ z ∈ openStrip m, m - δ < z.re → Φ z ∉ N

theorem period_strip {m : ℝ} {z : ℂ} (hz : z ∈ openStrip m) : z + period ∈ openStrip m := by
  show (z + period).re ∈ Ioo 0 m
  rw [Complex.add_re, period_re, add_zero]; exact hz

/-- One limit at a side of the strip. -/
theorem side_lim {χ : SphereMap} {U : Region} (h : Extended χ disc U) {Φ : ℂ → Sph} {g : ℂ → ℂ} {σ : ℝ} {x : ℂ} {r : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hr : 0 < r) (hΦ : ∀ z ∈ halfDisk σ x r, Φ z = χ (pt (g z)))
    (hd : DifferentiableOn ℂ g (halfDisk σ x r)) (hm : MapsTo g (halfDisk σ x r) (ball 0 1))
    (hlim : ∀ ρ < (1 : ℝ), ∃ δ > 0, ∀ z ∈ halfDisk σ x r, σ * (z.re - x.re) < δ → ρ < ‖g z‖) :
    ∃ y, Tendsto Φ (𝓝[halfDisk σ x r] x) (𝓝 y) := by
  obtain ⟨ξ, hξ, hg⟩ := stepSide σ x r g hσ hr hd hm hlim
  refine ⟨χ (pt ξ), ?_⟩
  have hcl : pt ξ ∈ closure disc := by
    rw [N76.closure_disc]; exact ⟨ξ, mem_closedBall_zero_iff.2 hξ.le, rfl⟩
  have h1 : Tendsto (fun z => pt (g z)) (𝓝[halfDisk σ x r] x) (𝓝[closure disc] (pt ξ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(cont_pt.tendsto ξ).comp hg, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact subset_closure (mem_disc.2 (hm hz))
  refine ((h.2 _ hcl).tendsto.comp h1).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (hΦ z hz).symm

theorem left_disk {m : ℝ} (hm : 0 < m) {x : ℂ} (hx : x.re = 0) :
    halfDisk 1 x m ⊆ openStrip m ∧ 𝓝[openStrip m] x = 𝓝[halfDisk 1 x m] x := by
  have h1 : halfDisk 1 x m = openStrip m ∩ ball x m := by
    ext z
    constructor
    · rintro ⟨hz, h⟩
      have h2 := (Complex.abs_re_le_norm (z - x)).trans_lt (mem_ball_iff_norm.1 hz)
      rw [Complex.sub_re, hx, sub_zero] at h2
      rw [hx] at h
      exact ⟨⟨by linarith, (le_abs_self _).trans_lt h2⟩, hz⟩
    · rintro ⟨hz, h⟩
      exact ⟨h, by rw [hx]; linarith [hz.1]⟩
  rw [h1]
  exact ⟨inter_subset_left, (nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hm))).symm⟩

theorem right_disk {m : ℝ} (hm : 0 < m) {x : ℂ} (hx : x.re = m) :
    halfDisk (-1) x m ⊆ openStrip m ∧ 𝓝[openStrip m] x = 𝓝[halfDisk (-1) x m] x := by
  have h1 : halfDisk (-1) x m = openStrip m ∩ ball x m := by
    ext z
    constructor
    · rintro ⟨hz, h⟩
      have h2 := (Complex.abs_re_le_norm (z - x)).trans_lt (mem_ball_iff_norm.1 hz)
      rw [Complex.sub_re, hx] at h2
      rw [hx] at h
      have := (abs_lt.1 h2).1
      exact ⟨⟨by linarith, by linarith⟩, hz⟩
    · rintro ⟨hz, h⟩
      exact ⟨h, by rw [hx]; linarith [hz.2]⟩
  rw [h1]
  exact ⟨inter_subset_left, (nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hm))).symm⟩

theorem value_ne {y : Sph} (h : y ≠ pole) : pt (value y) = y := by
  induction y using OnePoint.rec with
  | infty => exact absurd rfl h
  | coe z => rfl

/-- **The angle.** On the disc `1 / χ(w) = w exp (l w)`. -/
theorem exists_log {K L : Region} {χ ψ : SphereMap} (h : Fills K L) (c : Charts K L χ ψ) :
    ∃ l : ℂ → ℂ, DifferentiableOn ℂ l (ball 0 1) ∧
      ∀ w ∈ ball (0 : ℂ) 1, ∀ v : ℂ, χ (pt w) = pt v → v⁻¹ = w * Complex.exp (l w) := by
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hbij := c.extK.1.2.2.1
  set u : ℂ → ℂ := fun w => value (invert (χ (pt w))) with hu
  have hne0 : ∀ w ∈ ball (0 : ℂ) 1, χ (pt w) ≠ pt 0 := fun w hw h' => hbij.mapsTo (mem_disc.2 hw) (h' ▸ h.zero)
  have hnp : ∀ w ∈ ball (0 : ℂ) 1, invert (χ (pt w)) ≠ pole := fun w hw h' => hne0 w hw (by
    rw [← invert_invert (χ (pt w)), h']; rfl)
  have hnep : ∀ w ∈ ball (0 : ℂ) 1, w ≠ 0 → χ (pt w) ≠ pole := fun w hw hw0 h' =>
    hw0 (pt_injective (hbij.injOn (mem_disc.2 hw) (mem_disc.2 h00) (h'.trans c.cenK.symm)))
  have huv : ∀ w ∈ ball (0 : ℂ) 1, ∀ v : ℂ, χ (pt w) = pt v → u w = v⁻¹ := fun w hw v hv => by
    have hv0 : v ≠ 0 := fun h0 => hne0 w hw (by rw [hv, h0])
    rw [hu]; simp only
    rw [hv, SphereTopology.invert_pt_of_ne hv0]; rfl
  have hu0 : u 0 = 0 := by rw [hu]; simp only; rw [c.cenK]; rfl
  have hucont : ContinuousOn u (ball 0 1) := by
    intro w hw
    have h1 : ContinuousWithinAt (fun w => invert (χ (pt w))) (ball (0 : ℂ) 1) w :=
      continuous_invert.continuousAt.comp_continuousWithinAt
        ((c.extK.1.2.2.2.1.comp cont_pt.continuousOn fun z hz => mem_disc.2 hz) w hw)
    have h2 : ContinuousAt value (invert (χ (pt w))) := by
      rw [← value_ne (hnp w hw)]; exact continuousAt_value _
    exact ContinuousAt.comp_continuousWithinAt (g := value) (f := fun w => invert (χ (pt w))) h2 h1
  have hud : DifferentiableOn ℂ u (ball 0 1) := by
    refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (ball_mem_nhds _ one_pos)).1
      ⟨?_, hucont.continuousAt (ball_mem_nhds _ one_pos)⟩
    rintro w ⟨hw, hw0⟩
    have hd := c.extK.1.2.2.2.2 w (mem_disc.2 hw) (hnep w hw hw0)
    have hv0 : localCoord χ w ≠ 0 := fun h' => hne0 w hw (by
      rw [← value_ne (hnep w hw hw0)]; exact congrArg pt h')
    refine ((hd.inv hv0).congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [isOpen_ball.mem_nhds hw, isOpen_ne.mem_nhds hw0] with z hz hz0
    exact huv z hz _ (value_ne (hnep z hz hz0)).symm
  have hui : InjOn u (ball 0 1) := by
    intro w hw z hz he
    have h1 : invert (χ (pt w)) = invert (χ (pt z)) := by
      rw [← value_ne (hnp w hw), ← value_ne (hnp z hz)]; exact congrArg pt he
    have h2 := congrArg invert h1
    rw [invert_invert, invert_invert] at h2
    exact pt_injective (hbij.injOn (mem_disc.2 hw) (mem_disc.2 hz) h2)
  set k := dslope u 0 with hk
  have hkd : DifferentiableOn ℂ k (ball 0 1) := (Complex.differentiableOn_dslope (ball_mem_nhds _ one_pos)).2 hud
  have hkw : ∀ w, w * k w = u w := fun w => by
    have := sub_smul_dslope u 0 w
    rw [hu0, sub_zero, sub_zero, smul_eq_mul] at this
    exact this
  have hk0 : ∀ w ∈ ball (0 : ℂ) 1, k w ≠ 0 := by
    intro w hw h'
    by_cases hw0 : w = 0
    · subst hw0
      rw [hk, dslope_same] at h'
      exact QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball hud hui h00 h'
    · have := hkw w
      rw [h', mul_zero] at this
      exact hw0 (hui hw h00 (this.symm.trans hu0.symm))
  obtain ⟨l, hl, hle⟩ := InteractingSLE.exists_differentiableOn_exp_eq_of_isSimplyConnected isOpen_ball
    (InteractingSLE.isSimplyConnected_ball 0 one_pos) hkd hk0
  exact ⟨l, hl, fun w hw v hv => by rw [hle w hw, hkw, huv w hw v hv]⟩

theorem exists_raw {K L : Region} {χ ψ : SphereMap} (h : Fills K L) (c : Charts K L χ ψ) :
    ∃ (m : ℝ) (Φ : ℂ → Sph), Raw K L m Φ := by
  have hM := good_Mset h c
  obtain ⟨m, G, hm, hG, hT⟩ := stepBand _ hM
  obtain ⟨hE1, hE2⟩ := stepEnds _ m G hM hm hG hT
  have hbij := c.extK.1.2.2.1
  set e : ℂ → ℂ := fun z => Complex.exp (-G z) with he
  set Φ : ℂ → Sph := fun z => χ (pt (e z)) with hΦ
  have heV : ∀ z ∈ openStrip m, e z ∈ ball (0 : ℂ) 1 \ Mset χ L := fun z hz => mem_cov.1 (hG.2.mapsTo hz)
  have hed : DifferentiableOn ℂ e (openStrip m) := hG.1.neg.cexp
  have heb : ∀ z ∈ openStrip m, e z ∈ ball (0 : ℂ) 1 := fun z hz => (heV z hz).1
  have hKm : ∀ z ∈ openStrip m, Φ z ∉ K := fun z hz => hbij.mapsTo (mem_disc.2 (heb z hz))
  have hLm : ∀ z ∈ openStrip m, Φ z ∉ L := fun z hz h' => (heV z hz).2 ⟨heb z hz, h'⟩
  have hnp : ∀ z ∈ openStrip m, Φ z ≠ pole := fun z hz h' => hLm z hz (h' ▸ h.pole)
  have hcont : ContinuousOn Φ (openStrip m) :=
    c.extK.1.2.2.2.1.comp (cont_pt.comp_continuousOn hed.continuousOn) fun z hz => mem_disc.2 (heb z hz)
  have hholo : ∀ z ∈ openStrip m, DifferentiableAt ℂ (fun w => value (Φ w)) z := fun z hz =>
    (c.extK.1.2.2.2.2 (e z) (mem_disc.2 (heb z hz)) (hnp z hz)).comp z (hed.differentiableAt ((isOpen_strip m).mem_nhds hz))
  have hpropR : ∀ N : Region, IsCompact N → N ⊆ Lᶜ → ∃ δ > 0, ∀ z ∈ openStrip m, m - δ < z.re → Φ z ∉ N := by
    intro N hN hNL
    have hO : IsOpen (pt ⁻¹' (disc ∩ χ ⁻¹' Nᶜ)) :=
      (c.extK.1.2.2.2.1.isOpen_inter_preimage c.extK.1.1.1 hN.isClosed.isOpen_compl).preimage cont_pt
    obtain ⟨δ, hδ, h1⟩ := hE2 _ hO fun w hw => ⟨mem_disc.2 hw.1, fun hN' => hNL hN' hw.2⟩
    exact ⟨δ, hδ, fun z hz hzδ => (h1 z hz hzδ).2⟩
  refine ⟨m, Φ, hm, hcont, fun z hz => ?_, ?_, fun z hz w hw hzw => ?_, hholo, ?_, fun x hx => ?_, fun x hx => ?_,
    fun N hN hNK => ?_, hpropR⟩
  · rw [hΦ, he]; simp only
    rw [hT z hz, exp_neg_add_period]
  · ext y
    constructor
    · rintro ⟨z, hz, rfl⟩ h'
      exact h'.elim (hKm z hz) (hLm z hz)
    · intro hy
      have hyK : y ∈ Kᶜ := fun h' => hy (Or.inl h')
      obtain ⟨_, ⟨w, hw, rfl⟩, rfl⟩ := hbij.surjOn hyK
      have hwM : w ∉ Mset χ L := fun h' => hy (Or.inr h'.2)
      have hw0 : w ≠ 0 := fun h0 => hwM (h0 ▸ hM.zero)
      have hcv : -Complex.log w ∈ cov (Mset χ L) := by
        rw [mem_cov, neg_neg, Complex.exp_log hw0]; exact ⟨hw, hwM⟩
      obtain ⟨z, hz, hzw⟩ := hG.2.surjOn hcv
      refine ⟨z, hz, ?_⟩
      rw [hΦ, he]; simp only
      rw [hzw, neg_neg, Complex.exp_log hw0]
  · exact same_exp (col_strip m) hG hT hz hw (pt_injective (hbij.injOn (mem_disc.2 (heb z hz)) (mem_disc.2 (heb w hw)) hzw))
  · obtain ⟨l, hl, hlv⟩ := exists_log h c
    refine ⟨fun z => (G z - l (e z)).im, ?_, fun z hz => ?_, fun z hz v hv => ?_⟩
    · exact Complex.continuous_im.comp_continuousOn (hG.1.continuousOn.sub (hl.continuousOn.comp hed.continuousOn heb))
    · have h1 : e (z + period) = e z := by rw [he]; simp only; rw [hT z hz, exp_neg_add_period]
      simp only
      rw [h1, hT z hz, add_sub_right_comm, Complex.add_im, period_im, fullTurn]
    · have h1 := hlv _ (heb z hz) v hv
      have h2 : v = Complex.exp (G z - l (e z)) := by
        rw [← inv_inv v, h1, he]; simp only
        rw [← Complex.exp_add, ← Complex.exp_neg]
        congr 1; ring
      rw [h2, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
  · obtain ⟨hs, hn⟩ := left_disk hm hx
    rw [hn]
    refine side_lim c.extK (g := e) (Or.inl rfl) hm (fun z _ => rfl) (hed.mono hs) (fun z hz => heb z (hs hz)) fun ρ hρ => ?_
    obtain ⟨δ, hδ, h1⟩ := hE1 ρ hρ
    exact ⟨δ, hδ, fun z hz hzδ => h1 z (hs hz) (by rw [hx] at hzδ; linarith)⟩
  · obtain ⟨hs, hn⟩ := right_disk hm hx
    rw [hn]
    -- the outer chart read in the plane
    have hψb := c.extL.1.2.2.1
    have hψp : ∀ w ∈ ball (0 : ℂ) 1, ψ (pt w) ≠ pole := fun w hw h' => hψb.mapsTo (mem_disc.2 hw) (h' ▸ h.pole)
    have hψ : IsConformalBijection (localCoord ψ) (ball 0 1) {v | pt v ∈ Lᶜ} := by
      refine ⟨fun w hw => (c.extL.1.2.2.2.2 w (mem_disc.2 hw) (hψp w hw)).differentiableWithinAt, fun w hw => ?_,
        fun w hw z hz hwz => ?_, fun v hv => ?_⟩
      · show pt (value (ψ (pt w))) ∈ Lᶜ
        rw [value_ne (hψp w hw)]; exact hψb.mapsTo (mem_disc.2 hw)
      · refine pt_injective (hψb.injOn (mem_disc.2 hw) (mem_disc.2 hz) ?_)
        rw [← value_ne (hψp w hw), ← value_ne (hψp z hz)]; exact congrArg pt hwz
      · obtain ⟨_, ⟨w, hw, rfl⟩, hwv⟩ := hψb.surjOn hv
        exact ⟨w, hw, by show value (ψ (pt w)) = v; rw [hwv]; rfl⟩
    have hψi := InteractingSLE.isConformalBijection_invFunOn isOpen_ball hψ
    have hin : ∀ z ∈ openStrip m, value (Φ z) ∈ {v | pt v ∈ Lᶜ} := fun z hz => by
      show pt (value (Φ z)) ∈ Lᶜ; rw [value_ne (hnp z hz)]; exact hLm z hz
    set g : ℂ → ℂ := fun z => invFunOn (localCoord ψ) (ball 0 1) (value (Φ z)) with hg
    have hgb : ∀ z ∈ openStrip m, g z ∈ ball (0 : ℂ) 1 := fun z hz => hψi.2.mapsTo (hin z hz)
    have hgΦ : ∀ z ∈ openStrip m, Φ z = ψ (pt (g z)) := fun z hz => by
      have h1 : localCoord ψ (g z) = value (Φ z) := hψ.2.surjOn.rightInvOn_invFunOn (hin z hz)
      rw [← value_ne (hnp z hz), ← value_ne (hψp _ (hgb z hz))]; exact congrArg pt h1.symm
    have hgd : DifferentiableOn ℂ g (openStrip m) :=
      hψi.1.comp (fun z hz => (hholo z hz).differentiableWithinAt) hin
    refine side_lim c.extL (g := g) (Or.inr rfl) hm (fun z hz => hgΦ z (hs hz)) (hgd.mono hs) (fun z hz => hgb z (hs hz))
      fun ρ hρ => ?_
    have hsub : pt '' closedBall (0 : ℂ) ρ ⊆ disc := by
      rintro _ ⟨w, hw, rfl⟩
      exact mem_disc.2 (mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hw).trans_lt hρ))
    obtain ⟨δ, hδ, h1⟩ := hpropR (ψ '' (pt '' closedBall (0 : ℂ) ρ))
      (((isCompact_closedBall _ _).image cont_pt).image_of_continuousOn (c.extL.1.2.2.2.1.mono hsub))
      ((hψb.mapsTo.mono_left hsub).image_subset)
    refine ⟨δ, hδ, fun z hz hzδ => ?_⟩
    by_contra hcon
    refine h1 z (hs hz) (by rw [hx] at hzδ; linarith) ?_
    rw [hgΦ z (hs hz)]
    exact ⟨_, ⟨g z, mem_closedBall_zero_iff.2 (not_lt.1 hcon), rfl⟩, rfl⟩
  · obtain ⟨r, hr, h1⟩ := compact_radius c.extK hN hNK
    obtain ⟨δ, hδ, h2⟩ := hE1 r hr
    exact ⟨δ, hδ, fun z hz hzδ hzN => absurd (h1 _ (heb z hz) hzN) (not_le.2 (h2 z hz hzδ))⟩

end IGBlueprint.Lib.N77_4Cht
