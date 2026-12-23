import IGBlueprint.Lib.N72_7FinCcfLaw

/-!
# Node 72.7, `CcpField`: the law with a jump

`law_jump`: the opposite of the field of the word `c`, read in the chart `phc`, against the field with the two values `L`, `R`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Ccf

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_6Fin (up_sub)
open IGBlueprint.Lib.N72_7Fin.Abf
open IGBlueprint.Lib.N72_4Fin.Pex (mm harm_cont law_add)
open IGBlueprint.Lib.N63_3Fin (two two_valid two_bhe two_word)

variable {c : CircleWord} {q C A ρ k : ℝ}

/-- The marks of `c` over the arc about `A` are over `A`; the tip is not over the arc. -/
def Corn (c : CircleWord) (A ρ : ℝ) : Prop := ∀ θ ∈ Ioo (A - ρ) (A + ρ), cis θ ≠ cis c.w ∧ ∀ i, cis (c.v i) = cis A ∨ cis θ ≠ cis (c.v i)

/-- The boundary value at the angle `θ`. -/
def bval (c : CircleWord) (q C k A a₀ B₁ θ : ℝ) : ℝ := a₀ + B₁ * (θ - A) - chi k * (π / 2 + θ) - c.harmonic q C (cis θ)

/-- The added function. -/
def adj (k A ρ a₀ B₁ B₂ : ℝ) (z : ℂ) : ℝ := a₀ + B₁ * (ρ * (mu (mo z)).re) + B₂ * (ρ * (mu (mo z)).im) - chi k * twc A ρ z

/-- **The law near the corner.** -/
theorem law_jump (hf : Corn c A ρ) (hρ : 0 < ρ) (hπ : ρ ≤ π) (hk : 0 < k) (a₀ B₁ B₂ : ℝ) (hs : B₁ - (chi q - c.strength q) = chi k) {L R : ℝ}
    (hl : ∀ θ ∈ Ioo (A - ρ) A, bval c q C k A a₀ B₁ θ = L) (hr : ∀ θ ∈ Ioo A (A + ρ), bval c q C k A a₀ B₁ θ = R) :
    (gffLaw dWin fun ζ => -c.harmonic q C ζ).map (pullAdd (hCap 2) (phc A ρ) (adj k A ρ a₀ B₁ B₂)) ≪ (two L R).law.map (restrictField (hCap 2)) := by
  obtain ⟨C', κ, hκ⟩ := off_harm c q C A
  have hfr : Free (off c A) A ρ := off_free hf
  obtain ⟨A', c₀, G, g1, g2, g3, -, g5⟩ := exists_match (C := C') hfr hρ hπ a₀ B₁ B₂ (by rw [off_strength]; exact hs)
  set m := c.harmonic q C with hm
  set n := (off c A).harmonic q C' with hn
  set m' := fun ζ => mm k c.w A' ζ + (n ζ - m ζ) with hm'
  have hmc : ContinuousOn m (points dWin) := harm_cont _ _ _
  have hmc' : ContinuousOn m' (points dWin) := (harm_cont _ _ _).add ((harm_cont _ _ _).sub hmc)
  have hmh : Harmonic (points dWin) m' := by
    rw [N46_1Noise.dpts]
    exact fun z hz => (N21_1.harmonic_harmonic _ _ _ z hz).add ((N21_1.harmonic_harmonic _ _ _ z hz).sub (N21_1.harmonic_harmonic _ _ _ z hz))
  have hGG : ContinuousOn (fun ζ => m ζ + (m' ζ + G ζ)) (points dWin) := hmc.add (hmc'.add g1.continuous.continuousOn)
  have h1 : (gffLaw dWin fun ζ => -m ζ).map (fun T => T + regular dWin fun ζ => m ζ + (m' ζ + G ζ)) ≪ gffLaw dWin m' := by
    rw [law_add (a := fun ζ => -m ζ) hmc.neg hGG, show (fun ζ => -m ζ + (m ζ + (m' ζ + G ζ))) = m' + G from funext fun ζ => by simp]
    exact N72_0Fin.Loj.ac_shiftD (hmc'.locallyIntegrableOn dWin.isOpen.measurableSet) g1 g2 g3
  have gz : ∀ z ∈ halfDisk (5 / 2), G (phc A ρ z) = a₀ + B₁ * (ρ * (mu (mo z)).re) + B₂ * (ρ * (mu (mo z)).im) - n (phc A ρ z) - mm k c.w A' (phc A ρ z) :=
    fun z hz => g5 (mo z) ⟨mo_H hz.1, mem_ball_zero_iff.2 (mo_lt (mem_ball_zero_iff.1 hz.2))⟩
  have hp : points (hCap 2) = halfDisk 2 := N27_1Q3.points_hCap _
  have hsH : points (hCap 2) ⊆ H := by rw [hp]; exact inter_subset_left
  have hb := phc_bank (A := A) hρ hπ
  have d1 : DifferentiableOn ℂ (phc A ρ) (points (hCap 2)) := phc_diff.mono hsH
  have d2 : InjOn (phc A ρ) (points (hCap 2)) := (phc_inj hρ hπ).mono hsH
  have d3 : MapsTo (phc A ρ) (points (hCap 2)) (points dWin) := fun z hz => by rw [N46_1Noise.dpts]; exact phc_D hρ (hsH hz)
  have cta : ContinuousOn (twc A ρ) (points (hCap 2)) := (twc_lift hρ).1.mono hsH
  have cmu : ContinuousOn (fun z => mu (mo z)) (points (hCap 2)) := mu_mo_cont.mono (hsH.trans up_ne)
  have cadd : ContinuousOn (adj k A ρ a₀ B₁ B₂) (points (hCap 2)) :=
    ((continuousOn_const.add (continuousOn_const.mul (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn cmu)))).add
      (continuousOn_const.mul (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn cmu)))).sub (continuousOn_const.mul cta)
  have h2 : pullAdd (hCap 2) (phc A ρ) (adj k A ρ a₀ B₁ B₂) =
      coordField (hCap 2) (phc A ρ) (twc A ρ) (chi k) ∘ fun T : DiskField => T + regular dWin fun ζ => m ζ + (m' ζ + G ζ) := by
    funext T
    have := N72_4Fin.pa_mean d1 d2 d3 cadd hGG (-T)
    rw [neg_neg, neg_sub, sub_neg_eq_add, add_comm] at this
    rw [← this]
    refine N14_1.pullAdd_congrOn (fun _ _ => rfl) (fun z hz => ?_) _
    rw [hp] at hz
    show adj k A ρ a₀ B₁ B₂ z - (m (phc A ρ z) + (m' (phc A ρ z) + G (phc A ρ z))) = -chi k * twc A ρ z
    rw [gz z ⟨hz.1, ball_subset_ball (by norm_num) hz.2⟩]
    simp only [hm']; unfold adj; ring
  have hcm : Measurable (coordField (hCap 2) (phc A ρ) (twc A ρ) (chi k) : DiskField → Fld (hCap 2)) := N27_1Fin.coord_meas _ d1 d2 d3 cta
  rw [h2, ← Measure.map_map hcm (N25_2.measurable_add_fld _)]
  refine (h1.map hcm).trans ?_
  rw [← two_field hk L R]
  -- the values on the circle
  set f : ℝ → ℝ := fun θ => a₀ + B₁ * (θ - A) - chi k * (π / 2 + θ) - n (cis θ) + κ * tm c.w (cis θ) with hfd
  have hfv : ∀ θ, f θ - κ * tm A (cis θ) = bval c q C k A a₀ B₁ θ := fun θ => by
    simp only [hfd]; unfold bval; rw [show c.harmonic q C (cis θ) = _ from hκ (cis θ)]; ring
  have hcis : Continuous cis := by unfold cis; fun_prop
  have hnat : ∀ θ ∈ Ioo (A - ρ) (A + ρ), ContinuousAt n (cis θ) ∧ ContinuousAt (tm c.w) (cis θ) := fun θ hθ => by
    have s0 := slit_of (cis_unit θ).le (hfr θ hθ).1
    exact ⟨(harm_smooth q C' s0 fun i => slit_of (cis_unit θ).le ((hfr θ hθ).2 i)).continuousAt, tm_at s0⟩
  have hfA : ContinuousAt f A := by
    obtain ⟨k1, k2⟩ := hnat A ⟨by linarith, by linarith⟩
    have k3 : ContinuousAt (fun θ => a₀ + B₁ * (θ - A) - chi k * (π / 2 + θ)) A := by fun_prop
    exact (k3.sub (ContinuousAt.comp (g := n) k1 hcis.continuousAt)).add (continuousAt_const.mul (ContinuousAt.comp (g := tm c.w) k2 hcis.continuousAt))
  refine ((IGBlueprint.n4_1 k hk).2 (N27_1Q3.corr (5 / 2) 2 (phc A ρ) (twc A ρ)) dWin ((two L R).word k 0 0) m'
    (N27_1Q3.corr_fits N21_1Pair.diskWin_admissible (by norm_num) (by norm_num) hb ⟨(twc_lift hρ).1.mono inter_subset_left, fun z hz => (twc_lift hρ).2 z hz.1⟩)
    (N5_2.word_ordered _ k 0 0) hmh fun x hx => ⟨1 / 2, by norm_num, fun t ht => ?_⟩).1
  have hx' := abs_le.1 (N27_1Q3.contacts_iff.1 hx)
  have ht' : |t| < 5 / 2 := abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨s1, s2, s3, -⟩ := ang_spec (A := A) hρ ht'
  obtain ⟨k1, k2⟩ := hnat _ s3
  have p1 : Tendsto (phc A ρ) (𝓝[H] (t : ℂ)) (𝓝 (cis (ang A ρ t))) := by rw [← s2]; exact (phc_cont _ (up_8 ht')).mono up_ne
  have p2 : Tendsto (fun z => mu (mo z)) (𝓝[H] (t : ℂ)) (𝓝 (mu (mo t))) := (mu_mo_cont _ (up_8 ht')).mono up_ne
  have p3 : Tendsto (fun z => G (phc A ρ z)) (𝓝[H] (t : ℂ)) (𝓝 0) := by
    have := g1.continuous.continuousAt.tendsto.comp p1
    rwa [g3 _ (mem_sphere_zero_iff_norm.2 (cis_unit _))] at this
  have hF : Tendsto (fun u => a₀ + B₁ * (ρ * (mu (mo u)).re) + B₂ * (ρ * (mu (mo u)).im) - chi k * twc A ρ u - n (phc A ρ u) + κ * tm c.w (phc A ρ u) - G (phc A ρ u))
      (𝓝[H] (t : ℂ)) (𝓝 (f (ang A ρ t))) := by
    have p4 := (((((((Complex.continuous_re.tendsto _).comp p2).const_mul ρ).const_mul B₁).const_add a₀).add
      ((((Complex.continuous_im.tendsto _).comp p2).const_mul ρ).const_mul B₂)).sub ((twc_real (A := A) (ρ := ρ) ht').2.const_mul (chi k)))
    have p5 := ((p4.sub (k1.tendsto.comp p1)).add ((k2.tendsto.comp p1).const_mul κ)).sub p3
    have e : a₀ + B₁ * (ρ * (mu (mo t)).re) + B₂ * (ρ * (mu (mo t)).im) - chi k * (π / 2 + ang A ρ t) - n (cis (ang A ρ t)) + κ * tm c.w (cis (ang A ρ t)) - 0 = f (ang A ρ t) := by
      simp only [hfd]; rw [s1]
      have : ang A ρ t - A = ρ * (mu (mo t)).re := by unfold ang; ring
      rw [this]; ring
    rw [← e]; exact p5
  have h3 := lim_two hρ hπ hfA (fun θ hθ => (hfv θ).trans (hl θ hθ)) (fun θ hθ => (hfv θ).trans (hr θ hθ)) ht' hF
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (by rwa [Complex.norm_real] : ‖(t : ℂ)‖ < 5 / 2)))] with u hu hu'
  rw [two_word hk hu]
  show _ = mm k c.w A' (phc A ρ u) + (n (phc A ρ u) - m (phc A ρ u)) - chi k * twc A ρ u - _
  rw [gz u ⟨hu, hu'⟩, hκ (phc A ρ u)]; ring

end IGBlueprint.Lib.N72_7Fin.Ccf
