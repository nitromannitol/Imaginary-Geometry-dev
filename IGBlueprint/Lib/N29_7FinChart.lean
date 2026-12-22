import IGBlueprint.Lib.N29_7FinLoc
import IGBlueprint.Lib.N29_7FinWall

/-! A map of the half plane into the logarithmic exterior of the trace factors through the cover
map, and the factor has real boundary values wherever the map runs along the trace. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_7Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_6Fin IGBlueprint.Lib.N28_1Fin

variable {e : PlaneRay} {s : ℝ} {F : ℂ → ℂ} {W : Set ℝ}

/-- The half plane with a set of boundary points. -/
def Half (W : Set ℝ) : Set ℂ := H ∪ (fun x : ℝ => (x : ℂ)) '' W

theorem half_of_H {z : ℂ} (hz : z ∈ H) : z ∈ Half W := Or.inl hz
theorem half_of_W {x : ℝ} (hx : x ∈ W) : (x : ℂ) ∈ Half W := Or.inr ⟨x, hx, rfl⟩

theorem half_im {z : ℂ} (hz : z ∈ Half W) : 0 ≤ z.im := by
  rcases hz with h | ⟨x, -, rfl⟩
  · exact le_of_lt (show 0 < z.im from h)
  · simp

/-- The factor through the cover map. -/
structure Chart (e : PlaneRay) (s : ℝ) (F g : ℂ → ℂ) (W : Set ℝ) : Prop where
  diff : DifferentiableOn ℂ g H
  maps : MapsTo g H H
  val : ∀ z ∈ Half W, Psi e s (g z) = F z
  vis : ∀ z ∈ Half W, Vis e s (g z)
  cont : ContinuousOn g (Half W)
  real : ∀ x ∈ W, (g (x : ℂ)).im = 0

theorem ext_inv (hg : e.generated) (s : ℝ) : Extended (e.inv s) disc (e.domain s) := (gen_disk hg s).1

/-- Every logarithm of an exterior point is a value of the cover map. -/
theorem Psi_surj (hg : e.generated) (s : ℝ) {w : ℂ} (hw : pt (cexp w) ∈ e.domain s) :
    ∃ y ∈ H, Psi e s y = w := by
  have hb := (ext_inv hg s).1.2.2.1
  obtain ⟨_, ⟨q, hq, rfl⟩, he⟩ := hb.surjOn hw
  have h0 : q ≠ 0 := by
    rintro rfl
    rw [(gen_disk hg s).2.1] at he
    exact OnePoint.infty_ne_coe _ he
  have hy : cexp (I * (-I * Complex.log q)) = q := by
    rw [show I * (-I * Complex.log q) = Complex.log q by linear_combination (-Complex.log q) * Complex.I_sq,
      Complex.exp_log h0]
  have hyH : -I * Complex.log q ∈ H := by
    have h1 : cexp (I * (-I * Complex.log q)) ∈ D := by rw [hy]; exact hq
    exact N23_1Fin.exp_mem_D_iff.1 h1
  have hv := vis_of_pos hg s (show 0 < (-I * Complex.log q).im from hyH)
  have h2 := exp_Psi hg hv (by rw [hy]; exact he)
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
  refine ⟨-I * Complex.log q + 2 * π * n, ?_, ?_⟩
  · change 0 < (-I * Complex.log q + 2 * π * n).im
    have : (2 * (π : ℂ) * n).im = 0 := by
      rw [show (2 * (π : ℂ) * n) = ((2 * π * n : ℝ) : ℂ) by push_cast; ring]; exact Complex.ofReal_im _
    rw [Complex.add_im, this, add_zero]; exact hyH
  · rw [Psi_period, hn]; ring

theorem not_dom_of_real (hg : e.generated) {y : ℂ} (hy : Vis e s y)
    (h : pt (cexp (Psi e s y)) ∉ e.domain s) : y.im = 0 := by
  by_contra h0
  have h1 : 0 < y.im := lt_of_le_of_ne hy.1 (Ne.symm h0)
  refine h ?_
  rw [← inv_exp hg hy]
  exact (ext_inv hg s).1.2.2.1.mapsTo (mem_image_of_mem pt (exp_mem_D h1))

/-- Along an ultrafilter on which the value converges, the factor converges. -/
theorem factor_conv (hg : e.generated) {𝒰 : Ultrafilter ℂ} {g : ℂ → ℂ} {w : ℂ}
    (hH : ∀ᶠ z in (𝒰 : Filter ℂ), g z ∈ H)
    (hF : Tendsto (fun z => Psi e s (g z)) 𝒰 (𝓝 w)) :
    ∃ y, Tendsto g 𝒰 (𝓝 y) ∧ Vis e s y ∧ Psi e s y = w := by
  obtain ⟨R, hR0, hR⟩ := Psi_infty hg s one_pos
  -- the imaginary part is bounded
  have hre : ∀ᶠ z in (𝒰 : Filter ℂ), (Psi e s (g z)).re < w.re + 1 :=
    ((Complex.continuous_re.tendsto w).comp hF).eventually (gt_mem_nhds (by linarith))
  set M := max R (w.re + 2 - s) with hM
  have him : ∀ᶠ z in (𝒰 : Filter ℂ), (g z).im ≤ M := by
    filter_upwards [hre] with z hz
    by_contra hc
    push Not at hc
    have h1 := hR (g z) ((le_max_left _ _).trans hc.le)
    have h2 := (abs_le.1 ((Complex.abs_re_le_norm _).trans h1)).1
    have h3 : ((s : ℂ) - I * g z).re = s + (g z).im := by simp
    rw [Complex.sub_re, h3] at h2
    have h4 := (le_max_right R (w.re + 2 - s)).trans hc.le
    linarith
  -- shift to one period
  set n : ℂ → ℤ := fun z => ⌊(g z).re / (2 * π)⌋ with hn
  set y' : ℂ → ℂ := fun z => g z + 2 * π * ((-n z : ℤ) : ℂ) with hy'
  have hy're : ∀ z, (y' z).re = (g z).re - 2 * π * n z := by
    intro z
    simp only [hy']
    rw [show (2 * (π : ℂ) * ((-n z : ℤ) : ℂ)) = ((-(2 * π * n z) : ℝ) : ℂ) by push_cast; ring, Complex.add_re,
      Complex.ofReal_re]
    ring
  have hy'im : ∀ z, (y' z).im = (g z).im := by
    intro z
    simp only [hy']
    rw [show (2 * (π : ℂ) * ((-n z : ℤ) : ℂ)) = ((-(2 * π * n z) : ℝ) : ℂ) by push_cast; ring, Complex.add_im,
      Complex.ofReal_im, add_zero]
  have hK : ∀ᶠ z in (𝒰 : Filter ℂ), y' z ∈ Icc (0 : ℝ) (2 * π) ×ℂ Icc (0 : ℝ) M := by
    filter_upwards [hH, him] with z h1 h2
    refine ⟨?_, ?_⟩
    · change (y' z).re ∈ Icc (0 : ℝ) (2 * π)
      rw [hy're]
      have h3 := Int.floor_le ((g z).re / (2 * π))
      have h4 := Int.lt_floor_add_one ((g z).re / (2 * π))
      have h5 : (g z).re = (g z).re / (2 * π) * (2 * π) := by field_simp
      have hp := Real.two_pi_pos
      constructor
      · have := mul_le_mul_of_nonneg_right h3 hp.le
        rw [← h5] at this
        change _ ≤ _ - 2 * π * (⌊(g z).re / (2 * π)⌋ : ℝ)
        linarith
      · have := mul_lt_mul_of_pos_right h4 hp
        rw [← h5] at this
        change _ - 2 * π * (⌊(g z).re / (2 * π)⌋ : ℝ) ≤ _
        linarith
    · change (y' z).im ∈ Icc (0 : ℝ) M
      rw [hy'im]
      exact ⟨le_of_lt h1, h2⟩
  have hKc : IsCompact (Icc (0 : ℝ) (2 * π) ×ℂ Icc (0 : ℝ) M) := isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨y, hy, hlim⟩ := hKc.ultrafilter_le_nhds (𝒰.map y') (by
    rw [Ultrafilter.coe_map]; exact le_principal_iff.2 (mem_map.2 hK))
  have hlim' : Tendsto y' 𝒰 (𝓝 y) := by rwa [Ultrafilter.coe_map] at hlim
  have hy0 : 0 ≤ y.im := hy.2.1
  -- the limit is visible
  have hexp : ∀ z, cexp (I * y' z) = cexp (I * g z) := fun z => exp_period _ _
  have hvis : Vis e s y := by
    refine ⟨hy0, ?_⟩
    have h1 : Tendsto (fun z => e.inv s (pt (cexp (I * y' z)))) 𝒰 (𝓝 (e.inv s (pt (cexp (I * y))))) := by
      have hc := (ext_inv hg s).2 (pt (cexp (I * y)))
        (ArcNonconstancy.image_closedBall_subset (mem_image_of_mem pt (by
          rw [mem_closedBall_zero_iff, Complex.norm_exp]; simpa using hy0)))
      refine hc.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · exact ((OnePoint.continuous_coe.comp (by fun_prop : Continuous fun y : ℂ => cexp (I * y))).tendsto y).comp hlim'
      · filter_upwards [hH] with z hz
        rw [hexp]
        exact subset_closure (mem_image_of_mem pt (exp_mem_D hz))
    have h2 : Tendsto (fun z => e.inv s (pt (cexp (I * y' z)))) 𝒰 (𝓝 (pt (cexp w))) := by
      have h3 : Tendsto (fun z => pt (cexp (Psi e s (g z)))) 𝒰 (𝓝 (pt (cexp w))) :=
        ((OnePoint.continuous_coe.comp Complex.continuous_exp).tendsto w).comp hF
      refine h3.congr' ?_
      filter_upwards [hH] with z hz
      rw [hexp, inv_exp hg (vis_of_pos hg s hz)]
    rw [tendsto_nhds_unique h1 h2]
    exact fun h => Complex.exp_ne_zero w (OnePoint.coe_injective h)
  -- the shift converges
  have hP : Tendsto (fun z => Psi e s (y' z)) 𝒰 (𝓝 (Psi e s y)) := by
    refine (Psi_cont hg hvis).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim', ?_⟩)
    filter_upwards [hK] with z hz using hz.2.1
  have hsh : ∀ z, Psi e s (y' z) = Psi e s (g z) + 2 * π * n z * I := by
    intro z
    simp only [hy']; rw [Psi_period]; push_cast; ring
  have hN : Tendsto (fun z => (2 * π * n z : ℂ)) 𝒰 (𝓝 (-I * (Psi e s y - w))) := by
    refine ((hP.sub hF).const_mul (-I)).congr fun z => ?_
    rw [hsh]; linear_combination (-(2 * π * n z : ℂ)) * Complex.I_sq
  have hgl : Tendsto g 𝒰 (𝓝 (y + -I * (Psi e s y - w))) := by
    refine (hlim'.add hN).congr fun z => ?_
    simp only [hy']; push_cast; ring
  set y₁ := y + -I * (Psi e s y - w) with hy₁
  have h1 : cexp (I * y₁) = cexp (I * y) := by
    have a1 : Tendsto (fun z => cexp (I * g z)) 𝒰 (𝓝 (cexp (I * y₁))) :=
      ((by fun_prop : Continuous fun y : ℂ => cexp (I * y)).tendsto y₁).comp hgl
    have a2 : Tendsto (fun z => cexp (I * g z)) 𝒰 (𝓝 (cexp (I * y))) :=
      (((by fun_prop : Continuous fun y : ℂ => cexp (I * y)).tendsto y).comp hlim').congr hexp
    exact tendsto_nhds_unique a1 a2
  have hy₁0 : 0 ≤ y₁.im := ge_of_tendsto ((Complex.continuous_im.tendsto _).comp hgl)
    (hH.mono fun z hz => le_of_lt hz)
  have hv₁ : Vis e s y₁ := ⟨hy₁0, by rw [h1]; exact hvis.2⟩
  refine ⟨y₁, hgl, hv₁, ?_⟩
  exact tendsto_nhds_unique ((Psi_cont hg hv₁).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hgl, hH.mono fun z hz => le_of_lt (show 0 < (g z).im from hz)⟩)) hF

/-- **The factor through the cover map, with its boundary values.** -/
theorem exists_chart (hg : e.generated) (hFd : DifferentiableOn ℂ F H) (hFc : ContinuousOn F (Half W))
    (hin : ∀ z ∈ H, pt (cexp (F z)) ∈ e.domain s) (hout : ∀ x ∈ W, pt (cexp (F (x : ℂ))) ∉ e.domain s) :
    ∃ g, Chart e s F g W := by
  set g₀ : ℂ → ℂ := Function.invFunOn (Psi e s) H ∘ F with hg₀
  have hsurj : ∀ z ∈ H, ∃ y ∈ H, Psi e s y = F z := fun z hz => Psi_surj hg s (hin z hz)
  have h0m : MapsTo g₀ H H := fun z hz => Function.invFunOn_mem (hsurj z hz)
  have h0v : ∀ z ∈ H, Psi e s (g₀ z) = F z := fun z hz => Function.invFunOn_eq (hsurj z hz)
  have h0d : DifferentiableOn ℂ g₀ H := by
    intro z hz
    have h1 := QuantumZipper.CA.Koebe.hasDerivAt_invFunOn_of_injOn H_open (Psi_diff hg s) (Psi_inj hg s) (h0m hz)
    rw [h0v z hz] at h1
    exact (h1.differentiableAt.comp z (hFd.differentiableAt (H_open.mem_nhds hz))).differentiableWithinAt
  -- boundary limits
  have hlimF : ∀ x ∈ W, Tendsto F (𝓝[H] (x : ℂ)) (𝓝 (F x)) := fun x hx =>
    (hFc x (half_of_W hx)).mono_left (nhdsWithin_mono _ fun z hz => half_of_H hz)
  have hult : ∀ x ∈ W, ∀ 𝒰 : Ultrafilter ℂ, (𝒰 : Filter ℂ) ≤ 𝓝[H] (x : ℂ) →
      ∃ y : ℝ, Tendsto g₀ 𝒰 (𝓝 (y : ℂ)) ∧ Vis e s y ∧ Psi e s y = F x := by
    intro x hx 𝒰 h𝒰
    have hH : ∀ᶠ z in (𝒰 : Filter ℂ), z ∈ H := h𝒰 self_mem_nhdsWithin
    obtain ⟨y, h1, h2, h3⟩ := factor_conv hg (hH.mono h0m)
      (((hlimF x hx).mono_left h𝒰).congr' (hH.mono fun z hz => (h0v z hz).symm))
    have h4 := not_dom_of_real hg h2 (by rw [h3]; exact hout x hx)
    refine ⟨y.re, ?_⟩
    rw [ofReal_re_of h4]
    exact ⟨h1, h2, h3⟩
  have hlim : ∀ x ∈ W, ∃ y : ℝ, Tendsto g₀ (𝓝[H] (x : ℂ)) (𝓝 (y : ℂ)) ∧ Vis e s y ∧ Psi e s y = F x := by
    intro x hx
    have : (𝓝[H] (x : ℂ)).NeBot := nhds_H_neBot (by simp)
    obtain ⟨y, h1, h2, h3⟩ := hult x hx (Ultrafilter.of (𝓝[H] (x : ℂ))) (Ultrafilter.of_le _)
    refine ⟨y, ?_, h2, h3⟩
    rw [tendsto_iff_ultrafilter]
    intro 𝒰 h𝒰
    obtain ⟨y', h1', h2', h3'⟩ := hult x hx 𝒰 h𝒰
    suffices hyy : y' = y by rw [← hyy]; exact h1'
    -- two limits would give an arc of constant value
    have key : ∀ {𝒱 𝒲 : Ultrafilter ℂ} {a b : ℝ}, (𝒱 : Filter ℂ) ≤ 𝓝[H] (x : ℂ) → (𝒲 : Filter ℂ) ≤ 𝓝[H] (x : ℂ) →
        Tendsto g₀ 𝒱 (𝓝 (a : ℂ)) → Tendsto g₀ 𝒲 (𝓝 (b : ℂ)) → ¬ a < b := by
      intro 𝒱 𝒲 a b hV hW ha hb hab
      refine ArcNonconstancy.not_const_on_arc (ext_inv hg s) hab (pt (cexp (F x))) fun t ht => ?_
      have hfr : ∃ᶠ z in 𝓝[H] (x : ℂ), (g₀ z).re = t := by
        rw [frequently_iff]
        intro A hA
        obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hA
        have hpre : IsPreconnected ((fun z => (g₀ z).re) '' (ball (x : ℂ) δ ∩ H)) :=
          (((convex_ball _ _).inter convex_H).isPreconnected).image _
            (Complex.continuous_re.comp_continuousOn (h0d.continuousOn.mono inter_subset_right))
        have hmem : ball (x : ℂ) δ ∩ H ∈ 𝓝[H] (x : ℂ) :=
          inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hδ)) self_mem_nhdsWithin
        have ea : ∀ᶠ z in (𝒱 : Filter ℂ), (g₀ z).re < t :=
          ((Complex.continuous_re.tendsto _).comp ha).eventually (gt_mem_nhds (by simpa using ht.1))
        have eb : ∀ᶠ z in (𝒲 : Filter ℂ), t < (g₀ z).re :=
          ((Complex.continuous_re.tendsto _).comp hb).eventually (lt_mem_nhds (by simpa using ht.2))
        obtain ⟨u, hu1, hu2⟩ := (ea.and (hV hmem)).exists
        obtain ⟨v, hv1, hv2⟩ := (eb.and (hW hmem)).exists
        obtain ⟨z, hz, hzt⟩ := hpre.ordConnected.out (mem_image_of_mem _ hu2) (mem_image_of_mem _ hv2) ⟨hu1.le, hv1.le⟩
        exact ⟨z, hsub hz, hzt⟩
      have hne : (𝓝[H] (x : ℂ) ⊓ 𝓟 {z | (g₀ z).re = t}).NeBot := frequently_mem_iff_neBot.1 hfr |> fun h => h
      obtain ⟨y₂, k1, k2, k3⟩ := hult x hx (Ultrafilter.of (𝓝[H] (x : ℂ) ⊓ 𝓟 {z | (g₀ z).re = t}))
        ((Ultrafilter.of_le _).trans inf_le_left)
      have k4 : ∀ᶠ z in (Ultrafilter.of (𝓝[H] (x : ℂ) ⊓ 𝓟 {z | (g₀ z).re = t}) : Filter ℂ), (g₀ z).re = t :=
        ((Ultrafilter.of_le _).trans inf_le_right) (mem_principal_self _)
      have k5 : y₂ = t := by
        have := tendsto_nhds_unique ((Complex.continuous_re.tendsto _).comp k1)
          (tendsto_const_nhds.congr' (k4.mono fun z hz => hz.symm))
        simpa using this
      rw [← k5, inv_cpt hg k2, k3]
    rcases lt_trichotomy y' y with h | h | h
    · exact absurd h (key h𝒰 (Ultrafilter.of_le _) h1' h1)
    · exact h
    · exact absurd h (key (Ultrafilter.of_le _) h𝒰 h1 h1')
  have hex : ∀ z ∈ Half W, ∃ y, Tendsto g₀ (𝓝[H] z) (𝓝 y) := by
    rintro z (hz | ⟨x, hx, rfl⟩)
    · exact ⟨_, h0d.continuousOn z hz⟩
    · obtain ⟨y, h, -⟩ := hlim x hx; exact ⟨y, h⟩
  have hcl : Half W ⊆ closure H := fun z hz => H_mem_closure (half_im hz)
  have hc := continuousOn_extendFrom hcl hex
  have heH : ∀ z ∈ H, extendFrom H g₀ z = g₀ z := fun z hz =>
    extendFrom_eq (subset_closure hz) (h0d.continuousOn z hz)
  have heW : ∀ x ∈ W, ∃ y : ℝ, extendFrom H g₀ (x : ℂ) = y ∧ Vis e s y ∧ Psi e s y = F x := by
    intro x hx
    obtain ⟨y, h1, h2, h3⟩ := hlim x hx
    exact ⟨y, extendFrom_eq (hcl (half_of_W hx)) h1, h2, h3⟩
  refine ⟨extendFrom H g₀, h0d.congr heH, fun z hz => by rw [heH z hz]; exact h0m hz, ?_, ?_, hc, ?_⟩
  · rintro z (hz | ⟨x, hx, rfl⟩)
    · rw [heH z hz, h0v z hz]
    · obtain ⟨y, h1, -, h3⟩ := heW x hx
      simp only [h1, h3]
  · rintro z (hz | ⟨x, hx, rfl⟩)
    · rw [heH z hz]; exact vis_of_pos hg s (h0m hz)
    · obtain ⟨y, h1, h2, -⟩ := heW x hx
      simp only [h1]; exact h2
  · intro x hx
    obtain ⟨y, h1, -, -⟩ := heW x hx
    rw [h1]; simp

end IGBlueprint.Lib.N29_7Fin
