import IGBlueprint.Lib.N77_2FinHalf

/-!
# Node 77.2: the chart of the exterior at a later time in the half-plane

`Slot.big` composes the chart at `s₀` with the inverse of the mapping-out function of the filling at a later time `t`. It is a
uniformization of the exterior at time `t` which extends to the closed disc (`Slot.big_extended`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function
open scoped Real

namespace IGBlueprint.Lib.N77_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N33_1Fin
open InteractingSLE (fillH)
open InteractingSLE.YuanCharacterisation (IsBdryExt)

theorem im_I : Complex.I ∈ QuantumZipper.H := by show 0 < Complex.I.im; simp

theorem hp_I {z : ℂ} : hp Complex.I 1 z = dh Complex.I z := by rw [hp, inv_one, one_mul]

/-- Continuity on the sphere from continuity on the closed disc. -/
theorem continuousOn_closure_disc {G : SphereMap} (hG : ContinuousOn (fun z => G (pt z)) (closedBall 0 1)) :
    ContinuousOn G (closure disc) := by
  rw [closure_disc_eq]
  rintro _ ⟨z, hz, rfl⟩
  have e : map pt (𝓝[closedBall 0 1] z) = 𝓝[pt '' closedBall 0 1] (pt z) :=
    OnePoint.isOpenEmbedding_coe.isEmbedding.map_nhdsWithin_eq _ _
  show Tendsto G (𝓝[pt '' closedBall 0 1] (pt z)) _
  rw [← e]
  exact tendsto_map'_iff.2 (hG z hz)

namespace Slot

variable {γ : ℝ → ℂ} {s₀ S₁ : ℝ} {F : SphereMap} {J : Sph → ℂ} {β : ℝ → ℂ} {ζ q u : ℂ} {Z : Set ℂ}

/-- The chart at the later time. -/
def big (F : SphereMap) (u ζ q : ℂ) (E : ℂ → ℂ) : SphereMap := fun x =>
  if value x = 1 then pt q else F (pt (ph u ζ (E (dh Complex.I (value x)))))

theorem big_one (F : SphereMap) (u ζ q : ℂ) (E : ℂ → ℂ) : big F u ζ q E (pt 1) = pt q := ite_eq_left rfl

theorem big_ne (F : SphereMap) (u ζ q : ℂ) (E : ℂ → ℂ) {z : ℂ} (hz : z ≠ 1) :
    big F u ζ q E (pt z) = F (pt (ph u ζ (E (dh Complex.I z)))) := ite_eq_right hz

theorem dhI_bar {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) : dh Complex.I z ∈ QuantumZipper.Hbar := by
  rw [← hp_I]; exact hp_bar im_I norm_one hz

theorem dhI_H {z : ℂ} (hz : z ∈ D) : dh Complex.I z ∈ QuantumZipper.H := dh_mem im_I hz

theorem dhI_cont : ContinuousOn (dh Complex.I) {1}ᶜ := by
  have := hp_cont (u := Complex.I) (ζ := 1) norm_one
  refine this.congr fun z _ => hp_I.symm

theorem D_ne {z : ℂ} (hz : z ∈ D) : z ≠ 1 := fun e => one_sub_ne hz (by rw [e, sub_self])

variable {A : Set ℂ} {g E : ℂ → ℂ}

theorem ext_bar (hE : IsBdryExt A g E) {w : ℂ} (hw : w ∈ QuantumZipper.Hbar) : E w ∈ QuantumZipper.Hbar := by
  rcases (show (0 : ℝ) ≤ w.im from hw).lt_or_eq with h1 | h1
  · exact QuantumZipper.H_subset_Hbar (hE.mem w h1).1.1
  · have e : w = ((w.re : ℝ) : ℂ) := Complex.ext rfl (by simp [← h1])
    have h2 := frontier_subset_closure (hE.frontier_mem w.re)
    rw [← e] at h2
    have h3 : closure (QuantumZipper.H \ A) ⊆ QuantumZipper.Hbar :=
      closure_minimal (sdiff_subset.trans QuantumZipper.H_subset_Hbar)
        (isClosed_le continuous_const Complex.continuous_im)
    exact h3 h2

theorem ext_left (hE : IsBdryExt A g E) {w : ℂ} (hw : w ∈ QuantumZipper.H \ A) :
    g w ∈ QuantumZipper.H ∧ E (g w) = w := by
  have h1 := hE.isMapOut.1.2.mapsTo hw
  have h2 := hE.mem _ h1
  exact ⟨h1, hE.isMapOut.1.2.injOn h2.1 hw h2.2⟩

variable (h : Slot γ s₀ S₁ F J β ζ q u Z)
include h

theorem big_cont (hE : IsBdryExt A g E) : ContinuousOn (fun z => big F u ζ q E (pt z)) (closedBall 0 1) := by
  have hc : ContinuousOn (fun z => F (pt (ph u ζ (E (dh Complex.I z))))) (closedBall 0 1 \ {1}) :=
    h.F_cont.comp (hE.continuousOn.comp (dhI_cont.mono fun z hz => hz.2) fun z hz => dhI_bar hz.1)
      fun z hz => ext_bar hE (dhI_bar hz.1)
  intro z hz
  by_cases h1 : z = 1
  · subst h1
    show Tendsto _ _ (𝓝 (big F u ζ q E (pt 1)))
    rw [big_one, show closedBall (0 : ℂ) 1 = insert 1 (closedBall (0 : ℂ) 1 \ {1}) by
      rw [insert_sdiff_singleton, insert_eq_of_mem hz], nhdsWithin_insert, tendsto_sup]
    refine ⟨by rw [tendsto_pure_left]; intro s hs; rw [big_one]; exact mem_of_mem_nhds hs, ?_⟩
    have a1 : Tendsto (dh Complex.I) (𝓝[closedBall (0 : ℂ) 1 \ {1}] 1) (Bornology.cobounded ℂ) := by
      have b1 : Tendsto (fun z : ℂ => Complex.I - z * star Complex.I) (𝓝[closedBall (0 : ℂ) 1 \ {1}] 1)
          (𝓝 (Complex.I - 1 * star Complex.I)) :=
        ((by fun_prop : Continuous fun z : ℂ => Complex.I - z * star Complex.I).tendsto 1).mono_left nhdsWithin_le_nhds
      have b2 : Tendsto (fun z : ℂ => (1 - z)⁻¹) (𝓝[closedBall (0 : ℂ) 1 \ {1}] 1) (Bornology.cobounded ℂ) := by
        refine Filter.tendsto_inv₀_nhdsNE_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
        · have := ((by fun_prop : Continuous fun z : ℂ => 1 - z).tendsto 1).mono_left
            (nhdsWithin_le_nhds (s := closedBall (0 : ℂ) 1 \ {1}))
          rwa [sub_self] at this
        · filter_upwards [self_mem_nhdsWithin] with w hw e
          exact hw.2 (by have : (1 : ℂ) - w = 0 := e; show w = 1; linear_combination -this)
      have b3 : Complex.I - 1 * star Complex.I ≠ 0 := by rw [one_mul]; exact sub_star_ne im_I
      rw [← tendsto_norm_atTop_iff_cobounded] at b2 ⊢
      refine (Tendsto.pos_mul_atTop (norm_pos_iff.2 b3) b1.norm b2).congr fun w => ?_
      rw [← norm_mul, dh, div_eq_mul_inv]
    have a2 : Tendsto (fun z => E (dh Complex.I z)) (𝓝[closedBall (0 : ℂ) 1 \ {1}] 1) (Bornology.cobounded ℂ) := by
      obtain ⟨M, hM⟩ := hE.bdd
      rw [← tendsto_norm_atTop_iff_cobounded] at a1 ⊢
      refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (-M) a1)
      filter_upwards [self_mem_nhdsWithin] with w hw
      have := hM _ (dhI_bar hw.1)
      have h2 := norm_sub_norm_le (dh Complex.I w) (E (dh Complex.I w))
      rw [norm_sub_rev] at h2
      linarith
    have a3 : Tendsto (ph u ζ) (Bornology.cobounded ℂ) (𝓝 ζ) := by
      have b1 : Tendsto (fun w : ℂ => 1 + (star u - u) * (w - star u)⁻¹) (Bornology.cobounded ℂ) (𝓝 (1 + (star u - u) * 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_inv₀_cobounded.comp
          (tendsto_sub_const_cobounded (star u))))
      have b2 := b1.const_mul ζ
      rw [mul_zero, add_zero, mul_one] at b2
      refine b2.congr' ?_
      filter_upwards [Bornology.eventually_ne_cobounded (star u)] with w hw
      have hw' : w - star u ≠ 0 := sub_ne_zero.2 hw
      rw [ph, hd]; field_simp; ring
    have a4 : Tendsto (fun z => ph u ζ (E (dh Complex.I z))) (𝓝[closedBall (0 : ℂ) 1 \ {1}] 1) (𝓝[closedBall 0 1] ζ) :=
      tendsto_nhdsWithin_iff.2 ⟨a3.comp a2, by
        filter_upwards [self_mem_nhdsWithin] with w hw using ph_ball h.um h.ζn (ext_bar hE (dhI_bar hw.1))⟩
    have a5 := (cont_ball h.ext ζ (mem_closedBall_zero_iff.2 h.ζn.le)).tendsto.comp a4
    rw [h.ζF] at a5
    refine a5.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (big_ne F u ζ q E hw.2).symm
  · have h2 := (hc z ⟨hz, h1⟩).congr (fun w hw => big_ne F u ζ q E hw.2) (big_ne F u ζ q E h1)
    refine h2.mono_of_mem_nhdsWithin ?_
    exact inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds h1))

theorem J_off {t : ℝ} (h1 : s₀ ≤ t) (h2 : t ≤ S₁)
    (hA : A = fillH ((fun t => hp u ζ (β t)) '' Icc s₀ t)) {y : Sph} (hy : y ∈ Ex γ t) :
    hp u ζ (J y) ∈ QuantumZipper.H \ A := by
  have h3 := h.J_spec (ex_anti γ h1 hy)
  exact ⟨h3.1, by rw [hA]; exact (h.mem_iff h1 h2 h3.1).1 (by rw [h3.2]; exact hy)⟩

/-- The inverse of the chart at the later time. -/
theorem big_inv {t : ℝ} (h1 : s₀ ≤ t) (h2 : t ≤ S₁)
    (hA : A = fillH ((fun t => hp u ζ (β t)) '' Icc s₀ t)) (hE : IsBdryExt A g E) :
    ∀ y ∈ Ex γ t, hd Complex.I (g (hp u ζ (J y))) ∈ D ∧
      big F u ζ q E (pt (hd Complex.I (g (hp u ζ (J y))))) = y := by
  intro y hy
  have h5 := ext_left hE (h.J_off h1 h2 hA hy)
  have h6 : hd Complex.I (g (hp u ζ (J y))) ∈ D := by
    have := ph_D im_I norm_one h5.1; rwa [ph, one_mul] at this
  refine ⟨h6, ?_⟩
  rw [big_ne F u ζ q E (D_ne h6), dh_hd im_I (den_ne im_I (le_of_lt h5.1)), h5.2,
    (h.J_spec (ex_anti γ h1 hy)).2]

theorem big_inv_cont {t : ℝ} (h1 : s₀ ≤ t) (h2 : t ≤ S₁)
    (hA : A = fillH ((fun t => hp u ζ (β t)) '' Icc s₀ t)) (hE : IsBdryExt A g E) :
    ContinuousOn (fun y => hd Complex.I (g (hp u ζ (J y)))) (Ex γ t) := by
  have c1 : ContinuousOn (hd Complex.I) QuantumZipper.Hbar := by
    refine (ph_cont (ζ := 1) im_I).congr fun w _ => ?_
    rw [ph, one_mul]
  have c2 : ContinuousOn g (QuantumZipper.H \ A) := hE.isMapOut.1.1.continuousOn
  exact c1.comp (c2.comp (h.J_cont.mono (ex_anti γ h1)) fun y hy => h.J_off h1 h2 hA hy)
    fun y hy => QuantumZipper.H_subset_Hbar (ext_left hE (h.J_off h1 h2 hA hy)).1

/-- **The chart at the later time.** -/
theorem big_extended {t : ℝ} (h1 : s₀ ≤ t) (h2 : t ≤ S₁)
    (hA : A = fillH ((fun t => hp u ζ (β t)) '' Icc s₀ t)) (hE : IsBdryExt A g E) :
    Extended (big F u ζ q E) disc (Ex γ t) := by
  have hin : ∀ z ∈ D, E (dh Complex.I z) ∈ QuantumZipper.H \ A := fun z hz => (hE.mem _ (dhI_H hz)).1
  refine ⟨⟨h.ext.1.1, ⟨isOpen_ex h.fut.cont h.fut.zero t, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩,
    continuousOn_closure_disc (h.big_cont hE)⟩
  · exact isConnected_connectedComponentIn_iff.2 (connectedComponentIn_subset _ _ (pole_mem_ex γ t))
  · rintro _ ⟨z, hz, rfl⟩
    rw [big_ne F u ζ q E (D_ne hz)]
    exact (h.mem_iff h1 h2 (hin z hz).1).2 (hA ▸ (hin z hz).2)
  · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ e
    rw [big_ne F u ζ q E (D_ne hz), big_ne F u ζ q E (D_ne hw)] at e
    have h3 := h.F_inj (hin z hz).1 (hin w hw).1 e
    rw [injOn_dh im_I hz hw (hE.injOn (dhI_H hz) (dhI_H hw) h3)]
  · intro y hy
    have h3 := h.big_inv h1 h2 hA hE y hy
    exact ⟨_, ⟨_, h3.1, rfl⟩, h3.2⟩
  · exact (continuousOn_closure_disc (h.big_cont hE)).mono subset_closure
  · rintro z ⟨z', hz', e⟩ hp'
    obtain rfl : z' = z := OnePoint.coe_injective e
    rw [big_ne F u ζ q E (D_ne hz')] at hp'
    have hEz := hin z' hz'
    have d1 : DifferentiableAt ℂ (dh Complex.I) z' := (hasDerivAt_dh (one_sub_ne hz')).differentiableAt
    have d2 : DifferentiableAt ℂ E (dh Complex.I z') :=
      hE.differentiableOn.differentiableAt (QuantumZipper.isOpen_H.mem_nhds (dhI_H hz'))
    have d3 : DifferentiableAt ℂ (ph u ζ) (E (dh Complex.I z')) := by
      have : DifferentiableAt ℂ (fun w : ℂ => (w - u) / (w - star u)) (E (dh Complex.I z')) :=
        DifferentiableAt.fun_div (by fun_prop) (by fun_prop) (den_ne h.um (le_of_lt hEz.1))
      exact this.const_mul ζ
    have d4 := h.ext.1.2.2.2.2 _ ⟨_, ph_D h.um h.ζn hEz.1, rfl⟩ hp'
    have d5 : DifferentiableAt ℂ (localCoord F ∘ ph u ζ ∘ E ∘ dh Complex.I) z' :=
      d4.comp z' (d3.comp z' (d2.comp z' d1))
    refine d5.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_ball : IsOpen (ball (0 : ℂ) 1)).mem_nhds hz'] with w hw
    show value (big F u ζ q E (pt w)) = _
    rw [big_ne F u ζ q E (D_ne hw)]; rfl

end Slot

end IGBlueprint.Lib.N77_2Fin
