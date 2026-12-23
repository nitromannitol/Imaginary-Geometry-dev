import IGBlueprint.Lib.N28_2FinCastB
import IGBlueprint.Lib.N28_2FinFam

/-!
# Node 28.2: the joint situation exists, and a followed visit has a helper in the frozen sense

* `exists_cast`: over any space which carries the conical ray, an ordinary family over the
  zero-boundary field of `V` can be put with the same field in `O`.
* `helperAt_of_followed`: from `Followed` to the frozen `helperAt`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N28_2Fin

open IGBlueprint N25_6Fin

/-- The standard space of a proper field with a sequence of rays. -/
abbrev Std (V : Window) : Type := Fld V × (ℕ → RayStd)

def raysOf {V : Window} (e : Std V) : ℕ → Ray := fun i => decR (e.2 i)

theorem measurable_raysOf {V : Window} : Measurable (raysOf (V := V)) :=
  measurable_pi_iff.2 fun i =>
    measurable_decR.comp ((measurable_pi_apply i).comp measurable_snd)

/-- The canonical joint law seen from a larger space. -/
theorem compProd_comap_map {W Ω S A : Type} [MeasurableSpace W] [MeasurableSpace Ω]
    [MeasurableSpace S] [MeasurableSpace A] {J₀ : Measure W} [IsProbabilityMeasure J₀]
    {P : Measure Ω} {X : W → Ω} (hX : Measurable X) (hJ : J₀.map X = P) (κ : Kernel A S)
    [IsMarkovKernel κ] {F : Ω → A} (hF : Measurable F) {F' : W → A} (hF' : Measurable F')
    (he : (fun w => F (X w)) =ᵐ[J₀] F') :
    (J₀ ⊗ₘ κ.comap F' hF').map (fun e => (X e.1, e.2)) = P ⊗ₘ κ.comap F hF := by
  have : IsProbabilityMeasure P := hJ ▸ inferInstance
  have hm : Measurable fun e : W × S => (X e.1, e.2) :=
    (hX.comp measurable_fst).prodMk measurable_snd
  refine Measure.ext fun A hA => ?_
  rw [Measure.map_apply hm hA, Measure.compProd_apply (hm hA), Measure.compProd_apply hA, ← hJ,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hA) hX]
  refine lintegral_congr_ae ?_
  filter_upwards [he] with w hw
  rw [Kernel.comap_apply, Kernel.comap_apply, ← hw]
  rfl

/-- **The joint situation exists.** The last clause returns from the larger space. -/
theorem exists_cast (h22 : Frozen22_1) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {b : Background} {p : Seed} {θ : ℝ} {h : Ω → Fld b.U} {γ : Ω → Ray}
    {O V : Window} {l : Sheet} (hk : p.q < 4) (hs : OnSheet P p.q b p θ h γ O l) (hlV : l.over V)
    (hV : Greenian V) (hVt : V ≠ ⊤) (hVc : IsConnected (points V)) (hVU : V ≤ b.U)
    (hOne : (points O).Nonempty) (hOV : insideCompactly O V) {z : ℕ → ℂ}
    (hz : ∀ i, z i ∈ points V) (φ : ℝ) {W : Type} [MeasurableSpace W] {J₀ : Measure W}
    [IsProbabilityMeasure J₀] {X : W → Ω} (hX : Measurable X) (hJ₀ : J₀.map X = P) :
    ∃ (Λ : Measure (Std V)) (J : Measure (W × Std V)),
      Cast J P Λ (fun e => X e.1) Prod.snd p.q b p θ h γ O l V z φ Prod.fst raysOf ∧
      J.map Prod.fst = J₀ ∧
      (∀ q : W × Std V → Prop, (∀ᵐ e ∂J, q e) → ∀ᵐ x ∂J₀, ∃ y, q (x, y)) ∧
      ∀ i, Λ.map (fun e => (raysOf e i, moveField (around V (z i)) (z i) (φ * chi p.q) e.1)) =
        maximal (.flow p.q 0 0) (around V (z i)) (fun _ => φ * chi p.q) := by
  have hO : O ≤ V := fun w hw => hOV.2 (subset_closure hw)
  obtain ⟨Λ, hΛ, hkey⟩ := exists_family h22 ⟨hs.1.1, hk⟩ hV hVt hVc z hz φ
  have hPΛ : IsProbabilityMeasure Λ := hΛ.2.2.1
  have hlawF : Λ.map Prod.fst = gffLaw V 0 := hΛ.2.2.2.1.2.trans (ite_eq_right hVt)
  have hR : Measurable fun e : Std V => restrictField O e.1 :=
    (N25_2.measurable_restrictField hO).comp measurable_fst
  have hOU : O ≤ b.U := hO.trans hVU
  have hF : AEMeasurable (fun x => l.field O p (h x)) P :=
    ((N25_2.measurable_add_fld _).comp
      (N25_2.measurable_restrictField hOU)).comp_aemeasurable hs.2.2.2.1.1
  have hF' : AEMeasurable (fun w => l.field O p (h (X w))) J₀ := by
    subst hJ₀; exact hF.comp_measurable hX
  have hac : J₀.map (fun w => l.field O p (h (X w))) ≪ Λ.map fun e : Std V => restrictField O e.1 := by
    have e1 : J₀.map (fun w => l.field O p (h (X w))) = P.map fun x => l.field O p (h x) := by
      subst hJ₀; rw [AEMeasurable.map_map_of_aemeasurable hF hX.aemeasurable]; rfl
    have e2 : Λ.map (fun e : Std V => restrictField O e.1) =
        (gffLaw V 0).map (restrictField O) := by
      rw [← hlawF, Measure.map_map (N25_2.measurable_restrictField hO) measurable_fst]; rfl
    rw [e1, e2]
    exact field_ac hs.1 hs.2.2.1 hs.2.2.2.1 hV hVU hOne hOV.1 hOV.2 hlV
  have : Nonempty (Std V) := inferInstance
  obtain ⟨J, hJ, j1, j2, j3, j4, κ, hκ, F', hF1, k1, k2, k3⟩ := exists_conditional_sample J₀ Λ hF' hR hac
  refine ⟨Λ, J, ⟨hJ, hX.comp measurable_fst, measurable_snd, ?_, j2, hs, hΛ, measurable_fst,
    measurable_raysOf, j3, hO, ?_, κ, hκ, hF.mk _, hF.measurable_mk, k1, hF.ae_eq_mk, ?_⟩, j1, j4,
    fun i => ?_⟩
  · have : J.map (fun e => X e.1) = (J.map Prod.fst).map X := by
      rw [Measure.map_map hX measurable_fst]; rfl
    rw [this, j1, hJ₀]
  · have e1 : J₀.map (fun w => l.field O p (h (X w))) = P.map fun x => l.field O p (h x) := by
      subst hJ₀; rw [AEMeasurable.map_map_of_aemeasurable hF hX.aemeasurable]; rfl
    rw [← e1]; exact hac
  · have h1 : (fun w => hF.mk _ (X w)) =ᵐ[J₀] F' := by
      have h2 : ∀ᵐ x ∂J₀.map X, l.field O p (h x) = hF.mk _ x := by rw [hJ₀]; exact hF.ae_eq_mk
      filter_upwards [ae_of_ae_map hX.aemeasurable h2, k2] with w h3 h4
      exact h3.symm.trans h4
    rw [k3]
    exact compProd_comap_map hX hJ₀ κ hF.measurable_mk hF1 h1
  · have h1 := hkey i
    have e : (fun w => (0 : ℂ → ℝ) (w + z i) + φ * (Seed.flow p.q 0 0).σ) =
        fun _ => φ * chi p.q := by
      funext w; show (0 : ℝ) + φ * chi p.q = _; ring
    rw [e] at h1
    exact h1

/-- The seed lies in the closed past. -/
theorem Fine.seed_mem {U : Window} {z : ℂ} {γ : Ray} {p : Seed} {θ : ℝ} {j : ℤ}
    (h : Fine (around U z) γ) {t : ℝ} (ht : t ∈ Alive (around U z) γ) :
    z ∈ (Passage.fromRay U z γ p θ j).earlier t := by
  obtain ⟨n, hn⟩ := ht
  have hsub : Iic t ⊆ Alive (around U z) γ := low_alive ⟨n, hn⟩
  have h1 : Tendsto (fun s => (γ n).η s + z) atBot (𝓝 z) := by
    simpa using (h.walks.geo n).1.add_const z
  refine mem_closure_of_tendsto h1 ?_
  filter_upwards [Iic_mem_atBot t] with s hs
  refine ⟨s, ⟨hsub hs, hs⟩, ?_⟩
  rw [h.pos_eq (hsub hs), (h.walks.read (hs.trans hn)).2]

/-- Fresh visits are different points. -/
theorem injOn_fresh {a : Passage} {u v : ℝ} (h : a.freshInterval u v) : InjOn a.pos (Icc u v) := by
  have key : ∀ x ∈ Icc u v, ∀ y ∈ Icc u v, x < y → a.pos x ≠ a.pos y := by
    intro x hx y hy hxy he
    have h1 := (h.2.2 y hy).2.2 (Ioi x) (Ioi_mem_nhds hxy)
    refine h1 (subset_closure ⟨x, ⟨⟨h.2.1 hx, hxy.le⟩, fun h0 => lt_irrefl x h0⟩, he⟩)
  intro x hx y hy he
  rcases lt_trichotomy x y with h1 | h1 | h1
  · exact absurd he (key x hx y hy h1)
  · exact h1
  · exact absurd he.symm (key y hy x hx h1)

theorem agreesOn_of_track {a c : Passage} {k r t : ℝ} {τ : ℝ → ℝ} (pa : IsPath a) (pc : IsPath c)
    (hrt : r < t) (hI : Icc r t ⊆ a.I) (T : Track a c k r t τ) (hf : c.freshInterval (τ r) (τ t)) :
    a.agreesOn c k r t (τ r) (τ t) := by
  have hr : r ∈ Icc r t := ⟨le_rfl, hrt.le⟩
  have ht : t ∈ Icc r t := ⟨hrt.le, le_rfl⟩
  refine T.agreesOn hrt (pa.contIcc (hI hr) (hI ht)) (pc.contIcc (hf.2.1 ⟨le_rfl, hf.1.le⟩)
    (hf.2.1 ⟨hf.1.le, le_rfl⟩)) fun x hx y hy he => ?_
  have h1 := injOn_fresh hf (T.maps hx) (T.maps hy) (by rw [T.pos x hx, T.pos y hy, he])
  exact T.mono.injOn hx hy h1

end IGBlueprint.Lib.N28_2Fin
