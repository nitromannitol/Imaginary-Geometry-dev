import IGBlueprint.Lib.N72_8FinRraLed
import IGBlueprint.Lib.N72_4FinMaf
import IGBlueprint.Lib.N72_4FinCtc

/-!
# Node 72.8, `WallRide`: a path led by a strand, up to a constant of the field

`Lez C k g x s`: as `Rra.Led`, but for a path `x` and with an unknown constant. `lez_of_rail`: from a gate line without angle. `Lez.pull`: a path whose image by a conformal
map is led by a strand is led by it. `rides_of_lez`: then a curve rides, with some angle.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Wlr

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_8Fin (Sample)
open IGBlueprint.Lib.N28_4Fin (Germ Germ.trans)
open IGBlueprint.Lib.N52_1Fin (Rail)
open Goi (Rides)
open Rra

variable {k : ℝ} {C : Set Sample}

/-- **Near its time `s` the path `x` runs along the image of one good strand**, for the field `g` up to a constant. -/
def Lez (C : Set Sample) (k : ℝ) {O : Window} (g : Fld O) (x : ℝ → ℂ) (s : ℝ) : Prop :=
  ∃ (c : ℝ) (v : Word) (X : Stage) (h : HField) (φ : ℂ → ℂ) (α : ℂ → ℝ) (s₀ : ℝ≥0) (ρ : ℝ), Strand C k v X h ∧ 0 < s₀ ∧ (s₀ : ℝ≥0∞) < X.life ∧ 0 < ρ ∧
    ball (X.η s₀) ρ ⊆ H ∧ DifferentiableOn ℂ φ (ball (X.η s₀) ρ) ∧ InjOn φ (ball (X.η s₀) ρ) ∧ MapsTo φ (ball (X.η s₀) ρ) (points O) ∧
    Lift (ball (X.η s₀) ρ) φ α ∧
    restrictField (win (ball (X.η s₀) ρ)) h = shift (coordField (win (ball (X.η s₀) ρ)) φ α (chi k) g) c ∧
    Germ x (fun r : ℝ => φ (X.η r.toNNReal)) s s₀

theorem lez_of_led {O : Window} {g : Fld O} {a : Passage} {s : ℝ} (h : Led C k g a s) : Lez C k g a.pos s := by
  obtain ⟨v, X, h, φ, α, s₀, ρ, H⟩ := h
  exact ⟨_, v, X, h, φ, α, s₀, ρ, H⟩

/-- **A path which goes through a gate chart along a good first line is led by its strand.** -/
theorem lez_of_rail {O : Window} {h : Fld O} {g : GatePair} {H' : HField} {G : GateChart} {a : Passage} {τ : ℝ → ℝ} {s₀ s₁ s : ℝ}
    (hL : H' ∈ LineGood C k g) (hG : G.good O) (hf : coordField G.cap G.map G.arg (chi k) h = restrictField G.cap H')
    (R : Rail G a (g.first k H') τ s₀ s₁) (hs : s ∈ Ioo s₀ s₁) : Lez C k h a.pos s := by
  let a' : Passage := ⟨univ, a.pos, fun u w => (g.first k H').arg (τ u) (τ w) + G.turn ((g.first k H').pos (τ u)) ((g.first k H').pos (τ w)) + (0 : ℤ) * fullTurn,
    (g.first k H').offset⟩
  have L : N27_5Fin.Lead k G a' (g.first k H') τ s₀ s₁ 0 :=
    ⟨R.lt, fun _ _ => mem_univ _, R.cont, R.mono, R.zero, R.gate, R.cap, R.pos, fun _ _ => Eventually.of_forall fun _ _ _ _ => rfl, by
      show (g.first k H').offset + ((0 : ℤ) : ℝ) * _ = _
      simp⟩
  exact lez_of_led (a := a') (led_of_lead hL hG hf L hs)

theorem Lez.congr {O : Window} {g : Fld O} {x y : ℝ → ℂ} {s : ℝ} (h : Lez C k g x s) (e : x = y) : Lez C k g y s := e ▸ h

/-- **A path whose image under a conformal map is led by a strand is led by it.** -/
theorem Lez.pull {O V : Window} {G : Fld O} {g : Fld V} {F : ℂ → ℂ} {β : ℂ → ℝ} {c₂ : ℝ} {x y : ℝ → ℂ} {ω : ℝ → ℝ} {t : ℝ} (hx : Lez C k G x (ω t))
    (f1 : DifferentiableOn ℂ F (points V)) (f2 : InjOn F (points V)) (f3 : MapsTo F (points V) (points O)) (hβ : Lift (points V) F β)
    (hg : g = shift (coordField V F β (chi k) G) c₂) {δ : ℝ} (hδ : 0 < δ) (w1 : ContinuousOn ω (Icc (t - δ) (t + δ))) (w2 : StrictMonoOn ω (Icc (t - δ) (t + δ)))
    (w3 : ∀ u ∈ Icc (t - δ) (t + δ), y u ∈ points V ∧ F (y u) = x (ω u)) : Lez C k g y t := by
  obtain ⟨c, v, X, h, φ, α, s₀, ρ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, ε, hε, σ, e1, e2, e3, e4⟩ := hx
  have ht : t ∈ Icc (t - δ) (t + δ) := ⟨by linarith, by linarith⟩
  have hD : IsOpen (F '' points V) := SmallGammaGeodesics.CC.isOpen_image_conf V.isOpen f1 f2
  set ι := Function.invFunOn F (points V) with hι
  have hiv : ∀ w ∈ F '' points V, ι w ∈ points V ∧ F (ι w) = w := fun w hw => ⟨Function.invFunOn_mem hw, Function.invFunOn_eq hw⟩
  have hιd : DifferentiableOn ℂ ι (F '' points V) := N11_1FinGeo.inv_diff V.isOpen f1 f2
  have hιi : InjOn ι (F '' points V) := fun w hw w' hw' e => by rw [← (hiv w hw).2, ← (hiv w' hw').2, e]
  have hyt := w3 t ht
  set z₀ := X.η s₀ with hz₀
  have hp0 : φ z₀ = F (y t) := by
    have h := e4 (ω t) ⟨by linarith, by linarith⟩
    rw [e1, Real.toNNReal_coe] at h
    rw [h, hyt.2]
  -- the smaller disc
  have c1 : ContinuousAt φ z₀ := (h6.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self h4))).continuousAt
  obtain ⟨ρ₁, hρ₁, k1⟩ := Metric.eventually_nhds_iff_ball.1 (c1.eventually (hD.mem_nhds (by rw [hp0]; exact ⟨_, hyt.1, rfl⟩)))
  set ρ' := min ρ ρ₁ with hρ'
  have hρ0 : 0 < ρ' := lt_min h4 hρ₁
  have hsub : ball z₀ ρ' ⊆ ball z₀ ρ := ball_subset_ball (min_le_left _ _)
  have m1 : MapsTo φ (ball z₀ ρ') (F '' points V) := fun z hz => k1 z (ball_subset_ball (min_le_right _ _) hz)
  have d1 : DifferentiableOn ℂ (ι ∘ φ) (ball z₀ ρ') := hιd.comp (h6.mono hsub) m1
  have i1 : InjOn (ι ∘ φ) (ball z₀ ρ') := hιi.comp (h7.mono hsub) m1
  have m2 : MapsTo (ι ∘ φ) (ball z₀ ρ') (points V) := fun z hz => (hiv _ (m1 hz)).1
  have l1 : Lift (ball z₀ ρ') (ι ∘ φ) fun z => α z - β (ι (φ z)) := by
    refine ⟨(h9.1.mono hsub).sub (hβ.1.comp d1.continuousOn m2), fun z hz => ?_⟩
    have a1 : HasDerivAt (ι ∘ φ) (deriv (ι ∘ φ) z) z := (d1.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have a2 : HasDerivAt F (deriv F (ι (φ z))) ((ι ∘ φ) z) := (f1.differentiableAt (V.isOpen.mem_nhds (m2 hz))).hasDerivAt
    have a3 : φ =ᶠ[𝓝 z] F ∘ (ι ∘ φ) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw using (hiv _ (m1 hw)).2.symm
    have a4 : deriv φ z = deriv F (ι (φ z)) * deriv (ι ∘ φ) z := by rw [a3.deriv_eq]; exact (a2.comp z a1).deriv
    exact N72_4Fin.arg_div (a4 ▸ h9.2 z (hsub hz)) (hβ.2 _ (m2 hz))
  refine ⟨c - c₂, v, X, h, ι ∘ φ, fun z => α z - β (ι (φ z)), s₀, ρ', h1, h2, h3, hρ0, hsub.trans h5, d1, i1, m2, l1, ?_, ?_⟩
  · -- the field
    have hle : win (ball z₀ ρ') ≤ win (ball z₀ ρ) := by
      show points (win (ball z₀ ρ')) ⊆ points (win (ball z₀ ρ)); rw [points_disc, points_disc]; exact hsub
    have hup : win (ball z₀ ρ) ≤ hWin := by
      show points (win (ball z₀ ρ)) ⊆ points hWin; rw [points_disc]; exact h5
    have hcF : ContinuousOn (fun z => -chi k * β z) (points V) := continuousOn_const.mul hβ.1
    have hca : ContinuousOn (fun z => -chi k * (α z - β (ι (φ z)))) (points (win (ball z₀ ρ'))) := by rw [points_disc]; exact continuousOn_const.mul l1.1
    rw [← N21_2.restrictField_trans hle hup h, h10, N29_12Fin.restrict_shift hle]
    unfold coordField at hg ⊢
    rw [N21_2.restrictField_pullAdd hle (by rw [points_disc]; exact h6) (by rw [points_disc]; exact h7) (by rw [points_disc]; exact h8)
      (by rw [points_disc]; exact continuousOn_const.mul h9.1), hg,
      N21_2.pullAdd_shift_window (by rw [points_disc]; exact d1) (by rw [points_disc]; exact i1) (by rw [points_disc]; exact m2) hca,
      N4_6FieldCompose.pullAdd_comp f1 f2 f3 hcF (by rw [points_disc]; exact d1) (by rw [points_disc]; exact i1) (by rw [points_disc]; exact m2) hca,
      N21_2Fin.shift_shift]
    refine congrArg₂ shift (N21_2Fin.pullAdd_congr_window _ (fun z hz => ?_) fun z hz => ?_) (by ring)
    · rw [points_disc] at hz; exact (hiv _ (m1 hz)).2.symm
    · show -chi k * α z = -chi k * β (ι (φ z)) + -chi k * (α z - β (ι (φ z)))
      ring
  · -- the clock
    have hωc : ContinuousAt ω t := w1.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
    obtain ⟨δ₁, hδ₁, k2⟩ := Metric.eventually_nhds_iff_ball.1 (hωc.eventually (Icc_mem_nhds (show ω t - ε < ω t by linarith) (show ω t < ω t + ε by linarith)))
    set δ' := min δ (δ₁ / 2) with hδ'
    have hδ0 : 0 < δ' := lt_min hδ (half_pos hδ₁)
    have hI : Icc (t - δ') (t + δ') ⊆ Icc (t - δ) (t + δ) := Icc_subset_Icc (by linarith [min_le_left δ (δ₁ / 2)]) (by linarith [min_le_left δ (δ₁ / 2)])
    have k3 : MapsTo ω (Icc (t - δ') (t + δ')) (Icc (ω t - ε) (ω t + ε)) := fun u hu =>
      k2 u (by rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hu.1, min_le_right δ (δ₁ / 2)], by linarith [hu.2, min_le_right δ (δ₁ / 2)]⟩)
    refine ⟨δ', hδ0, σ ∘ ω, e1, e2.comp (w1.mono hI) k3, fun u hu u' hu' huu => e3 (k3 hu) (k3 hu') (w2 (hI hu) (hI hu') huu), fun u hu => ?_⟩
    have h := e4 (ω u) (k3 hu)
    obtain ⟨a1, a2⟩ := w3 u (hI hu)
    show ι (φ (X.η (σ (ω u)).toNNReal)) = y u
    rw [h, ← a2]
    exact f2.leftInvOn_invFunOn a1

/-- **A curve led by a strand over the half-plane rides**, with some angle. -/
theorem rides_of_lez (hk : chi k ≠ 0) {W : Window} (hW : points W ⊆ H) {g : Fld W} {A : Curve} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (h : Lez C k g (fun r => value (A.run r)) t) : ∃ θ, Rides C k θ g A t := by
  obtain ⟨c, v, X, h', φ, α, s₀, ρ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  obtain ⟨ε₁, hε₁, σ, e1, e2, e3, e4⟩ := N29_11Fin.Germ.symm h11
  have hs₀ : (s₀ : ℝ).toNNReal = s₀ := Real.toNNReal_coe
  have hηc : Continuous fun s : ℝ => X.η s.toNNReal := h1.reg.cont.comp continuous_real_toNNReal
  have k1 : ∀ᶠ r : ℝ in 𝓝 (s₀ : ℝ), 0 < r ∧ ENNReal.ofReal r < X.life ∧ X.η r.toNNReal ∈ ball (X.η s₀) ρ ∧ σ r ∈ Ioo (0 : ℝ) 1 := by
    refine (lt_mem_nhds (NNReal.coe_pos.2 h2)).and (((ENNReal.continuous_ofReal.tendsto (s₀ : ℝ)).eventually (Iio_mem_nhds ?_)).and
      ((hηc.continuousAt.eventually ?_).and ((e2.continuousAt (Icc_mem_nhds (by linarith) (by linarith))).eventually ?_)))
    · rw [ENNReal.ofReal_coe_nnreal]; exact h3
    · show ∀ᶠ y in 𝓝 (X.η (s₀ : ℝ).toNNReal), y ∈ ball (X.η s₀) ρ
      rw [hs₀]; exact ball_mem_nhds _ h4
    · rw [e1]; exact Ioo_mem_nhds ht.1 ht.2
  obtain ⟨δ, hδ, k2⟩ := Metric.eventually_nhds_iff_ball.1 k1
  set ε := min ε₁ (δ / 2) with hε
  have hε0 : 0 < ε := lt_min hε₁ (half_pos hδ)
  have hI : Icc ((s₀ : ℝ) - ε) (s₀ + ε) ⊆ Icc ((s₀ : ℝ) - ε₁) (s₀ + ε₁) :=
    Icc_subset_Icc (by linarith [min_le_left ε₁ (δ / 2)]) (by linarith [min_le_left ε₁ (δ / 2)])
  have k3 : ∀ r ∈ Icc ((s₀ : ℝ) - ε) (s₀ + ε), 0 < r ∧ ENNReal.ofReal r < X.life ∧ X.η r.toNNReal ∈ ball (X.η s₀) ρ ∧ σ r ∈ Ioo (0 : ℝ) 1 := fun r hr =>
    k2 r (by rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hr.1, min_le_right ε₁ (δ / 2)], by linarith [hr.2, min_le_right ε₁ (δ / 2)]⟩)
  refine ⟨c / chi k, v, X, h', φ, α, s₀, ρ, ε, σ,
    { ready := h1.ready, reg := h1.reg, rad := h4, eps := hε0, low := by linarith [(k3 _ ⟨le_rfl, by linarith⟩).1], high := (k3 _ ⟨by linarith, le_rfl⟩).2.1
      good := ?_
      up := by rw [hs₀]; exact h5
      diff := by rw [hs₀]; exact h6
      inj := by rw [hs₀]; exact h7
      maps := by rw [hs₀]; exact h8
      lift := by rw [hs₀]; exact h9
      fld := by rw [hs₀, h10, div_mul_cancel₀ _ hk]
      cont := e2.mono hI
      mono := e3.mono hI
      mem := fun r hr => (k3 r hr).2.2.2
      at_ := e1
      run := fun r hr => ⟨by rw [hs₀]; exact (k3 r hr).2.2.1, eq_pt_of_value (hW (h8 (k3 r hr).2.2.1)) (e4 r (hI hr))⟩ }⟩
  filter_upwards [h1.ae] with r hr hr'
  obtain ⟨a1, a2, -, -⟩ := k3 r (Ioo_subset_Icc_self hr')
  exact hr (Real.toNNReal_pos.2 a1) a2

end IGBlueprint.Lib.N72_8Fin.Wlr
