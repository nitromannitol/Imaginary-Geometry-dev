import IGBlueprint.Lib.N27_3FinEsc
import IGBlueprint.Lib.N27_3FinSeed

/-!
# Node 27.3: the place of one arc in a gate chart

`Place`: two rational regions at the tip of a stopped ray and a compact set `L` in the closed half-plane, for a
chart `Φ` which is flat at `x` over the tip. The first region contains the arc and is covered by the image of
`L`, the regions are ready for the reader, and almost every sample of a gate with a free root at `x` tells the
code of its line. `exists_place`: such places exist, as small as one likes at the real line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_3Fin

open IGBlueprint IGBlueprint.Lib.N24_3Fin
open IGBlueprint.Lib.N27_1Fin (phys kcap inest closure_kcap Clear)

/-- The chart `Φ` with the argument `a` of its derivative. -/
def chartOf (Φ : ℂ → ℂ) (a : ℂ → ℝ) : GateChart := ⟨hWin, Φ, fun _ _ => 0, a⟩

/-- The place of the arc `A` of the ray `e` after the time `τ` in the chart `Φ`. -/
structure Place (k : ℝ) (U V : Window) (e : PlaneRay) (τ : ℝ) (z : ℂ) (Φ : ℂ → ℂ) (a : ℂ → ℝ) (x θ : ℝ) (m : ℤ)
    (A : Set ℂ) (ε : ℝ) (F₁ F₂ : Rat3) (L : Set ℂ) : Prop where
  arc : A ⊆ points (Bq F₁)
  into : points (Bq F₂) ⊆ points (around U z)
  ready : Ready V (Seed.flow k 0 0).ρ (points (Bq F₁)) (points (Bq F₂)) e τ
  comp : IsCompact L
  near : ∀ w ∈ L, 0 < w.im ∨ ∃ y : ℝ, w = y ∧ |y - x| < ε
  cov : ∀ w ∈ points (Bq F₁), w ∉ e.trace τ → ∃ u ∈ L ∩ H, Φ u = w + z
  told : ∀ R : (Ix → ℝ) → Cd, Reads k (around U z) V e τ (points (Bq F₁)) (points (Bq F₂)) R →
    ∀ b : Steps, b.valid → ∀ α : ℝ, -α * chi k = -θ * chi k + m * period k →
    (∀ t : ℝ, |t - x| < ε → t ≠ x → t ∉ b.changes ∧
      b.value t = (if t < x then -lam k else lam k) + -α * chi k) →
    ∀ᵐ h₀ ∂b.law, Told k U e τ z (chartOf Φ a) x θ L (points (Bq F₁)) (points (Bq F₂)) R (b.line k x α h₀) h₀

theorem isCompact_kcap {a d : ℝ} (ha : 0 < a) (hd : 0 < d) : IsCompact (closure (kcap a d)) := by
  refine isCompact_of_isClosed_isBounded isClosed_closure ?_
  rw [closure_kcap ha hd]
  refine (isBounded_closedBall (x := (a : ℂ) * Complex.I) (r := Real.sqrt (a ^ 2 + d ^ 2))).subset fun w hw => ?_
  rw [mem_closedBall, dist_eq_norm, Complex.norm_def]
  refine Real.sqrt_le_sqrt ?_
  rw [Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im,
    Complex.sub_im, Complex.mul_im]
  nlinarith [hw.2]

/-- **Places exist.** The number `m` is the number of turns between the argument of the chart and the mean of the
field. -/
theorem exists_place {k : ℝ} (hk : flowing k) {U V : Window} (hU : U ≠ ⊤) {e : PlaneRay} {τ T : ℝ}
    (hg : e.geometricTo T) (hτ : τ ≤ T) (hN : New e τ) (hX : e.X τ ∈ Ioo 0 (2 * π)) {z : ℂ} {Φ : ℂ → ℂ} {a : ℂ → ℝ}
    (dΦ : DifferentiableOn ℂ Φ H) (iΦ : InjOn Φ H) (mΦ : MapsTo Φ H (points U))
    (hoff : MapsTo Φ H (hul z (τ, e.absolute τ))ᶜ) {x : ℝ} (hA : Anchored Φ z (τ, e.absolute τ) x)
    (hL : Lift H Φ a) (hV : closure ((fun u => Φ (u + x) - z) '' H) ⊆ points V) (hVU : V ≤ around U z)
    (θ : ℝ) {A : Set ℂ} (cA : IsCompact A) (htA : e.η τ ∈ A) (hA' : ∀ w ∈ A, w = e.η τ ∨ w + z ∈ Φ '' H) :
    ∃ m : ℤ,
      (∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t - x| < ε → Tendsto (fun u => ownMean k θ z (τ, e.absolute τ) (Φ u) -
        chi k * a u - heights k (-θ * chi k + m * period k) x u) (𝓝[H] (t : ℂ)) (𝓝 0)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ (F₁ F₂ : Rat3) (L : Set ℂ), Place k U V e τ z Φ a x θ m A ε F₁ F₂ L := by
  obtain ⟨o, c, G, k₀, δ, ℓ₁, ℓ₂, ℓ₃, m, S⟩ := exists_spot (C := chartOf Φ a) hk hg hτ hN dΦ iΦ hoff hA hL hV
  refine ⟨m, S.fit.heights hg hτ S.haw hX hk θ, fun ε hε => ?_⟩
  have himg : (fun u => phys (e.trace τ) o (G u)) '' H = (fun u => Φ (u + x) - z) '' H :=
    image_congr fun u hu => S.fit.eq u hu
  obtain ⟨a', d₁, d₂, F₁, F₂, ha, hd₁, h12, hdδ, hdε, h1, h2, h3, h4, h5⟩ := exists_regions S.fit.tip hN hg hτ S.haw
    hε cA (fun w hw => (hA' w hw).imp id fun ⟨u, hu, he⟩ => by
      rw [himg]
      refine ⟨u - x, (N27_3K4.sub_mem x).2 hu, ?_⟩
      beta_reduce
      rw [sub_add_cancel, he, add_sub_cancel_right]) (O := points V) V.isOpen (by rw [himg]; exact hV)
  have hd₂ : 0 < d₂ := hd₁.trans h12
  have hax : Continuous fun u : ℂ => u + (x : ℂ) := by fun_prop
  refine ⟨F₁, F₂, (fun u => u + (x : ℂ)) '' closure (kcap (a' + 3) (3 * d₂ / 4)), h1, h5.trans hVU, ?_, ?_, ?_, ?_, ?_⟩
  · exact S.ready ha hd₁ (h12.trans hdδ) (fun w hw => h2 ⟨subset_closure hw.1, hw.2⟩) h3
  · exact (isCompact_kcap (by linarith) (by linarith)).image hax
  · rintro _ ⟨u, hu, rfl⟩
    rw [closure_kcap (by linarith) (by linarith)] at hu
    obtain ⟨hu1, hu2⟩ := hu
    rcases hu1.lt_or_eq with h | h
    · left; rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact h
    · right
      refine ⟨u.re + x, ?_, ?_⟩
      · refine Complex.ext (by simp) (by simp [← h])
      · rw [← h] at hu2
        rw [add_sub_cancel_right]
        have h6 : |u.re| ≤ 3 * d₂ / 4 := abs_le_of_sq_le_sq (by nlinarith) (by linarith)
        linarith
  · intro w hw hwt
    obtain ⟨u, hu, he⟩ := h2 ⟨subset_closure hw, hwt⟩
    have huH : u ∈ H := kcap_H hu
    refine ⟨u + x, ⟨⟨u, subset_closure (kcap_le (by linarith) (by linarith) (by linarith) hu), rfl⟩,
      (N27_3K4.add_mem x).2 huH⟩, ?_⟩
    have h6 : phys (e.trace τ) o (G u) = Φ (u + x) - z := S.fit.eq u huH
    beta_reduce at he
    rw [← he, h6, sub_add_cancel]
  · intro R hR b hb α hα hfree
    obtain ⟨w, hord, hcl, hw⟩ := exists_clear_word hk.1 hb hε hfree
    exact S.fibre hk ha hd₁ h12 hdδ (Bq F₁).isOpen (Bq F₂).isOpen (h1 htA) h2 h4 hU (h5.trans hVU) hR hb hord
      (hcl.mono hdε.le) hw hα dΦ iΦ mΦ hL

/-- What is told about one line, for the sample. -/
theorem Told.says {k : ℝ} {U : Window} {e : PlaneRay} {τ : ℝ} {z : ℂ} {Φ : ℂ → ℂ} {a : ℂ → ℝ} {x θ : ℝ} {L : Set ℂ}
    {D' D : Set ℂ} {R : (Ix → ℝ) → Cd} {c : Curve} {h₀ : HField}
    (h : Told k U e τ z (chartOf Φ a) x θ L D' D R c h₀) (dΦ : DifferentiableOn ℂ Φ H) (hD : D'.Nonempty)
    {Ob : Window} (hOb : points Ob ⊆ H) (hLO : L ∩ H ⊆ points Ob) :
    Esc x (fun u => Φ u - z) D' c ∧ ∀ f : Fld U, coordField Ob Φ a (chi k) f = restrictField Ob h₀ →
      kode (fun u => Φ u - z) D' c =
        R (readF (around U z) D (e.trace τ) (moveField (around U z) z (θ * chi k) f)) := by
  obtain ⟨S, hS, h1, h2⟩ := h.out
  exact ⟨esc_of (dΦ.continuousOn.sub continuousOn_const) hD h.start hS h1 h2, fun f hf => h.code Ob f hOb hLO hf⟩

end IGBlueprint.Lib.N27_3Fin
