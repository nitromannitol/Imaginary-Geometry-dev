import IGBlueprint.Lib.N79_1PosFtmTub
import IGBlueprint.Lib.N79_1PosStaRef

/-!
# Step 1a of 79.1, `ShortStep`: the chart of the band seen from a height `y` of the opening

`exists_root`: the real point `x₀` of the height `y`. `arg_left`: the argument of the chart tends to `-π/2` there too. `chord_move`, `lift_move`: the
chart after the translation which sends 0 to `x₀`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1PosSho

open IGBlueprint IGBlueprint.Lib.N4_5
open IGBlueprint.Lib.N79_1Pos
open IGBlueprint.Lib.N79_1Pos.Ftm
open IGBlueprint.Lib.N79_1PosLan (Cht cban cht_of hg)
open IGBlueprint.Lib.N80_3Fin (spot)

variable {I : AnnularCut} {m : Bool → ℝ} {j : Bool} {η δ : ℝ} {f : SphereMap}

theorem exists_root (h : Cht I m j δ f) {y : ℝ} (hy : |y - mark I j| < δ * I.modulus) (hne : y ≠ mark I j) :
    ∃ x₀ : ℝ, x₀ ≠ 0 ∧ f (realPt x₀) = pt (y * Complex.I) := by
  have hr : (y * Complex.I : ℂ).re = 0 := by simp
  have hi : (y * Complex.I : ℂ).im = y := by simp
  obtain ⟨x, hx⟩ := real_param h (w := y * Complex.I) ⟨by rw [hr]; exact ⟨le_rfl, h.mod.le⟩, by unfold hg; rw [hr, hi, mul_zero, add_zero]; exact hy.le⟩
    (fun hb => by have := hb.1.1; rw [hr] at this; exact lt_irrefl _ this) fun e => by
      have := congrArg Complex.re e
      rw [hr] at this
      simp at this
      exact h.mod.ne this
  refine ⟨x, fun h0 => hne ?_, hx⟩
  rw [h0, Complex.ofReal_zero, h.chart.2.1] at hx
  have := congrArg Complex.im (OnePoint.coe_injective hx)
  simpa using this.symm

section fine
variable {s a μ b : ℝ} {A : ℂ → ℝ} {x₁ x₂ y₁ y₂ : ℝ}

/-- The parameter of a point of the open left edge. -/
theorem fine_left (h : Fine s a μ b f A x₁ x₂ y₁ y₂) (hs : 0 < s) {x : ℝ} (h0 : (localCoord f x).re = 0) (hb : |hgt a μ (localCoord f x)| < b) :
    x ∈ Ioo (-y₁) x₁ := by
  have R := Fine.reg h
  have hc : Continuous fun t : ℝ => localCoord f t := R.cont.comp_continuous Complex.continuous_ofReal fun t => by simp
  have hcl : IsClosed {t : ℝ | |hgt a μ (localCoord f t)| = b} := isClosed_eq ((continuous_hgt.comp hc).abs) continuous_const
  have side : ∀ t : ℝ, (localCoord f t).re ∈ Ioo 0 s → |hgt a μ (localCoord f t)| = b := fun t ht => by
    rcases (h.real t).2.2.2 with h1 | h1 | h1
    · exact absurd h1 ht.1.ne'
    · exact absurd h1 ht.2.ne
    · exact h1
  have key : ∀ u v : ℝ, u < v → (∀ t ∈ Ioo u v, (localCoord f t).re ∈ Ioo 0 s) → x ∉ Icc u v := fun u v huv ht hx => by
    rw [← closure_Ioo huv.ne] at hx
    exact hb.ne (hcl.closure_subset_iff.2 (fun t h1 => side t (ht t h1)) hx)
  constructor
  · by_contra hn
    rcases lt_or_ge x (-y₂) with h1 | h1
    · have := h.high₃ x h1; linarith
    · exact key (-y₂) (-y₁) (neg_lt_neg h.hy.2) (fun t ht => h.high₂ t ht.2 ht.1) ⟨h1, not_lt.1 hn⟩
  · by_contra hn
    rcases lt_or_ge x₂ x with h1 | h1
    · have := h.low₃ x h1; linarith
    · exact key x₁ x₂ h.hx.2 (fun t ht => h.low₂ t ht.1 ht.2) ⟨not_lt.1 hn, h1⟩

end fine

/-- **The argument of the chart on the inner edge.** -/
theorem arg_left {p : PairParameters} (hI : 0 < I.modulus) (hη : 0 < η) {T : N79_1Pos.Tube} (hT : T.fits p I m η j) {x y : ℝ}
    (hx : T.chart (realPt x) = pt (y * Complex.I)) (hy : |y - mark I j| < 2 * η * I.modulus) :
    Tendsto T.arg (𝓝[H] (x : ℂ)) (𝓝 (-(π / 2))) := by
  obtain ⟨f₀, A₀, x₁, x₂, y₁, y₂, h⟩ := par_chart one_pos (show 0 < 2 * η by linarith) 0 (m j)
  obtain ⟨l, hl, hF, hA⟩ := tub_move hI hη h hT
  have hMc : (I.modulus : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hI.ne'
  have e : (I.modulus : ℂ) * localCoord f₀ ((l * x : ℝ) : ℂ) + ((mark I j : ℝ) : ℂ) * Complex.I = y * Complex.I := by
    have h1 := hF x (by simp)
    have h2 : localCoord T.chart x = y * Complex.I := by show value (T.chart (realPt x)) = _; rw [hx]; rfl
    rw [h2, ← Complex.ofReal_mul] at h1
    exact h1.symm
  have er := congrArg Complex.re e
  have ei := congrArg Complex.im e
  simp only [Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_re, Complex.I_im, mul_zero, mul_one,
    add_zero] at er ei
  have h0 : (localCoord f₀ ((l * x : ℝ) : ℂ)).re = 0 := (mul_eq_zero.1 er).resolve_left hI.ne'
  have hw : |hgt 0 (m j) (localCoord f₀ ((l * x : ℝ) : ℂ))| < 2 * η := by
    unfold hgt
    rw [h0, mul_zero, add_zero, sub_zero]
    have h3 : (localCoord f₀ ((l * x : ℝ) : ℂ)).im = (y - mark I j) / I.modulus := by rw [eq_div_iff hI.ne']; linarith
    rw [h3, abs_div, abs_of_pos hI, div_lt_iff₀ hI]; exact hy
  have h1 : Tendsto (fun z : ℂ => (l : ℂ) * z) (𝓝[H] (x : ℂ)) (𝓝[H] ((l * x : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun z hz => ?_⟩
    · have : Continuous fun z : ℂ => (l : ℂ) * z := by fun_prop
      have := this.tendsto (x : ℂ)
      rw [← Complex.ofReal_mul] at this; exact this.mono_left nhdsWithin_le_nhds
    · show 0 < ((l : ℂ) * z).im
      rw [Complex.im_ofReal_mul]; exact mul_pos hl hz
  refine ((Fine.left_lim h (fine_left h one_pos h0 hw)).comp h1).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz using (hA z hz).symm

/-! ### The chart after a translation -/

theorem trans_half (x₀ : ℝ) {q : Sph} : translate (x₀ : ℂ) q ∈ half ↔ q ∈ half := by
  induction q using OnePoint.rec with
  | infty => exact Iff.rfl
  | coe z =>
    have e : ∀ w : ℂ, pt w ∈ half ↔ 0 < w.im := fun w =>
      ⟨by rintro ⟨v, hv, e⟩; rw [← OnePoint.coe_injective e]; exact hv, fun h => ⟨w, h, rfl⟩⟩
    show pt (z + x₀) ∈ half ↔ pt z ∈ half
    rw [e, e, Complex.add_im, Complex.ofReal_im, add_zero]

theorem trans_back (x₀ : ℝ) (q : Sph) : translate (x₀ : ℂ) (translate ((-x₀ : ℝ) : ℂ) q) = q := by
  induction q using OnePoint.rec with
  | infty => rfl
  | coe z => show pt (z + ((-x₀ : ℝ) : ℂ) + x₀) = pt z; congr 1; push_cast; ring

theorem trans_closure (x₀ : ℝ) {q : Sph} (hq : q ∈ closure half) : translate (x₀ : ℂ) q ∈ closure half :=
  (show MapsTo (translate (x₀ : ℂ)) half half from fun _ h => (trans_half x₀).2 h).closure (N30_2Trace.continuous_translate _) hq

theorem trans_inj (x₀ : ℝ) : Function.Injective (translate (x₀ : ℂ)) := fun p q h => by
  have h1 := trans_back (-x₀) p
  have h2 := trans_back (-x₀) q
  rw [neg_neg] at h1 h2
  rw [← h1, ← h2, h]

/-- The chart seen from the real point `x₀`. -/
def seen (f : SphereMap) (x₀ : ℝ) : SphereMap := f ∘ translate (x₀ : ℂ)

theorem seen_coord (f : SphereMap) (x₀ : ℝ) (z : ℂ) : localCoord (seen f x₀) z = localCoord f (z + x₀) := rfl

theorem chord_move {U : Set Sph} {x y' : Sph} (h : ChordChart f U x y') (x₀ : ℝ) :
    ChordChart (seen f x₀) U (f (realPt x₀)) y' := by
  obtain ⟨⟨⟨h1, h2, h3, h4, h5⟩, h6⟩, -, h7⟩ := h
  have hT := N30_2Trace.continuous_translate (x₀ : ℂ)
  have hm : MapsTo (translate (x₀ : ℂ)) half half := fun q hq => (trans_half x₀).2 hq
  refine ⟨⟨⟨h1, h2, ⟨h3.mapsTo.comp hm, ?_, ?_⟩, h4.comp hT.continuousOn hm, fun z hz hp => ?_⟩, h6.comp hT.continuousOn fun q => trans_closure x₀⟩, ?_, h7⟩
  · exact fun a ha b hb e => trans_inj x₀ (h3.injOn (hm ha) (hm hb) e)
  · intro w hw
    obtain ⟨q, hq, e⟩ := h3.surjOn hw
    refine ⟨translate ((-x₀ : ℝ) : ℂ) q, (trans_half _).2 hq, ?_⟩
    show f (translate _ (translate _ q)) = w
    rw [trans_back, e]
  · have h8 := h5 (z + x₀) (hm hz) hp
    exact DifferentiableAt.comp z (g := localCoord f) (f := fun z : ℂ => z + (x₀ : ℂ)) h8 (by fun_prop)
  · show f (pt (0 + x₀)) = f (realPt x₀)
    rw [zero_add]; rfl

theorem lift_move {A : ℂ → ℝ} (h : Lift H (localCoord f) A) (x₀ : ℝ) : Lift H (localCoord (seen f x₀)) fun z => A (z + x₀) := by
  have hm : MapsTo (fun z : ℂ => z + (x₀ : ℂ)) H H := fun z hz => by
    show 0 < (z + (x₀ : ℂ)).im
    rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hz
  refine ⟨h.1.comp (by fun_prop) hm, fun z hz => ?_⟩
  have e : deriv (localCoord (seen f x₀)) z = deriv (localCoord f) (z + x₀) := deriv_comp_add_const (f := localCoord f) (x₀ : ℂ) z
  rw [e]; exact h.2 _ (hm hz)

theorem lim_move {A : ℂ → ℝ} {x₀ L : ℝ} (h : Tendsto A (𝓝[H] (x₀ : ℂ)) (𝓝 L)) : Tendsto (fun z => A (z + x₀)) (𝓝[H] 0) (𝓝 L) := by
  refine h.comp (tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun z hz => ?_⟩)
  · have : Continuous fun z : ℂ => z + (x₀ : ℂ) := by fun_prop
    have := this.tendsto 0
    rw [zero_add] at this; exact this.mono_left nhdsWithin_le_nhds
  · show 0 < (z + (x₀ : ℂ)).im
    rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hz

end IGBlueprint.Lib.N79_1PosSho
