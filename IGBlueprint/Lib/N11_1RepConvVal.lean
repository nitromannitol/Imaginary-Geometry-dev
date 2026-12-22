import IGBlueprint.Lib.N11_1RepConvAng
import IGBlueprint.Lib.N11_1RepConvWord
import IGBlueprint.Lib.N11_1RepConvCut

/-! # Node 11.1, `Conv`, part (2): the limits of the active means -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Classical
open InteractingSLE InteractingSLE.MartChar.RealFlow

namespace IGBlueprint.Lib.N11_1Rep

open IGBlueprint
open IGBlueprint.Lib.N11_1FinDefs (Fine)
open IGBlueprint.Lib.N11_1FinRail (Dat)
open IGBlueprint.Lib.N4_1Diff (activeMean mean_reword_eq isBHE_reword)

/-- The mean as a function of its angles. -/
def comb (k : ℝ) (w : Word) (A0 : ℝ) (AL : Fin w.left.length → ℝ) (AR : Fin w.right.length → ℝ) : ℝ :=
  Real.pi / Real.sqrt k * (-1 + 2 * (1 - A0 / Real.pi) - ∑ i, w.ρL i * (1 - (1 - AL i / Real.pi))
    + ∑ i, w.ρR i * (1 - AR i / Real.pi))

theorem comb_lin (k : ℝ) (w : Word) : ∃ (c c0 : ℝ) (cL : Fin w.left.length → ℝ) (cR : Fin w.right.length → ℝ),
    ∀ A0 AL AR, comb k w A0 AL AR = c + c0 * A0 + ∑ i, cL i * AL i + ∑ i, cR i * AR i := by
  refine ⟨Real.pi / Real.sqrt k * (1 + ∑ i, w.ρR i), -(Real.pi / Real.sqrt k * (2 / Real.pi)),
    fun i => -(Real.pi / Real.sqrt k * (w.ρL i / Real.pi)), fun i => -(Real.pi / Real.sqrt k * (w.ρR i / Real.pi)),
    fun A0 AL AR => ?_⟩
  have h1 : ∑ i, w.ρL i * (1 - (1 - AL i / Real.pi)) = ∑ i, w.ρL i / Real.pi * AL i :=
    Finset.sum_congr rfl fun i _ => by ring
  have h2 : ∑ i, w.ρR i * (1 - AR i / Real.pi) = ∑ i, w.ρR i - ∑ i, w.ρR i / Real.pi * AR i := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  have h3 : ∑ i, -(Real.pi / Real.sqrt k * (w.ρL i / Real.pi)) * AL i = -(Real.pi / Real.sqrt k * ∑ i, w.ρL i / Real.pi * AL i) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  have h4 : ∑ i, -(Real.pi / Real.sqrt k * (w.ρR i / Real.pi)) * AR i = -(Real.pi / Real.sqrt k * ∑ i, w.ρR i / Real.pi * AR i) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [comb, h1, h2, h3, h4]; ring

theorem comb_tendsto {X : Type*} {G : Filter X} {k : ℝ} {w : Word} {f0 : X → ℝ} {fL : Fin w.left.length → X → ℝ}
    {fR : Fin w.right.length → X → ℝ} {A0 : ℝ} {AL : Fin w.left.length → ℝ} {AR : Fin w.right.length → ℝ}
    (h0 : Tendsto f0 G (𝓝 A0)) (hL : ∀ i, Tendsto (fL i) G (𝓝 (AL i))) (hR : ∀ i, Tendsto (fR i) G (𝓝 (AR i))) :
    Tendsto (fun x => comb k w (f0 x) (fun i => fL i x) fun i => fR i x) G (𝓝 (comb k w A0 AL AR)) := by
  obtain ⟨c, c0, cL, cR, h⟩ := comb_lin k w
  simp only [h]
  exact ((tendsto_const_nhds.add (h0.const_mul c0)).add (tendsto_finsetSum _ fun i _ => (hL i).const_mul (cL i))).add
    (tendsto_finsetSum _ fun i _ => (hR i).const_mul (cR i))

theorem harm_sum {n : ℕ} {A : Fin n → ℂ → ℝ} {c : Fin n → ℝ} {z : ℂ} (h : ∀ i, InnerProductSpace.HarmonicAt (A i) z) :
    ∀ S : Finset (Fin n), InnerProductSpace.HarmonicAt (fun z => ∑ i ∈ S, c i * A i z) z := by
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact ((h i).const_smul (c := c i)).add ih

theorem comb_harm {k : ℝ} {w : Word} {A0 : ℂ → ℝ} {AL : Fin w.left.length → ℂ → ℝ} {AR : Fin w.right.length → ℂ → ℝ}
    {z : ℂ} (h0 : InnerProductSpace.HarmonicAt A0 z) (hL : ∀ i, InnerProductSpace.HarmonicAt (AL i) z)
    (hR : ∀ i, InnerProductSpace.HarmonicAt (AR i) z) :
    InnerProductSpace.HarmonicAt (fun z => comb k w (A0 z) (fun i => AL i z) fun i => AR i z) z := by
  obtain ⟨c, c0, cL, cR, h⟩ := comb_lin k w
  simp only [h]
  exact (((InnerProductSpace.harmonicAt_const c).add (h0.const_smul (c := c0))).add (harm_sum hL _)).add (harm_sum hR _)

variable {w : Word} {a : Stage} {k B : ℝ}

/-- The mean of the reworded word is bounded by the partial sums of the weights. -/
theorem reword_le (ha : Fine w a) (hk : 0 < k) (ho : w.ordered) (hB : ∀ s r, 0 ≤ r → |w.cum s r| ≤ B) {s : ℝ≥0}
    (hs : (s : ℝ≥0∞) < a.life) : ∀ z ∈ H, |(a.reword w s).mean k z| ≤ lam k * (1 + B) := by
  obtain ⟨h1, ⟨C, hC⟩, h3⟩ := isBHE_reword k w a s
  have hW : Continuous a.toDrive.realDriver := ha.traced.frozen.1.comp continuous_real_toNNReal
  refine abs_le_of_data (E := (N4_1.marks_finite (a.reword w s)).toFinset) h1 hC
    (fun x hx => h3 x fun h => hx ((N4_1.marks_finite _).mem_toFinset.2 h)) fun x => ?_
  have hL : (fun i => a.toDrive.left w i s - a.W s) =
      fun i => (fun x => -rightImg (fun s => -a.toDrive.realDriver s) (-x) s) (w.xL i) - a.W s := by
    funext i; rw [N42_1Fin.left_img ha.traced.frozen.1 ha.traced.transports hs i]
  have hR : (fun i => a.toDrive.right w i s - a.W s) = fun i => (fun x => rightImg a.toDrive.realDriver x s) (w.xR i) - a.W s := by
    funext i; rw [N42_1Fin.right_img ha.traced.frozen.1 ha.traced.zero ha.traced.transports hs i]
  rw [hL, hR]
  exact heights_le hk ho hB (f := fun x => rightImg a.toDrive.realDriver x s)
    (g := fun x => -rightImg (fun s => -a.toDrive.realDriver s) (-x) s)
    (fun x y h => rightImg_mono_index hW s.coe_nonneg h)
    (fun x y h => neg_le_neg (rightImg_mono_index hW.neg s.coe_nonneg (neg_le_neg h))) _ _ x

theorem values : Values := by
  intro k w a τ O Y l v c hk hw ha hτ hτl hO hOc hOH hdis hF z hz hA
  have := tail_neBot hτ
  have hW : Continuous a.toDrive.realDriver := ha.traced.frozen.1.comp continuous_real_toNNReal
  have him : ∀ᶠ s in tail τ, ∀ y ∈ O, 0 < (a.toDrive.centered s y).im := by
    filter_upwards [tail_lt τ] with s hs y hy
    exact N4_1Diff.im_centered_pos ha.traced.frozen.1 (hOH hy) fun h => Set.disjoint_left.1 (hdis s hs) hy h
  have hYc := hF.diff.continuousOn
  have hYm : MapsTo Y O QuantumZipper.H := hF.bij.mapsTo
  have hNi : ∀ᶠ s in tail τ, ∀ y ∈ O, 0 < ((a.toDrive.centered s y - (v s : ℝ)) / (c s : ℝ) : ℂ).im := by
    filter_upwards [him, hF.pos] with s h1 h2 y hy
    rw [Complex.div_ofReal_im, Complex.sub_im, Complex.ofReal_im, sub_zero]
    exact div_pos (h1 y hy) h2
  have key : ∀ p : ℝ≥0 → ℝ, (∃ φ : ℝ, Tendsto (fun s => (a.toDrive.centered s z - (p s : ℝ)).arg) (tail τ) (𝓝 φ)) →
      ∃ A E g, AngLim A E g ∧
        TendstoLocallyUniformlyOn (fun s y => (a.toDrive.centered s y - (p s : ℝ)).arg) (fun y => A (Y y)) (tail τ) O := by
    rintro p ⟨φ, hφ⟩
    have he : ∀ᶠ s in tail τ, ∀ y : ℂ, ((a.toDrive.centered s y - (v s : ℝ)) / (c s : ℝ) - (((p s - v s) / c s : ℝ) : ℂ)).arg =
        (a.toDrive.centered s y - (p s : ℝ)).arg := by
      filter_upwards [hF.pos] with s hs y
      rw [← arg_pos_mul (a.toDrive.centered s y - (p s : ℝ)) hs]
      congr 1
      have : (c s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
      push_cast; field_simp; ring
    obtain ⟨A, E, g, h1, h2⟩ := marker_lim hF.conv hYc hYm hNi hz (q := fun s => (p s - v s) / c s) (φ := φ)
      (hφ.congr' (he.mono fun s hs => (hs z).symm))
    refine ⟨A, E, g, h1, fun u hu x hx => ?_⟩
    obtain ⟨t, ht, h3⟩ := h2 u hu x hx
    refine ⟨t, ht, ?_⟩
    filter_upwards [h3, he] with s h4 h5 y hy
    have h6 := h4 y hy
    simp only [h5 y] at h6
    exact h6
  obtain ⟨A0, E0, g0, h0, h0'⟩ := key (fun _ => 0) (by simpa using hA.tip)
  choose AL EL gL hL hL' using fun i => key _ (hA.left i)
  choose AR ER gR hR hR' using fun i => key _ (hA.right i)
  set b : ℂ → ℝ := fun z => comb k w (A0 z) (fun i => AL i z) fun i => AR i z with hb
  have hAc : ∀ {A : ℂ → ℝ} {E g}, AngLim A E g → ContinuousOn (fun y => A (Y y)) O := fun {A _ _} h => by
    have h1 : ContinuousOn A QuantumZipper.H := fun x hx => (h.harm x hx).1.continuousAt.continuousWithinAt
    exact h1.comp hYc hYm
  have hbc : ∀ x ∈ O, Tendsto (fun p : ℝ≥0 × ℂ => (a.reword w p.1).mean k (a.toDrive.centered p.1 p.2))
      (tail τ ×ˢ 𝓝[O] x) (𝓝 (b (Y x))) := fun x hx => by
    have h1 := comb_tendsto (k := k) (w := w) (cc_of h0' (hAc h0) hx) (fun i => cc_of (hL' i) (hAc (hL i)) hx)
      (fun i => cc_of (hR' i) (hAc (hR i)) hx)
    refine h1.congr' ?_
    filter_upwards [prod_mem_prod him self_mem_nhdsWithin] with p hp
    rw [mean_reword_eq k w a p.1 (hp.1 p.2 hp.2)]
    simp only [comb, Complex.ofReal_zero, sub_zero]
  have hlc := hF.lift.1
  refine ⟨b, E0 ∪ (Finset.univ.biUnion EL ∪ Finset.univ.biUnion ER), fun x => comb k w (g0 x) (fun i => gL i x) fun i => gR i x,
    fun B hB => ⟨fun ζ hζ => comb_harm (h0.harm ζ hζ) (fun i => (hL i).harm ζ hζ) fun i => (hR i).harm ζ hζ, ?_, ?_⟩, ?_⟩
  · intro ζ hζ
    obtain ⟨y, hy, rfl⟩ := hF.bij.surjOn hζ
    refine le_of_tendsto ((hbc y hy).comp (tendsto_id.prodMk (tendsto_const_pure.mono_right (pure_le_nhdsWithin hy)))).abs ?_
    filter_upwards [tail_lt τ, him] with s hs h1
    exact reword_le ha hk.1 hw.1 hB (hs.trans_le hτl) _ (h1 y hy)
  · intro x hx
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, not_or, not_exists] at hx
    exact comb_tendsto (h0.lim x hx.1) (fun i => (hL i).lim x (hx.2.1 i)) fun i => (hR i).lim x (hx.2.2 i)
  · refine of_cc ?_ fun x hx => (hbc x hx).sub ((cc_of hF.arg hlc hx).const_mul (chi k))
    refine ContinuousOn.sub (fun x hx => ?_) (continuousOn_const.mul hlc)
    exact ((comb_harm (h0.harm _ (hYm hx)) (fun i => (hL i).harm _ (hYm hx)) fun i =>
      (hR i).harm _ (hYm hx)).1.continuousAt.comp_continuousWithinAt (hYc x hx) : _)

end IGBlueprint.Lib.N11_1Rep
