import IGBlueprint.Lib.N9_3FinOrient
import IGBlueprint.Lib.N4_5E

/-!
# Node 11.4, `AgreeStep`: a point is not between the one pair of curves and outside the other

`no_split`: two strip charts from `0` to the pole whose boundary curves agree, on one common clock, inside the disk of radius `r`, and
two points `p`, `l` of this disk; `l` is off both charts. Then `p` is not inside the one region and off the other chart. The proof: the
quotient of the two readings of `(z - p)/(z - l)` along the boundary has the logarithm `far_log`, written with the principal one.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology

namespace IGBlueprint.Lib.N11_4Rdp

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_5Fin (ang cayley_ang ang_mem)
open IGBlueprint.Lib.N9_3Fin
open IGBlueprint.Lib.N17_2Chart (aff aff_pt continuous_aff mapsTo_aff mapsTo_aff_half)

local notation "cy" => QuantumZipper.CA.cayley
local notation "cyi" => QuantumZipper.CA.cayleyInv

/-! ### Changes of the chart -/

theorem aff_inv {a : ℝ} (ha : 0 < a) (b : ℝ) (z : Sph) : aff a b (aff a⁻¹ (-(b * a⁻¹)) z) = z := by
  induction z using OnePoint.rec with
  | infty => rfl
  | coe w =>
    show pt _ = pt w
    congr 1
    have : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
    push_cast
    field_simp
    ring

theorem aff_inj {a : ℝ} (ha : 0 < a) (b : ℝ) : Function.Injective (aff a b) := by
  refine Option.map_injective fun x y h => ?_
  have h1 : (a : ℂ) * x + b = a * y + b := h
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 ha.ne') (add_right_cancel h1)

/-- A strip chart after an affine map of the half plane. -/
theorem strip_aff {f : SphereMap} {U : Region} {x : Sph} (hf : StripChart f U x pole) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    StripChart (f ∘ aff a b) U (f (realPt b)) pole := by
  obtain ⟨⟨⟨⟨h1, h2, h3, h4, h5⟩, h6⟩, h7, h8⟩, h9⟩ := hf
  have hb : BijOn (aff a b) half half := by
    refine ⟨mapsTo_aff_half ha b, (aff_inj ha b).injOn, fun z hz => ⟨_, mapsTo_aff_half (inv_pos.2 ha) _ hz, aff_inv ha b z⟩⟩
  refine ⟨⟨⟨⟨h1, h2, h3.comp hb, h4.comp (continuous_aff ha b).continuousOn hb.mapsTo, fun z hz hn => ?_⟩,
    h6.comp (continuous_aff ha b).continuousOn (mapsTo_aff ha b)⟩, ?_, h8⟩, h9.comp (aff_inj ha b).injOn (mapsTo_aff ha b)⟩
  · have h10 := h5 ((a : ℂ) * z + b) (hb.mapsTo hz) hn
    exact DifferentiableAt.comp (f := fun z : ℂ => (a : ℂ) * z + b) z h10 (((differentiableAt_id).const_mul _).add_const _)
  · show f (pt ((a : ℂ) * 0 + b)) = _
    rw [mul_zero, zero_add]
    rfl

/-- The translation of the sphere. -/
def shift (c : ℂ) : Sph ≃ₜ Sph := (Homeomorph.addRight c).onePointCongr

theorem shift_pt (c z : ℂ) : shift c (pt z) = pt (z + c) := rfl

theorem shift_pole (c : ℂ) : shift c pole = pole := rfl

theorem strip_shift {f : SphereMap} {U : Region} {c : ℂ} (hf : StripChart f U (pt c) pole) (hU : pole ∉ U) :
    StripChart (shift (-c) ∘ f) (shift (-c) '' U) (pt 0) pole := by
  have h := N4_5E.stripChart_comp (shift (-c)) (fun w _ => (differentiableAt_id.add_const (-c) : DifferentiableAt ℂ (fun w : ℂ => w + -c) w))
    hf hU
  rwa [shift_pt, add_neg_cancel, shift_pole] at h

/-! ### The two logarithms on the boundary -/

theorem cay_mem (x : ℝ) : cy x ∈ closedBall (0 : ℂ) 1 ∧ cy x ≠ 1 ∧ ∀ f, rd f (cy x) = localCoord f x := by
  have hx : (x : ℂ) + Complex.I ≠ 0 := QuantumZipper.CA.add_I_ne_zero_of_im_nonneg (by simp)
  refine ⟨QuantumZipper.CA.cayley_mem_closedBall (show 0 ≤ (x : ℂ).im by simp), QuantumZipper.CA.cayley_ne_one hx, fun f => ?_⟩
  unfold rd
  rw [QuantumZipper.CA.cayleyInv_cayley hx]

theorem cay_cont : Continuous fun x : ℝ => cy x :=
  QuantumZipper.CA.continuousOn_cayley.comp_continuous Complex.continuous_ofReal fun x h => by
    have := congrArg Complex.im h
    simp at this

theorem cay_ne (x : ℝ) : cy x ≠ 0 := by rw [cayley_ang]; exact Complex.exp_ne_zero _

/-- The logarithm for a point in the region: it turns once. -/
theorem log_in {f : SphereMap} {U : Region} (hf : StripChart f U (pt 0) pole) (hU : pole ∉ U) {p l : ℂ} (hp : pt p ∈ U)
    (hl : pt l ∉ f '' closure half) : ∃ (a b : ℝ) (m : ℂ → ℂ), 0 < a ∧ ContinuousOn m (closedBall 0 1) ∧
      ∀ x : ℝ, Complex.exp (m (cy x)) * cy x =
        (localCoord f ((a * x + b : ℝ) : ℂ) - p) / (localCoord f ((a * x + b : ℝ) : ℂ) - l) := by
  obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := hf.1.1.1.2.2.1.surjOn hp
  have hz : 0 < z.im := hz
  set c := localCoord f (z.re : ℂ) with hc
  have ec : f (realPt z.re) = pt c := (N17_2Chart.pt_value (ne_pole hf (z := (z.re : ℂ)) (by simp))).symm
  have h1 := strip_aff hf hz z.re
  rw [ec] at h1
  have h2 := strip_shift h1 hU
  have val : ∀ w : ℂ, 0 ≤ w.im → localCoord (shift (-c) ∘ (f ∘ aff z.im z.re)) w = localCoord f ((z.im : ℂ) * w + z.re) - c := by
    intro w hw
    have h3 : 0 ≤ ((z.im : ℂ) * w + z.re).im := by
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      exact mul_nonneg hz.le hw
    show value (shift (-c) (f (pt ((z.im : ℂ) * w + z.re)))) = value (f (pt _)) - c
    rw [← N17_2Chart.pt_value (ne_pole hf h3), shift_pt]
    exact (sub_eq_add_neg _ _).symm
  obtain ⟨m, hm, he⟩ := exists_ratio_log h2 (b := l - c) (by
    rintro ⟨q, hq, e'⟩
    refine hl ⟨aff z.im z.re q, mapsTo_aff hz _ hq, ?_⟩
    refine (shift (-c)).injective (e'.trans ?_)
    rw [shift_pt, sub_eq_add_neg])
  refine ⟨z.im, z.re, m, hz, hm, fun x => ?_⟩
  obtain ⟨a1, a2, a3⟩ := cay_mem x
  have h0 : rd (shift (-c) ∘ (f ∘ aff z.im z.re)) 0 = p - c := by
    have h4 : cyi 0 = Complex.I := by simp [QuantumZipper.CA.cayleyInv]
    unfold rd
    rw [h4, val _ (by simp)]
    have h5 : (z.im : ℂ) * Complex.I + z.re = z := by rw [add_comm]; exact Complex.re_add_im z
    rw [h5]
    show value (f (pt z)) - c = _
    rw [e]
    rfl
  rw [he _ a1 a2, a3, h0, val _ (by simp)]
  push_cast
  congr 1 <;> ring

/-- The logarithm for a point off the chart: it does not turn. -/
theorem log_out {g : SphereMap} {V : Region} (hg : StripChart g V (pt 0) pole) {p l : ℂ} (hp : pt p ∉ g '' closure half)
    (hl : pt l ∉ g '' closure half) : ∃ n : ℂ → ℂ, ContinuousOn n (closedBall 0 1) ∧
      ∀ x : ℝ, Complex.exp (n (cy x)) = (localCoord g x - p) / (localCoord g x - l) := by
  obtain ⟨m, hm, he⟩ := exists_ratio_log hg hp
  obtain ⟨m', hm', he'⟩ := exists_ratio_log hg hl
  refine ⟨fun w => m' w - m w, hm'.sub hm, fun x => ?_⟩
  obtain ⟨a1, a2, a3⟩ := cay_mem x
  have e1 := he _ a1 a2
  have e2 := he' _ a1 a2
  rw [a3] at e1 e2
  have hx : pt (localCoord g x) = g (pt x) := N17_2Chart.pt_value (ne_pole hg (z := (x : ℂ)) (by simp))
  have off : ∀ {q : ℂ}, pt q ∉ g '' closure half → localCoord g x - q ≠ 0 := fun hq h => hq (by
    rw [← sub_eq_zero.1 h, hx]
    exact ⟨_, N14_1.mem_closure_half_of_im (by simp), rfl⟩)
  have o1 := off hp
  have o2 := off hl
  have o3 : localCoord g x - rd g 0 ≠ 0 := fun h => by
    rw [h, zero_div] at e1
    exact mul_ne_zero (Complex.exp_ne_zero _) (cay_ne x) e1
  have c0 := cay_ne x
  rw [Complex.exp_sub, ← mul_div_mul_right _ _ c0, e2, e1]
  field_simp

/-- **The logarithm of the quotient of the two readings**, for points in the disk where the readings agree. -/
theorem far_log {F G : ℝ → ℂ} (hF : Continuous F) (hG : Continuous G) {r : ℝ} {p l : ℂ} (hp : ‖p‖ < r) (hl : ‖l‖ < r)
    (h : ∀ x, ‖F x‖ < r ∨ ‖G x‖ < r → F x = G x) (np : ∀ x, G x ≠ p) (nl : ∀ x, G x ≠ l) :
    ∃ k : ℝ → ℂ, Continuous k ∧ (∀ x, Complex.exp (k x) * ((G x - p) / (G x - l)) = (F x - p) / (F x - l)) ∧
      ∀ L : Filter ℝ, Tendsto F L (cobounded ℂ) → Tendsto G L (cobounded ℂ) → Tendsto k L (𝓝 0) := by
  have small : ∀ {q z : ℂ}, ‖q‖ < r → r ≤ ‖z‖ → 1 - q / z ∈ Complex.slitPlane := fun {q z} hq hz => by
    have h0 : 0 < ‖z‖ := (norm_nonneg q).trans_lt (hq.trans_le hz)
    refine Complex.mem_slitPlane_of_norm_lt_one (z := -(q / z)) ?_ |> fun h => by rwa [← sub_eq_add_neg] at h
    rw [norm_neg, norm_div, div_lt_one h0]
    exact hq.trans_le hz
  let lam : ℂ → ℂ := fun z => Complex.log (1 - p / z) - Complex.log (1 - l / z)
  have lc : ∀ {z : ℂ}, r ≤ ‖z‖ → ContinuousAt lam z := fun {z} hz => by
    have h0 : z ≠ 0 := norm_pos_iff.1 ((norm_nonneg p).trans_lt (hp.trans_le hz))
    have c : ∀ q : ℂ, ContinuousAt (fun z => 1 - q / z) z := fun q => continuousAt_const.sub (continuousAt_const.div continuousAt_id h0)
    exact ((c p).clog (small hp hz)).sub ((c l).clog (small hl hz))
  have both : ∀ x, r ≤ ‖F x‖ → r ≤ ‖G x‖ := fun x hx => by
    by_contra hn
    have := h x (Or.inr (not_le.1 hn))
    exact hn (this ▸ hx)
  have el : ∀ {z : ℂ}, r ≤ ‖z‖ → Complex.exp (lam z) = (z - p) / (z - l) := fun {z} hz => by
    have h0 : z ≠ 0 := norm_pos_iff.1 ((norm_nonneg p).trans_lt (hp.trans_le hz))
    have h1 := Complex.slitPlane_ne_zero (small hp hz)
    have h2 := Complex.slitPlane_ne_zero (small hl hz)
    show Complex.exp (_ - _) = _
    rw [Complex.exp_sub, Complex.exp_log h1, Complex.exp_log h2]
    have h3 : z - l ≠ 0 := fun e => h2 (by rw [← sub_eq_zero.1 e, div_self h0, sub_self])
    rw [div_eq_div_iff h2 h3]
    field_simp
  refine ⟨fun x => lam (F x) - lam (G x), continuous_iff_continuousAt.2 fun x => ?_, fun x => ?_, fun L h1 h2 => ?_⟩
  · rcases lt_or_ge ‖F x‖ r with hx | hx
    · refine ContinuousAt.congr (f := fun _ => (0 : ℂ)) continuousAt_const ?_
      filter_upwards [hF.norm.continuousAt.eventually_lt_const hx] with y hy
      show 0 = lam (F y) - lam (G y)
      rw [h y (Or.inl hy), sub_self]
    · exact ((lc hx).comp hF.continuousAt).sub (ContinuousAt.comp (g := lam) (lc (both x hx)) hG.continuousAt)
  · rcases lt_or_ge ‖F x‖ r with hx | hx
    · show Complex.exp (lam (F x) - lam (G x)) * _ = _
      rw [h x (Or.inl hx), sub_self, Complex.exp_zero, one_mul]
    · have h1 := both x hx
      show Complex.exp (lam (F x) - lam (G x)) * _ = _
      rw [Complex.exp_sub, el hx, el h1]
      exact div_mul_cancel₀ _ (div_ne_zero (sub_ne_zero.2 (np x)) (sub_ne_zero.2 (nl x)))
  · have lim : Tendsto lam (cobounded ℂ) (𝓝 0) := by
      have c : ∀ q : ℂ, Tendsto (fun z : ℂ => Complex.log (1 - q / z)) (cobounded ℂ) (𝓝 0) := fun q => by
        have h3 : Tendsto (fun z : ℂ => 1 - q / z) (cobounded ℂ) (𝓝 1) := by
          have h4 : Tendsto (fun z : ℂ => 1 - q * z⁻¹) (cobounded ℂ) (𝓝 (1 - q * 0)) :=
            (tendsto_inv₀_cobounded.const_mul q).const_sub 1
          rw [mul_zero, sub_zero] at h4
          exact h4.congr fun z => by rw [div_eq_mul_inv]
        have h5 := h3.clog Complex.one_mem_slitPlane
        rwa [Complex.log_one] at h5
      have := (c p).sub (c l)
      rwa [sub_zero] at this
    have := (lim.comp h1).sub (lim.comp h2)
    rwa [sub_zero] at this

/-- **No point near the start lies in the one region and off the other chart.** -/
theorem no_split {f g : SphereMap} {U V : Region} (hf : StripChart f U (pt 0) pole) (hg : StripChart g V (pt 0) pole)
    (hU : pole ∉ U) {σ : ℝ → ℝ} (hσ : Continuous σ)
    (hσl : ∀ L : Filter ℝ, Tendsto (fun x : ℝ => |x|) L atTop → Tendsto (fun x => |σ x|) L atTop) {r : ℝ}
    (hm : ∀ x : ℝ, ‖localCoord f x‖ < r ∨ ‖localCoord g (σ x)‖ < r → localCoord f x = localCoord g (σ x))
    {p l : ℂ} (hp : ‖p‖ < r) (hl : ‖l‖ < r) (pU : pt p ∈ U) (pg : pt p ∉ g '' closure half) (lf : pt l ∉ f '' closure half)
    (lg : pt l ∉ g '' closure half) : False := by
  obtain ⟨a, b, m, ha, hm1, he⟩ := log_in hf hU pU lf
  obtain ⟨n, hn, hen⟩ := log_out hg pg lg
  have rc : ∀ {φ : SphereMap} {W : Region}, StripChart φ W (pt 0) pole → Continuous fun x : ℝ => localCoord φ x := fun {φ W} hφ => by
    have h1 : Continuous fun x : ℝ => rd φ (cy x) :=
      (rd_cont hφ).comp_continuous cay_cont fun x => ⟨(cay_mem x).1, (cay_mem x).2.1⟩
    exact h1.congr fun x => (cay_mem x).2.2 φ
  have lim : ∀ {φ : SphereMap} {W : Region}, StripChart φ W (pt 0) pole → ∀ {L : Filter ℝ} {τ : ℝ → ℝ},
      Tendsto (fun x => |τ x|) L atTop → Tendsto (fun x => localCoord φ (τ x)) L (cobounded ℂ) := fun {φ W} hφ {L τ} hτ => by
    have h1 : Tendsto (fun x : ℝ => cy x) (map τ L) (𝓝[closedBall 0 1 \ {1}] 1) := by
      have h2 := cay_tendsto (l := map τ L) (tendsto_map'_iff.2 hτ)
      refine tendsto_nhdsWithin_iff.2 ⟨h2.mono_right nhdsWithin_le_nhds, .of_forall fun x => ⟨(cay_mem x).1, (cay_mem x).2.1⟩⟩
    exact ((rd_one hφ).comp (h1.comp tendsto_map)).congr fun x => (cay_mem (τ x)).2.2 φ
  set τ : ℝ → ℝ := fun x => a * x + b with hτ
  have τc : Continuous τ := (continuous_const.mul continuous_id).add continuous_const
  have offg : ∀ {q : ℂ}, pt q ∉ g '' closure half → ∀ x : ℝ, localCoord g x ≠ q := fun {q} hq x e => hq (by
    rw [← e]
    exact ⟨pt x, N14_1.mem_closure_half_of_im (by simp), (N17_2Chart.pt_value (ne_pole hg (z := (x : ℂ)) (by simp))).symm⟩)
  obtain ⟨k, kc, ke, kl⟩ := far_log (F := fun x => localCoord f (τ x)) (G := fun x => localCoord g (σ (τ x))) ((rc hf).comp τc)
    ((rc hg).comp (hσ.comp τc)) hp hl (fun x => hm (τ x)) (fun x => offg pg _) (fun x => offg lg _)
  let T : ℝ → ℂ := fun x => (m (cy x) + (ang x : ℂ) * Complex.I) - n (cy (σ (τ x))) - k x
  have hTc : Continuous T :=
    (((hm1.comp_continuous cay_cont fun x => (cay_mem x).1).add ((Complex.continuous_ofReal.comp ang_cont).mul continuous_const)).sub
      (hn.comp_continuous (cay_cont.comp (hσ.comp τc)) fun x => (cay_mem _).1)).sub kc
  have hTe : ∀ x, Complex.exp (T x) = 1 := by
    intro x
    have e4 : Complex.exp (k x) * Complex.exp (n (cy (σ (τ x)))) = Complex.exp (m (cy x)) * cy x := by
      rw [hen, he x]; exact ke x
    show Complex.exp (_ + _ - _ - _) = 1
    rw [Complex.exp_sub, Complex.exp_sub, Complex.exp_add, ← cayley_ang x, ← e4, mul_div_assoc, div_self (Complex.exp_ne_zero _),
      mul_one, div_self (Complex.exp_ne_zero _)]
  obtain ⟨c, hc⟩ : ∃ c, ∀ x, T x = c := by
    refine ⟨T 0, fun x => ?_⟩
    exact congrFun (Complex.isCoveringMap_exp.eq_of_comp_eq hTc continuous_const
      (funext fun y => Subtype.ext ((hTe y).trans (hTe 0).symm)) 0 rfl) x
  have hlim : ∀ (L : Filter ℝ) (s : ℝ), L.NeBot → Tendsto (fun x : ℝ => |x|) L atTop → Tendsto (fun x : ℝ => |τ x|) L atTop →
      Tendsto ang L (𝓝 s) → c = (m 1 + (s : ℂ) * Complex.I) - n 1 - 0 := by
    intro L s hL h3 h4 h5
    refine tendsto_nhds_unique (l := L) (tendsto_const_nhds.congr fun x => (hc x).symm) ?_
    have h6 := hσl (map τ L) (tendsto_map'_iff.2 h4)
    have h7 : Tendsto (fun x => |σ (τ x)|) L atTop := h6.comp tendsto_map
    refine (((((hm1 1 (by simp)).tendsto.comp (cay_tendsto h3))).add
      (((Complex.continuous_ofReal.tendsto _).comp h5).mul_const _)).sub ?_).sub (kl L (lim hf h4) (lim hg h7))
    exact (hn 1 (by simp)).tendsto.comp ((cay_tendsto (l := map (fun x => σ (τ x)) L) (tendsto_map'_iff.2 h7)).comp tendsto_map)
  have t1 : Tendsto (fun x : ℝ => |τ x|) atTop atTop :=
    tendsto_abs_atTop_atTop.comp (tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop ha))
  have t2 : Tendsto (fun x : ℝ => |τ x|) atBot atTop :=
    tendsto_abs_atBot_atTop.comp (tendsto_atBot_add_const_right _ _ (tendsto_id.const_mul_atBot ha))
  have g1 := hlim atTop 0 inferInstance tendsto_abs_atTop_atTop t1 ang_top
  have g2 := hlim atBot _ inferInstance tendsto_abs_atBot_atTop t2 ang_bot
  rw [g1] at g2
  have g3 := congrArg Complex.im g2
  simp at g3

end IGBlueprint.Lib.N11_4Rdp
