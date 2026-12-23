import IGBlueprint.Lib.N64_3FinLcs
import IGBlueprint.Lib.N43_3FinInnC
import IGBlueprint.Lib.N43_2FinPol
import IGBlueprint.Lib.N43_2FinTal
import IGBlueprint.Lib.N42_4FinChd
import IGBlueprint.Lib.N49_2FinLwS
import IGBlueprint.Lib.N47_2FinPieRay

/-!
# Node 64.3: the root ray and the parent ray (`landStep`, `parentStep`, `stemStep`)

`stem_open`: a ray which lands stays in the half-plane before its end (for all `k < 4`; no simplicity is used).
`centered_root`: the outward field of the signed root field is the unsigned field lowered by half a period.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N64_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_2Fin (Lands Lv Xr R25.Repaired25_6 path_of_fine closeStep trk_fine lands_iff)
open IGBlueprint.Lib.N27_1Q3 (flat flat_valid)
open IGBlueprint.Lib.N43_3Fin (exists_clk whl whl_cont whl_zero whl_one whl_mid limit_whole limit_unique)

variable {k θ : ℝ} {b : Steps} {v : ℂ} {h : HField} {K : ℝ}

/-- **The closed ray stays in the half-plane before its end.** -/
theorem stem_open (hv : v ∈ H) (hG : Good k θ b v h) : (halfPath k θ b v h).openTrace ⊆ half := by
  obtain ⟨⟨hf, -⟩, q, hq, hl⟩ := hG
  have hP := path_of_fine hf
  have hw := hf.walks
  have hd : ∀ t ∈ Lv k θ b v h, ∀ s ≤ t, s ∈ Lv k θ b v h := fun t ⟨n, hn⟩ s hs => ⟨n, hs.trans hn⟩
  obtain ⟨φ, E, hc⟩ := exists_clk hP.ne hP.op hd
  have hcont := whl_cont hP (trk_fine hf 0).choose.bot (lands_iff.1 hl) hd hc
  have hlim := limit_whole hc hd hcont (T := Ray.endTime (around hWin v) (halfRay k θ b v h)) (fun n => ⟨n, le_rfl⟩)
    (fun a ha => by
      obtain ⟨N, hN⟩ := hw.level ha
      exact eventually_atTop.2 ⟨N, fun n hn => hN.trans_le ((strictMono_nat_of_lt_succ hw.strict).monotone hn)⟩)
    (G := Ray.geometry hWin v (halfRay k θ b v h)) (trk_fine hf)
  have e : halfPath k θ b v h = Curve.ofRaw (N43_3Fin.whole v (Xr k θ b v h) q φ hcont) :=
    limit_unique (Classical.epsilon_spec (p := fun c : Curve => directedLimit atTop (Ray.geometry hWin v (halfRay k θ b v h)) c)
      ⟨_, hlim⟩) hlim
  set g := N43_3Fin.whole v (Xr k θ b v h) q φ hcont with hg
  have g0 : g 0 = pt v := whl_zero
  have g1 : g 1 = q := whl_one
  have hL : 0 < Curve.clock g 1 := by
    by_contra h0
    have h1 := N43_1Fin.const_of_clock h0 1
    have h1 : g 1 = g 0 := h1
    rw [g0, g1] at h1
    rw [N17_2Far.isOpen_half.frontier_eq] at hq
    exact hq.2 (h1 ▸ ⟨v, hv, rfl⟩)
  rintro _ ⟨s, hs, rfl⟩
  obtain ⟨u, hu⟩ := N4_3Rep.Phi_surj g hL ⟨s, hs.1.le, hs.2.le⟩
  have hr : (Curve.ofRaw g).run s = g u := by
    have := N1_1.rep_ofRaw_Phi hL u
    rw [← this, hu]
    exact N1_2.run_eq_rep _ (⟨s, hs.1.le, hs.2.le⟩ : unitInterval)
  rw [e, hr]
  have hu1 : (u : ℝ) < 1 := lt_of_le_of_ne u.2.2 fun h2 => by
    have h3 : u = 1 := Subtype.ext h2
    rw [h3, N4_3Rep.Phi_one g hL] at hu
    exact hs.2.ne (congrArg Subtype.val hu).symm
  show whl v (Xr k θ b v h) q φ u ∈ half
  rcases u.2.1.eq_or_lt with h0 | h0
  · rw [← h0, whl_zero]; exact ⟨v, hv, rfl⟩
  · rw [whl_mid ⟨h0, hu1⟩]; exact ⟨_, hP.maps (hc.maps ⟨h0, hu1⟩), rfl⟩

/-- The law of the lowered unsigned field. -/
theorem root_law (hk : 0 < k) (s : Side) (c : ℝ) :
    (s.rootLaw K).map (fun h => shift h c) = (StepConstant (s.rootHeight K + c)).law := by
  have h1 : s.rootLaw K = (flat (s.rootHeight K)).law :=
    (N15_6.gffLaw_congr fun z hz => N43_2Fin.flat_mean' hk _ hz).symm
  rw [h1, N42_4Fin.law_height (flat_valid _)]; rfl

theorem const_valid (c : ℝ) : (StepConstant c).valid := flat_valid c

/-- From the constant steps to the unsigned field. -/
theorem root_ae (hk : 0 < k) (s : Side) (c : ℝ) {p : HField → Prop} (hp : ∀ᵐ g ∂(StepConstant (s.rootHeight K + c)).law, p g) :
    ∀ᵐ h ∂s.rootLaw K, p (shift h c) := by
  rw [← root_law (K := K) hk s c] at hp
  exact ae_of_ae_map (N14_1.measurable_shift_c c).aemeasurable hp

theorem flow_of {K : ℝ} (hK : narrow K) : flowing (dual K) ∧ 2 < dual K := by
  obtain ⟨h1, h2⟩ := hK
  have h0 : 0 < K := by linarith
  refine ⟨⟨div_pos (by norm_num) h0, ?_⟩, ?_⟩
  · show 16 / K < 4
    rw [div_lt_iff₀ h0]; linarith
  · show 2 < 16 / K
    rw [lt_div_iff₀ h0]; linarith

theorem I_H : Complex.I ∈ H := by show (0:ℝ) < Complex.I.im; simp

theorem neg_inv_H {u : ℂ} (hu : u ∈ H) : -u⁻¹ ∈ H := by
  show 0 < (-u⁻¹).im
  rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
  exact div_pos hu (Complex.normSq_pos.2 fun h => by rw [h] at hu; exact lt_irrefl (0:ℝ) hu)

/-- **The root ray lands**, outside of a null set. -/
theorem landStep : LandStep := by
  intro R K s θ hK A hA
  obtain ⟨hk, hk2⟩ := flow_of hK
  have hb := const_valid (s.rootHeight K + -period (dual K))
  refine root_ae (p := fun g => let a : Arrival := ⟨dual K, θ, StepConstant (s.rootHeight K - period (dual K)), Complex.I, g⟩
    a.regularHit ∧ a.x ∉ A ∧ a.stem.trace ⊆ closure half ∧ Good (dual K) θ a.b Complex.I a.h) hk.1 s (-period (dual K)) ?_
  rw [← sub_eq_add_neg] at hb ⊢
  filter_upwards [ae_good (θ := θ) hk hb I_H, N43_2Fin.poleStep N31_2Fin.n31_2 R (dual K) θ _ Complex.I hk hb I_H hk2 ⟨_, fun x _ => rfl⟩,
    N43_2Fin.nullStep N31_2Fin.n31_2 (dual K) θ _ Complex.I hk hb I_H A (by simp [StepConstant]) hA] with g h1 h2 h3
  obtain ⟨hP, q, hq, hl⟩ := h1
  obtain ⟨c1, c2, c3, -⟩ := closeStep Complex.I _ q I_H hP.1 hq hl
  obtain ⟨r, rfl⟩ := (N17_2Far.frontier_half_cases hq).resolve_left fun e => h2 (e ▸ hl)
  have hx : Arrival.x ⟨dual K, θ, StepConstant (s.rootHeight K - period (dual K)), Complex.I, g⟩ = r := by
    show (value (halfPath _ _ _ _ _).finish).re = r
    unfold halfPath
    rw [c2]; rfl
  refine ⟨⟨⟨c1, stem_open I_H ⟨hP, _, hq, hl⟩, ?_⟩, by simp [StepConstant]⟩, ?_, c3, hP, _, hq, hl⟩
  · rw [hx]; exact c2
  · rw [hx]; exact fun h => h3 r h hl

/-- **The parent ray**, for all words. -/
theorem parent_ae (w : Word) (θ : ℝ) (hK : narrow K) {u : ℂ} (hu : u ∈ H) : ∀ᵐ g ∂w.field K,
    Good (dual K) (θ - π) (w.outerSteps K) (-u⁻¹) (centeredOut (dual K) g) := by
  obtain ⟨h1, h2⟩ := N47_2Fin.Pie.out_law K w
  have h3 := ae_good (θ := θ - π) (flow_of hK).1 (N47_2Fin.outerSteps_valid K w) (neg_inv_H hu)
  rw [← h2] at h3
  exact ae_of_ae_map h1 h3

theorem parentStep : ParentStep := fun _ w θ hK _ _ hu => parent_ae w θ hK hu

theorem arg_neg_inv {z : ℂ} (hz : z ∈ H) : (-z⁻¹).arg = π - z.arg := by
  have h0 : 0 < z.im := hz
  have h1 : (z⁻¹).im < 0 := by
    rw [Complex.inv_im]; exact div_neg_of_neg_of_pos (neg_lt_zero.2 h0) (Complex.normSq_pos.2 fun h => by rw [h] at h0; exact lt_irrefl (0:ℝ) h0)
  rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg h1, Complex.arg_inv, ite_eq_right]
  · ring
  · intro h
    have := (Complex.arg_eq_pi_iff.1 h).2
    exact h0.ne' this

theorem pull_const (c : ℝ) (h : HField) : pullAdd hWin (fun z => z) (fun _ => -c) h = shift h (-c) := by
  have h1 := N21_2Fin.pullAdd_shift (U := hWin) (V := hWin) (f := fun z => z) (g := fun _ => 0) (g' := fun _ => -c) differentiableOn_id
    (injOn_id _) (fun _ hz => hz) continuousOn_const 0 c (fun _ _ => (zero_sub c).symm) h
  have h0 : shift h 0 = h := N25_2.fld_ext fun φ => by rw [N25_2Pin.shift_apply, zero_mul, add_zero]
  rw [h0, zero_sub, N27_3Fin.pullAdd_self le_rfl] at h1
  rw [h1, IGBlueprint.Lib.N21_2.restrictField_self]

/-- **The outward field of the signed root field.** -/
theorem centered_root (h : HField) : centeredOut (dual K) (rootSigned K 0 h) = shift h (-(π * chi (dual K))) := by
  have hinv : ∀ z ∈ H, z ≠ 0 := fun z hz h => by rw [h] at hz; exact lt_irrefl (0:ℝ) hz
  have harg : ContinuousOn Complex.arg H := fun z hz =>
    (Complex.continuousAt_arg (Or.inr (show (0 : ℝ) < z.im from hz).ne')).continuousWithinAt
  have hd : DifferentiableOn ℂ (fun z : ℂ => z⁻¹) H := differentiableOn_id.inv hinv
  have hi : InjOn (fun z : ℂ => z⁻¹) H := inv_injective.injOn
  have h1 := N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) (W := hWin) (f := fun z => ((0:ℝ) : ℂ) - z⁻¹) (g := fun z => -z⁻¹)
    (a := fun z => 2 * chi (dual K) * z.arg - period (dual K)) (b := fun z => chi (dual K) * (2 * z.arg - π)) (hd.const_sub _)
    (fun z hz w hw e => hi hz hw (sub_right_injective e)) (fun z hz => by
      show ((0:ℝ) : ℂ) - z⁻¹ ∈ H
      rw [Complex.ofReal_zero, zero_sub]; exact neg_inv_H hz)
    ((continuousOn_const.mul harg).sub continuousOn_const) hd.neg (fun z hz w hw e => hi hz hw (neg_injective e)) (fun z hz => neg_inv_H hz)
    (continuousOn_const.mul ((continuousOn_const.mul harg).sub continuousOn_const)) h
  show pullAdd hWin _ _ (-(-pullAdd hWin _ _ h)) = _
  rw [neg_neg]
  refine h1.trans ((N14_1.pullAdd_congrOn (fun z hz => ?_) (fun z hz => ?_) h).trans (pull_const (π * chi (dual K)) h))
  · show ((0:ℝ) : ℂ) - (-z⁻¹)⁻¹ = z
    rw [Complex.ofReal_zero, zero_sub, inv_neg, inv_inv, neg_neg]
  · show 2 * chi (dual K) * (-z⁻¹).arg - period (dual K) + chi (dual K) * (2 * z.arg - π) = -(π * chi (dual K))
    rw [arg_neg_inv hz]; unfold period; ring

/-- **The first stems of the banks are the root rays.** -/
theorem stemStep : StemStep := by
  intro hS K s t hK
  obtain ⟨hk, -⟩ := flow_of hK
  have hK0 : 0 < K := by linarith [hK.1]
  have e0 : -Complex.I⁻¹ = Complex.I := by rw [Complex.inv_I, neg_neg]
  have hL : HasLawOn (s.rootLaw K) (rootSigned K 0) ((s.rootWord K).field K) := N49_2Fin.law_root hK0 0
  have h1 := hS K s hK
  have hw := parent_ae (s.rootWord K) (t.θ + π) hK I_H
  rw [← hL.2] at h1 hw
  have hb := const_valid (s.rootHeight K + -period (dual K))
  have h3 := root_ae hk.1 s (-period (dual K)) (ae_good (θ := t.θ + π) hk hb I_H)
  filter_upwards [ae_of_ae_map hL.1 h1, ae_of_ae_map hL.1 hw, h3] with h a1 a2 a3
  have a1 := a1 t
  show ((geometricBanks K (s.rootWord K) (-Complex.I⁻¹) (rootSigned K 0 h) t).map _).through _ = _
  rw [e0, a1]
  show halfPath (dual K) (t.θ + π - π) _ (-Complex.I⁻¹) (centeredOut (dual K) (rootSigned K 0 h)) = _
  rw [e0] at a2 ⊢
  refine (angleStep (dual K) _ _ _ _ Complex.I _ _ hk I_H a2 a3 ?_).trans rfl
  rw [centered_root, N25_2Pin.shift_shift, N25_2Pin.shift_shift]
  congr 1
  unfold period; ring

end IGBlueprint.Lib.N64_3Fin
