import IGBlueprint.Lib.N79_1RulLauHul

/-!
# `EdgeFieldStep`: some constant value at the wall, also at contacts

`some_value`: let a half disc lie off the hull at the time `t`, with its wall on the path before `t`, and let the wall enter the open half-plane in each
interval. Then the field has one constant boundary value near the centre of the half disc, read at each wall point near the centre. The wall may touch the real line at the centre.

No weight of the word sits near the image of the centre: beyond the image of a weight all real points are images of live real points (`Drv.surj`), but the wall
has points in the open half-plane there.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1Rul.Lau

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N62_8Fin IGBlueprint.Lib.N27_4Fin IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N59_2Fin
open IGBlueprint.Lib.N7_3Fin

variable {w : Word} {a : Stage} {t : ℝ≥0}

/-- Two lifts of one derivative differ by whole turns. -/
theorem lift_turn {U : Set ℂ} (hU : IsPreconnected U) {f : ℂ → ℂ} {α β : ℂ → ℝ} (hα : Lift U f α) (hβ : Lift U f β) (hne : U.Nonempty) :
    ∃ n : ℤ, ∀ z ∈ U, α z = β z + n * (2 * π) := by
  obtain ⟨z₀, hz₀⟩ := hne
  have h1 : ∀ z ∈ U, ∃ j : ℤ, α z - β z = j * fullTurn := fun z hz => N27_3Fin.argOf_diff (hα.2 z hz) (hβ.2 z hz)
  obtain ⟨n, hn⟩ := h1 z₀ hz₀
  refine ⟨n, fun z hz => ?_⟩
  have h2 := N29_1.connected_turn_constant hU (hα.1.sub hβ.1) h1 hz hz₀
  have h3 : α z - β z = n * fullTurn := h2.trans hn
  unfold fullTurn at h3; linarith

/-- Beyond a weight of the word at the time `t` the zipper is real. -/
theorem beyond_real (hw : w.ordered) (h : Reg w a) (ht0 : 0 < t) (ht : (t : ℝ≥0∞) ≤ a.life) {e : Side} {m : ℝ × ℝ}
    (hm : m ∈ (a.reword w t).atSide e) {y : ℝ} (hy : e.sign * m.1 < e.sign * y) : (zipMap a t (y : ℂ)).im = 0 := by
  obtain ⟨W, -, hd, -, -, h3, h4, -⟩ := h.alive ht0 ht
  rw [h4, atSide_pushed] at hm
  obtain ⟨m', hm', rfl⟩ := List.mem_map.1 hm
  obtain ⟨z, -, ha, he⟩ := hd.surj (ordered_side hw hm') hy
  have h6 := h3 z ha
  rw [he] at h6
  have h8 : zipMap a t (y : ℂ) = (z : ℂ) := OnePoint.coe_injective ((pt_zip (h.geo ht0 ht) (real_mem_Hbar y)).trans h6)
  rw [h8, Complex.ofReal_im]

/-- The weight up to a point is constant on an interval without weights. -/
theorem cum_const {v : Word} (hv : v.ordered) {e : Side} {x y q q' : ℝ} (h : ∀ m ∈ v.atSide e, m.1 ∉ Ioo x y) (hs : ∀ z ∈ Ioo x y, 0 < e.sign * z)
    (hq : q ∈ Ioo x y) (hq' : q' ∈ Ioo x y) : v.cum e |q| = v.cum e |q'| := by
  unfold Word.cum
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := List.get_mem (v.atSide e) i
  generalize (v.atSide e).get i = m at hi
  have h1 := h m hi
  have h0 := ordered_side hv hi
  have key : ∀ {q q' : ℝ}, q ∈ Ioo x y → q' ∈ Ioo x y → |m.1| ≤ |q| → |m.1| ≤ |q'| := fun {q q'} hq hq' h2 => by
    by_contra h3
    push Not at h3
    have e1 := hs q hq
    have e2 := hs q' hq'
    refine h1 ?_
    have a1 : |m.1| = e.sign * m.1 := by rw [← side_abs e, abs_of_nonneg h0]
    have a2 : |q| = e.sign * q := by rw [← side_abs e, abs_of_pos e1]
    have a3 : |q'| = e.sign * q' := by rw [← side_abs e, abs_of_pos e2]
    rw [a1, a2] at h2; rw [a1, a3] at h3
    cases e <;> simp only [Side.sign] at h2 h3 <;> constructor <;> linarith [hq.1, hq.2, hq'.1, hq'.2]
  by_cases h2 : |m.1| ≤ |q|
  · rw [ite_eq_left h2, ite_eq_left (key hq hq' h2)]
  · rw [ite_eq_right h2, ite_eq_right fun h3 => h2 (key hq' hq h3)]

variable {k : ℝ} {g : HField}

/-- **Some constant value**, the same at all wall points near the centre. -/
theorem some_value (hw : w.ordered) (h : Reg w a) (ht0 : 0 < t) (htl : (t : ℝ≥0∞) < a.life) (hR : Reads k (a.reword w t) (a.active k g t))
    {Φ : ℂ → ℂ} {α : ℂ → ℝ} {r : ℝ} (hr : 0 < r) (hc : ContinuousOn Φ (base r)) (hi : InjOn Φ (base r)) (hd : DifferentiableOn ℂ Φ (halfDisk r))
    (hα : Lift (halfDisk r) Φ α) (hm : MapsTo Φ (halfDisk r) (H \ QuantumZipper.fwdHull a.toDrive.realDriver t))
    (hwall : ∀ x ∈ Ioo (-r) r, ∃ u < t, Φ (x : ℝ) = a.η u)
    (hup : ∀ x ∈ Ioo (-r) r, ∀ y ∈ Ioo (-r) r, x < y → ∃ z ∈ Ioo x y, 0 < (Φ (z : ℝ)).im) :
    ∃ v : ℝ, ∃ δ ∈ Ioc 0 (r / 2), ∀ x ∈ Ioo (-δ) δ, ∃ r' ∈ Ioc 0 δ,
      boundaryValue (coordField (hCap r') (fun z => Φ (z + (x : ℂ))) (fun z => α (z + (x : ℂ))) (chi k) g) (Ioo (-r') r') v := by
  have ht := htl.le
  have hP := zip_plate h ht0 ht
  have hR0 : ∀ {δ x : ℝ}, (x : ℂ) ∈ ball ((0 : ℝ) : ℂ) δ ↔ x ∈ Ioo (-δ) δ := fun {δ x} => by
    rw [ofReal_mem_ball, sub_zero, abs_lt]; rfl
  have hK : ∀ v ≤ t, a.η v ∉ H \ QuantumZipper.fwdHull a.toDrive.realDriver t := fun v hv h1 => by
    exact h1.2 (trace_sub_hull (N10_4Fin.hull_fill h.gen htl) ⟨v, ⟨bot_le, hv⟩, rfl⟩ h1.1)
  -- the germ
  obtain ⟨G, δ, hδ, hδr, hG, hGe, hGl, hGf, hGd⟩ := (flap h ht0 ht).collar (ψ := Φ) (p := 0) (r := r) hr
    (by rw [← base_ball]; exact hc) (by rw [← half_eq]; exact hd) (by rw [← half_eq]; exact hm)
    (by rw [← half_eq]; exact hi.mono half_base)
    (fun y hy => by
      obtain ⟨u, hu, e⟩ := hwall y (hR0.1 hy)
      rw [e]; exact hK u hu.le)
  have hsm : ∀ x ∈ Ioo (-δ) δ, x ∈ Ioo (-r) r := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h0δ : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ⟩
  have hGF : ∀ z ∈ base δ, zipMap a t (G z) = Φ z := fun z hz => hGf z (by rw [base_ball] at hz; exact hz.1) hz.1
  set q : ℝ → ℝ := fun x => (G x).re with hq
  have hGq : ∀ x ∈ Ioo (-δ) δ, G x = (q x : ℂ) := fun x hx => Complex.ext (by simp [hq]) (by simp [hG.real x (hR0.2 hx)])
  have hzq : ∀ x ∈ Ioo (-δ) δ, zipMap a t (q x : ℂ) = Φ (x : ℝ) := fun x hx => by rw [← hGq x hx, hGF x (mem_base hx)]
  have hmono : StrictMonoOn q (Ioo (-δ) δ) := by
    have := strictMono_re hG hGd
    rwa [zero_sub, zero_add] at this
  have hqc : ContinuousOn q (Ioo (-δ) δ) :=
    Complex.continuous_re.comp_continuousOn (hG.diff.continuousOn.comp (by fun_prop) fun x hx => hR0.2 hx)
  obtain ⟨e, he⟩ := side_const hδ hqc fun x hx h1 => by
    have h2 := hzq x hx
    obtain ⟨u, hu, h3⟩ := hwall x (hsm x hx)
    rw [h1, Complex.ofReal_zero, zip_tip h ht0 ht, h3] at h2
    exact hu.ne' (h.inj ht ((ENNReal.coe_le_coe.2 hu.le).trans ht) h2)
  -- an interval around the image of the centre
  have hhalf : ∀ x ∈ Icc (-(δ / 2)) (δ / 2), x ∈ Ioo (-δ) δ := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have m1 : -(δ / 2) ∈ Ioo (-δ) δ := ⟨by linarith, by linarith⟩
  have m2 : δ / 2 ∈ Ioo (-δ) δ := ⟨by linarith, by linarith⟩
  set J := Ioo (q (-(δ / 2))) (q (δ / 2)) with hJ
  have hJq : ∀ y ∈ J, ∃ x ∈ Ioo (-δ) δ, q x = y := fun y hy => by
    obtain ⟨x, hx, e⟩ := intermediate_value_Icc (by linarith : -(δ / 2) ≤ δ / 2) (hqc.mono hhalf) (Ioo_subset_Icc_self hy)
    exact ⟨x, hhalf x hx, e⟩
  have hq0 : q 0 ∈ J := ⟨hmono m1 h0δ (by linarith), hmono h0δ m2 (by linarith)⟩
  have hJs : ∀ y ∈ J, 0 < e.sign * y := fun y hy => by obtain ⟨x, hx, rfl⟩ := hJq y hy; exact he x hx
  have hfree : ∀ m ∈ (a.reword w t).atSide e, m.1 ∉ J := fun m hme hmJ => by
    obtain ⟨x, hx, e1⟩ := hJq _ hmJ
    obtain ⟨x', hx', h1, h2⟩ : ∃ x' ∈ Ioo (-δ) δ, e.sign * q x < e.sign * q x' ∧ 0 < (Φ (x' : ℝ)).im := by
      cases e
      · obtain ⟨z, hz, h3⟩ := hup ((-δ + x) / 2) (hsm _ ⟨by linarith [hx.1], by linarith [hx.1, hx.2]⟩) x (hsm x hx) (by linarith [hx.1])
        have hz' : z ∈ Ioo (-δ) δ := ⟨by linarith [hx.1, hz.1], hz.2.trans hx.2⟩
        have := hmono hz' hx hz.2
        exact ⟨z, hz', by simp only [Side.sign]; linarith, h3⟩
      · obtain ⟨z, hz, h3⟩ := hup x (hsm x hx) ((x + δ) / 2) (hsm _ ⟨by linarith [hx.1, hx.2], by linarith [hx.2]⟩) (by linarith [hx.2])
        have hz' : z ∈ Ioo (-δ) δ := ⟨hx.1.trans hz.1, by linarith [hx.2, hz.2]⟩
        have := hmono hx hz' hz.1
        exact ⟨z, hz', by simp only [Side.sign]; linarith, h3⟩
    rw [e1] at h1
    have h4 := beyond_real hw h ht0 ht hme h1
    rw [hzq x' hx'] at h4
    exact h2.ne' h4
  have hord : (a.reword w t).ordered := by
    obtain ⟨W, -, -, -, -, -, -, h5⟩ := h.alive ht0 ht
    exact h5 hw
  have hread := hR e J ((a.reword w t).cum e |q 0|) ⟨isOpen_Ioo, ⟨⟨_, hq0⟩, isPreconnected_Ioo⟩, fun y hy => hJs y hy, fun y hy =>
    cum_const hord hfree hJs hy hq0⟩
  have hco : coordField hWin (zipMap a t) (zipArg a t) (chi k) g = a.active k g t := by
    refine N4_6FieldRead.pullAdd_congr_on g (fun z hz => zip_eq h ht hz) fun z _ => ?_
    simp only [zipArg]; ring
  rw [← hco] at hread
  -- the lift
  have hsub : halfDisk δ ⊆ halfDisk r := half_mono hδr
  have hbb : halfDisk δ ⊆ ball ((0 : ℝ) : ℂ) δ := by rw [half_eq]; exact inter_subset_left
  have hGH : MapsTo G (halfDisk δ) H := fun z hz => im_pos_of_re hG hGd (hbb hz) hz.1
  have hGdz : ∀ z ∈ halfDisk δ, DifferentiableAt ℂ G z := fun z hz => hG.diff.differentiableAt (isOpen_ball.mem_nhds (hbb hz))
  have hcd : ContinuousOn (deriv G) (halfDisk δ) := ((hG.diff.deriv isOpen_ball).continuousOn).mono hbb
  have hL2 : Lift (halfDisk δ) Φ fun z => zipArg a t (G z) + (deriv G z).arg := by
    refine ⟨(hP.lift.1.comp (hG.diff.continuousOn.mono hbb) hGH).add fun z hz =>
      (Complex.continuousAt_arg (Or.inl (hGd z (hbb hz)))).comp_continuousWithinAt (hcd z hz), fun z hz => ?_⟩
    have h1 : deriv Φ z = deriv (zipMap a t) (G z) * deriv G z := by
      have h2 : Φ =ᶠ[𝓝 z] zipMap a t ∘ G := by
        filter_upwards [(half_open δ).mem_nhds hz] with y hy using (hGF y (half_base hy)).symm
      rw [h2.deriv_eq, deriv_comp z (hP.hol.differentiableAt (isOpen_uh.mem_nhds (hGH hz))) (hGdz z hz)]
    rw [h1]
    refine N27_3Fin.argOf_mul (hP.lift.2 _ (hGH hz)) (N27_1Fin.argOf_arg fun h0 => ?_)
    have := hGd z (hbb hz)
    rw [h0] at this; exact lt_irrefl _ this
  obtain ⟨n, hn⟩ := lift_turn (half_convex δ).isPreconnected ⟨hα.1.mono hsub, fun z hz => hα.2 z (hsub hz)⟩ hL2 (half_nonempty hδ)
  -- the reading
  refine ⟨e.sign * lam k * (1 + (a.reword w t).cum e |q 0|) - chi k * (n * (2 * π)), δ / 2, ⟨by linarith, by linarith⟩, fun x hx => ?_⟩
  have hxδ : x ∈ Ioo (-δ) δ := hhalf x (Ioo_subset_Icc_self hx)
  have hqx : q x ∈ J := ⟨hmono m1 hxδ hx.1, hmono hxδ m2 hx.2⟩
  have hδ2 : 0 < δ / 2 := by linarith
  have hsh : ∀ z ∈ ball ((0 : ℝ) : ℂ) (δ / 2), z + (x : ℂ) ∈ ball ((0 : ℝ) : ℂ) δ := fun z hz => by
    rw [Complex.ofReal_zero, mem_ball_zero_iff] at hz ⊢
    have h1 : ‖(x : ℂ)‖ < δ / 2 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_lt.2 hx
    exact (norm_add_le _ _).trans_lt (by linarith)
  have hder : ∀ z : ℂ, deriv (fun z => G (z + (x : ℂ))) z = deriv G (z + x) := fun z => deriv_comp_add_const _ _ _
  have hshH : ∀ z ∈ halfDisk (δ / 2), z + (x : ℂ) ∈ halfDisk δ := fun z hz => by
    have h1 := hsh z (by rw [Complex.ofReal_zero]; exact hz.2)
    rw [Complex.ofReal_zero] at h1
    exact ⟨by show 0 < (z + (x : ℂ)).im; rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hz.1, h1⟩
  have hG' : RH (fun z => G (z + (x : ℂ))) 0 (δ / 2) := ⟨hG.diff.comp (by fun_prop) hsh, fun y hy => by
    have h1 := hG.real (y + x) (by rw [Complex.ofReal_add]; exact hsh _ hy)
    rwa [Complex.ofReal_add] at h1⟩
  obtain ⟨Ψ, r₀, ρ₀, hr₀, -, gm⟩ := N59_2Fin.exists_germ hδ2 hG'
    (fun z hz h1 => hGl _ (hsh z hz) (by rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact h1))
    (fun z hz => by rw [hder]; exact hGd _ (hsh z hz))
  rw [Complex.ofReal_zero, zero_add] at gm
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.isOpen_iff.1 (isOpen_Ioo : IsOpen J) _ hqx
  rw [Real.ball_eq_Ioo] at hball
  obtain ⟨r', hr', hv⟩ := germ_read hP hread hr₀ gm hε₀ hball hδ2 n (F' := fun z => Φ (z + (x : ℂ))) (L' := fun z => α (z + (x : ℂ)))
    (fun z hz => (hGF _ (half_base (hshH z hz))).symm) (fun z hz => by rw [hder]; rw [hn _ (hshH z hz)]; ring)
  exact ⟨r', ⟨hr'.1, hr'.2⟩, hv⟩

end IGBlueprint.Lib.N79_1Rul.Lau
