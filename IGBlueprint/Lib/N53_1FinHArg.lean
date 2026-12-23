import IGBlueprint.Lib.N53_1FinHLen
import IGBlueprint.Lib.N48_1FinLens

/-!
# Node 53.1, `HitStep`: the argument of a half disk seen in two lenses

`Nm`: the argument of the derivative, read in the chart of a lens. `nm_eq`: it is the same for two lenses with one secant argument on the wall.
`read_seen`: the bank mark, read in a lens.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_7Fin (LiftOK mem_clH H_sub)
open IGBlueprint.Lib.N63_3Fin (Gm)
open IGBlueprint.Lib.N46_2Fin (Ready slitMap slitLift slitField)

variable {l l' : Lens} {F G G' : ℂ → ℂ} {y₀ y₀' R : ℝ}

/-- The divided difference of a map with a derivative in the right half-plane. -/
theorem quot_pos (hd : DifferentiableOn ℂ G (ball 0 R)) (hre : ∀ z ∈ ball (0 : ℂ) R, 0 < (deriv G z).re) {z w : ℂ} (hz : z ∈ ball (0 : ℂ) R)
    (hw : w ∈ ball (0 : ℂ) R) (hne : z ≠ w) : 0 < ((G w - G z) / (w - z)).re := by
  have h0 : w - z ≠ 0 := sub_ne_zero.2 hne.symm
  have hm : ∀ t ∈ Icc (0 : ℝ) 1, z + t * (w - z) ∈ ball (0 : ℂ) R := fun t ht => by
    have := (convex_ball (0 : ℂ) R).add_smul_sub_mem hz hw ht
    simpa using this
  set φ : ℝ → ℝ := fun t => ((G (z + t * (w - z)) - G z) / (w - z)).re with hφ
  have hD : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (deriv G (z + t * (w - z))).re t := fun t ht => by
    have h1 : HasDerivAt G (deriv G (z + t * (w - z))) (z + t * (w - z)) := (hd.differentiableAt (isOpen_ball.mem_nhds (hm t ht))).hasDerivAt
    have h2 : HasDerivAt (fun s : ℂ => z + s * (w - z)) (w - z) (t : ℂ) := by
      simpa using ((hasDerivAt_id (t : ℂ)).mul_const (w - z)).const_add z
    have h3 := ((HasDerivAt.comp (t : ℂ) h1 h2).sub_const (G z)).div_const (w - z)
    rw [mul_div_cancel_right₀ _ h0] at h3
    exact h3.real_of_complex
  obtain ⟨t, ht, h1⟩ := exists_hasDerivAt_eq_slope φ (fun t => (deriv G (z + t * (w - z))).re) zero_lt_one
    (fun t ht => (hD t ht).continuousAt.continuousWithinAt) fun t ht => hD t (Ioo_subset_Icc_self ht)
  have h2 : φ 0 = 0 := by simp [hφ]
  have h3 : φ 1 = ((G w - G z) / (w - z)).re := by simp [hφ]
  rw [h2, h3, sub_zero, sub_zero, div_one] at h1
  rw [← h1]; exact hre _ (hm t (Ioo_subset_Icc_self ht))

/-- The argument of the derivative, read in the chart of the lens. -/
def Nm (l : Lens) (y₀ : ℝ) (G : ℂ → ℂ) (z : ℂ) : ℝ := l.argument ((y₀ : ℂ) + G z) + (deriv G z).arg

theorem hd_sub : halfDisk R ⊆ Hd R := fun z hz => ⟨hz.2, le_of_lt (show 0 < z.im from hz.1)⟩

theorem Seen.up (S : Seen l F y₀ G R) {z : ℂ} (hz : z ∈ halfDisk R) : (y₀ : ℂ) + G z ∈ H := by
  show 0 < ((y₀ : ℂ) + G z).im
  have : 0 < (G z).im := S.gm.up hz
  simpa using this

theorem Seen.nm_lift (hv : l.valid) (hL : LiftOK l) (S : Seen l F y₀ G R) (hre : ∀ z ∈ ball (0 : ℂ) R, 0 < (deriv G z).re) :
    Lift (halfDisk R) F (Nm l y₀ G) := by
  obtain ⟨h1, h2⟩ := N34_5FinDsk.arg_lens hv
  have hb : halfDisk R ⊆ ball (0 : ℂ) R := fun z hz => hz.2
  have ho := hdo R
  have hG := S.gm.diff.mono hb
  refine ⟨?_, fun z hz => ?_⟩
  · refine (h1.comp (continuousOn_const.add hG.continuousOn) fun z hz => S.up hz).add ?_
    intro z hz
    refine ContinuousAt.comp_continuousWithinAt (g := Complex.arg) (f := deriv G) (Complex.continuousAt_arg (Or.inl (hre z hz.2))) ?_
    exact ((S.gm.diff.deriv isOpen_ball).continuousOn.mono hb) z hz
  · have e : F =ᶠ[𝓝 z] l.liftMap ∘ fun z => (y₀ : ℂ) + G z := by
      filter_upwards [ho.mem_nhds hz] with w hw using (S.eq w (hd_sub hw)).symm
    have h3 : HasDerivAt (fun z => (y₀ : ℂ) + G z) (deriv G z) z := ((hG.differentiableAt (ho.mem_nhds hz)).hasDerivAt).const_add _
    have h4 := (hL.diff.differentiableAt (N27_1Fin.isOpen_H.mem_nhds (S.up hz))).hasDerivAt
    rw [e.deriv_eq, (h4.comp z h3).deriv]
    exact N27_3Fin.argOf_mul (h2 _ (S.up hz)) (N27_3Fin.argOf_arg fun h => by have := hre z hz.2; rw [h] at this; simp at this)

/-- The pairs of points of a half disk from left to right. -/
def Prs (R : ℝ) : Set (ℂ × ℂ) := {q | q.1 ∈ Hd R ∧ q.2 ∈ Hd R ∧ q.1.re < q.2.re}

theorem prs_convex (R : ℝ) : Convex ℝ (Prs R) := by
  have h1 : Convex ℝ (Hd R) := (convex_ball 0 R).inter (convex_halfSpace_im_ge 0)
  rintro x ⟨a1, a2, a3⟩ y ⟨b1, b2, b3⟩ s t hs ht hst
  refine ⟨h1 a1 b1 hs ht hst, h1 a2 b2 hs ht hst, ?_⟩
  simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul]
  rcases hs.eq_or_lt with rfl | hs
  · obtain rfl : t = 1 := by linarith
    simpa using b3
  · nlinarith [mul_lt_mul_of_pos_left a3 hs, mul_le_mul_of_nonneg_left b3.le ht]

/-- The secant argument in the chart of the lens. -/
def Sc (l : Lens) (y₀ : ℝ) (G : ℂ → ℂ) (q : ℂ × ℂ) : ℝ :=
  l.turn ((y₀ : ℂ) + G q.1) ((y₀ : ℂ) + G q.2) + ((G q.2 - G q.1) / (q.2 - q.1)).arg

theorem Seen.sc_cont (hv : l.valid) (S : Seen l F y₀ G R) (hre : ∀ z ∈ ball (0 : ℂ) R, 0 < (deriv G z).re) : ContinuousOn (Sc l y₀ G) (Prs R) := by
  have hG := S.gm.diff.continuousOn
  have g1 : ContinuousOn (fun q : ℂ × ℂ => G q.1) (Prs R) := hG.comp continuousOn_fst fun q hq => hq.1.1
  have g2 : ContinuousOn (fun q : ℂ × ℂ => G q.2) (Prs R) := hG.comp continuousOn_snd fun q hq => hq.2.1.1
  have hne : ∀ q ∈ Prs R, q.1 ≠ q.2 := fun q hq h => (h ▸ hq.2.2).false
  refine ContinuousOn.add ?_ ?_
  · refine hv.2.2.2.2.1.comp ((continuousOn_const.add g1).prodMk (continuousOn_const.add g2)) fun q hq => ⟨S.dom _ hq.1, S.dom _ hq.2.1, fun h => ?_⟩
    exact hne q hq (S.gm.inj hq.1.1 hq.2.1.1 (add_left_cancel h))
  · intro q hq
    refine ContinuousAt.comp_continuousWithinAt (g := Complex.arg) (f := fun q : ℂ × ℂ => (G q.2 - G q.1) / (q.2 - q.1))
      (Complex.continuousAt_arg (Or.inl (quot_pos S.gm.diff hre hq.1.1 hq.2.1.1 (hne q hq)))) ?_
    exact ((g2.sub g1).div (continuousOn_snd.sub continuousOn_fst) fun q hq => sub_ne_zero.2 (hne q hq).symm) q hq

theorem Seen.sc_arg (hv : l.valid) (S : Seen l F y₀ G R) (hre : ∀ z ∈ ball (0 : ℂ) R, 0 < (deriv G z).re) {q : ℂ × ℂ} (hq : q ∈ Prs R) :
    ArgOf (Sc l y₀ G q) ((F q.2 - F q.1) / (q.2 - q.1)) := by
  have hne : q.1 ≠ q.2 := fun h => (h ▸ hq.2.2).false
  have h1 : (y₀ : ℂ) + G q.1 ≠ (y₀ : ℂ) + G q.2 := fun h => hne (S.gm.inj hq.1.1 hq.2.1.1 (add_left_cancel h))
  have h2 := (hv.2.2.2.2.2 _ (S.dom _ hq.1) _ (S.dom _ hq.2.1) h1).1
  have h3 := quot_pos S.gm.diff hre hq.1.1 hq.2.1.1 hne
  have h6 : (G q.2 - G q.1) / (q.2 - q.1) ≠ 0 := fun h => by rw [h] at h3; simp at h3
  have h4 := N27_3Fin.argOf_mul h2 (N27_3Fin.argOf_arg h6)
  have h5 : G q.2 - G q.1 ≠ 0 := sub_ne_zero.2 fun h => h1 (by rw [h])
  rw [S.eq _ hq.1, S.eq _ hq.2.1, add_sub_add_left_eq_sub, div_mul_div_cancel₀ h5] at h4
  exact h4

/-- The secants tend to the derivative. -/
theorem Seen.sc_lim (hv : l.valid) (S : Seen l F y₀ G R) (hre : ∀ z ∈ ball (0 : ℂ) R, 0 < (deriv G z).re) {z : ℂ} (hz : z ∈ halfDisk R) :
    Tendsto (fun ε : ℝ => Sc l y₀ G (z, z + ε)) (𝓝[>] 0) (𝓝 (Nm l y₀ G z)) := by
  have hzb : z ∈ ball (0 : ℂ) R := hz.2
  have hGz := S.gm.diff.differentiableAt (isOpen_ball.mem_nhds hzb)
  have h1 : Tendsto (fun ε : ℝ => z + (ε : ℂ)) (𝓝[>] 0) (𝓝[≠] z) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun ε : ℝ => z + (ε : ℂ) := by fun_prop
      have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have : (0 : ℝ) < ε := hε
      simp [this.ne']
  have h2 : Tendsto (fun w => (y₀ : ℂ) + G w) (𝓝[≠] z) (𝓝[≠] ((y₀ : ℂ) + G z)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(hGz.continuousAt.const_add _).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ball.mem_nhds hzb)] with w hw hw' h
    exact hw (S.gm.inj hw' hzb (add_left_cancel h))
  have h3 := ((N36_2Fin.arg_tend hv (S.up hz)).comp h2).comp h1
  have h4 : Tendsto (fun w => (G w - G z) / (w - z)) (𝓝[≠] z) (𝓝 (deriv G z)) := by
    have := hasDerivAt_iff_tendsto_slope.1 hGz.hasDerivAt
    refine this.congr fun w => ?_
    rw [slope_def_field]
  exact h3.add (((Complex.continuousAt_arg (Or.inl (hre z hzb))).tendsto.comp h4).comp h1)

/-- **Two lenses with one secant argument on the wall read the same argument.** -/
theorem nm_eq (hv : l.valid) (hv' : l'.valid) (S : Seen l F y₀ G R) (S' : Seen l' F y₀' G' R) (hre : ∀ z ∈ ball (0 : ℂ) R, 0 < (deriv G z).re)
    (hre' : ∀ z ∈ ball (0 : ℂ) R, 0 < (deriv G' z).re) {x₁ x₂ : ℝ} (h1 : |x₁| < R) (h2 : |x₂| < R) (h12 : x₁ < x₂)
    (he : l.turn ((y₀ : ℂ) + G x₁) ((y₀ : ℂ) + G x₂) = l'.turn ((y₀' : ℂ) + G' x₁) ((y₀' : ℂ) + G' x₂)) :
    ∀ z ∈ halfDisk R, Nm l y₀ G z = Nm l' y₀' G' z := by
  have hx : ∀ x : ℝ, |x| < R → (x : ℂ) ∈ Hd R := fun x h => ⟨by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact h, by simp⟩
  have hp : ((x₁ : ℂ), (x₂ : ℂ)) ∈ Prs R := ⟨hx _ h1, hx _ h2, by simpa using h12⟩
  have hreal : ∀ {G : ℂ → ℂ}, Gm G R → (∀ z ∈ ball (0 : ℂ) R, 0 < (deriv G z).re) → ((G x₂ - G x₁) / ((x₂ : ℂ) - x₁)).arg = 0 := fun {G} hG hr => by
    have h3 := quot_pos hG.diff hr (hx _ h1).1 (hx _ h2).1 (by exact_mod_cast h12.ne)
    have e1 : G x₁ = ((G x₁).re : ℂ) := Complex.ext (by simp) (by simpa using (hG.real x₁ h1).1)
    have e2 : G x₂ = ((G x₂).re : ℂ) := Complex.ext (by simp) (by simpa using (hG.real x₂ h2).1)
    rw [e1, e2] at h3 ⊢
    have e3 : (((G x₂).re : ℂ) - ((G x₁).re : ℂ)) / ((x₂ : ℂ) - x₁) = ((((G x₂).re - (G x₁).re) / (x₂ - x₁) : ℝ) : ℂ) := by push_cast; rfl
    rw [e3] at h3 ⊢
    rw [Complex.ofReal_re] at h3
    exact Complex.arg_ofReal_of_nonneg h3.le
  have h0 : Sc l y₀ G (x₁, x₂) - Sc l' y₀' G' (x₁, x₂) = 0 := by
    unfold Sc; dsimp only; rw [hreal S.gm hre, hreal S'.gm hre', he, sub_self]
  have key : ∀ q ∈ Prs R, Sc l y₀ G q = Sc l' y₀' G' q := fun q hq => by
    have := N29_1.connected_turn_constant (prs_convex R).isPreconnected ((S.sc_cont hv hre).sub (S'.sc_cont hv' hre'))
      (fun q hq => N27_3Fin.argOf_diff (S.sc_arg hv hre hq) (S'.sc_arg hv' hre' hq)) hq hp
    exact sub_eq_zero.1 (this.trans h0)
  intro z hz
  refine tendsto_nhds_unique ((S.sc_lim hv hre hz).congr' ?_) (S'.sc_lim hv' hre' hz)
  have h3 : ∀ᶠ ε : ℝ in 𝓝 0, z + (ε : ℂ) ∈ halfDisk R := by
    have h4 : ContinuousAt (fun ε : ℝ => z + (ε : ℂ)) 0 := by fun_prop
    exact h4.eventually ((hdo R).mem_nhds (by simpa using hz))
  filter_upwards [nhdsWithin_le_nhds h3, self_mem_nhdsWithin] with ε h4 h5
  exact key _ ⟨hd_sub hz, hd_sub h4, by have : (0 : ℝ) < ε := h5; simpa using this⟩

/-- **The bank mark, read in a lens.** -/
theorem read_seen {p : Seed} {h : PlaneField} {e : Curve} {x : ℚ} {b : ℝ} (hv : l.valid) (hi : InjOn l.project H) (S : Seen l (slitMap e x) y₀ G R)
    (hy : 0 < y₀) (hb : boundaryValue (l.field p 0 h) (Ioi 0) b) :
    ∃ r₀ > 0, r₀ ≤ R ∧ (∀ z ∈ ball (0 : ℂ) r₀, 0 < (deriv G z).re) ∧ ∀ r : ℚ, 4 * (r : ℝ) ≤ r₀ → Ready e x r → ∀ κ : ℝ,
      (∀ z ∈ halfDisk r, slitLift e x r z = Nm l y₀ G z + κ) → e.bankMark p h x r = some (b - p.σ * κ) := by
  obtain ⟨r₀, h0, hR, hre, H1⟩ := bv_pull hb hy S.gm
  refine ⟨r₀, h0, hR, hre, fun r hr hrd κ hκ => bank_of_bv hrd ?_⟩
  have hrp := hrd.pos'
  have hrr : (r : ℝ) ≤ r₀ := by linarith
  have hs : ball (0 : ℂ) r₀ ⊆ ball 0 R := ball_subset_ball hR
  have hc : ContinuousOn (fun z => -p.σ * (deriv G z).arg - p.σ * κ) (ball 0 r₀) := by
    refine (continuousOn_const.mul fun z hz => ?_).sub continuousOn_const
    exact ContinuousAt.comp_continuousWithinAt (g := Complex.arg) (f := deriv G) (Complex.continuousAt_arg (Or.inl (hre z hz)))
      (((S.gm.diff.deriv isOpen_ball).continuousOn.mono hs) z hz)
  have h1 := H1 r hrp hr _ hc (-p.σ * κ) fun x hx => by
    have h2 := (S.gm.real x (hx.trans_le hR)).2
    have h3 : (deriv G x).arg = 0 := by
      rw [Complex.arg_eq_zero_iff]; exact ⟨h2.2.le, h2.1⟩
    rw [h3]; ring
  have hp : points (hCap r) = halfDisk r := N62_8Fin.cap_pts r
  have hsr : halfDisk r ⊆ ball (0 : ℂ) r₀ := fun z hz => ball_subset_ball hrr hz.2
  have hsR : halfDisk r ⊆ halfDisk R := fun z hz => ⟨hz.1, hs (hsr hz)⟩
  have e1 : pullAdd (hCap r) (fun z => (y₀ : ℂ) + G z) (fun z => -p.σ * (deriv G z).arg - p.σ * κ) (l.field p 0 h) = slitField p e x r h := by
    have hd : DifferentiableOn ℂ l.project (points hWin) := (N34_5FinDsk.lift_conf hv).1.cexp
    unfold Lens.field
    rw [N4_6FieldCompose.pullAdd_comp (U := ⊤) (V := hWin) (W := hCap r) hd hi (fun _ _ => mem_univ _) (N48_1Fin.corr_cont hv p)
      ((S.gm.diff.mono (by rw [hp]; exact hsr.trans hs)).const_add _) (fun z hz w hw h => S.gm.inj (hs (hsr (hp ▸ hz))) (hs (hsr (hp ▸ hw))) (add_left_cancel h))
      (fun z hz => S.up (hsR (hp ▸ hz))) (hc.mono (by rw [hp]; exact hsr))]
    unfold slitField
    refine N14_1.pullAdd_congrOn (fun z hz => ?_) (fun z hz => ?_) h
    · show Complex.exp (l.liftMap ((y₀ : ℂ) + G z)) = Complex.exp (slitMap e x z)
      rw [S.eq z (hd_sub (hsR (hp ▸ hz)))]
    · rw [S.eq z (hd_sub (hsR (hp ▸ hz))), hκ z (hp ▸ hz)]
      unfold Nm; ring
  rw [← e1]
  have e2 : b - p.σ * κ = b + -p.σ * κ := by ring
  rw [e2]; exact h1

end IGBlueprint.Lib.N53_1Fin
