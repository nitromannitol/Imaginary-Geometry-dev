import MoT.S11C3G

/-!
# 11.C3, part H: the exact statement at a finite height

`finite`: on the event `Ev`, when the tip of the zoomed slit is far away, the two zooms at the roots are carried by small transitions into the
fields of the two pieces, and the order of the times on the curve is the order of the lengths.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open QuantumZipper (IsSimpleChord)
open IGBlueprint.Lib
open IGBlueprint.Lib.CurveBorel
open scoped Classical ENNReal

namespace MoT.S11C3

open Anc Sk11 S13C2 S11ZA2

attribute [local instance] sphMetric sph_secondCountable polish_sph borel_sph

variable {γ w y b p ρ R : ℝ} {𝒢 : Set Curve} {a : Stage} {σ : Test hWin} {G : HField}

theorem root0 (γ : ℝ) (h : HField) : atRoot γ 0 h = h := by
  have e : (fun z : ℂ => z + ((0 : ℝ) : ℂ)) = id := by funext z; simp
  unfold atRoot; rw [e, chg_id]

theorem bk_arc (s : Side) (x : ℝ) : bk s x = S11C1.arc s 0 x := by ext v; simp [bk, S11C1.arc]

/-- The zoomed `J`: its length exists, and the length of a bank grows strictly. -/
theorem zoomJ_len (L : SlitLen γ w σ a G) (b : ℝ) :
    Lm γ (zoomJ γ w σ a G b) ∧ ∀ s, StrictMonoOn (len γ s (zoomJ γ w σ a G b)) (Ici 0) := by
  set ε := scaleJ γ w σ a G b with hεd
  have hε : 0 < ε := scaleJ_pos _ _ _ _ _ _
  have hZ : zoomJ γ w σ a G b = rescale γ ε b (atRoot γ 0 (fieldJ γ w σ a G)) := by rw [root0]; rfl
  have hE : ∀ v ∈ ({0}ᶜ : Set ℝ), 0 + ε * v ∈ ({0}ᶜ : Set ℝ) := fun v hv => by
    rw [zero_add]; exact mul_ne_zero hε.ne' hv
  constructor
  · have hc := S11C1.chart_aff hε 0 open0 hE
    have h1 := (L.ruleJ (fun _ => b) continuousOn_const hWin _ _ _ hc).1
    rw [S03S2.chg_add γ hc.1 _ continuousOn_const] at h1
    rw [hZ, S11C1.zoom_aff γ 0 hε]
    exact h1
  · intro s x hx x' hx' hxx
    have hF : S11C1.Fine {0}ᶜ (qLen γ (fieldJ γ w σ a G)) := S11C1.Fine.of L.diffJ L.finJ
    have key : ∀ x, len γ s (zoomJ γ w σ a G b) x = ENNReal.ofReal (Real.exp (γ / 2 * b)) * qLen γ (fieldJ γ w σ a G) (S11C1.arc s 0 (ε * x)) := fun x => by
      unfold len
      rw [edgeLen_half, hZ, S11C1.zoom_len L.ruleJ hε b open0 hE (fun v hv => bk_ne hv) (measurableSet_bk s x), ← bk_arc]
      congr 2
      ext v; constructor
      · rintro ⟨v, hv, rfl⟩
        refine ⟨?_, ?_⟩
        · show 0 < s.sign * (0 + ε * v)
          rw [zero_add, mul_left_comm]; exact mul_pos hε hv.1
        · show s.sign * (0 + ε * v) ≤ ε * x
          rw [zero_add, mul_left_comm]; exact mul_le_mul_of_nonneg_left hv.2 hε.le
      · rintro ⟨h1, h2⟩
        refine ⟨ε⁻¹ * v, ⟨?_, ?_⟩, by show 0 + ε * (ε⁻¹ * v) = v; field_simp; ring⟩
        · rw [mul_left_comm]; exact mul_pos (inv_pos.2 hε) h1
        · rw [mul_left_comm, inv_mul_le_iff₀ hε]; exact h2
    show len γ s _ x < len γ s _ x'
    rw [key, key]
    have h0 : (0 : ℝ) ≤ x := hx
    have h1 := hF.mono s (x := 0) (r := ε * x' + 1) (fun v hv _ => by rw [zero_add]; exact hv)
      (show ε * x ∈ Ico 0 (ε * x' + 1) from ⟨by positivity, by nlinarith⟩) (show ε * x' ∈ Ico 0 (ε * x' + 1) from ⟨by nlinarith, by linarith⟩)
      (mul_lt_mul_of_pos_left hxx hε)
    exact ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top h1

/-- The normalization on the right is the point of the exact identities. -/
theorem nrm_exact {J : HField} (H : Lm γ J) (hm : StrictMonoOn (len γ .right J) (Ici 0)) (hp : 0 < p) (h1 : len γ .right J p = 1) (hR : 0 < R)
    (hs : 1 < (Gauge.len .right).size γ (Metric.ball 0 R) J (R / 2)) : nrm γ R J .right = p := by
  have hs' : ∀ x < R, edgeLen γ (Jw (Metric.ball 0 R)) J (bk .right x) = len γ .right J x := fun x hx => by
    rw [← size_eq, size_ball H hx]
  rw [size_eq, hs' _ (by linarith), ← h1] at hs
  have hpR : p < R / 2 := (hm.lt_iff_lt hp.le (by show 0 ≤ R / 2; linarith)).1 hs
  rw [nrm_right, zoomScale_eq, mul_zero, Real.exp_zero, ENNReal.ofReal_one]
  refine scaleOf_single hp ((ENNReal.ofReal_lt_ofReal_iff hR).2 (by linarith)) fun x hx hxR => ?_
  rw [hs' x ((ENNReal.ofReal_lt_ofReal_iff hR).1 hxR), ← h1]
  exact ⟨fun h => hm.injOn hx.le hp.le h, fun h => by rw [h]⟩

theorem ext_bdry {f : ℂ → ℂ} {x : ℝ} {l : ℂ} (h : Tendsto f (𝓝[H] (x : ℂ)) (𝓝 l)) : extendFrom H f x = l ∧ bdry f x = l := by
  have hn : (𝓝[H] (x : ℂ)).NeBot := S11C1.neBot_real x
  exact ⟨extendFrom_eq (mem_closure_iff_nhdsWithin_neBot.2 hn) h, h.limUnder_eq⟩

theorem ext_frame (h : SlitGeom a y) {ε : ℝ} (hε : 0 < ε) (e₀ x v : ℝ) :
    extendFrom H (fun z : ℂ => slitMap a (x + ε * z) / e₀) v = bdry (slitMap a) (x + ε * v) / e₀ ∧
    bdry (fun z : ℂ => slitMap a (x + ε * z) / e₀) v = bdry (slitMap a) (x + ε * v) / e₀ := ext_bdry (S11C1.frame_lim h hε e₀ x v)

theorem tip (h : SlitGeom a y) : bdry (slitMap a) 0 = etaLine a (lastVisit a) := by
  obtain ⟨τ, -, -, -, h0, hτ⟩ := h.left
  rw [show ((0 : ℝ)) = 0 from rfl, hτ 0 ⟨by norm_num, le_rfl⟩, h0]

/-- The bound of a transition. -/
def Small (ρ : ℝ) (ψ : ℂ → ℂ) : Prop := Conf ψ hWin hWin ∧ (32 ≤ ρ → ∀ z : ℂ, ‖z‖ ≤ ρ / 4 → ‖ψ z - z‖ ≤ 32 * ‖z‖ * (1 + ‖z‖) / ρ)

theorem small_of {s : Side} {U : ℝ} {F Ft ψ : ℂ → ℂ} (h : S11J.Transition s U F Ft ψ) (hρ : 0 < ρ) (hU : ρ ≤ U) : Small ρ ψ := by
  refine ⟨conf_trans h, fun h32 z hz => (h.bound (h32.trans hU) z (by linarith)).trans ?_⟩
  exact div_le_div_of_nonneg_left (by positivity) hρ hU

variable (S : Pick γ 𝒢)

/-- One side of `finite`. -/
theorem one_side (h : SlitGeom a y) (L : SlitLen γ w σ a G) {J : HField} {ε : ℝ} (hε : 0 < ε) {c : Curve} (hx : (J, c) ∈ S.Ev ρ R) (hρ : 0 < ρ)
    (hR : 0 < R) (hpar : Par (zoomEta a ε) c) (hbig : R < ‖zoomEta a ε (lastVisit a / ε ^ 2)‖) (s : Side) {x₀ e M : ℝ} (he : 0 < e) (hM0 : 0 < M)
    (hM : x₀ + e * (s.opp.sign * M) = 0)
    (hFt : S11J.SlitChart (zoomEta a ε) (lastVisit a / ε ^ 2) s (nrm γ R J s) fun z => slitMap a (x₀ + e * z) / ε)
    (hE : ∀ v : ℝ, v ≠ 0 → s.opp.sign * v < M → x₀ + e * v ∈ offTwo)
    (hZ : rescale γ e b (atRoot γ x₀ (fieldS γ w σ a G)) = chg γ hWin (fun z => slitMap a (x₀ + e * z) / ε) J)
    {θ : ℝ → ℝ} (h2 : θ '' Ici 0 = Ico 0 1) (h3 : ∀ t, 0 ≤ t → c.run (θ t) = pt (zoomEta a ε t)) :
    ∃ (u : ℝ → ℝ) (ψ : ℂ → ℂ), StrictMonoOn u (Ici 0) ∧ (∀ x, 0 < x → ∃ t, 0 < t ∧ u t = x) ∧ Small ρ ψ ∧
      S.X s (nrm γ R J s) (J, c) = chg γ hWin ψ (rescale γ e b (atRoot γ x₀ (fieldS γ w σ a G))) ∧
      ∀ t, 0 < t → u t < ρ → S.clk s (nrm γ R J s) c (u t) = θ t ∧ ∃ m, 0 < m ∧ m < M ∧
        bdry (fun z => slitMap a (x₀ + e * z) / ε) (s.opp.sign * m) = zoomEta a ε t ∧
        (Gauge.len s.opp).size γ (Metric.ball 0 ρ) (S.X s (nrm γ R J s) (J, c)) (u t) =
          qLenOn γ (obk s.opp M) (rescale γ e b (atRoot γ x₀ (fieldS γ w σ a G))) (bk s.opp m) := by
  have hη := chord_zoomEta h.chord hε
  have hT0 : (0 : ℝ) < lastVisit a := NNReal.coe_pos.2 h.pos
  have hT : 0 < (lastVisit a : ℝ) / ε ^ 2 := by positivity
  have eT : zoomEta a ε (lastVisit a / ε ^ 2) = etaLine a (lastVisit a) / ε := by
    unfold zoomEta; congr 2; field_simp
  obtain ⟨u, ψ, uc, um, u0, ut, hu, hU, hψ⟩ := transit hx hη hpar hR hT hbig s hFt
  have hext := (S.spec hx.1 hη hpar s (nrm_pos γ R J s)).2.2.1
  have hu' : ∀ t, 0 ≤ t → extendFrom H (S.cht s (nrm γ R J s) c) ((s.opp.sign * u t : ℝ) : ℂ) = zoomEta a ε t := fun t ht => by
    rw [← hu t ht, sign_opp, neg_mul]; exact hext _ (real_hbar _)
  have hMt : extendFrom H (fun z => slitMap a (x₀ + e * z) / ε) ((s.opp.sign * M : ℝ) : ℂ) = zoomEta a ε (lastVisit a / ε ^ 2) := by
    rw [(ext_frame h he ε x₀ _).1, hM, tip h, eT]
  have hlt := gd_lt hη uc u0 hT hu' hψ hM0 hMt
  obtain ⟨e1, e2⟩ := side_len hx hU hFt hψ hM0 hlt L.ruleH he hE hZ
  refine ⟨u, ψ, um, fun x hx => ?_, small_of hψ hρ hU, e1, fun t ht htρ => ?_⟩
  · obtain ⟨N, hN, hN0⟩ := ((ut.eventually_ge_atTop x).and (eventually_ge_atTop 0)).exists
    obtain ⟨t, ht, e⟩ := intermediate_value_Icc hN0 (uc.mono fun v hv => hv.1) (show x ∈ Icc (u 0) (u N) from ⟨by rw [u0]; exact hx.le, hN⟩)
    refine ⟨t, lt_of_le_of_ne ht.1 fun h0 => ?_, e⟩
    rw [← h0, u0] at e; exact hx.ne e
  · have h0 : 0 < u t := by rw [← u0]; exact um self_mem_Ici ht.le ht
    have h1 : u t < u (lastVisit a / ε ^ 2) := htρ.trans_le hU
    refine ⟨clk_eq hx.1 hη hpar s (nrm_pos γ R J s) h2 h3 h0 ht (hu t ht.le), gd s ψ (u t), ?_, hlt _ h0 h1, ?_, e2 _ h0 htρ⟩
    · rw [← gd_zero hψ]; exact gd_mono hψ (h0.trans h1) h1 h0
    · rw [(ext_frame h he ε x₀ _).2, ← (ext_frame h he ε x₀ _).1, gd_bdry hψ h1, hu' t ht.le]

/-- **The exact statement at a finite height.** -/
theorem finite (h : SlitGeom a y) (L : SlitLen γ w σ a G) (Z : ZoomExact γ w σ y a G b p)
    {c : Curve} (hpar : Par (zoomEta a (scaleJ γ w σ a G b)) c) (hx : (zoomJ γ w σ a G b, c) ∈ S.Ev ρ R) (hρ : 0 < ρ) (hR : 0 < R)
    (hbig : R * scaleJ γ w σ a G b < ‖etaLine a (lastVisit a)‖) :
    (∃ ψ, Small ρ ψ ∧ S.X .left (nrm γ R (zoomJ γ w σ a G b) .left) (zoomJ γ w σ a G b, c) = chg γ hWin ψ (zoomL γ w σ a G b)) ∧
    (∃ ψ, Small ρ ψ ∧ S.X .right (nrm γ R (zoomJ γ w σ a G b) .right) (zoomJ γ w σ a G b, c) = chg γ hWin ψ (zoomR γ w σ y a G b)) ∧
    ∀ x ∈ Ioo 0 ρ, ∀ x' ∈ Ioo 0 ρ,
      let l := (Gauge.len .right).size γ (Metric.ball 0 ρ) (S.X .left (nrm γ R (zoomJ γ w σ a G b) .left) (zoomJ γ w σ a G b, c)) x
      let l' := (Gauge.len .left).size γ (Metric.ball 0 ρ) (S.X .right (nrm γ R (zoomJ γ w σ a G b) .right) (zoomJ γ w σ a G b, c)) x'
      let t := S.clk .left (nrm γ R (zoomJ γ w σ a G b) .left) c x
      let t' := S.clk .right (nrm γ R (zoomJ γ w σ a G b) .right) c x'
      (t ≤ t' → l ≤ l') ∧ (t' ≤ t → l' ≤ l) := by
  set J := zoomJ γ w σ a G b
  set ε := scaleJ γ w σ a G b
  obtain ⟨hJ1, hJ2⟩ := zoomJ_len L b
  have hε : 0 < ε := Z.scale0
  have hp : nrm γ R J .right = p := nrm_exact hJ1 (hJ2 .right) Z.p_pos (by
    have := Z.p_len
    unfold qLen at this
    unfold len
    rw [edgeLen_half, ← this]; congr 1; ext v; simp [bk, Side.sign]) hR hx.2.1
  have eT : zoomEta a ε (lastVisit a / ε ^ 2) = etaLine a (lastVisit a) / ε := by
    unfold zoomEta; congr 2; field_simp
  have hbig' : R < ‖zoomEta a ε (lastVisit a / ε ^ 2)‖ := by
    rw [eT, norm_div, Complex.norm_real, Real.norm_of_nonneg hε.le, lt_div_iff₀ hε]; exact hbig
  obtain ⟨θ, θm, θi, θr, -⟩ := id hpar
  have h1 : 0 < scaleL γ w σ a G b := Z.scale1
  have h2 : 0 < scaleR γ w σ y a G b := Z.scale2
  have eL : mapL γ w σ a G b = fun z => slitMap a (((-1 : ℝ) : ℂ) + scaleL γ w σ a G b * z) / ε := by
    funext z; unfold mapL; push_cast; rfl
  have eR : mapR γ w σ y a G b = fun z => slitMap a ((y : ℂ) + scaleR γ w σ y a G b * z) / ε := rfl
  have cL := Z.chartL
  have cR := Z.chartR
  have fL := Z.fieldL
  have fR := Z.fieldR
  have seam := Z.seam
  rw [eL] at cL fL seam
  rw [eR] at cR fR seam
  rw [← hp] at cR
  rw [← nrm_left γ R J] at cL
  obtain ⟨u, ψ, um, us, hψ, hX, hu⟩ := one_side S h L hε hx hρ hR hpar hbig' .left (x₀ := -1) h1 (inv_pos.2 h1)
    (by simp only [Side.opp, Side.sign]; field_simp; ring) cL (fun v hv hv' => by
      simp only [Side.opp, Side.sign, one_mul] at hv'
      have : scaleL γ w σ a G b * v < 1 := by rw [← mul_inv_cancel₀ h1.ne']; exact mul_lt_mul_of_pos_left hv' h1
      have h0 : scaleL γ w σ a G b * v ≠ 0 := mul_ne_zero h1.ne' hv
      rintro (h3 | h3)
      · exact h0 (by linarith)
      · have h3 : -1 + scaleL γ w σ a G b * v = 0 := h3
        linarith) (b := b) fL θi θr
  obtain ⟨u', ψ', um', us', hψ', hX', hu'⟩ := one_side S h L hε hx hρ hR hpar hbig' .right (x₀ := y) h2 (div_pos h.y_pos h2)
    (by simp only [Side.opp, Side.sign]; field_simp; ring) cR (fun v hv hv' => by
      simp only [Side.opp, Side.sign] at hv'
      have : -(scaleR γ w σ y a G b * v) < y := by
        have := mul_lt_mul_of_pos_left hv' h2
        rw [mul_div_cancel₀ _ h2.ne'] at this; linarith
      rintro (h3 | h3)
      · linarith
      · have h3 : y + scaleR γ w σ y a G b * v = 0 := h3
        linarith) (b := b) fR θi θr
  refine ⟨⟨ψ, hψ, hX⟩, ⟨ψ', hψ', hX'⟩, fun x hx1 x' hx1' => ?_⟩
  obtain ⟨t, ht, rfl⟩ := us x hx1.1
  obtain ⟨t', ht', rfl⟩ := us' x' hx1'.1
  -- the lengths at the same time are equal
  have key : ∀ r, 0 < r → u r < ρ → u' r < ρ →
      (Gauge.len .right).size γ (Metric.ball 0 ρ) (S.X .left (nrm γ R J .left) (J, c)) (u r) =
      (Gauge.len .left).size γ (Metric.ball 0 ρ) (S.X .right (nrm γ R J .right) (J, c)) (u' r) := fun r hr h4 h5 => by
    obtain ⟨-, m, m0, m1, mb, ml⟩ := hu r hr h4
    obtain ⟨-, m', m0', m1', mb', ml'⟩ := hu' r hr h5
    have h6 := (seam m ⟨m0, m1⟩ m' ⟨m0', m1'⟩).1 (by
      simp only [Side.opp, Side.sign, one_mul, neg_mul] at mb mb'
      rw [mb, mb'])
    have o1 : obk Side.right (scaleL γ w σ a G b)⁻¹ = Ioo 0 (scaleL γ w σ a G b)⁻¹ := by ext v; simp [obk, Side.sign]
    have o2 : bk Side.right m = Ioc 0 m := by ext v; simp [bk, Side.sign]
    have o3 : obk Side.left (y / scaleR γ w σ y a G b) = Ioo (-(y / scaleR γ w σ y a G b)) 0 := by
      ext v; simp only [obk, Side.sign, mem_ofPred_eq, mem_Ioo]; constructor <;> rintro ⟨h7, h8⟩ <;> constructor <;> linarith
    have o4 : bk Side.left m' = Ico (-m') 0 := by
      ext v; simp only [bk, Side.sign, mem_ofPred_eq, mem_Ico]; constructor <;> rintro ⟨h7, h8⟩ <;> constructor <;> linarith
    have ml : _ = qLenOn γ (obk Side.right (scaleL γ w σ a G b)⁻¹) (zoomL γ w σ a G b) (bk Side.right m) := ml
    have ml' : _ = qLenOn γ (obk Side.left (y / scaleR γ w σ y a G b)) (zoomR γ w σ y a G b) (bk Side.left m') := ml'
    rw [o1, o2] at ml
    rw [o3, o4] at ml'
    exact ml.trans (h6.trans ml'.symm)
  have mono : ∀ (s : Side) (X : HField) {v v' : ℝ}, v ≤ v' → (Gauge.len s).size γ (Metric.ball 0 ρ) X v ≤ (Gauge.len s).size γ (Metric.ball 0 ρ) X v' :=
    fun s X v v' hv => by rw [size_eq, size_eq]; exact measure_mono (bk_mono s hv)
  intro l l' tt tt'
  have e1 : tt = θ t := (hu t ht hx1.2).1
  have e2 : tt' = θ t' := (hu' t' ht' hx1'.2).1
  rw [e1, e2]
  constructor
  · intro h3
    have h4 : t ≤ t' := (θm.le_iff_le ht.le ht'.le).1 h3
    have h5 : u' t ≤ u' t' := um'.monotoneOn ht.le ht'.le h4
    exact (key t ht hx1.2 (h5.trans_lt hx1'.2)).trans_le (mono _ _ h5)
  · intro h3
    have h4 : t' ≤ t := (θm.le_iff_le ht'.le ht.le).1 h3
    have h5 : u t' ≤ u t := um.monotoneOn ht'.le ht.le h4
    exact (key t' ht' (h5.trans_lt hx1.2) hx1'.2).symm.trans_le (mono _ _ h5)

end MoT.S11C3
