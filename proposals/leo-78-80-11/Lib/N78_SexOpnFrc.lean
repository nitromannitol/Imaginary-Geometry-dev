import IGBlueprint.Lib.N78_StubBanks
import IGBlueprint.Lib.N78_SexFinRing
import IGBlueprint.Lib.N81_2FinGroC
import IGBlueprint.Lib.N77_2FinUnq

/-!
# 78.1, `OpenPointStep`: where the force is read

`exists_cut_read`: the cut of `N78_StubBanks.exists_cut` (text of the proof taken over from there), with the driver in any given turn and with the
point where the force is read. `force_read`: so in every marked cut with a stub mark the force is read at the image of the angle `e.v s`.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N78_SexOpn
open IGBlueprint IGBlueprint.Lib Set Metric Complex Filter Topology
open IGBlueprint.Lib.N4_3Rep IGBlueprint.Lib.N78_CutMap IGBlueprint.Lib.N78_StubBanks
open IGBlueprint.Lib.N30_1FinKoebe (Ann)

/-- `N78_StubBanks.exists_cut` with the reading of the force; the driver is taken in any turn. Its proof is the one there. -/
theorem exists_cut_read {M : OuterObservation} (hM : M.good) {e : PlaneRay} (he : e.generated) {s L : ℝ}
    {f : ℂ → ℂ} (hb : e.banksAt s) (h0 : e.η s ≠ 0) (h1 : e.η s ∉ e.η '' Iio s)
    (hF : stubFill (e.prefixTo s) ⊆ M.region)
    (h : RingData (chartSet M (e.prefixTo s)) L f) :
    ∃ d₀ : ℝ, ∀ k : ℤ, ∃ φ : ℝ,
      let I : AnnularCut := ⟨M, e.prefixTo s, s, L, d₀ - k * (2 * Real.pi), φ⟩
      I.marked ∧ I.stubMark ∧ I.logPoint (I.force * Complex.I) = e.inv s (cpt (e.v s)) := by
  have hπ := Real.pi_pos
  obtain ⟨hX, hbank⟩ := hb
  set X := e.X s with hXdef
  have hX0 : 0 < X := hX.1
  have hX1 : X < 2 * Real.pi := hX.2
  set F : ℝ → Sph := fun t => pt (N24_5Ray.arcFun e s t) with hFdef
  have hFc : ContinuousOn F unitInterval := OnePoint.continuous_coe.continuousOn.comp
    (N24_5Ray.continuousOn_arcFun he s) (fun _ _ => mem_univ _)
  have hpre : e.prefixTo s = Curve.ofFun F := by
    unfold PlaneRay.prefixTo
    congr 1
    funext t
    simp only [hFdef, N24_5Ray.arcFun]
    split_ifs <;> rfl
  have hF0 : F 0 = pt 0 := by simp [hFdef, N24_5Ray.arcFun]
  have hF1 : F 1 = pt (e.η s) := by norm_num [hFdef, N24_5Ray.arcFun]
  have hF01 : F 0 ≠ F 1 := fun e' => h0 (OnePoint.coe_injective (hF0.symm.trans (e'.trans hF1)
      |>.symm))
  set G : Side → ℝ → Sph := fun side x => e.inv s (cpt (e.v s + x * (X - side.select 0 fullTurn)))
    with hG
  have hGc : ∀ side, ContinuousOn (G side) unitInterval := fun side => side_read he side
  have harc : ∀ side, e.outerArc s side = Curve.ofFun (G side) := fun side => rfl
  -- a full bank
  have full : ∀ side, e.outerArc s side = e.prefixTo s →
      ∃ m : ℝ → ℝ, ContinuousOn m (Icc 0 1) ∧ MonotoneOn m (Icc 0 1) ∧ m 1 = 1 ∧ m 0 = 0 ∧
        ∀ x ∈ Icc (0:ℝ) 1, m x ∈ Icc (0:ℝ) 1 ∧ G side x = (e.prefixTo s).run (m x) := by
    intro side hs
    obtain ⟨m, hc, hmo, hm1, -, hm0, hr⟩ := reread (F := F) (G := G side) (ψ := id) hFc (hGc side)
      continuousOn_id (mapsTo_id _) monotoneOn_id rfl
      (by rw [Function.comp_id, ← harc, hs, hpre]) hF01 hF01
    exact ⟨m, hc, hmo, hm1, hm0 rfl, fun x hx => ⟨(hr x hx).1, hpre ▸ (hr x hx).2⟩⟩
  -- a bank from the time `r`
  have part : ∀ side r, r < s → e.outerArc s side = e.portion r s →
      ∃ m : ℝ → ℝ, ContinuousOn m (Icc 0 1) ∧ MonotoneOn m (Icc 0 1) ∧ m 1 = 1 ∧
        m 0 = (Phi (N5_2.rawOf F) (projIcc 0 1 zero_le_one (Real.exp (r - s))) : ℝ) ∧
        ∀ x ∈ Icc (0:ℝ) 1, m x ∈ Icc (0:ℝ) 1 ∧ G side x = (e.prefixTo s).run (m x) := by
    intro side r hr hs
    set ψ : ℝ → ℝ := fun x => Real.exp ((r - s) * (1 - x)) with hψ
    have hψ0 : ψ 0 = Real.exp (r - s) := by simp [hψ]
    have hψ1 : ψ 1 = 1 := by simp [hψ]
    have hFψ : ∀ x, F (ψ x) = pt (e.η (r + (s - r) * x)) := fun x => by
      have hpos : ¬ ψ x ≤ 0 := not_le.2 (Real.exp_pos _)
      simp only [hFdef, N24_5Ray.arcFun, ite_eq_right hpos]
      rw [hψ]
      simp only [Real.log_exp]
      congr 2; ring
    have hcur : Curve.ofFun (G side) = Curve.ofFun (F ∘ ψ) := by
      rw [← harc, hs]
      unfold PlaneRay.portion
      congr 1
      funext x
      exact (hFψ x).symm
    have hne : F (ψ 0) ≠ F 1 := by
      rw [hFψ, hF1, mul_zero, add_zero]
      exact fun e' => h1 ⟨r, hr, OnePoint.coe_injective e'⟩
    have hmaps : MapsTo ψ unitInterval unitInterval := fun x hx =>
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hx.2]))⟩
    have hmono : MonotoneOn ψ unitInterval := fun x _ y _ hxy =>
      Real.exp_le_exp.2 (by nlinarith)
    obtain ⟨m, hc, hmo, hm1, hm0, -, hr'⟩ := reread (F := F) (G := G side) (ψ := ψ) hFc (hGc side)
      (by rw [hψ]; fun_prop) hmaps hmono hψ1 hcur hF01 hne
    exact ⟨m, hc, hmo, hm1, by rw [hm0, hψ0], fun x hx => ⟨(hr' x hx).1, hpre ▸ (hr' x hx).2⟩⟩
  have banks : ∃ ma mb : ℝ → ℝ,
      (ContinuousOn ma (Icc 0 1) ∧ MonotoneOn ma (Icc 0 1) ∧ ma 1 = 1 ∧
        ∀ x ∈ Icc (0:ℝ) 1, ma x ∈ Icc (0:ℝ) 1 ∧ G Side.left x = (e.prefixTo s).run (ma x)) ∧
      (ContinuousOn mb (Icc 0 1) ∧ MonotoneOn mb (Icc 0 1) ∧ mb 1 = 1 ∧
        ∀ x ∈ Icc (0:ℝ) 1, mb x ∈ Icc (0:ℝ) 1 ∧ G Side.right x = (e.prefixTo s).run (mb x)) ∧
      (ma 0 ≠ mb 0 ∨ (ma 0 = 0 ∧ mb 0 = 0)) := by
    rcases hbank with ⟨-, hfull⟩ | ⟨v, u, side, hv, hu, -, hsu, hsv⟩
    · obtain ⟨ma, a1, a2, a3, a0, a4⟩ := full Side.left (hfull _)
      obtain ⟨mb, b1, b2, b3, b0, b4⟩ := full Side.right (hfull _)
      exact ⟨ma, mb, ⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩, Or.inr ⟨a0, b0⟩⟩
    · have hvs : v < s := hv.1.1
      have huv : u < v := hu.1.1
      have hus : u < s := huv.trans hvs
      obtain ⟨mu, a1, a2, a3, a0, a4⟩ := part side u hus hsu
      obtain ⟨mv, b1, b2, b3, b0, b4⟩ := part side.opp v hvs hsv
      have hne : mu 0 ≠ mv 0 := by
        intro e'
        have LF : 0 < Curve.clock (N5_2.rawOf F) 1 := by
          refine N14_2.clock_of_distinct ?_
          have spec : ∀ u : unitInterval, N5_2.rawOf F u = F u := N1_2.ofFun_spec hFc
          rw [spec, spec]; exact hF01
        have hmem : ∀ r < s, Real.exp (r - s) ∈ Icc (0:ℝ) 1 := fun r hr =>
          ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩
        rw [a0, b0, projIcc_of_mem _ (hmem u hus), projIcc_of_mem _ (hmem v hvs)] at e'
        have e'' := Subtype.ext (a1 := Phi (N5_2.rawOf F) ⟨_, hmem u hus⟩)
          (a2 := Phi (N5_2.rawOf F) ⟨_, hmem v hvs⟩) e'
        have hle : (⟨_, hmem u hus⟩ : unitInterval) ≤ ⟨_, hmem v hvs⟩ :=
          Real.exp_le_exp.2 (by linarith)
        have hconst : ∀ t ∈ Icc u v, e.η t = e.η u := by
          intro t ht
          have hts : t < s := ht.2.trans_lt hvs
          have := N1_1.const_of_Phi_eq LF hle e'' (t := ⟨_, hmem t hts⟩)
            ⟨Real.exp_le_exp.2 (by linarith [ht.1]), Real.exp_le_exp.2 (by linarith [ht.2])⟩
          have spec : ∀ u : unitInterval, N5_2.rawOf F u = F u := N1_2.ofFun_spec hFc
          rw [spec, spec] at this
          have val : ∀ r : ℝ, F (Real.exp (r - s)) = pt (e.η r) := fun r => by
            simp only [hFdef, N24_5Ray.arcFun, ite_eq_right (not_le.2 (Real.exp_pos _)), Real.log_exp]
            congr 2; ring
          simp only [val] at this
          exact OnePoint.coe_injective this
        set t := (u + v) / 2 with ht
        have htu : u < t := by rw [ht]; linarith
        have htv : t < v := by rw [ht]; linarith
        have htm : t ∈ {r | r < v ∧ e.η r = e.η v} :=
          ⟨htv, (hconst t ⟨htu.le, htv.le⟩).trans (hconst v ⟨huv.le, le_rfl⟩).symm⟩
        exact absurd (hu.2 htm) (not_le.2 htu)
      cases side
      · exact ⟨mu, mv, ⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩, Or.inl hne⟩
      · exact ⟨mv, mu, ⟨b1, b2, b3, b4⟩, ⟨a1, a2, a3, a4⟩, Or.inl hne.symm⟩
  obtain ⟨ma, mb, ⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩, hab⟩ := banks
  obtain ⟨θ₀, hθc₀, hθa₀, hθp₀, hθ₀⟩ := inner_read hM he hF h
  set w := e.w s with hw
  have hvw : e.v s = w - X := rfl
  -- the driver is read at the tip, and is taken in the first turn
  have hθpn : ∀ (y : ℝ) (n : ℤ), θ₀ (y + n * (2 * Real.pi)) = θ₀ y - n * (2 * Real.pi) := by
    intro y n
    have hp : Function.Periodic (fun y => θ₀ y + y) (2 * Real.pi) := fun y => by
      show θ₀ (y + 2 * Real.pi) + (y + 2 * Real.pi) = θ₀ y + y
      rw [hθp₀]; ring
    have := hp.int_mul n y
    linarith
  have hsurj₀ : ∀ a : ℝ, ∃ y, θ₀ y = a := by
    intro a
    obtain ⟨n, hn⟩ := exists_nat_gt (|θ₀ 0 - a| / (2 * Real.pi))
    rw [div_lt_iff₀ (by positivity)] at hn
    have h1 : θ₀ (n * (2 * Real.pi)) = θ₀ 0 - n * (2 * Real.pi) := by
      have := hθpn 0 n
      simpa using this
    have h2 : θ₀ (-(n * (2 * Real.pi))) = θ₀ 0 + n * (2 * Real.pi) := by
      have := hθpn 0 (-n)
      push_cast at this
      simpa [neg_mul, sub_neg_eq_add] using this
    have h3 := abs_le.1 (le_of_lt hn)
    have hab' : -(n * (2 * Real.pi)) ≤ (n:ℝ) * (2 * Real.pi) := by
      have : (0:ℝ) ≤ n * (2 * Real.pi) := by positivity
      linarith
    obtain ⟨y, -, hy⟩ := intermediate_value_Icc' hab' hθc₀.continuousOn
      (show a ∈ Icc (θ₀ (n * (2 * Real.pi))) (θ₀ (-(n * (2 * Real.pi)))) by
        rw [h1, h2]; exact ⟨by linarith [h3.2], by linarith [h3.1]⟩)
    exact ⟨y, hy⟩
  obtain ⟨d₀, hd₀⟩ := hsurj₀ w
  refine ⟨d₀, fun k => ?_⟩
  set θ : ℝ → ℝ := fun y => θ₀ y - k * (2 * Real.pi) with hθdef
  have hθc : Continuous θ := hθc₀.sub continuous_const
  have hθa : StrictAnti θ := fun x y hxy => sub_lt_sub_right (hθa₀ hxy) _
  have hθp : ∀ y, θ (y + 2 * Real.pi) = θ y - 2 * Real.pi := fun y => by
    simp only [hθdef, hθp₀]; ring
  have hθ : ∀ y : ℝ, cutMap M L f (pt (Complex.exp ((y:ℂ) * I - (L:ℂ))))
      = e.inv s (cpt (θ y)) := fun y => by
    rw [hθ₀]
    have e1 : cpt (θ₀ y) = cpt (θ y) := by
      unfold cpt cis
      congr 1
      have e2 : (θ₀ y : ℂ) * I = (θ y : ℂ) * I + k * (2 * Real.pi * I) := by
        simp only [hθdef]; push_cast; ring
      rw [e2, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [e1]
  have hsurj : ∀ a : ℝ, ∃ y, θ y = a := fun a => by
    obtain ⟨y, hy⟩ := hsurj₀ (a + k * (2 * Real.pi))
    exact ⟨y, by simp only [hθdef, hy]; ring⟩
  set d : ℝ := d₀ - k * (2 * Real.pi) with hddef
  have hd : θ d = w := by
    have := hθpn d₀ (-k)
    rw [show d₀ + ((-k : ℤ) : ℝ) * (2 * Real.pi) = d by rw [hddef]; push_cast; ring, hd₀] at this
    simp only [hθdef, this]; push_cast; ring
  obtain ⟨c, hc⟩ := hsurj (w - X)
  have hdc : d < c := hθa.lt_iff_gt.1 (by rw [hc, hd]; linarith)
  have hcd : c < d + 2 * Real.pi := hθa.lt_iff_gt.1 (by rw [hθp, hc, hd]; linarith)
  set C : AnnularCut := ⟨M, e.prefixTo s, s, L, d, c⟩ with hC
  obtain ⟨hmap, hext, -, hfits⟩ := cut_map hM hF h C rfl rfl rfl
  have hlogθ : ∀ y : ℝ, C.logPoint (y * I) = e.inv s (cpt (θ y)) := fun y => by
    show C.map (pt (Complex.exp ((y:ℂ) * I - (L:ℂ)))) = _
    rw [hmap]
    exact hθ y
  have hfin : (e.prefixTo s).finish = pt (e.η s) := IGBlueprint.Lib.N43_2Fin.finish_prefixTo (he s)
  have htip : C.logPoint (C.driver * I) = C.stub.finish := by
    show C.logPoint (d * I) = (e.prefixTo s).finish
    rw [hlogθ, hd]
    have := (a4 1 (right_mem_Icc.2 zero_le_one)).2
    rw [a3] at this
    have e1 : G Side.left 1 = e.inv s (cpt w) := by
      show e.inv s (cpt (e.v s + 1 * (X - Side.left.select 0 fullTurn))) = _
      rw [show Side.left.select 0 fullTurn = 0 from rfl, hvw]
      congr 2; ring
    rw [← e1]
    exact this
  have hturn : c - d ∈ Ioo 0 fullTurn :=
    ⟨by linarith, show c - d < 2 * Real.pi by linarith⟩
  refine ⟨c, ⟨hM, hF, (isClosed_stubFill _).isCompact, h.pos, hext, htip,
    Ioo_subset_Icc_self hturn,
    ⟨e, he, rfl, N78_Member.readsTip_of_once C he rfl h.pos hext htip h0 h1⟩, hfits⟩, ?_, (hlogθ c).trans (by rw [hc, hvw])⟩
  -- the two banks on the inner edge
  have h2X : 0 < 2 * Real.pi - X := by linarith
  set x1 : ℝ → ℝ := fun y => (θ y - (w - X)) / X with hx1
  set x2 : ℝ → ℝ := fun y => (w - X - θ y) / (2 * Real.pi - X) with hx2
  have hx1m : ∀ y ∈ Icc d c, x1 y ∈ Icc (0:ℝ) 1 := by
    intro y hy
    have h1' : θ y ≤ w := hd ▸ hθa.antitone hy.1
    have h2' : w - X ≤ θ y := hc ▸ hθa.antitone hy.2
    exact ⟨div_nonneg (by linarith) hX0.le, (div_le_one hX0).2 (by linarith)⟩
  have hx2m : ∀ y ∈ Icc c (d + fullTurn), x2 y ∈ Icc (0:ℝ) 1 := by
    intro y hy
    have h1' : θ y ≤ w - X := hc ▸ hθa.antitone hy.1
    have h2' : w - 2 * Real.pi ≤ θ y := by
      have := hθa.antitone (show y ≤ d + 2 * Real.pi from hy.2)
      rwa [hθp, hd] at this
    exact ⟨div_nonneg (by linarith) h2X.le, (div_le_one h2X).2 (by linarith)⟩
  have hx1d : x1 d = 1 := by
    simp only [hx1, hd]
    rw [show w - (w - X) = X by ring, div_self hX0.ne']
  have hx1c : x1 c = 0 := by simp only [hx1, hc, sub_self, zero_div]
  have hx2c : x2 c = 0 := by simp only [hx2, hc, sub_self, zero_div]
  have hx2e : x2 (d + fullTurn) = 1 := by
    simp only [hx2, fullTurn, hθp, hd]
    rw [show w - X - (w - 2 * Real.pi) = 2 * Real.pi - X by ring, div_self h2X.ne']
  have hlog1 : ∀ y ∈ Icc d c, C.logPoint (y * I) = (e.prefixTo s).run (ma (x1 y)) := by
    intro y hy
    rw [hlogθ, ← (a4 _ (hx1m y hy)).2]
    show _ = e.inv s (cpt (e.v s + x1 y * (X - Side.left.select 0 fullTurn)))
    rw [show Side.left.select 0 fullTurn = 0 from rfl, hvw, sub_zero]
    congr 2
    simp only [hx1]
    rw [div_mul_cancel₀ _ hX0.ne']; ring
  have hlog2 : ∀ y ∈ Icc c (d + fullTurn),
      C.logPoint (y * I) = (e.prefixTo s).run (mb (x2 y)) := by
    intro y hy
    rw [hlogθ, ← (b4 _ (hx2m y hy)).2]
    show _ = e.inv s (cpt (e.v s + x2 y * (X - Side.right.select 0 fullTurn)))
    rw [show Side.right.select 0 fullTurn = 2 * Real.pi from rfl, hvw]
    congr 2
    simp only [hx2]
    rw [show X - 2 * Real.pi = -(2 * Real.pi - X) by ring, mul_neg, div_mul_cancel₀ _ h2X.ne']; ring
  have hx1c' : ContinuousOn x1 (Icc d c) := by
    rw [hx1]; exact ((hθc.sub continuous_const).div_const _).continuousOn
  have hx2c' : ContinuousOn x2 (Icc c (d + fullTurn)) := by
    rw [hx2]; exact ((continuous_const.sub hθc).div_const _).continuousOn
  refine ⟨fun y => ma (x1 y), fun y => mb (x2 y),
    ⟨a1.comp hx1c' hx1m, ?_, ?_, fun y hy => ⟨(a4 _ (hx1m y hy)).1, hlog1 y hy⟩⟩,
    ⟨b1.comp hx2c' hx2m, ?_, ?_, fun y hy => ⟨(b4 _ (hx2m y hy)).1, hlog2 y hy⟩⟩, ?_⟩
  · intro p hp q hq hpq
    refine a2 (hx1m q hq) (hx1m p hp) ?_
    exact div_le_div_of_nonneg_right (by linarith [hθa.antitone hpq]) hX0.le
  · show ma (x1 d) = 1
    rw [hx1d, a3]
  · intro p hp q hq hpq
    refine b2 (hx2m p hp) (hx2m q hq) ?_
    exact div_le_div_of_nonneg_right (by linarith [hθa.antitone hpq]) h2X.le
  · show mb (x2 (d + fullTurn)) = 1
    rw [hx2e, b3]
  · show ma (x1 c) ≠ mb (x2 c) ∨ (ma (x1 c) = 0 ∧ mb (x2 c) = 0)
    rw [hx1c, hx2c]
    exact hab

/-- **The force of a marked cut is read at the angle of the force of its ray.** -/
theorem force_read {I : AnnularCut} (hI : I.marked) (hk : I.stubMark) {e : PlaneRay} (he : e.generated)
    (hst : I.stub = e.prefixTo I.time) (hb : e.banksAt I.time) (h0 : e.η I.time ≠ 0) (h1 : e.η I.time ∉ e.η '' Iio I.time) :
    I.logPoint (I.force * Complex.I) = e.inv I.time (cpt (e.v I.time)) := by
  have hs0 : I.stub.start = pt 0 := by rw [hst]; exact N77_2Fin.start_prefix he _
  have hfin : I.stub.finish = pt (e.η I.time) := by rw [hst]; exact IGBlueprint.Lib.N43_2Fin.finish_prefixTo (he _)
  obtain ⟨f, hR, -⟩ := N78_SexFin.ring_data hI hs0 (by rw [hfin]; exact fun h => h0 (OnePoint.coe_injective h))
  have hF : stubFill I.stub ⊆ I.outer.region := hI.2.1
  rw [hst] at hR hF
  obtain ⟨d₀, hd⟩ := exists_cut_read hI.1 he hb h0 h1 hF hR
  obtain ⟨φ, c1, -, -⟩ := hd 0
  obtain ⟨k, hkd⟩ := QMeas.driverTurn _ I c1 hI rfl hst rfl rfl
  obtain ⟨ψ, b1, b2, b3⟩ := hd (-k)
  have hdr : I.driver = d₀ - ((-k : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [hkd]; simp only [fullTurn]; push_cast; ring
  have hfo := QMeas.forceUnique _ I b1 hI b2 hk rfl hst rfl rfl hdr
  have hlp := QMeas.logPoint_eq (J := ⟨I.outer, e.prefixTo I.time, I.time, I.modulus, d₀ - ((-k : ℤ) : ℝ) * (2 * Real.pi), ψ⟩) (J' := I) rfl hst rfl
  rw [hlp, hfo]; exact b3

end IGBlueprint.Lib.N78_SexOpn
