import IGBlueprint.Lib.N62_8FinStRes
import IGBlueprint.Lib.N62_8FinStTur
import IGBlueprint.Lib.N62_8FinBkMove
import IGBlueprint.Lib.N8_3FinReal

/-!
# Node 62.8: the heights of the path of a stage at an interior point

`stage_banked`: at an interior point the path of a regular stage has the flow line heights on both sides, for the field of
the stage. The stage is restarted at a time shortly before, where the path of the restarted stage does not meet the line.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Real
open QuantumZipper (fwdHull fwdMap fwdMapInv Hbar)

namespace IGBlueprint.Lib.N62_8Fin

open IGBlueprint IGBlueprint.Lib.N62_4 IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N4_6Gen IGBlueprint.Lib.N27_4Fin

variable {X : Stage} {w : Word} {q : ℝ≥0} {k : ℝ} {g : HField}

/-- The secants of an arc from the origin on an interval. -/
theorem arc_secants {c : ℝ → ℂ} {u u₁ : ℝ} (hu : 0 < u) (h1 : u < u₁) (hc : ContinuousOn c (Ico 0 u₁)) (hi : InjOn c (Ico 0 u₁))
    (h0 : c 0 = 0) (him : ∀ t ∈ Ico 0 u₁, 0 ≤ (c t).im) :
    ∃ a : ℝ → ℝ → ℝ, liftedSecants (Icc 0 u) c a ∧ ∀ s ∈ Ioc 0 u, a 0 s = (c s).arg := by
  have hu1 : 0 < u₁ := hu.trans h1
  have hm : MapsTo (fun s => u₁ * s) (Ico 0 1) (Ico 0 u₁) := fun s hs =>
    ⟨mul_nonneg hu1.le hs.1, by have := mul_lt_mul_of_pos_left hs.2 hu1; simpa using this⟩
  have hm' : MapsTo (fun s => s / u₁) (Icc 0 u) (Ico 0 1) := fun s hs =>
    ⟨div_nonneg hs.1 hu1.le, (div_lt_one hu1).2 (hs.2.trans_lt h1)⟩
  have e : ∀ s, u₁ * (s / u₁) = s := fun s => mul_div_cancel₀ _ hu1.ne'
  obtain ⟨a, ha, ha0⟩ := exists_secants (v := fun s => c (u₁ * s)) (hc.comp (by fun_prop) hm)
    (fun s hs r hr h => mul_left_cancel₀ hu1.ne' (hi (hm hs) (hm hr) h)) (fun t ht => by
      show 0 ≤ (c (u₁ * t) - c (u₁ * 0)).im
      rw [mul_zero, h0, sub_zero]; exact him _ (hm ht))
  refine ⟨fun s r => a (s / u₁) (r / u₁), ⟨?_, fun p hp => ?_⟩, fun s hs => ?_⟩
  · exact ha.1.comp (f := fun p : ℝ × ℝ => (p.1 / u₁, p.2 / u₁)) (by fun_prop) fun p hp =>
      ⟨hm' hp.1, hm' hp.2.1, (div_lt_div_iff_of_pos_right hu1).2 hp.2.2⟩
  · have := ha.2 (p.1 / u₁, p.2 / u₁) ⟨hm' hp.1, hm' hp.2.1, (div_lt_div_iff_of_pos_right hu1).2 hp.2.2⟩
    simpa only [e] using this
  · have := ha0 (s / u₁) ⟨div_pos hs.1 hu1, (hm' (Ioc_subset_Icc_self hs)).2⟩
    dsimp only at this ⊢
    rw [zero_div, this, e, mul_zero, h0, sub_zero]

/-- The path of a stage in the closed half-plane. -/
theorem reg_im (h : Reg w X) {t : ℝ≥0} (ht : (t : ℝ≥0∞) ≤ X.life) : 0 ≤ (X.η t).im := h.gen.2.1 t ht

theorem zip_low (hX : Reg w X) (hq : (q : ℝ≥0∞) ≤ X.life) {z : ℂ} (hz : z ∈ QuantumZipper.H) : z.im ≤ (zipMap X q z).im := by
  rw [zip_eq hX hq hz]
  exact N8_3Fin.im_le_inv (drv_cont hX) (drv_zero hX) q.coe_nonneg hz

theorem zip_zero (hX : Reg w X) (hq0 : 0 < q) (hq : (q : ℝ≥0∞) < X.life) : zipMap X q 0 = X.η q := by
  have h := (N4_6PostPhys.zipChart_geom hX.gen hX.fr.1 hX.zero hq0 hq).2.2.2
  unfold zipMap
  rw [h]; rfl

/-- The chart of a stage misses its past. -/
theorem zip_off (R : N43_1Fin.Rst X (later X w q) q) (hX : Reg w X) {z : ℂ} (hz : z ∈ QuantumZipper.H) {r : ℝ≥0} (hr : r ≤ q) :
    zipMap X q z ≠ X.η r := by
  rw [zip_eq hX R.lt.le hz]
  intro h
  have h1 : X.unzip q z ∈ IGBlueprint.H \ fwdHull X.toDrive.realDriver q := R.unzip_image ▸ mem_image_of_mem _ hz
  obtain ⟨⟨z₀, hz₀, hcomp⟩, -⟩ := R.ga.1.2.2 q R.lt
  have hcomp' : connectedComponentIn (IGBlueprint.H \ X.η '' Icc 0 q) z₀ = IGBlueprint.H \ fwdHull X.toDrive.realDriver q := hcomp
  rw [← hcomp'] at h1
  exact (connectedComponentIn_subset _ _ h1).2 ⟨r, ⟨bot_le, hr⟩, h.symm⟩

/-- **The turn of the chart of a stage, seen from the tip.** -/
theorem exists_zipTurn (R : N43_1Fin.Rst X (later X w q) q) (hX : Reg w X) :
    ∃ L : ℂ → ℂ → ℝ, PairLift (insert 0 QuantumZipper.H) (zipMap X q) L ∧
      (∀ z ∈ QuantumZipper.H, Tendsto (L z) (𝓝[≠] z) (𝓝 (zipArg X q z))) ∧
      ∃ B > 0, ∀ y : ℝ, B < y → L 0 (y * Complex.I) =
        (zipMap X q (y * Complex.I) - zipMap X q 0).arg - ((y : ℂ) * Complex.I).arg := by
  have hP := zip_plate hX R.pos R.lt.le
  have hHS : QuantumZipper.H ⊆ insert 0 QuantumZipper.H := subset_insert _ _
  have hSH : insert 0 QuantumZipper.H ⊆ Hbar :=
    insert_subset (show (0 : ℝ) ≤ (0 : ℂ).im by simp) fun z hz => (show (0 : ℝ) < z.im from hz).le
  have hi : InjOn (zipMap X q) (insert 0 QuantumZipper.H) := by
    refine (injOn_insert fun h => lt_irrefl (0 : ℝ) (by simpa using (show (0 : ℝ) < (0 : ℂ).im from h))).2 ⟨hP.inj, ?_⟩
    rintro ⟨z, hz, h⟩
    rw [zip_zero hX R.pos R.lt] at h
    exact zip_off R hX hz le_rfl h
  obtain ⟨B, hB⟩ := zip_tame hX R.pos R.lt.le .right (π / 2) (by positivity)
  obtain ⟨t1, t2⟩ := hB (B + 1) (by linarith)
  set y₀ : ℝ := Side.right.sign * (B + 1) with hy₀
  obtain ⟨ρ, hρ, t2⟩ := Metric.mem_nhdsWithin_iff.1 t2
  obtain ⟨L, h1, h2, h3⟩ := exists_turnO hHS hSH (hP.cont.mono hSH) hP.hol hi hP.lift hρ
    (fun z hz hzb => t2 ⟨hzb, hz⟩)
  exact ⟨L, h1, h2, turn_high hHS hSH (mem_insert _ _) hP.cont h1 (fun z hz => zip_low hX R.lt.le hz) hρ t1.self_of_nhds h3⟩

/-- **The path of the stage seen from the restarted stage.** -/
theorem stage_carries (R : N43_1Fin.Rst X (later X w q) q) (hX : Reg w X) {L : ℂ → ℂ → ℝ}
    (hL : PairLift (insert 0 QuantumZipper.H) (zipMap X q) L)
    (hhigh : ∃ B > 0, ∀ y : ℝ, B < y → L 0 (y * Complex.I) =
        (zipMap X q (y * Complex.I) - zipMap X q 0).arg - ((y : ℂ) * Complex.I).arg)
    {a : Passage} {τ : ℝ → ℝ≥0} (A : Rides a X.η X.life τ) (ha0 : a.offset = 0) {v : Passage} (hv0 : v.offset = 0) {T : ℝ≥0}
    (hT : (T : ℝ≥0∞) < X.life) (hvI : v.I = Ioo 0 ((T : ℝ) - q)) (hvp : ∀ s, v.pos s = (later X w q).η s.toNNReal)
    (hva : liftedSecants (Icc 0 ((T : ℝ) - q)) v.pos v.arg) (hvn : ∀ s ∈ Ioc 0 ((T : ℝ) - q), v.arg 0 s = (v.pos s).arg)
    (hup : ∀ s : ℝ≥0, q < s → s ≤ T → X.η s ∈ IGBlueprint.H) (k : ℝ) :
    Carries k 0 QuantumZipper.H (zipMap X q) L a v {r ∈ Ioo (0 : ℝ) 1 | q < τ r ∧ τ r < T} (fun r => (τ r : ℝ) - q) := by
  have hP := zip_plate hX R.pos R.lt.le
  have hI : ∀ {r : ℝ}, r ∈ Ioo (0 : ℝ) 1 → r ∈ Ico (0 : ℝ) 1 := fun h => Ioo_subset_Ico_self h
  -- the restarted path
  have hp : ∀ s : ℝ≥0, q < s → s ≤ T → v.pos ((s : ℝ) - q) ∈ QuantumZipper.H ∧ zipMap X q (v.pos ((s : ℝ) - q)) = X.η s := by
    intro s hs hsT
    have h1 : q + (s - q) = s := add_tsub_cancel_of_le hs.le
    have h2 : ((s : ℝ) - q).toNNReal = s - q := by rw [← NNReal.coe_sub hs.le, Real.toNNReal_coe]
    have h3 := R.future (tsub_pos_of_lt hs) (by rw [h1]; exact (ENNReal.coe_le_coe.2 hsT).trans_lt hT) (by rw [h1]; exact hup s hs hsT)
    rw [h1] at h3
    rw [hvp, h2]
    exact ⟨h3.1, (zip_eq hX R.lt.le h3.1).trans h3.2⟩
  obtain ⟨r₀, hr₀, hτ₀⟩ := A.surj q R.lt
  have hr₀0 : 0 ≤ r₀ := hr₀.1
  refine ⟨fun r hr => by rw [A.I]; exact hr.1, fun r hr => ?_, fun r hr s hs hrs => ?_, ?_, fun r hr => ?_, fun r hr s hs hrs => ?_⟩
  · rw [hvI]
    have h1 : (q : ℝ) < τ r := hr.2.1
    have h2 : (τ r : ℝ) < T := hr.2.2
    exact ⟨by linarith, by linarith⟩
  · have : (τ r : ℝ) < τ s := A.mono (hI hr.1) (hI hs.1) hrs
    linarith
  · exact ((NNReal.continuous_coe.comp_continuousOn A.cont).mono fun r hr => hI hr.1).sub continuousOn_const
  · obtain ⟨h1, h2⟩ := hp (τ r) hr.2.1 hr.2.2.le
    exact ⟨h1, h2.trans (A.pos r (hI hr.1)).symm⟩
  · rw [ha0, hv0]
    simp only [zero_add]
    congr 1
    -- the later point is held
    obtain ⟨z1, z2⟩ := hp (τ s) hs.2.1 hs.2.2.le
    set z := v.pos ((τ s : ℝ) - q) with hz
    have hs' := hI hs.1
    have z3 : zipMap X q z = a.pos s := z2.trans (A.pos s hs').symm
    have hrs0 : r₀ < s := (A.mono.lt_iff_lt hr₀ hs').1 (by rw [hτ₀]; exact hs.2.1)
    have hsub : Icc 0 r₀ ⊆ Ico (0 : ℝ) 1 := fun x hx => ⟨hx.1, hx.2.trans_lt hr₀.2⟩
    have hsub' : Ico r₀ s ⊆ Ico (0 : ℝ) 1 := fun x hx => ⟨hr₀0.trans hx.1, hx.2.trans hs'.2⟩
    have ha : ∀ x ∈ Ico (0 : ℝ) s, ArgOf (a.arg x s) (zipMap X q z - a.pos x) := fun x hx => by
      rw [z3]; exact A.sec.2 (x, s) ⟨⟨hx.1, hx.2.trans hs'.2⟩, hs', hx.2⟩
    have hac : ContinuousOn (fun x => a.arg x s) (Ico 0 s) :=
      A.sec.1.comp (f := fun x : ℝ => (x, s)) (by fun_prop) fun x hx => ⟨⟨hx.1, hx.2.trans hs'.2⟩, hs', hx.2⟩
    have hp0 : a.pos 0 = 0 := by
      rw [A.pos 0 (by simp), A.zero]; exact hX.gen.1.1
    have s0 : 0 < s := hs.1.1
    have base : a.arg r₀ s = z.arg + L 0 z := by
      refine turn_past (subset_insert _ _) (mem_insert _ _) hP.cont hP.up hL (fun z hz => zip_low hX R.lt.le hz) hhigh
        (γ := a.pos) hr₀0 (A.posCont.mono hsub) hp0 ?_ (fun x hx z hz => ?_) z1 (β := fun x => a.arg x s)
        (hac.mono fun x hx => ⟨hx.1, hx.2.trans_lt hrs0⟩) (fun x hx => ha x ⟨hx.1, hx.2.trans_lt hrs0⟩) ?_
      · rw [A.pos _ hr₀, hτ₀, zip_zero hX R.pos R.lt]
      · rw [A.pos x (hsub hx)]
        exact zip_off R hX hz (hτ₀ ▸ A.mono.monotoneOn (hsub hx) hr₀ hx.2)
      · show a.arg 0 s = _
        rw [A.start s hs.1, hp0, sub_zero, z3]
    -- the earlier point moves from the tip
    have hts : (τ s : ℝ) - q ∈ Ioc 0 ((T : ℝ) - q) := by
      have h1 : (q : ℝ) < τ s := hs.2.1
      have h2 : (τ s : ℝ) < T := hs.2.2
      exact ⟨by linarith, by linarith⟩
    have htx : ∀ x ∈ Ico r₀ s, (τ x : ℝ) - q ∈ Icc 0 ((T : ℝ) - q) ∧ (τ x : ℝ) - q < (τ s : ℝ) - q := fun x hx => by
      have h1 : (q : ℝ) ≤ τ x := by exact_mod_cast hτ₀ ▸ A.mono.monotoneOn hr₀ (hsub' hx) hx.1
      have h2 : (τ x : ℝ) < τ s := A.mono (hsub' hx) hs' hx.2
      exact ⟨⟨by linarith, by linarith [hts.2]⟩, by linarith⟩
    have hx0 : ∀ x ∈ Ico r₀ s, v.pos ((τ x : ℝ) - q) ∈ insert 0 QuantumZipper.H ∧ zipMap X q (v.pos ((τ x : ℝ) - q)) = a.pos x ∧
        v.pos ((τ x : ℝ) - q) ≠ z := fun x hx => by
      have hne : a.pos x ≠ a.pos s := fun h => hx.2.ne (A.posInj (hsub' hx) hs' h)
      rcases eq_or_lt_of_le hx.1 with h1 | h1
      · subst h1
        have h2 : v.pos ((τ r₀ : ℝ) - q) = 0 := by
          rw [hvp, hτ₀, sub_self, Real.toNNReal_zero]; exact R.gb.1.1
        have h3 : zipMap X q 0 = a.pos r₀ := by rw [zip_zero hX R.pos R.lt, A.pos _ hr₀, hτ₀]
        rw [h2]
        exact ⟨mem_insert _ _, h3, fun h => hne (by rw [← h3, h, z3])⟩
      · have h2 : q < τ x := hτ₀ ▸ A.mono hr₀ (hsub' hx) h1
        obtain ⟨h3, h4⟩ := hp (τ x) h2 ((A.mono (hsub' hx) hs' hx.2).le.trans hs.2.2.le)
        have h5 := h4.trans (A.pos x (hsub' hx)).symm
        exact ⟨mem_insert_of_mem _ h3, h5, fun h => hne (by rw [← h5, h, z3])⟩
    have hτc : ContinuousOn (fun x => (τ x : ℝ) - q) (Ico r₀ s) :=
      ((NNReal.continuous_coe.comp_continuousOn A.cont).mono hsub').sub continuousOn_const
    have hvc : Continuous v.pos := by
      have : v.pos = fun s : ℝ => (later X w q).η s.toNNReal := funext hvp
      rw [this]; exact (N2_5.continuous_eta_of_generated R.gb).comp continuous_real_toNNReal
    have k1 : ContinuousOn (fun x => v.arg ((τ x : ℝ) - q) ((τ s : ℝ) - q) + L (v.pos ((τ x : ℝ) - q)) z) (Ico r₀ s) := by
      refine ContinuousOn.add ?_ ?_
      · exact hva.1.comp (f := fun x : ℝ => ((τ x : ℝ) - q, (τ s : ℝ) - q)) (hτc.prodMk continuousOn_const) fun x hx =>
          ⟨(htx x hx).1, Ioc_subset_Icc_self hts, (htx x hx).2⟩
      · exact hL.1.comp (f := fun x : ℝ => (v.pos ((τ x : ℝ) - q), z)) ((hvc.comp_continuousOn hτc).prodMk continuousOn_const)
          fun x hx => ⟨(hx0 x hx).1, mem_insert_of_mem _ z1, (hx0 x hx).2.2⟩
    have h1 := lift_diff isPreconnected_Ico (hac.mono fun x hx => ⟨hr₀0.trans hx.1, hx.2⟩) k1
      (G := fun x => zipMap X q z - a.pos x) (fun x hx => ha x ⟨hr₀0.trans hx.1, hx.2⟩) (fun x hx => by
        obtain ⟨g1, g2, g3⟩ := hx0 x hx
        have h2 := N29_1.argOf_product (hva.2 ((τ x : ℝ) - q, (τ s : ℝ) - q) ⟨(htx x hx).1, Ioc_subset_Icc_self hts, (htx x hx).2⟩)
          ((hL.2 _ g1 z (mem_insert_of_mem _ z1) g3).1)
        dsimp only at h2
        rwa [mul_div_cancel₀ _ (sub_ne_zero.2 g3.symm), g2] at h2) (x := r) (y := r₀)
      ⟨((A.mono.lt_iff_lt hr₀ (hI hr.1)).1 (by rw [hτ₀]; exact hr.2.1)).le, hrs⟩ ⟨le_rfl, hrs0⟩
    have h2 : v.pos ((τ r₀ : ℝ) - q) = 0 := by
      rw [hvp, hτ₀, sub_self, Real.toNNReal_zero]; exact R.gb.1.1
    rw [base, h2, hτ₀, sub_self, hvn _ hts, sub_self] at h1
    exact sub_eq_zero.1 h1

/-- **The heights of the path of a stage at an interior point.** -/
theorem stage_banked (hX : Reg w X) (R : N43_1Fin.Rst X (later X w q) q) (hb : Reg (X.reword w q) (later X w q))
    (ho : (X.reword w q).ordered) {a : Passage} {τ : ℝ → ℝ≥0} (A : Rides a X.η X.life τ) (ha0 : a.offset = 0)
    {T : ℝ≥0} (hT : (T : ℝ≥0∞) < X.life) (hR : Reads k (X.reword w T) (X.active k g T))
    (hup : ∀ s : ℝ≥0, q < s → s ≤ T → X.η s ∈ IGBlueprint.H) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hqr : q < τ r) (hrT : τ r < T) :
    Banked k g a r := by
  have hqT : (q : ℝ) < T := hqr.trans hrT
  obtain ⟨L, h1, h2, h3⟩ := exists_zipTurn R hX
  -- a little more time
  obtain ⟨T₁, hTT, hT₁⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hT
  have hTT' : (T : ℝ) < T₁ := ENNReal.coe_lt_coe.1 hTT
  have hlife : ∀ s ∈ Ico (0 : ℝ) ((T₁ : ℝ) - q), ((s.toNNReal : ℝ≥0) : ℝ≥0∞) < (later X w q).life := fun s hs => by
    show _ < X.life - q
    refine lt_tsub_iff_right.2 (lt_trans ?_ hT₁)
    rw [← ENNReal.coe_add, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, NNReal.coe_add, Real.coe_toNNReal _ hs.1]
    linarith [hs.2]
  have hbc : Continuous fun s : ℝ => (later X w q).η s.toNNReal := hb.cont.comp continuous_real_toNNReal
  obtain ⟨arg, k1, k2⟩ := arc_secants (c := fun s : ℝ => (later X w q).η s.toNNReal) (u := (T : ℝ) - q) (u₁ := (T₁ : ℝ) - q)
    (by linarith) (by linarith) hbc.continuousOn (fun s hs t ht hst => by
      have := hb.inj (hlife s hs).le (hlife t ht).le hst
      rwa [Real.toNNReal_eq_toNNReal_iff hs.1 ht.1] at this) (by rw [Real.toNNReal_zero]; exact R.gb.1.1)
    (fun s hs => reg_im hb (hlife s hs).le)
  set v : Passage := ⟨Ioo 0 ((T : ℝ) - q), fun s => (later X w q).η s.toNNReal, arg, 0⟩ with hv
  have C := stage_carries R hX h1 h3 A ha0 (v := v) rfl hT rfl (fun _ => rfl) k1 k2 hup k
  -- the restarted path before the time `T`
  have hqT' : q ≤ T := (hqr.trans hrT).le
  have e1 : q + (T - q) = T := add_tsub_cancel_of_le hqT'
  have hlt : ((T - q : ℝ≥0) : ℝ≥0∞) < (later X w q).life := by
    show _ < X.life - q
    refine lt_tsub_iff_right.2 ?_
    rw [← ENNReal.coe_add, add_comm, e1]; exact hT
  have hB : Banked k (X.active k g q) v ((τ r : ℝ) - q) := by
    refine reg_banked (t := T - q) (u := (T : ℝ) - q) ho hb (tsub_pos_of_lt (hqr.trans hrT)) hlt.le (fun s hs => ?_)
      (by rw [later_reword, later_active hX, e1]; exact hR) (by linarith) continuousOn_id strictMonoOn_id rfl
      (NNReal.coe_sub hqT').symm (fun _ _ => rfl) k1 k2 rfl ⟨sub_pos.2 hqr, by
        have : (τ r : ℝ) < T := hrT
        linarith⟩
    have hsT : q + s ≤ T := (add_le_add_right hs.2 q).trans e1.le
    exact (R.future hs.1 ((ENNReal.coe_le_coe.2 hsT).trans_lt hT) (hup _ (lt_add_of_pos_right q hs.1) hsT)).1
  have hP := zip_plate hX R.pos R.lt.le
  have hsub : QuantumZipper.H ⊆ insert 0 QuantumZipper.H := subset_insert _ _
  refine banked_carry (V := hWin) (W := hWin) (O := hWin) (f := zipMap X q) (β := zipArg X q) (c := 0) le_rfl hP.hol hP.inj hP.up
    hP.lift.1 (PairLift.mono' h1 hsub) h2 ?_ C ?_ rfl hB
  · rw [N21_2.restrictField_self, N21_2Fin.shift_zero]
    exact (N4_6FieldRead.pullAdd_congr_on g (fun z hz => zip_eq hX R.lt.le hz) fun z _ => by simp only [zipArg]; ring).symm
  · have h4 : ContinuousAt τ r := (A.cont r (Ioo_subset_Ico_self hr)).continuousAt (Ico_mem_nhds hr.1 hr.2)
    filter_upwards [Ioo_mem_nhds hr.1 hr.2, h4.eventually (Ioo_mem_nhds hqr hrT)] with x hx hx'
    exact ⟨hx, hx'⟩

end IGBlueprint.Lib.N62_8Fin
