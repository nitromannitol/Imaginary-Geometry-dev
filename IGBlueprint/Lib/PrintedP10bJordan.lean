import IGBlueprint.Lib.PrintedP10b
import IGBlueprint.Lib.PrintedP10a
import IGBlueprint.Lib.N35_1BranchPlane

/-! IG IV, Theorems 4.1 and 4.6: the sides of the cone in a Jordan domain. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.P10b
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N25_6Fin
open IGBlueprint.Lib.N62_8Fin (Sample Carrier)
open IGBlueprint.Lib.N57_2Fin (wp wp_ne wp_inj wp_cont wp_zero)
open IGBlueprint.Lib.N72_0Fin.Loc (Lin)
open IGBlueprint.Lib.N72_8Fin (rayArc arcFun arc_cont)

/-! ### Curves -/

/-- A piece of a curve, between two times of a clock. -/
theorem sub_part {G : ℝ → Sph} {φ : ℝ → ℝ} (hmono : MonotoneOn φ unitInterval)
    (hφ : ContinuousOn φ unitInterval) (hmaps : MapsTo φ unitInterval unitInterval)
    (hrun : ∀ s ∈ unitInterval, (Curve.ofFun G).run (φ s) = G s)
    (hG : ContinuousOn G unitInterval) {a b : ℝ} (ha : a ∈ unitInterval) (hb : b ∈ unitInterval)
    (hab : a ≤ b) (hlt : φ a < φ b) :
    (Curve.ofFun G).part (φ a) (φ b) = Curve.ofFun fun u => G (a + (b - a) * u) := by
  set X := Curve.ofFun G with hX
  have haff : ∀ u ∈ unitInterval, a + (b - a) * u ∈ unitInterval := fun u hu => by
    refine ⟨by nlinarith [ha.1, hu.1], ?_⟩
    have : (b - a) * u ≤ (b - a) * 1 := mul_le_mul_of_nonneg_left hu.2 (by linarith)
    linarith [hb.2]
  have hle : ∀ u ∈ unitInterval, a ≤ a + (b - a) * u ∧ a + (b - a) * u ≤ b := fun u hu => by
    have h1 : 0 ≤ (b - a) * u := mul_nonneg (by linarith) hu.1
    have h2 : (b - a) * u ≤ (b - a) * 1 := mul_le_mul_of_nonneg_left hu.2 (by linarith)
    exact ⟨by linarith, by linarith⟩
  set ψ : ℝ → ℝ := fun u => (φ (a + (b - a) * u) - φ a) / (φ b - φ a) with hψ
  have hd : 0 < φ b - φ a := by linarith
  have hψm : ∀ u ∈ unitInterval, ψ u ∈ unitInterval := fun u hu => by
    have h1 := hmono ha (haff u hu) (hle u hu).1
    have h2 := hmono (haff u hu) hb (hle u hu).2
    exact ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith)⟩
  have hψc : ContinuousOn ψ unitInterval :=
    ((hφ.comp (by fun_prop) haff).sub continuousOn_const).div_const _
  have hψmono : MonotoneOn ψ unitInterval := fun u hu v hv huv => by
    have h1 := hmono (haff u hu) (haff v hv)
      (by nlinarith [mul_le_mul_of_nonneg_left huv (show 0 ≤ b - a by linarith)])
    exact div_le_div_of_nonneg_right (by linarith) hd.le
  have h0 : ψ 0 = 0 := by simp [hψ]
  have h1 : ψ 1 = 1 := by
    simp only [hψ, mul_one, add_sub_cancel]
    exact div_self hd.ne'
  have hFc : ContinuousOn (fun s => X.run (φ a + (φ b - φ a) * s)) unitInterval := by
    refine (N1_2.continuousOn_run X).comp (by fun_prop) fun s hs => ?_
    have h2 : (φ b - φ a) * s ≤ (φ b - φ a) * 1 := mul_le_mul_of_nonneg_left hs.2 hd.le
    exact ⟨by nlinarith [(hmaps ha).1, hs.1], by linarith [(hmaps hb).2]⟩
  show Curve.ofFun (fun s => X.run (φ a + (φ b - φ a) * s)) = _
  rw [← N5_2.ofFun_comp hFc hψm hψc hψmono h0 h1]
  refine N5_2.ofFun_congr fun u hu => ?_
  have e : φ a + (φ b - φ a) * ψ u = φ (a + (b - a) * u) := by
    simp only [hψ]; field_simp; ring
  show X.run (φ a + (φ b - φ a) * ψ u) = _
  rw [e]
  exact hrun _ (haff u hu)

/-- Continuity on the image of the unit interval is continuity along the map. -/
theorem contOn_image {Y Z : Type*} [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z]
    {f : ℝ → Y} {g : Y → Z} (hf : ContinuousOn f unitInterval)
    (hg : ContinuousOn (g ∘ f) unitInterval) : ContinuousOn g (f '' unitInterval) := by
  rw [continuousOn_iff_isClosed]
  intro t ht
  obtain ⟨u, hu, e⟩ := (continuousOn_iff_isClosed.1 hg) t ht
  have hc : IsCompact (f '' (u ∩ unitInterval)) :=
    ((isCompact_Icc.inter_left hu)).image_of_continuousOn (hf.mono inter_subset_right)
  refine ⟨_, hc.isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨hy, x, hx, rfl⟩
    have : x ∈ (g ∘ f) ⁻¹' t ∩ unitInterval := ⟨hy, hx⟩
    rw [e] at this
    exact ⟨⟨x, this, rfl⟩, x, hx, rfl⟩
  · rintro ⟨⟨x, hx, rfl⟩, h2⟩
    have : x ∈ (g ∘ f) ⁻¹' t ∩ unitInterval := by rw [e]; exact hx
    exact ⟨this.1, h2⟩

/-- A curve given by a path, mapped by a map which is continuous where the path runs. -/
theorem map_ofFun {F : ℝ → Sph} (hF : ContinuousOn F unitInterval) {g : SphereMap} {A : Set Sph}
    (hmaps : MapsTo F unitInterval A) (hg : ContinuousOn g A) :
    (Curve.ofFun F).map g = Curve.ofFun (g ∘ F) := by
  obtain ⟨φ, h1, h2, h3, h4, h5, -, h7⟩ := N11_1FinFin.clock_exists hF
  have hr : MapsTo (Curve.ofFun F).run unitInterval A := fun t ht => by
    have : (Curve.ofFun F).run t ∈ (Curve.ofFun F).trace := ⟨t, ht, rfl⟩
    rw [N5_2.trace_ofFun hF] at this
    obtain ⟨u, hu, e⟩ := this
    exact e ▸ hmaps hu
  have hGc : ContinuousOn (g ∘ (Curve.ofFun F).run) unitInterval :=
    hg.comp (N1_2.continuousOn_run _) hr
  show Curve.ofFun (g ∘ (Curve.ofFun F).run) = _
  rw [← N5_2.ofFun_comp hGc h3 h2 h1 h4 h5]
  refine N5_2.ofFun_congr fun u hu => ?_
  exact congrArg g (h7 u hu)

/-! ### The cone projection -/

theorem cone_maps : MapsTo coneProjection (closure half) (closure disc) := by
  intro y hy
  rw [N46_1.closure_disc]
  rcases N29_5.closure_half ▸ hy with rfl | ⟨w, hw, rfl⟩
  · rw [N72_7Fin.cone_pole]
    exact ⟨1, by simp, rfl⟩
  · by_cases h0 : w = 0
    · subst h0
      rw [N72_5Fin.cone_zero]
      exact ⟨0, by simp, rfl⟩
    · rw [N72_6Fin.cone_pt h0]
      refine ⟨_, ?_, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_exp, ← Real.exp_zero, Real.exp_le_exp]
      have h4 : (coverTurn w).re = -w.im / Complex.normSq w := by
        simp [coverTurn, Complex.div_re, neg_div]
      rw [h4]
      exact div_nonpos_of_nonpos_of_nonneg (by simpa using hw) (Complex.normSq_nonneg _)

/-- A point has only countably many preimages in the closed half plane. -/
theorem cone_count (y : Sph) : (closure half ∩ coneProjection ⁻¹' {y}).Countable := by
  have h1 : ∀ c : ℂ, {w : ℂ | Complex.exp (coverTurn w) = c}.Countable := by
    intro c
    have h2 : {v : ℂ | Complex.exp v = c}.Countable := by
      rcases eq_empty_or_nonempty {v : ℂ | Complex.exp v = c} with h | ⟨v0, hv0⟩
      · rw [h]; exact countable_empty
      refine (countable_range fun n : ℤ => v0 + n * (2 * π * Complex.I)).mono fun v hv => ?_
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (hv.trans hv0.symm)
      exact ⟨n, hn.symm⟩
    have h5 : {w : ℂ | Complex.exp (coverTurn w) = c} ⊆ (fun v => -Complex.I / v) '' {v : ℂ | Complex.exp v = c} := by
      intro w hw
      refine ⟨coverTurn w, hw, ?_⟩
      show -Complex.I / (-Complex.I / w) = w
      rcases eq_or_ne w 0 with rfl | h0
      · simp
      · have hI := Complex.I_ne_zero
        field_simp
    exact (h2.image _).mono h5
  have h3 : ∀ c : ℂ, ({pole, pt 0} ∪ pt '' {w : ℂ | Complex.exp (coverTurn w) = c}).Countable :=
    fun c => (((countable_singleton _).insert _)).union ((h1 c).image _)
  have h4 : ∀ z : ℂ, pt z = y → True := fun _ _ => trivial
  refine (h3 (value y)).mono fun x hx => ?_
  obtain ⟨hx, e⟩ := hx
  change coneProjection x = y at e
  rcases N29_5.closure_half ▸ hx with rfl | ⟨w, -, rfl⟩
  · exact Or.inl (Or.inl rfl)
  · by_cases h0 : w = 0
    · subst h0; exact Or.inl (Or.inr rfl)
    · refine Or.inr ⟨w, ?_, rfl⟩
      rw [N72_6Fin.cone_pt h0] at e
      show Complex.exp (coverTurn w) = value y
      rw [← e]; rfl

/-! ### The arc of the source ray -/

/-- Each side begins with the arc of its source line up to every live time. This repeats the proof of
`p10a_proof`, with the arc itself in the conclusion. -/
theorem arcs (p : ConeProfile) (hp : p.good) (hr : p.a₀ ≤ p.r) :
    ∀ᵐ x ∂p.markedLaw, ∀ s : Side,
      Fine (around dWin 0) (p.sourceRay (s.θ+π) (-x.2)) ∧ ((p.banks x) s).Simple ∧
      ((p.banks x) s).start = pt 0 ∧ ((p.banks x) s).finish = pole ∧
      ((p.banks x) s).trace ⊆ closure half ∧
      ∀ T ∈ (p.sourceLine (s.θ+π) x).I, ∃ v ∈ Ioo (0 : ℝ) 1,
        ((p.banks x) s).part 0 v = rayArc (p.sourceLine (s.θ+π) x).pos T ∧
        Lin (p.sourceLine (s.θ+π) x).pos T := by
  have hk := N47_2Fin.dual_flowing hp.1
  obtain ⟨C, hC⟩ := N72_8Fin.exists_rig hk
  have o := N72_8Fin.rest Lib.N33_2.MarkedSplit n34_2 n34_3 n34_4 n25_6 n35_3 n42_2 n46_1
  have h1 := N72_8Fin.allHeldC Lib.N33_2.MarkedSplit n34_2 n34_3 n34_4 n25_6 n35_3 n42_2 n46_1 N72_8Fin.ridOfSeen
    (N72_8Fin.Tp.seamStep Lib.N33_2.MarkedSplit n34_2 n34_3 n34_4 n25_6 n35_3 n42_2 n46_1 o)
    (N72_8Fin.Tp.innerStep Lib.N33_2.MarkedSplit n34_2 n34_3 n34_4 n25_6 n35_3 n42_2 n46_1 o) N72_8Fin.mirStep' hC hp hr
    (fun _ _ => univ) (fun _ _ _ _ _ => Eventually.of_forall fun _ => mem_univ _)
  have h2 := N72_8Fin.starts Lib.N33_2.MarkedSplit n34_2 n34_3 n34_4 n25_6 n35_3 n42_2 n46_1
    (N72_8Fin.startStep Lib.N33_2.MarkedSplit n34_2 n34_3 n34_4 n25_6 n35_3 n42_2 n46_1) hp hr
  have : Countable Side := ⟨⟨fun s => if s = .left then 0 else 1, fun a b h => by cases a <;> cases b <;> simp_all⟩⟩
  have hsrc := ae_all_iff.2 fun s : Side => P10a.source_led (C := C) hp hr hC.carrier (s.θ + π)
  filter_upwards [h1, h2, hsrc] with x hZ hSt hS s
  obtain ⟨hF, hLed⟩ := hS s
  set L := p.sourceLine (s.θ+π) x with hLdef
  set Z := (p.banks x) s with hZdef
  set ℓ := L.pos with hℓ
  have hheld : N72_8Fin.HeldC C p (fun _ _ => univ) x s Z := hZ s
  obtain ⟨hre, hlin⟩ := P10a.source_line hF
  have hZs : Z.start = pt 0 := hheld.half.1
  refine ⟨hF, hheld.simple, hZs, hheld.half.2.1, hheld.half.2.2, fun T hT => ?_⟩
  obtain ⟨hlow, hLin⟩ := hlin T hT
  change Iic T ⊆ L.I at hlow
  change Lin ℓ T at hLin
  change ∀ t ∈ L.I, (ℓ t).re < 0 at hre
  have hne : ∀ t ≤ T, ℓ t ≠ 0 := fun t ht e => by
    have := hre t (hlow ht); rw [e] at this; exact lt_irrefl _ this
  have hZf : ∀ t ≤ T, Z.finish ≠ wp (-Complex.I * ℓ t) := fun t ht e => by
    have h3 : wp 0 = wp (-Complex.I * ℓ t) := by rw [wp_zero, ← e]; exact hheld.half.2.1.symm
    exact mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) (hne t ht) (wp_inj h3).symm
  set A : Set ℝ := {S | S ≤ T ∧ ∀ t ≤ S, wp (-Complex.I * ℓ t) ∈ Z.trace} with hA
  have hAne : A.Nonempty := by
    obtain ⟨S, ⟨w, hw, e1⟩, hST⟩ := ((hSt s).and (Iic_mem_atBot T)).exists
    change Z.part 0 w = rayArc ℓ S at e1
    refine ⟨S, hST, fun t ht => ?_⟩
    have h3 := (P10a.arc_facts hLin hST).2.2.2.1 t ht
    rw [← e1, N15_1.trace_part Z le_rfl hw.1.le hw.2.le] at h3
    exact image_mono (Icc_subset_Icc le_rfl hw.2.le) h3
  have hAb : BddAbove A := ⟨T, fun S hS => hS.1⟩
  set σ := sSup A with hσdef
  have hσT : σ ≤ T := csSup_le hAne fun S hS => hS.1
  have hbelow : ∀ t < σ, wp (-Complex.I * ℓ t) ∈ Z.trace := fun t ht => by
    obtain ⟨S, hS, htS⟩ := exists_lt_of_lt_csSup hAne ht
    exact hS.2 t htS.le
  have hσA : σ ∈ A := by
    refine ⟨hσT, fun t ht => ?_⟩
    rcases ht.lt_or_eq with h3 | rfl
    · exact hbelow t h3
    have hc : ContinuousWithinAt (fun u => wp (-Complex.I * ℓ u)) (Iio σ) σ :=
      (wp_cont.comp_continuousOn (continuousOn_const.mul hLin.cont) σ hσT).mono fun u hu => (le_of_lt hu).trans hσT
    have h4 : wp (-Complex.I * ℓ σ) ∈ closure Z.trace :=
      hc.mem_closure (by rw [closure_Iio]; exact self_mem_Iic) fun u hu => hbelow u hu
    have hcl : IsClosed Z.trace := (isCompact_Icc.image_of_continuousOn (N1_2.continuousOn_run Z)).isClosed
    rwa [hcl.closure_eq] at h4
  have hfull : σ = T := by
    by_contra hcon
    have hlt : σ < T := lt_of_le_of_ne hσT hcon
    obtain ⟨v, hv, eZ, eZr⟩ := P10a.arc_of_trace hLin hσT (hne σ hσT) hheld.simple hZs (hZf σ hσT) hσA.2
    obtain ⟨hYs, hY0, hY1, hYt, hYtr⟩ := P10a.arc_facts hLin (le_refl T)
    set Y := rayArc ℓ T with hY
    have hYf : Y.finish ≠ wp (-Complex.I * ℓ σ) := fun e => by
      rw [hY1] at e
      have := hLin.inj (le_refl T) hσT (mul_left_cancel₀ (neg_ne_zero.2 Complex.I_ne_zero) (wp_inj e))
      exact hlt.ne' this
    obtain ⟨v', hv', eY, eYr⟩ := P10a.arc_of_trace hLin hσT (hne σ hσT) hYs hY0 hYf fun t ht => hYt t (ht.trans hσT)
    have hPne : ℓ σ ≠ 0 := hne σ hσT
    have hPH : coverTurn (ℓ σ) ∈ H := by
      show 0 < (coverTurn (ℓ σ)).im
      have h3 : (ℓ σ).re < 0 := hre σ (hlow hσT)
      have h4 : (coverTurn (ℓ σ)).im = -(ℓ σ).re / Complex.normSq (ℓ σ) := by
        simp [coverTurn, Complex.div_im, neg_div]
      rw [h4]; exact div_pos (by linarith) (Complex.normSq_pos.2 hPne)
    have hZr : Z.run v = pt (coverTurn (ℓ σ)) := by rw [eZr, P10a.wp_turn hPne]
    have hcone : coneProjection (Z.run v) ∈ onSphere dWin := by
      rw [hZr, N72_6Fin.cone_pt (N72_8Fin.Goi.ne0 hPH), P10a.turn_turn hPne]
      refine ⟨_, ?_, rfl⟩
      rw [N40_2Rep.points_dWin]
      show _ ∈ Metric.ball (0 : ℂ) 1
      rw [mem_ball_zero_iff, Complex.norm_exp, ← Real.exp_zero, Real.exp_lt_exp]; exact hre σ (hlow hσT)
    have hRY : N72_8Fin.Rid C p x s Y v' := P10a.rid_arc hp hk hF hLed hT hlt hv' eYr
    obtain ⟨a, ha, b, hb, eAB⟩ := N72_8Fin.Rid.goOfRid p hp C hC x x s Z Y hheld.simple hYs dWin rfl v hv v' hv' (eZ.trans eY.symm)
      (by rw [hZr]; exact ⟨_, hPH, rfl⟩) hcone (hheld.inner v hv) hRY
    have hb0 : 0 ≤ b := hv'.1.le.trans hb.1.le
    have hbI : b ∈ unitInterval := ⟨hb0, hb.2⟩
    have hv'I : v' ∈ unitInterval := Ioo_subset_Icc_self hv'
    have hbY : Y.run b ∈ Y.trace := ⟨b, hbI, rfl⟩
    obtain ⟨t, htT, et⟩ : ∃ t ≤ T, Y.run b = wp (-Complex.I * ℓ t) := by
      refine (hYtr _ hbY).resolve_left fun e => ?_
      have := hYs hbI ⟨le_rfl, zero_le_one⟩ (e.trans hY0.symm)
      linarith [hv'.1, hb.1]
    have htσ : σ < t := by
      by_contra h3
      have h4 := (P10a.arc_facts hLin hσT).2.2.2.1 t (not_lt.1 h3)
      rw [← eY, N15_1.trace_part Y le_rfl hv'.1.le hv'.2.le, ← et] at h4
      obtain ⟨c, hc, e⟩ := h4
      have := hYs ⟨hc.1, hc.2.trans hv'.2.le⟩ hbI e
      linarith [hc.2, hb.1]
    have htA : t ∈ A := by
      refine ⟨htT, fun u hu => ?_⟩
      obtain ⟨hdS, hd0, hd1, hdt, hdtr⟩ := P10a.arc_facts hLin htT
      have hsub : (rayArc ℓ t).trace ⊆ Y.trace := fun P hP => by
        rcases hdtr P hP with rfl | ⟨w, hw, rfl⟩
        · rw [← hY0]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
        · exact hYt w (hw.trans htT)
      have e3 : Y.part 0 b = rayArc ℓ t :=
        N62_4.ordered_subarc_of_trace hYs hdS hsub le_rfl (hv'.1.trans hb.1) hb.2 (hY0.trans hd0.symm) (et.trans hd1.symm)
      have h4 := hdt u hu
      rw [← e3, N15_1.trace_part Y le_rfl hb0 hb.2] at h4
      obtain ⟨c, hc, e⟩ := h4
      rw [← e]
      rcases le_total c v' with h5 | h5
      · have h6 : Y.run c ∈ (Z.part 0 v).trace := by
          rw [eZ.trans eY.symm, N15_1.trace_part Y le_rfl hv'.1.le hv'.2.le]
          exact ⟨c, ⟨hc.1, h5⟩, rfl⟩
        rw [N15_1.trace_part Z le_rfl hv.1.le hv.2.le] at h6
        exact image_mono (Icc_subset_Icc le_rfl hv.2.le) h6
      · have h6 : Y.run c ∈ (Z.part v a).trace := by
          rw [eAB, N15_1.trace_part Y hv'.1.le hb.1.le hb.2]
          exact ⟨c, ⟨h5, hc.2⟩, rfl⟩
        rw [N15_1.trace_part Z hv.1.le ha.1.le ha.2] at h6
        exact image_mono (Icc_subset_Icc hv.1.le ha.2) h6
    exact absurd (le_csSup hAb htA) (not_le.2 htσ)
  have hTA : ∀ t ≤ T, wp (-Complex.I * ℓ t) ∈ Z.trace := fun t ht => hσA.2 t (hfull ▸ ht)
  obtain ⟨v, hv, eZ, -⟩ := P10a.arc_of_trace hLin le_rfl (hne T le_rfl) hheld.simple hZs (hZf T le_rfl) hTA
  exact ⟨v, hv, eZ, hLin⟩

/-- The cone projection is continuous along the arc of a source line, the source included. -/
theorem cone_arc {ℓ : ℝ → ℂ} {T : ℝ} (h : Lin ℓ T) (hre : ∀ t ≤ T, (ℓ t).re < 0) :
    ContinuousOn (coneProjection ∘ arcFun ℓ T) unitInterval ∧
    ∀ u ∈ unitInterval, 0 < u →
      coneProjection (arcFun ℓ T u) = pt (Complex.exp (ℓ (T + Real.log u))) := by
  have hlog : ∀ u ∈ unitInterval, T + Real.log u ≤ T := fun u hu => by
    simpa using Real.log_nonpos hu.1 hu.2
  have hval : ∀ u ∈ unitInterval, 0 < u →
      coneProjection (arcFun ℓ T u) = pt (Complex.exp (ℓ (T + Real.log u))) := by
    intro u hu h0
    have hne : ℓ (T + Real.log u) ≠ 0 := fun e => by
      have := hre _ (hlog u hu); rw [e] at this; exact lt_irrefl _ this
    have hH : coverTurn (ℓ (T + Real.log u)) ≠ 0 := by
      unfold coverTurn
      exact div_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) hne
    unfold arcFun
    rw [ite_eq_right (not_le.2 h0), P10a.wp_turn hne, N72_6Fin.cone_pt hH, P10a.turn_turn hne]
  refine ⟨?_, hval⟩
  have hg : ContinuousOn (fun t => pt (Complex.exp (ℓ t))) (Iic T) :=
    OnePoint.continuous_coe.comp_continuousOn (Complex.continuous_exp.comp_continuousOn h.cont)
  have h0 : Tendsto (fun t => pt (Complex.exp (ℓ t))) atBot (𝓝 (pt 0)) := by
    refine (OnePoint.continuous_coe.tendsto (0 : ℂ)).comp ?_
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [Complex.norm_exp]
    exact Real.tendsto_exp_atBot.comp h.low
  refine (N72_0Fin.Grm.clock_cont (T := T) hg h0).congr fun u hu => ?_
  dsimp only [Function.comp_apply]
  by_cases h1 : u ≤ 0
  · rw [ite_eq_left h1]
    show coneProjection (arcFun ℓ T u) = pt 0
    unfold arcFun
    rw [ite_eq_left h1, N72_5Fin.cone_zero]
  · rw [ite_eq_right h1]
    exact hval u hu (not_le.1 h1)

/-- The cone projection is continuous on the whole side. -/
theorem cone_trace {ℓ : ℝ → ℂ} {T v : ℝ} (h : Lin ℓ T) (hre : ∀ t ≤ T, (ℓ t).re < 0) {Z : Curve}
    (hZ : Z.Simple) (hs : Z.start = pt 0) (hv : v ∈ Ioo (0 : ℝ) 1) (e : Z.part 0 v = rayArc ℓ T) :
    ContinuousOn coneProjection Z.trace ∧ arcFun ℓ T '' unitInterval ⊆ Z.trace := by
  have hac : ContinuousOn (arcFun ℓ T) unitInterval := arc_cont h le_rfl
  have ht : (Z.part 0 v).trace = Z.run '' Icc 0 v := N15_1.trace_part Z le_rfl hv.1.le hv.2.le
  have ha : arcFun ℓ T '' unitInterval = Z.run '' Icc 0 v := by
    rw [← ht, e]
    unfold rayArc
    rw [N5_2.trace_ofFun hac]
  have hsub : Icc 0 v ⊆ unitInterval := Icc_subset_Icc le_rfl hv.2.le
  have hsub' : Icc v 1 ⊆ unitInterval := Icc_subset_Icc hv.1.le le_rfl
  have c1 : ContinuousOn coneProjection (Z.run '' Icc 0 v) := by
    rw [← ha]; exact contOn_image hac (cone_arc h hre).1
  have c2 : ContinuousOn coneProjection (Z.run '' Icc v 1) := by
    refine N72_7Fin.cone_cont.mono ?_
    rintro _ ⟨t, ht', rfl⟩ e0
    have := hZ (hsub' ht') ⟨le_rfl, zero_le_one⟩ (e0.trans hs.symm)
    linarith [ht'.1, hv.1]
  have k1 : IsClosed (Z.run '' Icc 0 v) :=
    (isCompact_Icc.image_of_continuousOn ((N1_2.continuousOn_run Z).mono hsub)).isClosed
  have k2 : IsClosed (Z.run '' Icc v 1) :=
    (isCompact_Icc.image_of_continuousOn ((N1_2.continuousOn_run Z).mono hsub')).isClosed
  have hu : Z.trace = Z.run '' Icc 0 v ∪ Z.run '' Icc v 1 := by
    rw [← image_union, Icc_union_Icc_eq_Icc hv.1.le hv.2.le]; rfl
  refine ⟨?_, ?_⟩
  · rw [hu]; exact c1.union_of_isClosed c2 k1 k2
  · rw [ha, hu]; exact subset_union_left

end IGBlueprint.Lib.P10b

namespace IGBlueprint.PrintedIV
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N25_6Fin
open IGBlueprint.Lib.N72_8Fin (rayArc arcFun arc_cont)

/-- Theorems 4.1 and 4.6 in a Jordan domain with marked points `F 0` moved to `z` and `F 1`. -/
theorem p10b_jordan_of (hlawAll : ChartExitLaw) (p : ConeProfile) (hp : p.good) (hr : p.a₀ ≤ p.r)
    (V : Window) (f g : ℂ → ℂ) (a ℓ : ℂ → ℝ)
    (hc : (InteriorChart.mk dWin V f g a).good)
    (hℓ : ChartTurn (InteriorChart.mk dWin V f g a) ℓ)
    (F : SphereMap) (hF : Extended F disc (onSphere V)) (hFi : InjOn F (closure disc))
    (hFf : EqOn F (atInfinity f) disc) (z : ℂ) (s : Side) :
    let c := InteriorChart.mk dWin V f g a
    let q := p.sourceSeed
    let m := chartMean c q p.sourceMean ℓ
    let Φ : SphereMap := translate z ∘ F ∘ coneProjection
    let D : Region := translate z '' onSphere V
    let y : Sph := translate z (F (pt 1))
    (∃ G : Fld V → Ray, RaySample (.proper V m) q (gffLaw V m) 0 (s.θ+π) id G ∧
      ∀ B, exitWindow B dWin → ∀ᵐ x ∂p.markedLaw,
        ∃ t ∈ Ioo (0 : ℝ) 1, ((p.banks x s).map Φ).part 0 t =
          ((Ray.stop V (c.image B) (G (chartField c q ℓ (-x.2)))).exitPath (c.image B)).map
            (translate z)) ∧
    ∀ T : WalkTests, T.Full (dual p.K) → ∀ᵐ x ∂p.markedLaw,
      let Z := p.banks x s
      let Y := Z.map Φ
      p.Graph T x s Z ∧ Y.start = pt z ∧ Y.finish = y ∧
      (∀ t ∈ unitInterval, Y.run t ∈ closure D) ∧ Y.trace = Φ '' Z.trace ∧
      (∀ t ∈ unitInterval,
        Φ (Z.run t) ∈ frontier D ↔ coneProjection (Z.run t) ∉ disc) ∧
      ∀ t' ∈ Ioo (0 : ℝ) 1, ∃ l' ∈ Ioo (0 : ℝ) t', ∃ r' ∈ Ioo t' 1, ∃ l r : ℝ,
        p.Passes T x (s.θ+π) Z l r ∧ Y.part l' r' = (Z.part l r).map Φ := by
  intro c q m Φ D y
  have hsrc : properData dWin p.sourceMean :=
    ⟨Lib.N26_4Fin.disk_data.1, Lib.N26_4Fin.disk_data.2.1, Lib.N26_4Fin.disk_data.2.2.1,
      Lib.N26_4Fin.disk_data.2.2.2.1, Lib.N72_0FinSrc.source_harmonic p⟩
  have hch := Lib.N24_3Fin.ch_of_good hc hsrc.2.2.1
  have hfc : ContinuousOn f (points dWin) := hch.fd.continuousOn
  have h0D : (0 : ℂ) ∈ points dWin := hsrc.2.2.1
  have hdisc : ∀ w ∈ points dWin, pt w ∈ disc := fun w hw => by
    rw [N40_2Rep.points_dWin] at hw
    exact ⟨w, hw, rfl⟩
  have hF0 : F (pt 0) = pt 0 := by
    rw [hFf (hdisc 0 h0D)]
    exact congrArg pt hch.f0
  have hFc : ContinuousOn F (closure disc) := hF.2
  have htc : Continuous (translate z) := N30_2Trace.continuous_translate z
  have hti : Function.Injective (translate z) := ((Homeomorph.addRight z).onePointCongr).injective
  have ht0 : translate z (pt 0) = pt z := by
    show pt (0 + z) = pt z
    rw [zero_add]
  -- what holds on every side
  have hΦ : ∀ Z : Curve, ContinuousOn coneProjection Z.trace → Z.trace ⊆ closure half →
      ContinuousOn Φ Z.trace := fun Z h1 h2 =>
    htc.comp_continuousOn (hFc.comp h1 fun w hw => P10b.cone_maps (h2 hw))
  -- non-constancy of the image
  have hnc : ∀ Z : Curve, Z.Simple → Z.trace ⊆ closure half → ∀ l t : ℝ, 0 ≤ l → l < t → t ≤ 1 →
      ¬ ∀ u ∈ Icc l t, Φ (Z.run u) = Φ (Z.run l) := by
    intro Z hZ hZh l t hl hlt ht h
    have hI : Icc l t ⊆ unitInterval := Icc_subset_Icc hl ht
    have hmaps : MapsTo Z.run (Icc l t)
        (closure half ∩ coneProjection ⁻¹' {coneProjection (Z.run l)}) := by
      intro u hu
      have hm : ∀ w ∈ Icc l t, coneProjection (Z.run w) ∈ closure disc := fun w hw =>
        P10b.cone_maps (hZh ⟨w, hI hw, rfl⟩)
      refine ⟨hZh ⟨u, hI hu, rfl⟩, ?_⟩
      exact hFi (hm u hu) (hm l ⟨le_rfl, hlt.le⟩) (hti (h u hu))
    have hcount : (Icc l t).Countable :=
      hmaps.countable_of_injOn (hZ.mono hI) (P10b.cone_count _)
    have h1 := hcount.le_aleph0
    rw [Cardinal.mk_Icc_real hlt] at h1
    exact absurd h1 (not_le.2 Cardinal.aleph0_lt_continuum)
  -- the clock of the image
  have hclock : ∀ Z : Curve, Z.Simple → Z.trace ⊆ closure half → ContinuousOn Φ Z.trace →
      ∃ φ : ℝ → ℝ, MonotoneOn φ unitInterval ∧ ContinuousOn φ unitInterval ∧
        MapsTo φ unitInterval unitInterval ∧ φ 0 = 0 ∧ φ 1 = 1 ∧ SurjOn φ unitInterval unitInterval ∧
        (∀ u ∈ unitInterval, (Z.map Φ).run (φ u) = Φ (Z.run u)) ∧
        ∀ l ∈ unitInterval, ∀ t ∈ unitInterval, l < t → φ l < φ t := by
    intro Z hZ hZh hcont
    have hGc : ContinuousOn (Φ ∘ Z.run) unitInterval :=
      hcont.comp (N1_2.continuousOn_run Z) fun u hu => ⟨u, hu, rfl⟩
    obtain ⟨φ, h1, h2, h3, h4, h5, h6, h7⟩ := N11_1FinFin.clock_exists hGc
    refine ⟨φ, h1, h2, h3, h4, h5, fun w hw => h6 w hw, h7, fun l hl t ht hlt => ?_⟩
    refine lt_of_le_of_ne (h1 hl ht hlt.le) fun e => ?_
    refine hnc Z hZ hZh l t hl.1 hlt ht.2 fun u hu => ?_
    have huI : u ∈ unitInterval := ⟨hl.1.trans hu.1, hu.2.trans ht.2⟩
    have eu : φ u = φ l := le_antisymm ((h1 huI ht hu.2).trans e.ge) (h1 hl huI hu.1)
    have a1 : (Curve.ofFun (Φ ∘ Z.run)).run (φ u) = Φ (Z.run u) := h7 u huI
    have a2 : (Curve.ofFun (Φ ∘ Z.run)).run (φ l) = Φ (Z.run l) := h7 l hl
    rw [eu, a2] at a1
    exact a1.symm
  have harcs := P10b.arcs p hp hr
  constructor
  · obtain ⟨-, G, hG, hGB⟩ := p10b_ray_chart_of hlawAll p hp hr V f g a ℓ hc hℓ (s.θ+π)
    refine ⟨G, hG, fun B hB => ?_⟩
    have hmn : AEMeasurable (fun x : DiskPair => -x.2) p.markedLaw :=
      (Lib.N72_0Fin.Ltc.meas_neg.comp measurable_snd).aemeasurable
    have h := hGB B hB
    rw [show gffLaw dWin p.sourceMean = p.markedLaw.map (fun x => -x.2) from
      (Lib.N72_0Fin.neg_field hp (Lib.N72_8Fin.low hp hr)).symm] at h
    filter_upwards [ae_of_ae_map hmn h, harcs] with x hx hax
    obtain ⟨hFine, hZ, hZs, -, hZh, harc⟩ := hax s
    set Z := (p.banks x) s with hZdef
    set γ := p.sourceRay (s.θ+π) (-x.2) with hγ
    have hA : around dWin 0 = dWin := Lib.N27_5.around_zero _
    have hwalk := hFine.walks
    rw [hA] at hwalk
    have hex : Exhausts dWin (exhauster dWin) :=
      Classical.epsilon_spec (Lib.N22_1.exists_exhausts hsrc.2.1 h0D)
    have hne : {j | insideCompactly B (exhauster dWin j)}.Nonempty := by
      obtain ⟨n, hn⟩ := Lib.N25_1Fin.exists_level hex hB.2.2
      exact ⟨n, hB.2.2.1, hn⟩
    set i := sInf {j | insideCompactly B (exhauster dWin j)} with hi
    have hiB : insideCompactly B (exhauster dWin i) := Nat.sInf_mem hne
    set e := γ i with he
    set E := Ray.endTime dWin γ i with hE
    have hcons := hwalk.cons i
    have hstop : e.η E ∉ points (exhauster dWin i) := hcons.1.1
    have heta : Continuous e.η := by
      have h1 : e.exitRay (exhauster dWin i) = e := hcons.1.2.2
      have h2 : e.η = e.η ∘ min E := (congrArg PlaneRay.η h1).symm
      rw [h2]
      exact (hwalk.geo i).2.2.1.comp_continuous (continuous_const.min continuous_id)
        fun t => mem_Iic.2 (min_le_left E t)
    have h0B : (0 : ℂ) ∈ points B := hB.1
    have hEB : e.η E ∉ points B := fun hm => hstop (hiB.2 (subset_closure hm))
    set S := e.exitTime B with hS
    have hbdd : BddBelow {t | e.η t ∉ points B} := by
      obtain ⟨R, hR⟩ := eventually_atBot.1
        ((hwalk.geo i).1.eventually (B.isOpen.mem_nhds h0B))
      exact ⟨R, fun t ht => le_of_not_ge fun h => ht (hR t h)⟩
    have hSE : S ≤ E := csInf_le hbdd hEB
    have hbefore : ∀ t < S, e.η t ∈ points B := fun t ht => by
      by_contra hcon
      exact absurd (csInf_le hbdd hcon) (not_le.2 ht)
    have hcl : ∀ t ≤ S, e.η t ∈ closure (points B) := by
      have h1 : Iio S ⊆ e.η ⁻¹' closure (points B) := fun t ht => subset_closure (hbefore t ht)
      have h2 := closure_minimal h1 (isClosed_closure.preimage heta)
      rw [closure_Iio] at h2
      exact fun t ht => h2 ht
    have hBD : closure (points B) ⊆ points dWin := hB.2.2.2
    have hSI : S ∈ (p.sourceLine (s.θ+π) x).I := by
      show Ray.live (around dWin 0) γ S
      rw [hA]
      exact ⟨i, hSE⟩
    obtain ⟨v, hv, ev, hLin⟩ := harc S hSI
    set L := p.sourceLine (s.θ+π) x with hL
    have hLre := (Lib.P10a.source_line hFine).1
    have hlow := ((Lib.P10a.source_line hFine).2 S hSI).1
    have hre : ∀ t ≤ S, (L.pos t).re < 0 := fun t ht => hLre t (hlow ht)
    have hpos : ∀ t ≤ S, Complex.exp (L.pos t) = e.η t := by
      intro t ht
      have htI : t ∈ Alive (around dWin 0) γ := hlow ht
      have h1 : (Passage.fromRay dWin 0 γ p.sourceSeed (s.θ+π) 0).pos t = posAt (around dWin 0) γ t + 0 :=
        hFine.pos_eq htI
      have h2 : Complex.exp (L.pos t) + 0 = posAt (around dWin 0) γ t + 0 := h1
      rw [add_zero, add_zero, hA] at h2
      exact h2.trans (hwalk.read (ht.trans hSE)).2
    obtain ⟨hcZ, harcZ⟩ := P10b.cone_trace hLin hre hZ hZs hv ev
    have hΦZ := hΦ Z hcZ hZh
    obtain ⟨φ, h1, h2, h3, h4, h5, -, h7, h8⟩ := hclock Z hZ hZh hΦZ
    have hvI : v ∈ unitInterval := Ioo_subset_Icc_self hv
    have h0I : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
    have h1I : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
    have hφv : φ v ∈ Ioo (0 : ℝ) 1 := by
      have a1 := h8 0 h0I v hvI hv.1
      have a2 := h8 v hvI 1 h1I hv.2
      rw [h4] at a1
      rw [h5] at a2
      exact ⟨a1, a2⟩
    refine ⟨φ v, hφv, ?_⟩
    have hGc : ContinuousOn (Φ ∘ Z.run) unitInterval :=
      hΦZ.comp (N1_2.continuousOn_run Z) fun u hu => ⟨u, hu, rfl⟩
    have hYpart : (Z.map Φ).part 0 (φ v) = Curve.ofFun fun u => Φ (Z.run (0 + (v - 0) * u)) := by
      have a := P10b.sub_part h1 h2 h3 h7 hGc h0I hvI hv.1.le (by rw [h4]; exact hφv.1)
      rw [h4] at a
      exact a
    have haffc : ContinuousOn (fun u => Z.run (0 + (v - 0) * u)) unitInterval := by
      refine (N1_2.continuousOn_run Z).comp (by fun_prop) fun u hu => ?_
      have h1 : v * u ≤ v * 1 := mul_le_mul_of_nonneg_left hu.2 hv.1.le
      exact ⟨by nlinarith [hv.1, hu.1], by nlinarith [hv.2]⟩
    have haffm : MapsTo (fun u => Z.run (0 + (v - 0) * u)) unitInterval Z.trace := fun u hu => by
      have h1 : v * u ≤ v * 1 := mul_le_mul_of_nonneg_left hu.2 hv.1.le
      exact ⟨_, ⟨by nlinarith [hv.1, hu.1], by nlinarith [hv.2]⟩, rfl⟩
    have hac : ContinuousOn (arcFun L.pos S) unitInterval := arc_cont hLin le_rfl
    have ham : MapsTo (arcFun L.pos S) unitInterval Z.trace := fun u hu => harcZ ⟨u, hu, rfl⟩
    have hL1 : (Z.map Φ).part 0 (φ v) = Curve.ofFun (Φ ∘ arcFun L.pos S) := by
      have e1 := P10b.map_ofFun haffc haffm hΦZ
      have e2 := P10b.map_ofFun hac ham hΦZ
      have e3 : Curve.ofFun (fun u => Z.run (0 + (v - 0) * u)) = Curve.ofFun (arcFun L.pos S) := ev
      rw [hYpart, ← e2, ← e3]
      exact e1.symm
    set P : ℝ → Sph := fun t => if t ≤ 0 then pt 0 else pt (e.η (S + Real.log t)) with hP
    have hPc : ContinuousOn P unitInterval :=
      N72_0Fin.Grm.clock_cont (T := S) (g := fun t => pt (e.η t))
        (OnePoint.continuous_coe.comp heta).continuousOn
        ((OnePoint.continuous_coe.tendsto (0 : ℂ)).comp (hwalk.geo i).1)
    have hPm : MapsTo P unitInterval (pt '' closure (points B)) := fun t ht => by
      simp only [hP]
      split_ifs with h
      · exact ⟨0, subset_closure h0B, rfl⟩
      · exact ⟨_, hcl _ (by simpa using Real.log_nonpos ht.1 ht.2), rfl⟩
    have hfat : ContinuousOn (atInfinity f) (pt '' closure (points B)) := by
      rintro _ ⟨w, hw, rfl⟩
      refine (OnePoint.isOpenEmbedding_coe.continuousAt_iff.1 ?_).continuousWithinAt
      exact OnePoint.continuous_coe.continuousAt.comp
        (hfc.continuousAt (dWin.isOpen.mem_nhds (hBD hw)))
    have hR1 : (((Ray.stop dWin B γ).exitPath B).map (atInfinity f)).map (translate z)
        = Curve.ofFun (translate z ∘ atInfinity f ∘ P) := by
      have e0 : (Ray.stop dWin B γ).exitPath B = Curve.ofFun P := by
        show (e.exitRay B).exitPath B = _
        rw [N35_1.exitPath_exitRay h0B Subset.rfl heta (hwalk.geo i).1 ⟨E, hEB⟩]
        rfl
      have e1 := P10b.map_ofFun hPc hPm hfat
      have e2 := P10b.map_ofFun (F := atInfinity f ∘ P) (g := translate z) (A := univ)
        (hfat.comp hPc hPm) (mapsTo_univ _ _) htc.continuousOn
      rw [e0, e1]
      exact e2
    rw [hL1, hx, hR1]
    refine N5_2.ofFun_congr fun u hu => ?_
    show translate z (F (coneProjection (arcFun L.pos S u))) = translate z (atInfinity f (P u))
    refine congrArg (translate z) ?_
    by_cases h0 : u ≤ 0
    · have a1 : arcFun L.pos S u = pt 0 := ite_eq_left h0
      have a2 : P u = pt 0 := ite_eq_left h0
      rw [a1, a2, N72_5Fin.cone_zero, hFf (hdisc 0 h0D)]
    · have hu0 := not_le.1 h0
      have hle : S + Real.log u ≤ S := by simpa using Real.log_nonpos hu.1 hu.2
      have a2 : P u = pt (e.η (S + Real.log u)) := ite_eq_right h0
      rw [a2, (P10b.cone_arc hLin hre).2 u hu hu0, hpos _ hle]
      exact hFf (hdisc _ (hBD (hcl _ hle)))
  · intro T hT
    filter_upwards [(n72_1 p hp hr).2.1 T hT, harcs] with x hcomp hax
    obtain ⟨hFine, hZ, hZs, hZf, hZh, harc⟩ := hax s
    set Z := (p.banks x) s with hZdef
    dsimp only
    set Y := Z.map Φ with hY
    have hgraph : p.Graph T x s Z := hcomp.2.2.1 s
    set γ := p.sourceRay (s.θ+π) (-x.2) with hγ
    have hA : around dWin 0 = dWin := Lib.N27_5.around_zero _
    have hS0 : Ray.endTime dWin γ 0 ∈ (p.sourceLine (s.θ+π) x).I := by
      show Ray.live (around dWin 0) γ (Ray.endTime dWin γ 0)
      rw [hA]
      exact ⟨0, le_rfl⟩
    obtain ⟨v, hv, ev, hLin⟩ := harc _ hS0
    have hLre := (Lib.P10a.source_line hFine).1
    have hlow := ((Lib.P10a.source_line hFine).2 _ hS0).1
    obtain ⟨hcZ, -⟩ := P10b.cone_trace hLin (fun t ht => hLre t (hlow ht)) hZ hZs hv ev
    have hΦZ := hΦ Z hcZ hZh
    obtain ⟨φ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hclock Z hZ hZh hΦZ
    have h0I : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
    have h1I : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
    have hcm : ∀ t ∈ unitInterval, coneProjection (Z.run t) ∈ closure disc := fun t ht =>
      P10b.cone_maps (hZh ⟨t, ht, rfl⟩)
    have himg : F '' disc = onSphere V := hF.1.2.2.1.image_eq
    have hclos : ∀ t ∈ unitInterval, Φ (Z.run t) ∈ closure D := fun t ht => by
      have a1 : F (coneProjection (Z.run t)) ∈ closure (onSphere V) := by
        rw [← himg]
        exact hFc.image_closure ⟨_, hcm t ht, rfl⟩
      exact image_closure_subset_closure_image htc ⟨_, a1, rfl⟩
    have hrun : ∀ t ∈ unitInterval, ∃ u ∈ unitInterval, φ u = t ∧ Y.run t = Φ (Z.run u) := by
      intro t ht
      obtain ⟨u, hu, e⟩ := h6 ht
      exact ⟨u, hu, e, by rw [← e]; exact h7 u hu⟩
    refine ⟨hgraph, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have a1 : Y.run 0 = Φ (Z.run 0) := by
        have k := h7 0 h0I
        rw [h4] at k
        exact k
      have a2 : Z.run 0 = pt 0 := hZs
      show Y.run 0 = pt z
      rw [a1, a2]
      show translate z (F (coneProjection (pt 0))) = pt z
      rw [N72_5Fin.cone_zero, hF0, ht0]
    · have a1 : Y.run 1 = Φ (Z.run 1) := by
        have k := h7 1 h1I
        rw [h5] at k
        exact k
      have a2 : Z.run 1 = pole := hZf
      show Y.run 1 = y
      rw [a1, a2]
      show translate z (F (coneProjection pole)) = y
      rw [N72_7Fin.cone_pole]
    · intro t ht
      obtain ⟨u, hu, -, e⟩ := hrun t ht
      rw [e]
      exact hclos u hu
    · apply Subset.antisymm
      · rintro _ ⟨t, ht, rfl⟩
        obtain ⟨u, hu, -, e⟩ := hrun t ht
        exact ⟨_, ⟨u, hu, rfl⟩, e.symm⟩
      · rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        exact ⟨φ u, h3 hu, h7 u hu⟩
    · intro t ht
      have hDo : IsOpen D := by
        have a1 : IsOpen (onSphere V) := OnePoint.isOpenEmbedding_coe.isOpenMap _ V.isOpen
        exact ((Homeomorph.addRight z).onePointCongr).isOpenMap _ a1
      rw [hDo.frontier_eq, Set.mem_sdiff, and_iff_right (hclos t ht), not_iff_not]
      constructor
      · rintro ⟨q', hq', e⟩
        rw [← himg] at hq'
        obtain ⟨w, hw, rfl⟩ := hq'
        have e' : F w = F (coneProjection (Z.run t)) := hti e
        rw [← hFi (subset_closure hw) (hcm t ht) e']
        exact hw
      · intro hm
        exact ⟨_, himg ▸ mem_image_of_mem F hm, rfl⟩
    · intro t' ht'
      obtain ⟨u, hu, e⟩ := h6 (Ioo_subset_Icc_self ht')
      have hu0 : u ≠ 0 := fun h => by rw [h, h4] at e; exact ht'.1.ne e
      have hu1 : u ≠ 1 := fun h => by rw [h, h5] at e; exact ht'.2.ne' e
      have huI : u ∈ Ioo (0 : ℝ) 1 := ⟨hu.1.lt_of_ne hu0.symm, hu.2.lt_of_ne hu1⟩
      obtain ⟨l, hl, r, hr', hpass⟩ := hgraph.2.2.2 u huI
      have hlI : l ∈ unitInterval := ⟨hl.1.le, hl.2.le.trans hu.2⟩
      have hrI : r ∈ unitInterval := ⟨hu.1.trans hr'.1.le, hr'.2.le⟩
      have hlr : l < r := hl.2.trans hr'.1
      have a1 : φ 0 < φ l := h8 0 h0I l hlI hl.1
      have a2 : φ l < φ u := h8 l hlI u hu hl.2
      have a3 : φ u < φ r := h8 u hu r hrI hr'.1
      have a4 : φ r < φ 1 := h8 r hrI 1 h1I hr'.2
      rw [h4] at a1
      rw [h5] at a4
      refine ⟨φ l, ⟨a1, e ▸ a2⟩, φ r, ⟨e ▸ a3, a4⟩, l, r, hpass, ?_⟩
      have hGc : ContinuousOn (Φ ∘ Z.run) unitInterval :=
        hΦZ.comp (N1_2.continuousOn_run Z) fun w hw => ⟨w, hw, rfl⟩
      have b1 : Y.part (φ l) (φ r) = Curve.ofFun fun w => Φ (Z.run (l + (r - l) * w)) :=
        P10b.sub_part h1 h2 h3 h7 hGc hlI hrI hlr.le (a2.trans a3)
      have haff : ∀ w ∈ unitInterval, l + (r - l) * w ∈ unitInterval := fun w hw => by
        have k1 : (r - l) * w ≤ (r - l) * 1 := mul_le_mul_of_nonneg_left hw.2 (by linarith)
        have k2 : 0 ≤ (r - l) * w := mul_nonneg (by linarith) hw.1
        exact ⟨by linarith [hlI.1], by linarith [hrI.2]⟩
      have b2 := P10b.map_ofFun (F := fun w => Z.run (l + (r - l) * w)) (g := Φ) (A := Z.trace)
        ((N1_2.continuousOn_run Z).comp (by fun_prop) haff)
        (fun w hw => ⟨_, haff w hw, rfl⟩) hΦZ
      rw [b1]
      exact b2.symm

end IGBlueprint.PrintedIV
