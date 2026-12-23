import IGBlueprint.Lib.N79_1DkrBas
import IGBlueprint.Lib.GaLines79
import IGBlueprint.Lib.GaTransport79
import IGBlueprint.Lib.N79_1Dkr03
import IGBlueprint.Lib.N79_1Dkr10

/-! Taken over from the other group: `roots/79.1/Line1CutRef.lean`, branch `team/x2`, commit d5767ffc, text and names unchanged, from lines 11163 to 11697. What stands in our tree is imported and not repeated; `set_option maxHeartbeats` is left out. -/

/-! ### from Line1.lean -/
section

section Part_CutStopModulus
set_option autoImplicit false

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-! ### Root of CutStop: the named parts and the proof of the theorem from them -/
namespace IGBlueprint.CutRoute
open IGBlueprint IGBlueprint.QLines
open IGBlueprint.Lib.N23_1 (radialCoverTip)

/-! ### The theorem from the parts -/
theorem cutStop_of_parts (p : PairParameters) [StandardBorelSpace AnnularCut]
    (hL : ∀ I : AnnularCut, I.marked → I.separated → ∀ x ∈ Ioo 0 I.modulus, LineAt p I x)
    (hM : ∀ I : AnnularCut, I.marked → I.separated → ModulusAlong I)
    (hR : ∀ I : AnnularCut, I.marked → I.separated → ReachAll I)
    (hA : GrowthAnalytic) : CutStop p := by
  intro I hI hsep s hs
  have hmod : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨x, hx, hreach⟩ := hR I hI hsep s hs
  obtain ⟨hfin, hline⟩ := hL I hI hsep x hx
  obtain ⟨Y, mY, sY, Q, hQm, hQ⟩ := hA
  set μ := radial p.q 0 (refWord p I) with hμ
  obtain ⟨hSm1, hSm2, hSinj⟩ := stripChart_marked I hI
  have hopen : IsOpen I.openStrip := isOpen_Ioo.preimage Complex.continuous_re
  set Φ1 : ℂ → ℂ := I.openStrip.piecewise (stubMap I) 0 with hΦ1
  set Φ2 : ℂ → ℝ := I.openStrip.piecewise (refArg I) 0 with hΦ2
  have hΦ1m : Measurable Φ1 := hSm1.measurable_piecewise continuousOn_const hopen.measurableSet
  have hΦ2m : Measurable Φ2 := hSm2.measurable_piecewise continuousOn_const hopen.measurableSet
  set τ : Radial → ℝ≥0 := fun r => sInf {t | ∃ J, CutAt I s r t J} with hτ
  set sn : ℕ → ℝ := fun n => s + (I.modulus - s) / (n + 2) with hsn
  have hsnI : ∀ n, sn n ∈ Ioo s I.modulus := by
    intro n
    have h0 : 0 < I.modulus - s := sub_pos.2 hs.2
    have h2 : (1 : ℝ) < (n : ℝ) + 2 := by have := n.cast_nonneg (α := ℝ); linarith
    have h3 := div_lt_self h0 h2
    have h4 : 0 < (I.modulus - s) / ((n : ℝ) + 2) := div_pos h0 (by linarith)
    exact ⟨by simp only [hsn]; linarith, by simp only [hsn]; linarith⟩
  have hsn0 : ∀ n, sn n ∈ Ioo 0 I.modulus := fun n => ⟨hs.1.trans (hsnI n).1, (hsnI n).2⟩
  let S : ℕ → ℚ≥0 → Set ((ℚ≥0 → ℝ) × C(Ipar, ℂ) × C(Ipar, ℂ) × AnnularCut × Y) := fun n q =>
    {w | w.2.2.1 0 = (w.1 0 : ℂ) ∧ (∀ s : QPar,
        Complex.exp (Complex.I * w.2.2.1 (qpar s)) =
          IGBlueprint.Lib.N20_1T.tipM (((s.1 : ℝ)).toNNReal * (q : ℝ≥0)) (extW w.1) ∧
        (0 < (w.2.2.1 (qpar s)).im → w.2.1 (qpar s) ∈ I.openStrip ∧
          Φ1 (w.2.1 (qpar s)) = Complex.exp (Complex.I * w.2.2.1 (qpar s)) ∧
          Φ2 (w.2.1 (qpar s)) = (w.2.2.1 (qpar s)).re)) ∧
      (curveOf w.2.1).finish ∈ I.strip ∧ ((((I, sn n), curveOf w.2.1), w.2.2.2.1), w.2.2.2.2) ∈ Q}
  let E : ℕ → ℚ≥0 → Set (ℚ≥0 → ℝ) := fun n q => Prod.fst '' S n q
  let G : ℝ≥0 → Set (ℚ≥0 → ℝ) := fun t =>
    ⋂ n : ℕ, ⋃ q : ℚ≥0, ⋃ (_ : 0 < q ∧ (q : ℝ≥0) ≤ t), E n q
  let X : ℝ≥0 → Radial → (ℚ≥0 → ℝ) := fun t r q' => r.W (min t q')
  have key : ∀ᵐ r ∂μ, ((τ r : ℝ≥0∞) < r.life ∧ ∃ J, CutAt I s r (τ r) J) ∧
      0 < τ r ∧ ∀ t : ℝ≥0, 0 < t → (τ r ≤ t ↔ X t r ∈ G t) := by
    filter_upwards [hline] with r hr
    obtain ⟨T, hT0, hlife, Pt, hc, hinj, h0, hTx, hPu, hcov, hcont, hWc, hgen, hdriven⟩ := hr
    have hexp : ∀ u ≤ T, Complex.exp (Complex.I * radialCoverTip r.W u) = radialTip r.W u := fun u hu =>
      IGBlueprint.Lib.N23_1.radialCoverTip_exp hWc (hgen u hu)
    have htipc : ContinuousOn (radialTip r.W) (Icc 0 T) :=
      ((Complex.continuous_exp.comp (continuous_const.mul hcont)).continuousOn).congr
        fun u hu => (hexp u hu.2).symm
    have hdense : ∀ a b : ℝ≥0, a < b → b ≤ T → ∃ u ∈ Ioo a b, ‖radialTip r.W u‖ < 1 := fun a b hab hb =>
      tip_dense hab (fun u hu => hgen u (hu.trans hb)) (htipc.mono (Icc_subset_Icc_right hb))
    have hlevel : ∀ u ∈ Ioc 0 T, ∀ z ∈ (arcOf Pt u).trace, (value z).re ≤ x := by
      intro u hu z hz
      rw [(arc_facts hc hinj hu.1 hu.2).2.2.2.1] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      exact (hPu w (hw.2.trans hu.2)).1.2
    have hrad : ∀ u ∈ Ioc 0 T, RadialArc I r u (arcOf Pt u) := by
      intro u hu
      have hsub : Icc 0 u ⊆ Icc 0 T := Icc_subset_Icc_right hu.2
      refine ⟨hu.1, Pt, hc.mono hsub, hinj.mono hsub, fun w hw => ?_, fun w hw => hcov w (hw.trans hu.2),
        hcont, rfl⟩
      have h := hPu w (hw.trans hu.2)
      exact ⟨⟨h.1.1, h.1.2.trans_lt hx.2⟩, h.2⟩
    have hLD : ∀ u ∈ Ioc 0 T, 0 < (Pt u).re → LineData I (arcOf Pt u) := by
      intro u hu hpos
      obtain ⟨hsim, hstart, hfinish, htrace, -⟩ := arc_facts hc hinj hu.1 hu.2
      refine ⟨hsim, ?_, ?_, ?_⟩
      · rw [hstart, h0]; rfl
      · rw [hfinish]
        exact ⟨Pt u, ⟨hpos, (hPu u hu.2).1.2.trans_lt hx.2⟩, rfl⟩
      · rw [htrace]
        rintro z ⟨w, hw, rfl⟩
        have h := (hPu w (hw.2.trans hu.2)).1
        rcases h.1.lt_or_eq with h' | h'
        · exact Or.inl ⟨Pt w, ⟨h', h.2.trans_lt hx.2⟩, rfl⟩
        · exact Or.inr ⟨Pt w, h'.symm, rfl⟩
    have hTm : T ∈ Ioc 0 T := ⟨hT0, le_rfl⟩
    have hTpos : 0 < (Pt T).re := by rw [hTx]; exact hx.1
    set A := arcOf Pt T with hAdef
    obtain ⟨-, -, hAfin, -, c, hcp, hcm, hcs⟩ := arc_facts hc hinj hT0 le_rfl
    have hALD : LineData I A := hLD T hTm hTpos
    have hADr : Driven I A := hdriven
    have hAreach : ∃ t ∈ unitInterval, x ≤ (value (A.run t)).re := by
      refine ⟨1, unitInterval.one_mem, ?_⟩
      have e : A.run 1 = pt (Pt T) := hAfin
      rw [e]
      exact hTx.ge
    obtain ⟨vs, hvs, J, hJ⟩ := hreach A hALD hADr hAreach
    obtain ⟨m, hmc, hma, hm0, hmiff⟩ := hM I hI hsep A hALD hADr
    have hmvs : m vs = s := (hmiff vs hvs s hs).1 ⟨J, hJ⟩
    have hcIoc : ∀ v ∈ Ioo (0 : ℝ) 1, c v ∈ Ioc 0 T := fun v hv => ⟨(hcp v hv).1.1, (hcp v hv).1.2.le⟩
    have hcT : ∀ v ∈ Ioo (0 : ℝ) 1, c v < T := fun v hv => (hcp v hv).1.2
    have huniq : ∀ t ≤ T, ∀ A' : Curve, RadialArc I r t A' → A' = arcOf Pt t := by
      rintro t htT A' ⟨ht0, Pt', hc', -, hP', hcov', -, rfl⟩
      have heq : EqOn Pt' Pt (Icc 0 t) := by
        have h1 : EqOn Pt' Pt {u | u ∈ Icc 0 t ∧ ‖radialTip r.W u‖ < 1} := by
          rintro u ⟨hu, hin⟩
          have huT := hu.2.trans htT
          have a1 := (hP' u hu.2).2 (hcov' u hu.2 hin)
          have a2 := (hPu u huT).2 (hcov u huT hin)
          exact hSinj a1.1 a2.1 (Prod.ext (a1.2.1.trans a2.2.1.symm) (a1.2.2.trans a2.2.2.symm))
        exact h1.of_subset_closure hc' (hc.mono (Icc_subset_Icc_right htT)) (fun u hu => hu.1)
          (Icc_subset_closure_of_dense ht0 fun a b hab hb => hdense a b hab (hb.trans htT))
      refine IGBlueprint.Lib.N1_2.ofFun_congr fun v hv => ?_
      exact congrArg (fun z => pt z) (heq ⟨zero_le, mul_le_of_le_one_left zero_le (Real.toNNReal_le_one.2 hv.2)⟩)
    have hcut : ∀ v ∈ Ioo (0 : ℝ) 1, ∀ s' ∈ Ioo 0 I.modulus, ((∃ J, CutAt I s' r (c v) J) ↔ m v = s') := by
      intro v hv s' hs'
      rw [← hmiff v hv s' hs', (hcp v hv).2]
      constructor
      · rintro ⟨J', A', hA', h⟩
        have e := huniq (c v) (hcT v hv).le A' hA'
        rw [e] at h
        exact ⟨J', h⟩
      · rintro ⟨J', h⟩
        exact ⟨J', _, hrad _ (hcIoc v hv), h⟩
    have hIoo : Ioo (0 : ℝ) 1 ⊆ Icc 0 1 := Ioo_subset_Icc_self
    have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have hτr : τ r = c vs := by
      refine IsLeast.csInf_eq ⟨(hcut vs hvs s hs).2 hmvs, ?_⟩
      intro t ht
      by_contra hlt
      rw [not_le] at hlt
      obtain ⟨J', hJ'⟩ := ht
      have htpos : 0 < t := by
        obtain ⟨A', hA', -⟩ := hJ'
        exact hA'.1
      obtain ⟨v, hv, rfl⟩ := hcs t ⟨htpos, hlt.trans (hcT vs hvs)⟩
      have h1 : m v = s := (hcut v hv s hs).1 ⟨J', hJ'⟩
      have h2 : v < vs := (hcm.lt_iff_lt hv hvs).1 hlt
      have h3 := hma (hIoo hv) (hIoo hvs) h2
      rw [h1, hmvs] at h3
      exact lt_irrefl _ h3
    have hreadW : ∀ t u : ℝ≥0, u ≤ t → u ≤ T →
        IGBlueprint.Lib.N20_1T.tipM u (extW (X t r)) = radialTip r.W u := by
      intro t u hut huT
      have e : extW (X t r) = fun v => r.W (min t v) := extW_eq hWc t
      have heq : EqOn r.W (fun v => r.W (min t v)) (Iic u) := fun v hv => by
        change r.W v = r.W (min t v)
        rw [min_eq_right (le_trans (mem_Iic.1 hv) hut)]
      have hc' : Continuous fun v => r.W (min t v) := hWc.comp (continuous_const.min continuous_id)
      rw [e, IGBlueprint.Lib.N20_1T.tipM_eq (g := fun v => r.W (min t v)) hc'
        (IGBlueprint.Lib.N27_1.DiskCongr.diskGenerated_congr heq (hgen u huT))]
      exact (IGBlueprint.Lib.N27_1.DiskCongr.radialTip_congr heq le_rfl).symm
    have hX0 : ∀ t, X t r 0 = r.W 0 := fun t => by simp [X]
    have hcov0 : radialCoverTip r.W 0 = (r.W 0 : ℂ) :=
      IGBlueprint.Lib.N23_1.radialCoverTip_zero hWc (hgen 0 zero_le)
    have hsq : ∀ (q : ℚ≥0) (s : Ipar), (s : ℝ).toNNReal * (q : ℝ≥0) ≤ q := fun q s =>
      mul_le_of_le_one_left zero_le (Real.toNNReal_le_one.2 s.2.2)
    have hsqc : ∀ q : ℚ≥0, Continuous fun s : Ipar => (s : ℝ).toNNReal * (q : ℝ≥0) := fun q =>
      (continuous_real_toNNReal.comp continuous_subtype_val).mul continuous_const
    have hwit : ∀ t : ℝ≥0, ∀ q : ℚ≥0, 0 < (q : ℝ≥0) → (q : ℝ≥0) ≤ t → (q : ℝ≥0) < T → ∀ n J y,
        (arcOf Pt q).finish ∈ I.strip →
        ((((I, sn n), arcOf Pt q), J), y) ∈ Q → X t r ∈ E n q := by
      intro t q hq0 hqt hqT n J y hfinw hQw
      set g : C(Ipar, ℂ) := ⟨fun s : Ipar => Pt ((s : ℝ).toNNReal * (q : ℝ≥0)), hc.comp_continuous (hsqc q)
          (fun s => ⟨zero_le, (hsq q s).trans hqT.le⟩)⟩ with hg
      set l : C(Ipar, ℂ) := ⟨fun s : Ipar => radialCoverTip r.W ((s : ℝ).toNNReal * (q : ℝ≥0)),
        hcont.comp (hsqc q)⟩ with hl
      have hgq : curveOf g = arcOf Pt q := curveOf_eq_arcOf fun s => rfl
      refine ⟨(X t r, g, l, J, y), ⟨?_, fun s => ?_, (by change (curveOf g).finish ∈ I.strip; rw [hgq]; exact hfinw), ?_⟩, rfl⟩
      · change radialCoverTip r.W (((0 : Ipar) : ℝ).toNNReal * (q : ℝ≥0)) = (X t r 0 : ℂ)
        rw [hX0, ← hcov0]
        simp
      · have hu := hsq q (qpar s)
        have huT : (s.1 : ℝ).toNNReal * (q : ℝ≥0) ≤ T := hu.trans hqT.le
        refine ⟨?_, fun him => ?_⟩
        · exact (hexp _ huT).trans (hreadW t _ (hu.trans hqt) huT).symm
        · have hin : ‖radialTip r.W ((s.1 : ℝ).toNNReal * (q : ℝ≥0))‖ < 1 := by
            rw [← hexp _ huT, Complex.norm_exp, Real.exp_lt_one_iff]
            change 0 < (radialCoverTip r.W ((s.1 : ℝ).toNNReal * (q : ℝ≥0))).im at him
            simpa using him
          have h := (hPu _ huT).2 (hcov _ huT hin)
          refine ⟨h.1, ?_, ?_⟩
          · change Φ1 (Pt ((s.1 : ℝ).toNNReal * (q : ℝ≥0))) =
              Complex.exp (Complex.I * radialCoverTip r.W ((s.1 : ℝ).toNNReal * (q : ℝ≥0)))
            rw [hΦ1, Set.piecewise_eq_of_mem _ _ _ h.1, h.2.1, hexp _ huT]
          · change Φ2 (Pt ((s.1 : ℝ).toNNReal * (q : ℝ≥0))) =
              (radialCoverTip r.W ((s.1 : ℝ).toNNReal * (q : ℝ≥0))).re
            rw [hΦ2, Set.piecewise_eq_of_mem _ _ _ h.1, h.2.2]
      · change ((((I, sn n), curveOf g), J), y) ∈ Q
        rw [hgq]
        exact hQw
    have hread : ∀ t : ℝ≥0, ∀ q : ℚ≥0, 0 < (q : ℝ≥0) → (q : ℝ≥0) ≤ t → (q : ℝ≥0) < T → ∀ n,
        X t r ∈ E n q → (arcOf Pt q).finish ∈ I.strip ∧ ∃ J y, ((((I, sn n), arcOf Pt q), J), y) ∈ Q := by
      rintro t q hq0 hqt hqT n ⟨⟨z, g, l, J, y⟩, ⟨hl0, hls, hfinw, hQw⟩, hz⟩
      change z = X t r at hz
      subst hz
      change l 0 = (X t r 0 : ℂ) at hl0
      set l2 : C(Ipar, ℂ) := ⟨fun s : Ipar => radialCoverTip r.W ((s : ℝ).toNNReal * (q : ℝ≥0)),
        hcont.comp (hsqc q)⟩ with hl2
      have huT : ∀ s : Ipar, (s : ℝ).toNNReal * (q : ℝ≥0) ≤ T := fun s => (hsq q s).trans hqT.le
      have hle : (fun s : Ipar => Complex.exp (Complex.I * l s)) =
          fun s => Complex.exp (Complex.I * l2 s) := by
        refine dense_qpar.equalizer (Complex.continuous_exp.comp (continuous_const.mul l.continuous))
          (Complex.continuous_exp.comp (continuous_const.mul l2.continuous)) (funext fun s => ?_)
        have h1 : Complex.exp (Complex.I * l (qpar s)) =
            IGBlueprint.Lib.N20_1T.tipM ((s.1 : ℝ).toNNReal * (q : ℝ≥0)) (extW (X t r)) := (hls s).1
        change Complex.exp (Complex.I * l (qpar s)) = Complex.exp (Complex.I * l2 (qpar s))
        rw [h1, hreadW t ((s.1 : ℝ).toNNReal * (q : ℝ≥0)) ((hsq q (qpar s)).trans hqt) (huT (qpar s))]
        exact (hexp _ (huT (qpar s))).symm
      have hdiff : ∀ s : Ipar, ∃ k : ℤ, l s - l2 s = ((k * (2 * π) : ℝ) : ℂ) := by
        intro s
        obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 (congrFun hle s)
        refine ⟨k, mul_left_cancel₀ Complex.I_ne_zero ?_⟩
        rw [mul_sub, hk]
        push_cast
        ring
      have hll : ∀ s : Ipar, l s = l2 s := by
        set d : Ipar → ℝ := fun s => (l s - l2 s).re / (2 * π) with hd
        have h2π : (0 : ℝ) < 2 * π := by positivity
        have hdc : Continuous d :=
          (Complex.continuous_re.comp (l.continuous.sub l2.continuous)).div_const _
        have hdk : ∀ s, ∀ k : ℤ, l s - l2 s = ((k * (2 * π) : ℝ) : ℂ) → d s = k := by
          intro s k hk
          simp only [hd, hk, Complex.ofReal_re]
          exact mul_div_cancel_right₀ _ h2π.ne'
        have hd0 : d 0 = 0 := by
          have e : l 0 - l2 0 = 0 := by
            have e2 : l2 0 = (r.W 0 : ℂ) := by
              change radialCoverTip r.W (((0 : Ipar) : ℝ).toNNReal * (q : ℝ≥0)) = (r.W 0 : ℂ)
              rw [← hcov0]
              simp
            rw [e2, hl0, hX0, sub_self]
          change (l 0 - l2 0).re / (2 * π) = 0
          rw [e, Complex.zero_re, zero_div]
        intro s
        obtain ⟨k, hk⟩ := hdiff s
        have hk0 : k = 0 := by
          by_contra hne
          have hds := hdk s k hk
          have hhalf : ∀ v : ℝ, (v = 1 / 2 ∨ v = -(1 / 2)) → v ∈ range d → False := by
            rintro v hv ⟨s', hs'⟩
            obtain ⟨k', hk'⟩ := hdiff s'
            rw [hdk s' k' hk'] at hs'
            have h2 : (2 * k' : ℤ) = 1 ∨ (2 * k' : ℤ) = -1 := by
              rcases hv with hv | hv
              · left
                have : (2 : ℝ) * k' = 1 := by rw [hs', hv]; norm_num
                exact_mod_cast this
              · right
                have : (2 : ℝ) * k' = -1 := by rw [hs', hv]; norm_num
                exact_mod_cast this
            omega
          rcases lt_or_gt_of_ne hne with hneg | hpos
          · have h1 : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
            exact hhalf _ (Or.inr rfl) (intermediate_value_univ s 0 hdc
              ⟨by rw [hds]; linarith, by rw [hd0]; norm_num⟩)
          · have h1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : (1 : ℤ) ≤ k)
            exact hhalf _ (Or.inl rfl) (intermediate_value_univ 0 s hdc
              ⟨by rw [hd0]; norm_num, by rw [hds]; linarith⟩)
        rw [hk0] at hk
        simpa [sub_eq_zero] using hk
      set Din : Set Ipar := {s | ‖radialTip r.W ((s : ℝ).toNNReal * (q : ℝ≥0))‖ < 1} with hDin
      have hDo : IsOpen Din := by
        have h1 : Continuous fun s : Ipar => radialTip r.W ((s : ℝ).toNNReal * (q : ℝ≥0)) :=
          htipc.comp_continuous (hsqc q) fun s => ⟨zero_le, huT s⟩
        exact isOpen_lt h1.norm continuous_const
      have hDd : Dense Din := by
        refine Metric.dense_iff.2 fun s e he => ?_
        have h : max 0 ((s : ℝ) - e) < min 1 ((s : ℝ) + e) := by
          refine max_lt (lt_min zero_lt_one ?_) (lt_min ?_ ?_)
          · linarith [s.2.1]
          · linarith [s.2.2]
          · linarith
        set a : ℝ := max 0 ((s : ℝ) - e) with ha
        set b : ℝ := min 1 ((s : ℝ) + e) with hb
        have ha0 : 0 ≤ a := le_max_left _ _
        have hb1 : b ≤ 1 := min_le_left _ _
        have hb0 : 0 < b := ha0.trans_lt h
        have hab : a.toNNReal * (q : ℝ≥0) < b.toNNReal * (q : ℝ≥0) :=
          mul_lt_mul_of_pos_right ((Real.toNNReal_lt_toNNReal_iff hb0).2 h) hq0
        obtain ⟨u, hu, hin⟩ := hdense _ _ hab
          ((mul_le_of_le_one_left zero_le (Real.toNNReal_le_one.2 hb1)).trans hqT.le)
        have hqr : (0 : ℝ) < (q : ℝ≥0) := by exact_mod_cast hq0
        set v : ℝ := (u : ℝ) / ((q : ℝ≥0) : ℝ) with hv
        have h1 : a < v := by
          rw [hv, lt_div_iff₀ hqr]
          have := NNReal.coe_lt_coe.2 hu.1
          rwa [NNReal.coe_mul, Real.coe_toNNReal a ha0] at this
        have h2 : v < b := by
          rw [hv, div_lt_iff₀ hqr]
          have := NNReal.coe_lt_coe.2 hu.2
          rwa [NNReal.coe_mul, Real.coe_toNNReal b hb0.le] at this
        have hvI : v ∈ unitInterval := ⟨ha0.trans h1.le, h2.le.trans hb1⟩
        have huv : v.toNNReal * (q : ℝ≥0) = u := by
          apply NNReal.eq
          rw [NNReal.coe_mul, Real.coe_toNNReal v hvI.1, hv, div_mul_cancel₀ _ hqr.ne']
        refine ⟨⟨v, hvI⟩, ?_, ?_⟩
        · have h3 := (le_max_right _ _).trans_lt h1
          have h4 := h2.trans_le (min_le_right _ _)
          rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_sub_lt_iff]
          change v - (s : ℝ) < e ∧ (s : ℝ) - v < e
          constructor <;> linarith
        · change ‖radialTip r.W (v.toNNReal * (q : ℝ≥0))‖ < 1
          rw [huv]
          exact hin
      have hgs : ∀ s : Ipar, g s = Pt ((s : ℝ).toNNReal * (q : ℝ≥0)) := by
        have h1 : EqOn g (fun s : Ipar => Pt ((s : ℝ).toNNReal * (q : ℝ≥0))) (Din ∩ range qpar) := by
          rintro _ ⟨hin, s, rfl⟩
          have hu := huT (qpar s)
          have him : 0 < (l (qpar s)).im := by
            have h2 : ‖radialTip r.W ((s.1 : ℝ).toNNReal * (q : ℝ≥0))‖ < 1 := hin
            rw [← hexp ((s.1 : ℝ).toNNReal * (q : ℝ≥0)) hu, Complex.norm_exp, Real.exp_lt_one_iff] at h2
            rw [hll]
            change 0 < (radialCoverTip r.W ((s.1 : ℝ).toNNReal * (q : ℝ≥0))).im
            simpa using h2
          have h3 : 0 < (l (qpar s)).im → g (qpar s) ∈ I.openStrip ∧
              Φ1 (g (qpar s)) = Complex.exp (Complex.I * l (qpar s)) ∧ Φ2 (g (qpar s)) = (l (qpar s)).re := (hls s).2
          obtain ⟨hgS, hg1, hg2⟩ := h3 him
          have a2 := (hPu _ hu).2 (hcov _ hu hin)
          rw [hΦ1, Set.piecewise_eq_of_mem _ _ _ hgS, hll] at hg1
          rw [hΦ2, Set.piecewise_eq_of_mem _ _ _ hgS, hll] at hg2
          refine hSinj hgS a2.1 (Prod.ext ?_ ?_)
          · exact (hg1.trans (hexp _ hu)).trans a2.2.1.symm
          · exact hg2.trans a2.2.2.symm
        have h2 : Dense (Din ∩ range qpar) := by
          rw [inter_comm]
          exact dense_qpar.inter_of_isOpen_right hDd hDo
        intro s
        exact congrFun (Continuous.ext_on h2 g.continuous
          ((hc.comp_continuous (hsqc q) fun s => ⟨zero_le, huT s⟩)) h1) s
      have hgq : curveOf g = arcOf Pt q := curveOf_eq_arcOf hgs
      change (curveOf g).finish ∈ I.strip at hfinw
      change ((((I, sn n), curveOf g), J), y) ∈ Q at hQw
      rw [hgq] at hfinw hQw
      exact ⟨hfinw, J, y, hQw⟩
    refine ⟨⟨?_, ?_⟩, ?_, fun t ht => ?_⟩
    · rw [hτr]
      exact lt_trans (by exact_mod_cast hcT vs hvs) hlife
    · rw [hτr]
      exact (hcut vs hvs s hs).2 hmvs
    · rw [hτr]
      exact (hcp vs hvs).1.1
    rw [hτr]
    constructor
    · intro hle
      refine mem_iInter.2 fun n => ?_
      have hmem : sn n ∈ Ioo (m vs) (m 0) := by
        rw [hmvs, hm0]
        exact hsnI n
      obtain ⟨vn, hvn, hmvn⟩ := intermediate_value_Ioo' hvs.1.le
        (hmc.mono (Icc_subset_Icc_right hvs.2.le)) hmem
      have hvn1 : vn ∈ Ioo (0 : ℝ) 1 := ⟨hvn.1, hvn.2.trans hvs.2⟩
      obtain ⟨q, hq, hqin⟩ : ∃ q : ℚ≥0, (q : ℝ≥0) ∈ Ioo (c vn) (c vs) ∧ ‖radialTip r.W q‖ < 1 := by
        have h1 := hcm hvn1 hvs hvn.2
        obtain ⟨u, hu, hin⟩ := hdense _ _ h1 (hcT vs hvs).le
        have hsub : Ioo (c vn) (c vs) ⊆ Icc 0 T := fun w hw => ⟨zero_le, hw.2.le.trans (hcT vs hvs).le⟩
        have hopen' : IsOpen (Ioo (c vn) (c vs) ∩ (fun w => ‖radialTip r.W w‖) ⁻¹' Iio 1) :=
          ((htipc.mono hsub).norm).isOpen_inter_preimage isOpen_Ioo isOpen_Iio
        have hdq : DenseRange fun q : ℚ≥0 => (q : ℝ≥0) := by
          refine dense_of_exists_between fun a b hab => ?_
          obtain ⟨m, hm1, hm2⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 hab)
          have hm0 : 0 ≤ m := by exact_mod_cast a.coe_nonneg.trans hm1.le
          have e : (((m.toNNRat : ℚ≥0) : ℝ≥0) : ℝ) = (m : ℝ) := by
            have h' : ((m.toNNRat : ℚ) : ℝ) = (m : ℝ) := by rw [Rat.coe_toNNRat m hm0]
            change ((m.toNNRat : ℚ≥0) : ℝ) = (m : ℝ)
            exact_mod_cast h'
          refine ⟨((m.toNNRat : ℚ≥0) : ℝ≥0), ⟨_, rfl⟩, ?_, ?_⟩
          · rw [← NNReal.coe_lt_coe, e]; exact hm1
          · rw [← NNReal.coe_lt_coe, e]; exact hm2
        obtain ⟨q, hq⟩ := hdq.exists_mem_open hopen' ⟨u, hu, hin⟩
        exact ⟨q, hq.1, hq.2⟩
      have hqpos : 0 < (q : ℝ≥0) := (hcp vn hvn1).1.1.trans hq.1
      have hqpos' : 0 < q := by exact_mod_cast hqpos
      have hqT : (q : ℝ≥0) < T := hq.2.trans (hcT vs hvs)
      have hqm : (q : ℝ≥0) ∈ Ioc 0 T := ⟨hqpos, hqT.le⟩
      have hqt' : (q : ℝ≥0) ≤ t := hq.2.le.trans hle
      refine mem_iUnion.2 ⟨q, mem_iUnion.2 ⟨⟨hqpos', hqt'⟩, ?_⟩⟩
      have hre : 0 < (Pt q).re := hcov q hqT.le hqin
      have hLDq := hLD _ hqm hre
      obtain ⟨-, -, -, -, cq, hqp, -, hqs⟩ := arc_facts hc hinj hqpos hqT.le
      obtain ⟨w, hw, hcw⟩ := hqs (c vn) ⟨(hcp vn hvn1).1.1, hq.1⟩
      obtain ⟨J', hJ'⟩ := (hmiff vn hvn1 (sn n) (hsn0 n)).2 hmvn
      have hpart : (arcOf Pt q).part 0 w = A.part 0 vn := by
        rw [(hqp w hw).2, hcw, (hcp vn hvn1).2]
      obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hJ'
      have hgrow : I.growthCut (arcOf Pt q) (sn n) J' :=
        ⟨g1, g2, g3, g4, g5, w, hw, by rw [hpart]; exact g6, by rw [hpart]; exact g7⟩
      obtain ⟨y, hy⟩ := (hQ I J' (sn n) (arcOf Pt q) hI hLDq).1 hgrow
      exact hwit t q hqpos hqt' hqT n J' y hLDq.2.2.1 hy
    · intro hG
      by_contra hlt
      rw [not_le] at hlt
      obtain ⟨vt, hvt, hcvt⟩ := hcs t ⟨ht, hlt.trans (hcT vs hvs)⟩
      have hbound : ∀ n, m vt ≤ sn n := by
        intro n
        obtain ⟨q, hq⟩ := mem_iUnion.1 (mem_iInter.1 hG n)
        obtain ⟨⟨hqpos', hqt⟩, hmem⟩ := mem_iUnion.1 hq
        have hqpos : 0 < (q : ℝ≥0) := by exact_mod_cast hqpos'
        have hqT : (q : ℝ≥0) < T := hqt.trans_lt (hlt.trans (hcT vs hvs))
        have hqm : (q : ℝ≥0) ∈ Ioc 0 T := ⟨hqpos, hqT.le⟩
        obtain ⟨hfinq, J', y, hy⟩ := hread t q hqpos hqt hqT n hmem
        have hre : 0 < (Pt q).re := by
          obtain ⟨-, -, hfq, -⟩ := arc_facts hc hinj hqpos hqT.le
          rw [hfq] at hfinq
          obtain ⟨z, hz, e⟩ := hfinq
          rw [← OnePoint.coe_injective e]
          exact hz.1
        have hLDq := hLD _ hqm hre
        have hgrow := (hQ I J' (sn n) (arcOf Pt q) hI hLDq).2 ⟨y, hy⟩
        obtain ⟨g1, g2, g3, g4, g5, w, hw, g6, g7⟩ := hgrow
        obtain ⟨-, -, -, -, cq, hqp, -, -⟩ := arc_facts hc hinj hqpos hqT.le
        have hu' := (hqp w hw).1
        obtain ⟨v', hv', hcv'⟩ := hcs (cq w) ⟨hu'.1, hu'.2.trans hqT⟩
        have hpart : (arcOf Pt q).part 0 w = A.part 0 v' := by
          rw [(hqp w hw).2, ← hcv', (hcp v' hv').2]
        have hmv' : m v' = sn n :=
          (hmiff v' hv' (sn n) (hsn0 n)).1 ⟨J', g1, g2, g3, g4, g5, by rw [← hpart]; exact g6,
            by rw [← hpart]; exact g7⟩
        have hlt' : v' < vt := by
          refine (hcm.lt_iff_lt hv' hvt).1 ?_
          rw [hcv', hcvt]
          exact hu'.2.trans_le hqt
        exact (hma (hIoo hv') (hIoo hvt) hlt').le.trans_eq hmv'
      have hle : m vt ≤ s := by
        by_contra hgt
        rw [not_le] at hgt
        obtain ⟨n, hn⟩ := exists_nat_gt ((I.modulus - s) / (m vt - s))
        have h1 : 0 < m vt - s := sub_pos.2 hgt
        have h2 : (I.modulus - s) / ((n : ℝ) + 2) < m vt - s := by
          rw [div_lt_iff₀ (by positivity)]
          rw [div_lt_iff₀ h1] at hn
          nlinarith
        have h3 := hbound n
        simp only [hsn] at h3
        linarith
      have hvv : vs ≤ vt := by
        by_contra h
        rw [not_le] at h
        have h1 := hma (hIoo hvt) (hIoo hvs) h
        rw [hmvs] at h1
        linarith
      have h2 : c vs ≤ c vt := (hcm.le_iff_le hvs hvt).2 hvv
      rw [hcvt] at h2
      exact absurd hlt (not_lt.2 h2)
  have hXm : ∀ t, Measurable (X t) := by
    intro t
    have hW : Measurable fun r : Radial => r.W := by
      have h : Measurable fun r : Radial =>
          (r.W, r.V, r.life, decide (Continuous r.W ∧ ∀ i, Continuous (r.V i))) :=
        Measurable.of_comap_le le_rfl
      exact measurable_fst.comp h
    exact Measurable.of_eval fun q' => (measurable_pi_apply (min t q')).comp hW
  have hnull : ∀ t, NullMeasurableSet (G t) (μ.map (X t)) := by
    intro t
    have : IsFiniteMeasure (μ.map (X t)) := by
      haveI := hfin
      infer_instance
    refine NullMeasurableSet.iInter fun n => NullMeasurableSet.iUnion fun q =>
      NullMeasurableSet.iUnion fun _ => ?_
    have hbs : BorelSpace Sph := ⟨rfl⟩
    have hPol : PolishSpace C(Ipar, ℂ) := by
      have h1 : SecondCountableTopology C(Ipar, ℂ) := inferInstance
      have h2 : TopologicalSpace.IsCompletelyMetrizableSpace C(Ipar, ℂ) :=
        MetricSpace.toIsCompletelyMetrizableSpace
      exact inferInstance
    have hstrip : MeasurableSet I.strip := by
      refine (OnePoint.isOpenEmbedding_coe.isOpenMap _ ?_).measurableSet
      exact isOpen_Ioo.preimage Complex.continuous_re
    refine IGBlueprint.Lib.N36_3.nullMeasurableSet_of_analytic _ ?_
    have hz : Measurable fun w : (ℚ≥0 → ℝ) × C(Ipar, ℂ) × C(Ipar, ℂ) × AnnularCut × Y => w.1 :=
      measurable_fst
    have hg : Measurable fun w : (ℚ≥0 → ℝ) × C(Ipar, ℂ) × C(Ipar, ℂ) × AnnularCut × Y => w.2.1 :=
      measurable_fst.comp measurable_snd
    have hl : Measurable fun w : (ℚ≥0 → ℝ) × C(Ipar, ℂ) × C(Ipar, ℂ) × AnnularCut × Y => w.2.2.1 :=
      measurable_fst.comp (measurable_snd.comp measurable_snd)
    have hJ : Measurable fun w : (ℚ≥0 → ℝ) × C(Ipar, ℂ) × C(Ipar, ℂ) × AnnularCut × Y => w.2.2.2.1 :=
      measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
    have hy : Measurable fun w : (ℚ≥0 → ℝ) × C(Ipar, ℂ) × C(Ipar, ℂ) × AnnularCut × Y => w.2.2.2.2 :=
      measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
    have hev : ∀ s : Ipar, Measurable fun g : C(Ipar, ℂ) => g s := fun s =>
      (continuous_eval_const s).measurable
    have hSm : MeasurableSet (S n q) := by
      refine MeasurableSet.inter (measurableSet_eq_fun ((hev 0).comp hl)
        (Complex.measurable_ofReal.comp ((measurable_pi_apply 0).comp hz))) ?_
      refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
      · refine measurableSet_setOfPred.2 (Measurable.forall fun s => measurableSet_setOfPred.1 ?_)
        have hls := (hev (qpar s)).comp hl
        have hgs := (hev (qpar s)).comp hg
        have hex : Measurable fun w : (ℚ≥0 → ℝ) × C(Ipar, ℂ) × C(Ipar, ℂ) × AnnularCut × Y =>
            Complex.exp (Complex.I * w.2.2.1 (qpar s)) :=
          Complex.measurable_exp.comp (hls.const_mul _)
        refine MeasurableSet.inter (measurableSet_eq_fun hex
          (((IGBlueprint.Lib.N20_1T.measurable_tipM _).comp measurable_extW).comp hz)) ?_
        refine MeasurableSet.imp (measurableSet_lt measurable_const (Complex.measurable_im.comp hls)) ?_
        exact (hopen.measurableSet.preimage hgs).inter ((measurableSet_eq_fun (hΦ1m.comp hgs) hex).inter
          (measurableSet_eq_fun (hΦ2m.comp hgs) (Complex.measurable_re.comp hls)))
      · exact ((IGBlueprint.Lib.N1_1.measurable_finish.comp measurable_curveOf).comp hg) hstrip
      · refine hQm.preimage ?_
        exact ((measurable_const.prodMk (measurable_curveOf.comp hg)).prodMk hJ).prodMk hy
    exact hSm.analyticSet_image hz
  have hknown : ∀ t : ℝ≥0, Known μ (observed (fun r => Radial.past r t)) {r | τ r ≤ t} := by
    intro t
    rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ t from zero_le) with ht | ht
    · refine ⟨∅, @MeasurableSet.empty _ (observed (fun r => Radial.past r t)), ?_⟩
      filter_upwards [key] with r hr
      refine iff_of_false (fun h => ?_) (notMem_empty r)
      exact absurd (hr.2.1.trans_le h) (by rw [← ht]; exact lt_irrefl _)
    set E' := toMeasurable (μ.map (X t)) (G t) with hE'
    refine ⟨X t ⁻¹' E', ?_, ?_⟩
    · have h : Measurable fun pp : (ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞ => fun q' : ℚ≥0 => pp.1 (q' : ℝ≥0) :=
        Measurable.of_eval fun q' => (measurable_pi_apply (q' : ℝ≥0)).comp measurable_fst
      exact ⟨_, (measurableSet_toMeasurable (μ.map (X t)) (G t)).preimage h, rfl⟩
    · have h1 : ∀ᵐ z ∂μ.map (X t), (z ∈ E' ↔ z ∈ G t) := by
        filter_upwards [(hnull t).toMeasurable_ae_eq] with z hz
        exact Iff.of_eq hz
      filter_upwards [key, ae_of_ae_map (hXm t).aemeasurable h1] with r hr h2
      exact (hr.2.2 t ht).trans h2.symm
  have hτm : AEMeasurable τ μ := by
    refine NullMeasurable.aemeasurable ?_
    have h : @Measurable (NullMeasurableSpace Radial μ) ℝ≥0 _ _ τ := by
      refine measurable_of_Iic fun t => ?_
      obtain ⟨B, hB', hae⟩ := hknown t
      have hBm : MeasurableSet B := by
        obtain ⟨V, hV, rfl⟩ := hB'
        refine hV.preimage ?_
        have hfull : Measurable fun r : Radial =>
            (r.W, r.V, r.life, decide (Continuous r.W ∧ ∀ i, Continuous (r.V i))) :=
          Measurable.of_comap_le le_rfl
        have hW : Measurable fun r : Radial => r.W := measurable_fst.comp hfull
        have hVm : Measurable fun r : Radial => r.V := (measurable_fst.comp measurable_snd).comp hfull
        have hlm : Measurable fun r : Radial => r.life :=
          (measurable_fst.comp (measurable_snd.comp measurable_snd)).comp hfull
        unfold Radial.past
        refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
        · exact Measurable.of_eval fun u => (measurable_pi_apply (min t u)).comp hW
        · exact Measurable.of_eval fun i => Measurable.of_eval fun u =>
            (measurable_pi_apply (min t u)).comp ((measurable_pi_apply i).comp hVm)
        · exact Measurable.ite (measurableSet_le hlm measurable_const) hlm measurable_const
      have e : ({r | τ r ≤ t} : Set Radial) =ᵐ[μ] B := by
        filter_upwards [hae] with r hr
        exact propext hr
      exact hBm.nullMeasurableSet.congr e.symm
    exact h
  exact ⟨τ, ⟨hτm, hknown⟩, key.mono fun r h => h.1⟩

end IGBlueprint.CutRoute

end

end Part_CutStopModulus

end
