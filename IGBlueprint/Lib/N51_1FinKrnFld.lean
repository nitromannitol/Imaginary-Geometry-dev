import IGBlueprint.Lib.N51_1FinKrnSid
import IGBlueprint.Lib.N30_4FinEneLim
import IGBlueprint.Lib.N30_2FinFPlane

/-!
# Node 51.1, the step `FieldStep`: the pieces and the assembly

`Dtm P Φ f`: the data `Φ` determine `f` outside a null set. `OneStep`: tests which shrink to one point `q` have in the field a value which the
data determine, up to an error which tends to zero in the second mean. `DenStep`: a linear form on the tests which is bounded in a weighted
square norm and tends to zero along the tests which shrink to a point, for each point, is zero. `field_of`: these two give `FieldStep`
(the functions determined by the data are a closed subspace of `L²`; a vector orthogonal to it gives a form as in `DenStep`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical RealInnerProductSpace

namespace IGBlueprint.Lib.N51_1Fin.Krn

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N22_1Fin (Anch gc_le)

/-- The cuts and the fields in the cells. -/
def dat (K : ℝ) (w : Word) (z : ℕ → ℂ) (g : HField) (i : ℕ) : Curve × HField :=
  (Fusion.past (fusedAt K w g (z i)), Fusion.unsigned (fusedAt K w g (z i)))

/-- `Φ` determines `f` outside a null set. -/
def Dtm {Ω α β : Type} [MeasurableSpace Ω] (P : Measure Ω) (Φ : Ω → α) (f : Ω → β) : Prop :=
  ∃ D : Set Ω, (∀ᵐ x ∂P, x ∈ D) ∧ ∀ x ∈ D, ∀ y ∈ D, Φ x = Φ y → f x = f y

/-- Tests which shrink to the point `q` and have a bounded mass. -/
def Shrinks (q : ℂ) (φ : ℕ → HTest) : Prop := ∃ (c : ℝ) (δ : ℕ → ℝ), Tendsto δ atTop (𝓝 0) ∧
  ∀ᶠ n in atTop, 0 < δ n ∧ tsupport (φ n : ℂ → ℝ) ⊆ Metric.closedBall q (δ n) ∧ ∀ w, |φ n w| ≤ c / δ n ^ 2

/-- **One point**: the data determine the mean of the field near `q` up to a small error. -/
def OneStep : Prop := Open35_3 → ∀ K w, narrow K → w.branching K → ∀ z : ℕ → ℂ, inHalf z → ∀ q ∈ H, ∀ φ : ℕ → HTest, Shrinks q φ →
  ∃ R : ℕ → HField → ℝ, (∀ n, AEMeasurable (R n) (w.field K)) ∧ (∀ n, Dtm (w.field K) (dat K w z) (R n)) ∧
    Tendsto (fun n => ∫⁻ g, ENNReal.ofReal ((g (φ n) - R n g) ^ 2) ∂w.field K) atTop (𝓝 0)

/-- **Density**: a bounded form which vanishes at each point is zero. -/
def DenStep : Prop := ∀ ℓ : HTest →ₗ[ℝ] ℝ, (∃ C : ℝ, ∀ φ, |ℓ φ| ≤ C * √(∫ w : ℂ, (φ w * ‖w‖) ^ 2)) →
  (∀ q ∈ H, ∀ φ : ℕ → HTest, Shrinks q φ → Tendsto (fun n => ℓ (φ n)) atTop (𝓝 0)) → ∀ φ, ℓ φ = 0

/-! ### Functions determined by the data -/

section Dtm

variable {Ω α : Type} [MeasurableSpace Ω] {P : Measure Ω} {Φ : Ω → α}

theorem Dtm.congr {f f' : Ω → ℝ} (h : Dtm P Φ f) (e : f =ᵐ[P] f') : Dtm P Φ f' := by
  obtain ⟨D, hD, hd⟩ := h
  refine ⟨D ∩ {x | f x = f' x}, by filter_upwards [hD, e] with x h1 h2 using ⟨h1, h2⟩, ?_⟩
  rintro x ⟨h1, h2⟩ y ⟨h3, h4⟩ h
  rw [← show f x = f' x from h2, ← show f y = f' y from h4]; exact hd x h1 y h3 h

theorem Dtm.const (c : ℝ) : Dtm P Φ fun _ => c := ⟨univ, ae_of_all _ fun _ => mem_univ _, fun _ _ _ _ _ => rfl⟩

theorem Dtm.add {f f' : Ω → ℝ} (h : Dtm P Φ f) (h' : Dtm P Φ f') : Dtm P Φ fun x => f x + f' x := by
  obtain ⟨D, hD, hd⟩ := h
  obtain ⟨D', hD', hd'⟩ := h'
  refine ⟨D ∩ D', by filter_upwards [hD, hD'] with x h1 h2 using ⟨h1, h2⟩, ?_⟩
  rintro x ⟨h1, h2⟩ y ⟨h3, h4⟩ h
  show _ + _ = _ + _
  rw [hd x h1 y h3 h, hd' x h2 y h4 h]

theorem Dtm.smul {f : Ω → ℝ} (h : Dtm P Φ f) (c : ℝ) : Dtm P Φ fun x => c * f x := by
  obtain ⟨D, hD, hd⟩ := h
  exact ⟨D, hD, fun x h1 y h2 h => by show c * _ = c * _; rw [hd x h1 y h2 h]⟩

/-- The functions which the data determine. -/
def dtmSub (P : Measure Ω) (Φ : Ω → α) : Submodule ℝ (Lp ℝ 2 P) where
  carrier := {f | Dtm P Φ f}
  zero_mem' := (Dtm.const 0).congr (Lp.coeFn_zero ℝ 2 P).symm
  add_mem' := fun {f f'} h h' => (Dtm.add h h').congr (Lp.coeFn_add f f').symm
  smul_mem' := fun c f h => (Dtm.smul h c).congr (Lp.coeFn_smul c f).symm

theorem isClosed_dtm : IsClosed (dtmSub P Φ : Set (Lp ℝ 2 P)) := by
  refine isClosed_of_closure_subset fun f hf => ?_
  obtain ⟨u, hu, hf⟩ := mem_closure_iff_seq_limit.1 hf
  have h1 := tendstoInMeasure_of_tendsto_Lp hf
  obtain ⟨ns, -, h2⟩ := h1.exists_seq_tendsto_ae
  choose D hD hd using fun n => (hu n : Dtm P Φ (u n))
  refine ⟨{x | (∀ n, x ∈ D n) ∧ Tendsto (fun i => u (ns i) x) atTop (𝓝 (f x))}, ?_, ?_⟩
  · filter_upwards [ae_all_iff.2 hD, h2] with x a1 a2 using ⟨a1, a2⟩
  rintro x ⟨a1, a2⟩ y ⟨b1, b2⟩ h
  exact tendsto_nhds_unique (a2.congr fun i => hd _ x (a1 _) y (b1 _) h) b2

theorem norm_toLp_le {f : Ω → ℝ} (hf : MemLp f 2 P) {v : ℝ} (hv : 0 ≤ v) (h : ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂P ≤ ENNReal.ofReal v) :
    ‖hf.toLp f‖ ≤ √v := by
  refine Real.le_sqrt_of_sq_le ?_
  have e : ‖hf.toLp f‖ ^ 2 = ∫ x, f x ^ 2 ∂P := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (hf.coeFn_toLp.mono fun x hx => ?_)
    show ⟪(hf.toLp f) x, (hf.toLp f) x⟫ = _
    rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  rw [e, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _) (hf.1.pow 2)]
  exact ENNReal.toReal_le_of_le_ofReal hv h

end Dtm

/-! ### The field on one test -/

section Field

variable {K : ℝ} {w : Word}

theorem field_dev (K : ℝ) (w : Word) (φ : HTest) : ∫⁻ g : HField, ENNReal.ofReal ((g φ - regular hWin (w.mean K) φ) ^ 2) ∂w.field K ≤
    ENNReal.ofReal (greenCov (points hWin) φ φ) := by
  have hm := N7_1F.locInt_mean K w
  have hg := N25_2.gff_gffLaw N7_1F.hWin_adm hm
  set v := greenCov (points hWin) φ φ with hv
  have hv0 : 0 ≤ v := N26_1Fin.greenCov_nonneg N7_1F.hWin_adm le_rfl φ
  have hms : Measurable fun x : ℝ => ENNReal.ofReal ((x - regular hWin (w.mean K) φ) ^ 2) :=
    ((measurable_id.sub_const _).pow_const 2).ennreal_ofReal
  have e1 : ∫⁻ T, ENNReal.ofReal (((T : HField) φ - regular hWin (w.mean K) φ) ^ 2) ∂w.field K =
      ∫⁻ x, ENNReal.ofReal ((x - regular hWin (w.mean K) φ) ^ 2) ∂(w.field K).map (fun T : HField => T φ) :=
    (lintegral_map hms (LQGMetric.measurable_distOn_apply φ)).symm
  have e2 : (w.field K).map (fun T : HField => T φ) = gaussianReal (∫ z, w.mean K z * φ z) v.toNNReal := N26_1Fin.gff_law hg φ
  rw [e1, e2, N25_2.regular_apply hm φ]
  set a := ∫ z, w.mean K z * φ z
  have e3 : (gaussianReal a v.toNNReal).map (fun x => x - a) = gaussianReal 0 v.toNNReal := by
    rw [gaussianReal_map_sub_const, sub_self]
  have hms2 : Measurable fun x : ℝ => ENNReal.ofReal (x ^ 2) := (measurable_id.pow_const 2).ennreal_ofReal
  rw [show ∫⁻ x, ENNReal.ofReal ((x - a) ^ 2) ∂gaussianReal a v.toNNReal =
    ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂(gaussianReal a v.toNNReal).map (fun x => x - a) from
      (lintegral_map hms2 (measurable_id.sub_const a)).symm, e3]
  have e4 : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 v.toNNReal) := memLp_id_gaussianReal 2
  have e4' : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 v.toNNReal) := e4.integrable_sq
  rw [← ofReal_integral_eq_lintegral_ofReal e4' (ae_of_all _ fun _ => sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have e5 := variance_id_gaussianReal (μ := 0) (v := v.toNNReal)
  rw [variance_eq_integral measurable_id.aemeasurable] at e5
  simp only [id, integral_id_gaussianReal, sub_zero] at e5
  rw [e5, Real.coe_toNNReal _ hv0]

theorem field_memLp (K : ℝ) (w : Word) (φ : HTest) : MemLp (fun g : HField => g φ) 2 (w.field K) := by
  have hg := N25_2.gff_gffLaw N7_1F.hWin_adm (N7_1F.locInt_mean K w)
  have e2 : (w.field K).map (fun T : HField => T φ) = gaussianReal _ _ := N26_1Fin.gff_law hg φ
  have e4 : MemLp (id : ℝ → ℝ) 2 ((w.field K).map (fun T : HField => T φ)) := e2 ▸ memLp_id_gaussianReal 2
  exact (memLp_map_measure_iff e4.1 (LQGMetric.measurable_distOn_apply φ).aemeasurable).1 e4

theorem green_half (φ : HTest) : greenCov (points hWin) φ φ ≤ (2 * π) ^ 3 * ∫ z : ℂ, (φ z * ‖z‖) ^ 2 := by
  have hne : ((hWin : TopologicalSpace.Opens ℂ) : Set ℂ).Nonempty := ⟨Complex.I, by show (0:ℝ) < Complex.I.im; simp⟩
  have hA : Anch hWin := N22_1Fin.anch_of_adm N7_1F.hWin_adm hne
  let ψ : LQGMetric.TestC := ⟨φ, φ.contDiff, φ.hasCompactSupport, subset_univ _⟩
  have hc : IsCompact (tsupport (φ : ℂ → ℝ)) := φ.hasCompactSupport.isCompact
  obtain ⟨b, hb'⟩ := hc.exists_bound_of_continuousOn (f := fun z : ℂ => z) continuousOn_id
  have h0 : ∃ a : ℝ, 0 < a ∧ ∀ z ∈ tsupport (φ : ℂ → ℝ), a < ‖z‖ := by
    rcases (tsupport (φ : ℂ → ℝ)).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by rw [h]; exact fun _ h => h.elim⟩
    · obtain ⟨x, hx, hm⟩ := hc.exists_isMinOn h continuous_norm.continuousOn
      have h1 : 0 < ‖x‖ := norm_pos_iff.2 fun e => by
        have : (0:ℝ) < x.im := φ.tsupport_subset hx
        rw [e] at this; exact lt_irrefl _ this
      exact ⟨‖x‖/2, by linarith, fun z hz => lt_of_lt_of_le (by linarith) (hm hz)⟩
  obtain ⟨a, ha, ha'⟩ := h0
  have key := N30_2FinF.cov_le hA hne ψ (z := 0) (a := a) (b := b + 1) ha (fun z hz => by
    show ‖z - 0‖ ∈ Ioo a (b + 1); rw [sub_zero]; exact ⟨ha' z hz, by linarith [hb' z hz]⟩) fun r hr => ⟨(r : ℂ), by
      rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ha.trans hr.1)], fun h => by
        have : (0:ℝ) < (r : ℂ).im := h
        rw [Complex.ofReal_im] at this; exact lt_irrefl _ this⟩
  simp only [sub_zero] at key
  exact key

end Field

/-! ### The assembly -/

/-- **`FieldStep` from the two pieces.** -/
theorem field_of (sO : OneStep) (sD : DenStep) : FieldStep := by
  intro h35 K w hK hw z hz
  have hP := N7_1F.isProb_word K w
  set P := w.field K with hPd
  set Φ := dat K w z with hΦ
  let V : HTest →ₗ[ℝ] Lp ℝ 2 P :=
    { toFun := fun φ => (field_memLp K w φ).toLp _
      map_add' := fun φ ψ => by
        refine Eq.trans ?_ (MemLp.toLp_add (field_memLp K w φ) (field_memLp K w ψ))
        exact MemLp.toLp_congr _ _ (ae_of_all _ fun g => map_add g φ ψ)
      map_smul' := fun c φ => by
        refine Eq.trans ?_ (MemLp.toLp_const_smul c (field_memLp K w φ))
        exact MemLp.toLp_congr _ _ (ae_of_all _ fun g => map_smul g c φ) }
  have hV : ∀ φ, V φ = (field_memLp K w φ).toLp _ := fun _ => rfl
  -- each value of the field is determined
  have key : ∀ φ, V φ ∈ dtmSub P Φ := fun φ => by
    have hcl := (isClosed_dtm (P := P) (Φ := Φ)).submodule_topologicalClosure_eq
    rw [← hcl, ← Submodule.orthogonal_orthogonal_eq_closure]
    refine (Submodule.mem_orthogonal _ _).2 fun y hy => ?_
    have hy' : ∀ f ∈ dtmSub P Φ, ⟪y, f⟫ = 0 := (Submodule.mem_orthogonal' _ _).1 hy
    refine sD ((innerₛₗ ℝ y).comp V) ⟨‖y‖ * √((2 * π) ^ 3), fun φ => ?_⟩ (fun q hq φ hφ => ?_) φ
    · set c := regular hWin (w.mean K) φ
      have m1 : MemLp (fun g : HField => g φ - c) 2 P := (field_memLp K w φ).sub (memLp_const c)
      have e1 : ⟪y, V φ⟫ = ⟪y, m1.toLp _⟫ := by
        have h1 := hy' ((memLp_const c).toLp fun _ => c) ((Dtm.const c).congr (memLp_const c).coeFn_toLp.symm)
        have h2 : m1.toLp _ = V φ - (memLp_const c).toLp fun _ => c := MemLp.toLp_sub (field_memLp K w φ) (memLp_const c)
        rw [h2, inner_sub_right, h1, sub_zero]
      show |⟪y, V φ⟫| ≤ _
      rw [e1, mul_assoc, ← Real.sqrt_mul (by positivity)]
      refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      exact norm_toLp_le m1 (mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _))
        ((field_dev K w φ).trans (ENNReal.ofReal_le_ofReal (green_half φ)))
    · obtain ⟨R, hRm, hRd, hR⟩ := sO h35 K w hK hw z hz q hq φ hφ
      set a := fun n => ∫⁻ g, ENNReal.ofReal ((g (φ n) - R n g) ^ 2) ∂P with ha
      have hf : ∀ᶠ n in atTop, a n < 1 := hR.eventually (gt_mem_nhds one_pos)
      have hs : Tendsto (fun n => ‖y‖ * √((a n).toReal)) atTop (𝓝 0) := by
        have := (Real.continuous_sqrt.tendsto _).comp ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hR)
        simpa using this.const_mul ‖y‖
      refine squeeze_zero_norm' ?_ hs
      filter_upwards [hf] with n hn
      have m0 : AEStronglyMeasurable (fun g : HField => g (φ n) - R n g) P := (field_memLp K w (φ n)).1.sub (hRm n).aestronglyMeasurable
      have hfin : a n ≠ ∞ := (hn.trans ENNReal.one_lt_top).ne
      have m1 : MemLp (fun g : HField => g (φ n) - R n g) 2 P := (memLp_two_iff_integrable_sq m0).2
        ⟨m0.pow 2, by
          rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)]; exact hfin.lt_top⟩
      have m2 : MemLp (R n) 2 P := by
        have := (field_memLp K w (φ n)).sub m1
        refine this.ae_eq (ae_of_all _ fun g => ?_)
        show g (φ n) - (g (φ n) - R n g) = _; ring
      have e1 : ⟪y, V (φ n)⟫ = ⟪y, m1.toLp _⟫ := by
        have h1 := hy' (m2.toLp _) ((hRd n).congr m2.coeFn_toLp.symm)
        have h2 : m1.toLp _ = V (φ n) - m2.toLp _ := MemLp.toLp_sub (field_memLp K w (φ n)) m2
        rw [h2, inner_sub_right, h1, sub_zero]
      show ‖⟪y, V (φ n)⟫‖ ≤ _
      rw [e1, Real.norm_eq_abs]
      refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      exact norm_toLp_le m1 ENNReal.toReal_nonneg (ENNReal.ofReal_toReal hfin).ge
  -- the countable family
  choose D hD hd using fun i : N11_1Rep.Tix => (Dtm.congr (key (N11_1Rep.tst i)) (field_memLp K w (N11_1Rep.tst i)).coeFn_toLp :
    Dtm P Φ fun g : HField => g (N11_1Rep.tst i))
  refine ⟨{g | ∀ i, g ∈ D i}, ae_all_iff.2 hD, fun g hg g' hg' h => ?_⟩
  have h1 : Φ g = Φ g' := funext fun i => Prod.ext (h i).1 (h i).2
  refine N25_2.fld_ext fun φ => ?_
  exact eq_tst N49_1Fin.Cu.isOpen_H subset_rfl (fun i _ => hd i g (hg i) g' (hg' i) h1) φ.tsupport_subset

end IGBlueprint.Lib.N51_1Fin.Krn
