import IGBlueprint.Lib.N72_0FinLoc
import IGBlueprint.Lib.N72_0FinTwe
import IGBlueprint.Lib.N27_1Q6Tip
import IGBlueprint.Lib.N29_8PropLaw
import IGBlueprint.Lib.N27_5FinLRImg
import IGBlueprint.Lib.N28_2FinFine
import IGBlueprint.Lib.N23_1Fin

/-!
# Node 72.0: the local ray under a chart

`mov_fixed`: `f` is a chart of `U` onto `V` which fixes the source. For almost every field `φ` on `U` the ray read from the image field near the
source is, near the source, the image of the ray read from `φ`, with the logarithms: `v ↦ v + ℓ (exp v)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_0Fin.Loc

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin
open IGBlueprint.Lib.N24_3Fin (Ch Ctx Setup Emb imgE imgRay clk back fldI meanI clk_strict clk_le clk_bot clk_back back_mono back_clk back_le emb_of adm_ray exit_img imgM imgM_eq)
open IGBlueprint.Lib.N72_0Fin.Cov
open IGBlueprint.Lib.N24_3Fin (push_ex)
open IGBlueprint.Lib.N27_3K8 (Ob h21 h22)

/-- Near the source the line of `e'` lies on the moved line of `e`. -/
def Moved (ℓ : ℂ → ℂ) (e e' : PlaneRay) (T T' : ℝ) : Prop :=
  ∃ t₀ ≤ T', ∀ t ≤ t₀, ∃ s ≤ T, e'.tipLog t = e.tipLog s + ℓ (Complex.exp (e.tipLog s))

variable {U V : Window} {f g : ℂ → ℂ} {a : ℂ → ℝ} {C O : Set ℂ} {h : ℝ} {C' O' : Set ℂ} {h' : ℝ} {B B₁ B₂ : Window} {ℓ : ℂ → ℂ}

theorem moved_det (X : Ctx U V f g a C O h C' O' h' B) {p : Seed} {e : PlaneRay} (hA : Adm p B e) (tw : Twist (points U) f a ℓ)
    (hne : ∀ s ≤ e.exitTime B, e.η s ≠ 0) (h1 : (0 : ℂ) ∈ points B₁) (h1B : points B₁ ⊆ points B) (h2 : (0 : ℂ) ∈ points B₂)
    (h2B : points B₂ ⊆ f '' points B) :
    Moved ℓ (e.exitRay B₁) ((imgE f a h B e).exitRay B₂) ((e.exitRay B₁).exitTime B₁) (((imgE f a h B e).exitRay B₂).exitTime B₂) := by
  have m := emb_of X hA
  have hA' := adm_ray X hA
  have h2B' : points B₂ ⊆ points (win (f '' points B)) := by rw [X.pts]; exact h2B
  rw [hA.exitTime_restrict h1 h1B, hA'.exitTime_restrict h2 h2B']
  have hT := hA.le_exit h1 h1B
  set T := e.exitTime B with hTd
  set T₁ := e.exitTime B₁ with hT₁
  refine ⟨min ((imgE f a h B e).exitTime B₂) (clk f e T₁), min_le_left _ _, fun t ht => ?_⟩
  have ht2 := ht.trans (min_le_left _ _)
  have ht1 := ht.trans (min_le_right _ _)
  have hb : back f e T t ≤ T₁ := (back_mono X.S m ht1).trans_eq (back_clk X.S m hT)
  have hc : clk f e (back f e T t) = t := by rw [clk_back X.S m, min_eq_left (ht1.trans (clk_le X.S m hT))]
  have hbT := hb.trans hT
  refine ⟨back f e T t, hb, ?_⟩
  have e1 : ((imgE f a h B e).exitRay B₂).tipLog t = (imgE f a h B e).tipLog t := N29_1.tipLog_absolute ht2
  have e2 : (e.exitRay B₁).tipLog (back f e T t) = e.tipLog (back f e T t) := N29_1.tipLog_absolute hb
  have h0 := hne _ hbT
  have e3 := N27_1Q6.tipLog_image X hA tw.diff tw.exp tw.zero hbT h0
  rw [hc] at e3
  rw [e1, e2, e3, N29_1.exp_tipLog ((hA.geometricTo_le le_rfl).2.2.2 _ hbT).2.1 h0]

/-- The law of the maximal ray is a sample of angle `θ`. -/
theorem max_sample {p : Seed} (hp : p.good) {m : ℂ → ℝ} (hU : properData U m) (θ : ℝ) :
    let M := maximal p U fun w => m w + θ * p.σ
    IsProbabilityMeasure M ∧ HasLawOn M (fun x => shift x.2 (-(θ * p.σ))) (gffLaw U m) ∧
      RaySample (.proper U m) p M 0 θ (fun x => shift x.2 (-(θ * p.σ))) Prod.fst := by
  intro M
  have hU' := N29_8Prop.properData_add hU (θ * p.σ)
  have hE := exitLaws_of h22 hp hU'
  have hprob : IsProbabilityMeasure M := hE.max.1
  have hsh : Measurable fun h : Fld U => shift h (-(θ * p.σ)) := N25_2.measurable_add_fld _
  have hsnd : M.map Prod.snd = gffLaw U fun w => m w + θ * p.σ := by
    have b1 := (hE.max.2.2 0).2
    have b2 := gff_map_eq hU' (hE.pres _ (hE.ex.1 0).1).1
    rw [← b1, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable (hE.max.2.2 0).1] at b2
    exact b2
  refine ⟨hprob, ⟨(hsh.comp measurable_snd).aemeasurable, ?_⟩, hU.2.2.1, measurable_fst.aemeasurable, ?_⟩
  · have e1 : (fun x : MaxPair U => shift x.2 (-(θ * p.σ))) = (fun h : Fld U => shift h (-(θ * p.σ))) ∘ Prod.snd := rfl
    rw [e1, ← Measure.map_map hsh measurable_snd, hsnd,
      N29_8Prop.gffLaw_shift hU.1 (N25_2.continuousOn_of_harmonic hU'.2.2.2.2)]
    congr 1; funext w; ring
  · refine (ite_eq_right (show (Background.proper U m).U ≠ ⊤ from hU.2.2.2.1)).mpr ?_
    have key : ∀ W : Window, W = U → HasLawOn M (fun x => (x.1, (moveField W 0 (θ * p.σ) (shift x.2 (-(θ * p.σ))) : Fld W)))
        (maximal p W fun w => m (w + 0) + θ * p.σ) := by
      rintro W rfl
      have e2 : (fun x : MaxPair W => (x.1, (moveField W 0 (θ * p.σ) (shift x.2 (-(θ * p.σ))) : Fld W))) = id := by
        funext x
        refine Prod.ext rfl ?_
        show moveField W 0 (θ * p.σ) (shift x.2 (-(θ * p.σ))) = x.2
        have h3 : ∀ w ∈ points W, w + 0 ∈ points W := fun w hw => by rwa [add_zero]
        rw [N29_8Prop.moveField_shift h3, add_neg_cancel]
        refine N25_2.fld_ext fun φ => ?_
        rw [N28_2Fin.moveField_apply h3, zero_mul, add_zero]
        congr 1
        refine TestFunction.ext fun w => ?_
        show φ (w - 0) = φ w
        rw [sub_zero]
      rw [e2]
      simp only [add_zero]
      exact ⟨aemeasurable_id, Measure.map_id⟩
    exact key _ (N25_6Fin.around_zero U)

/-- `c` reads the ray of angle `θ`, stopped at the exit of `V`, from the field in `O`, for every background. -/
def Reads (p : Seed) (θ : ℝ) (V O : Window) (c : Fld O → RayPath) : Prop :=
  Measurable c ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {b : Background},
    b.fits p → ∀ {h : Ω → Fld b.U} {γ : Ω → Ray}, HasLawOn P h b.law → RaySample b p P 0 θ h γ → Ob b 0 V O →
      ∀ᵐ x ∂P, rayCode (Ray.stop (around b.U 0) V (γ x)) = c (restrictField O (h x))

theorem exists_reads {p : Seed} (hp : p.good) (hq : flowing p.q) (θ : ℝ) {V O : Window} (hO : Ob (.proper dWin 0) 0 V O) :
    ∃ c, Reads p θ V O c := exists_loc hp hq θ hO

theorem stop_ne {p : Seed} {γ : Ray} (hr : Rg p U γ) (hf : N28_2Fin.Fine U γ) (h0 : (0 : ℂ) ∈ points B) (hB : insideCompactly B U) :
    ∀ s ≤ (Ray.stop U B γ).exitTime B, (Ray.stop U B γ).η s ≠ 0 := by
  intro s hs
  obtain ⟨n, -, hn, e1, e2⟩ := hr.level h0 hB 0
  rw [e2] at hs
  rw [e1]
  show (γ n).η (min ((γ n).exitTime B) s) ≠ 0
  rw [min_eq_right hs]
  exact ((hf.ord n).2.2 s (hs.trans ((hr.adm n).le_exit h0 hn))).1

theorem fldI_shift (c : Ch (points U) (points V) f g a) {κ : ℂ → ℝ} (hκ : Harmonic (points V) κ) (φ : Fld U) (d : ℝ) :
    fldI V g κ 1 (shift φ d) = shift (fldI V g κ 1 φ) d := by
  refine N25_2.fld_ext fun φ' => ?_
  obtain ⟨ψ, hψ, -⟩ := push_ex c φ'
  rw [N25_2Pin.shift_apply, fldI_ap1 c hκ _ hψ, fldI_ap1 c hκ _ hψ, N25_2Pin.shift_apply]
  have h1 := hψ.integral (u := fun _ => 1) c.gd c.gbij.injOn c.gbij.mapsTo
  have h2 : mass ψ = mass φ' := by
    unfold mass
    simpa using h1
  rw [h2]; ring

theorem stdAe_max {p : Seed} {J : Measure (MaxPair U)} (hJ : ∀ᵐ x ∂J, Rg p U x.1) : StdAe J := by
  have : StandardBorelSpace (Fld U) := LQGMetric.standardBorelSpace_distOn U
  refine ⟨(ℕ → RayPath) × Fld U, inferInstance, inferInstance, fun x => (fun n => rayCode (x.1 n), x.2),
    fun s => (fun n => rayDecode (s.1 n), s.2), ?_, ?_, ?_⟩
  · exact (measurable_pi_iff.2 fun n => measurable_rayCode.comp ((measurable_pi_apply n).comp measurable_fst)).prodMk measurable_snd
  · exact (measurable_pi_iff.2 fun n => measurable_rayDecode.comp ((measurable_pi_apply n).comp measurable_fst)).prodMk measurable_snd
  · filter_upwards [hJ] with x hx
    exact Prod.ext (funext fun n => rayDecode_rayCode (hx.adm n).good) rfl

/-- **The ray of the image field is the image of the ray.** -/
theorem mov_fixed {p : Seed} (hp : p.good) (hq : flowing p.q) (θ : ℝ) (c : Ch (points U) (points V) f g a) {m₀ : ℂ → ℝ}
    (hU : properData U m₀) (tw : Twist (points U) f a ℓ) {O₁ O₂ : Window} (h1 : Ob (.proper U m₀) 0 B₁ O₁)
    (h2 : Ob (.proper V (meanI g (cor p a ℓ g) 1 m₀)) 0 B₂ O₂) {c₁ : Fld O₁ → RayPath} {c₂ : Fld O₂ → RayPath}
    (hc₁ : Reads p θ B₁ O₁ c₁) (hc₂ : Reads p θ B₂ O₂ c₂) :
    ∀ᵐ φ ∂gffLaw U m₀, Moved ℓ (rayDecode (c₁ (restrictField O₁ φ))) (rayDecode (c₂ (restrictField O₂ (fldI V g (cor p a ℓ g) 1 φ))))
      ((rayDecode (c₁ (restrictField O₁ φ))).exitTime B₁)
      ((rayDecode (c₂ (restrictField O₂ (fldI V g (cor p a ℓ g) 1 φ)))).exitTime B₂) := by
  set κ := cor p a ℓ g with hκd
  set d := θ * p.σ with hd
  have hE := exitLaws_of h22 hp (N29_8Prop.properData_add hU d)
  -- a window which contains both small windows
  have b1U : insideCompactly B₁ U := ⟨h1.inO.1, h1.inO.2.trans (by rw [N25_6Fin.around_zero]; exact subset_closure.trans h1.inU.2)⟩
  have b2V : insideCompactly B₂ V := ⟨h2.inO.1, h2.inO.2.trans (by rw [N25_6Fin.around_zero]; exact subset_closure.trans h2.inU.2)⟩
  have hK2 : IsCompact (g '' closure (points B₂)) := b2V.1.image_of_continuousOn (c.gd.continuousOn.mono b2V.2)
  have hK2U : g '' closure (points B₂) ⊆ points U := by rintro _ ⟨w, hw, rfl⟩; exact c.gmem (b2V.2 hw)
  obtain ⟨n, hn⟩ : ∃ n, closure (points B₁) ∪ g '' closure (points B₂) ⊆ points (exhauster U n) := by
    have hcov : closure (points B₁) ∪ g '' closure (points B₂) ⊆ ⋃ k, points (exhauster U k) := by
      rw [hE.ex.2]; exact union_subset b1U.2 hK2U
    exact (b1U.1.union hK2).elim_directed_cover (fun k => points (exhauster U k)) (fun k => (exhauster U k).isOpen) hcov
      (directed_of_isDirected_le (exhausts_mono hE.ex))
  set B := exhauster U n with hBd
  have hB : exitWindow B U := (hE.ex.1 n).1
  have hB1 : points B₁ ⊆ points B := fun z hz => hn (Or.inl (subset_closure hz))
  have hB2 : points B₂ ⊆ f '' points B := fun w hw => ⟨g w, hn (Or.inr ⟨w, subset_closure hw, rfl⟩), c.fg (b2V.2 (subset_closure hw))⟩
  have hB2c : closure (points B₂) ⊆ f '' points B := fun w hw => ⟨g w, hn (Or.inr ⟨w, hw, rfl⟩), c.fg (b2V.2 hw)⟩
  obtain ⟨C, O, h, C', O', h', S, hC, hC', h0C⟩ := exists_src c hB.2.2.1 hB.2.2.2
  have X : Ctx U V f g a C O h C' O' h' B := ⟨S, hB, hC, hC'⟩
  have R : Src (points U) (points V) f g a C O h C' O' h' ℓ := ⟨S, tw, h0C⟩
  have hκ := R.cor_harmonic p
  have hV := img_data1 c hκ hU
  have hE' := exitLaws_of h22 hp (N29_8Prop.properData_add hV d)
  have hB' := N24_3Fin.img_exit c hB
  -- the sample in the image
  obtain ⟨q1, q2, q3⟩ := max_sample hp hV θ
  obtain ⟨p1, p2, p3⟩ := max_sample hp hU θ
  have hV0 : around V 0 = V := N25_6Fin.around_zero V
  have hU0 : around U 0 = U := N25_6Fin.around_zero U
  set W : Window := win (f '' points B) with hW
  have hB2W : points B₂ ⊆ points W := by rw [hW, X.pts]; exact hB2
  have fV := N29_8Prop.properFits (p := p) hV
  have fU := N29_8Prop.properFits (p := p) hU
  have hsh : ∀ A : Window, Measurable fun h : Fld A => shift h (-d) := fun A => N25_2.measurable_add_fld _
  have mR₂ : Measurable fun h : Fld V => c₂ (restrictField O₂ (shift h (-d))) :=
    hc₂.1.comp ((N25_2.measurable_restrictField h2.le).comp (hsh V))
  have mC : Measurable fun e : PlaneRay => rayCode (cutRay B₂ e) := measurable_rayCode.comp (measurable_cutRay B₂)
  have d3 : ∀ᵐ q ∂exitJoint p (fun w => meanI g κ 1 m₀ w + d) W V, rayCode (cutRay B₂ q.1) = c₂ (restrictField O₂ (shift q.2 (-d))) := by
    have a1 := hc₂.2 fV ⟨q2.1, q2.2.trans (ite_eq_right hV.2.2.2.1).symm⟩ q3 h2
    have a2 := N27_1Q10.ae_rg1 hp fV q3
    have a3 := law_stop hE' (P := maximal p V fun w => meanI g κ 1 m₀ w + d) (γ := Prod.fst) (X := Prod.snd) ⟨aemeasurable_id, Measure.map_id⟩ hB'
    rw [← a3.2]
    refine (ae_map_iff a3.1 (measurableSet_eq_fun (mC.comp measurable_fst) (mR₂.comp measurable_snd))).2 ?_
    filter_upwards [a1, a2] with y y1 y2
    have y1' : rayCode (Ray.stop (around V 0) B₂ y.1) = _ := y1
    have y2' : Rg p (around V 0) y.1 := y2
    rw [hV0] at y1' y2'
    show rayCode (cutRay B₂ (Ray.stop V W y.1)) = c₂ (restrictField O₂ (shift y.2 (-d)))
    rw [cutRay_eq (y2'.adm_stop hB'.1 hB'.2.2).good, y2'.stop_stop h2.zero hB'.2.2 hB2W]
    exact y1'
  have e1 : (fun w => meanI g κ 1 m₀ w + d) = meanI g κ 1 fun w => m₀ w + d := by
    funext w; show m₀ (g w) - 1 * κ w + d = m₀ (g w) + d - 1 * κ w; ring
  have hUd := N29_8Prop.properData_add hU d
  rw [e1, law_img1 X tw h0C (N27_5FinLR.oneExit hp) hUd] at d3
  have d4 := ae_of_ae_map (push_meas1 X hκ).aemeasurable d3
  have b3 := law_stop hE (P := maximal p U fun w => m₀ w + d) (γ := Prod.fst) (X := Prod.snd) ⟨aemeasurable_id, Measure.map_id⟩ hB
  rw [← b3.2] at d4
  have d5 := ae_of_ae_map b3.1 d4
  have a1 := hc₁.2 fU ⟨p2.1, p2.2.trans (ite_eq_right hU.2.2.2.1).symm⟩ p3 h1
  have a2 := N27_1Q10.ae_rg1 hp fU p3
  have a4 := N28_2Fin.ae_fine N22_1Fin.n22_1_of N23_1Fin.n23_1 hp hq.2 fU p3
  have hsb : StandardBorelSpace (Fld U) := LQGMetric.standardBorelSpace_distOn U
  have a5 : ∀ᵐ y ∂maximal p U fun w => m₀ w + d, Rg p U y.1 := by
    filter_upwards [a2] with y y2
    have y2' : Rg p (around U 0) y.1 := y2
    rwa [hU0] at y2'
  rw [← p2.2]
  refine N27_3Fin.ae_map_std' (stdAe_max a5) p2.1 ⟨Fld U, inferInstance, hsb, id, id, measurable_id, measurable_id, ae_of_all _ fun _ => rfl⟩ ?_
  filter_upwards [d5, a1, a5, a4] with y y1 y2 y3 y4
  have y2' : rayCode (Ray.stop (around U 0) B₁ y.1) = c₁ (restrictField O₁ (shift y.2 (-d))) := y2
  have y4' : N28_2Fin.Fine (around U 0) y.1 := y4
  rw [hU0] at y2' y4'
  have hA : Adm p B (Ray.stop U B y.1) := y3.adm_stop hB.1 hB.2.2
  set e := Ray.stop U B y.1 with he
  have hAi := adm_ray X hA
  have k1 : rayDecode (c₁ (restrictField O₁ (shift y.2 (-d)))) = e.exitRay B₁ := by
    rw [← y2', rayDecode_rayCode (y3.adm_stop h1.zero b1U).good, y3.stop_stop h1.zero hB.2.2 hB1]
  have k2 : rayDecode (c₂ (restrictField O₂ (fldI V g κ 1 (shift y.2 (-d))))) = (imgE f a h B e).exitRay B₂ := by
    rw [fldI_shift c hκ]
    have y1' : rayCode (cutRay B₂ (imgM X e)) = c₂ (restrictField O₂ (shift (fldI V g κ 1 y.2) (-d))) := y1
    rw [← y1', imgM_eq X hA, cutRay_eq hAi.good, rayDecode_rayCode (hAi.restrict h2.zero (by rw [X.pts]; exact hB2)).good]
  show Moved ℓ (rayDecode (c₁ (restrictField O₁ (shift y.2 (-d))))) (rayDecode (c₂ (restrictField O₂ (fldI V g κ 1 (shift y.2 (-d)))))) _ _
  rw [k1, k2]
  exact moved_det X hA tw (stop_ne y3 y4' hB.1 hB.2.2) h1.zero hB1 h2.zero hB2

end IGBlueprint.Lib.N72_0Fin.Loc
