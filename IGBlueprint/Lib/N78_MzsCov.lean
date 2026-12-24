import IGBlueprint.Lib.N78_MzsBck
import IGBlueprint.Lib.N78_MzsPtw
import IGBlueprint.Lib.N78_MzsTxt

/-!
# Node 78.1, `cx_cond`: the covering `CoverStepT`

`piece_fits`: equal values of the record and the lines give `Fits`. `gapZero_of`: rays in the sets `LndG` have `GapZero`. `cover_logs`: the covering for one pair of logarithms
of the seeds. **`coverStepT_of : PointStep → CoverStepT`**: the sum over the countably many pairs of logarithms.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mzs
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N78_Mof (Hel)
open IGBlueprint.Lib.N78_Mxf (SameLens lensAtSeed pointAtSeed liftSeed)
open IGBlueprint.Lib.N78_Mxv
open IGBlueprint.Lib.N78_Mzf (Fits Sides both HeldLands)
open IGBlueprint.Lib.N78_Mzi (FSet)
open IGBlueprint.Lib.N78_Mzp (TrisL)

attribute [-instance] IGBlueprint.curveTopology

variable {p : PairParameters} {P : Measure DirectedPair} {e : Exp} {j : Bool} {sm sh : ℂ}

/-- **Equal values of the record and the lines give `Fits`** (`N78_Mxv.piece_witness`, without success). -/
theorem piece_fits {x x' : DirectedPair} {γ : Ray × Ray} {h : HField} (hs : e.side false ≠ e.side true)
    (hG : SeedM.Good (sj j x)) (hL : Logs e j (pr x j) sm sh)
    (hv : val e j sm sh x' γ = (rec j sm x, two p j (near e j (!j)) sm sh (pr x j) h)) : Fits p e j x h x' γ := by
  have ho := good_lifts hG
  obtain ⟨-, l1, l2⟩ := logs_lens hG hL
  obtain ⟨v1, v2⟩ := Prod.ext_iff.1 hv
  obtain ⟨q1, q2⟩ := Prod.ext_iff.1 v1
  obtain ⟨t1, v3⟩ := Prod.ext_iff.1 v2
  obtain ⟨t2, v4⟩ := Prod.ext_iff.1 v3
  obtain ⟨t3, -⟩ := Prod.ext_iff.1 v4
  have q1 : pr x' j = pr x j := q1
  have q2 : out sm (pr x' j, pr x' (!j)) = out sm (pr x j, pr x (!j)) := q2
  have t1 : trv sm (pr x' j, pr x' (!j)) = graphPath p.q (movingWord p j) h := t1
  rw [q1] at q2 t1
  have t3 : aux e x' γ j = _ := t3
  have t2 : aux e x' γ (!j) = _ := t2
  refine ⟨q1, ?_, ?_, ?_, ?_⟩
  · intro l hl hsc hd
    have hd' : l.dom ≠ (gapLens (heldLift (pr x j)) sm).dom := by
      rwa [show lensAtSeed (pr x j) (e.seed (!j)) = gapLens (heldLift (pr x j)) sm by unfold lensAtSeed; rw [l1]] at hd
    exact (out_read ho q2.symm hl hsc hd').symm
  · rw [show lensAtSeed (pr x j) (e.seed (!j)) = gapLens (heldLift (pr x j)) sm by unfold lensAtSeed; rw [l1]]
    exact t1
  · unfold lensAtSeed pointAtSeed
    rw [l1]; exact t2
  · unfold lensAtSeed pointAtSeed
    rw [l2, ← flag_other hs]; exact t3

/-- The rays of almost every trial are regular. -/
theorem reg_all (hp : p.good) (hP : OrderedResampling p P) {κ : Kernel DirectedPair (Ray × Ray)} [hκm : IsMarkovKernel κ]
    (hκ : ∀ᵐ x ∂P, κ x = (auxLaw p e x false).prod (auxLaw p e x true)) :
    ∀ᵐ z ∂(P ⊗ₘ κ), ∀ i, (∃ l, lensProp e z.1 i l) → rayOf z.2 i ∈ N78_Gpz.Reg p.q ∧ ∀ m, rayOf z.2 i m ∈ N22_1.PrefixRegular := by
  have s : E3.Setting p P e κ := ⟨hp, hP, inferInstance, hκ⟩
  refine ae_all_iff.2 fun i => ?_
  have h1 := N78_Gpz.ae_rays s i ((N78_Gpz.measurableSet_reg ⟨hp.1.1, hp.1.2⟩).inter RayW.measurableSet_regular) fun x hx =>
    show ∀ᵐ γ ∂sideRayLaw p (e.side i) i (chartSeed e x i), _ from (N78_Msm.side_reg hp (e.side i) i (E3.seed_height hx)).mono fun _ h => h
  exact h1.mono fun _ h => h

/-- **Rays in the sets `LndG` have `GapZero`.** -/
theorem gapZero_of (hp : p.good) (hs : e.side false ≠ e.side true) {z : DirectedPair × (Ray × Ray)}
    (hz : z ∈ TrisL e j sm sh (fun n => LndG (!n)) (fun n => LndG (!n)))
    (hr : ∀ i, (∃ l, lensProp e z.1 i l) → rayOf z.2 i ∈ N78_Gpz.Reg p.q ∧ ∀ m, rayOf z.2 i m ∈ N22_1.PrefixRegular) : GapZero e z.1 z.2 := by
  obtain ⟨⟨-, hl⟩, a1, a2⟩ := hz
  have key : ∀ i, GZ (chartSeed e z.1 i) (!near e j (!j)) (rayOf z.2 i) := fun i => by
    refine (gz_iff ⟨hp.1.1, hp.1.2⟩ _ (E3.seed_height (hl i)) (hr i (hl i)).1 (hr i (hl i)).2).2 ?_
    by_cases hi : i = j
    · rw [hi]; exact a2
    · rw [show i = !j by cases i <;> cases j <;> simp_all]; exact a1
  have hc : ∀ i : Bool, e.side i ≠ i ↔ (!near e j (!j)) = true := fun i => by
    unfold near
    cases i <;> cases j <;> cases h1 : e.side false <;> cases h2 : e.side true <;> simp_all
  intro i y hy
  obtain ⟨b1, b2⟩ := hy
  refine key i y ?_ b2
  by_cases h : e.side i ≠ i
  · rw [ite_eq_left h] at b1
    rw [ite_eq_left ((hc i).1 h)]; exact b1
  · rw [ite_eq_right h] at b1
    rw [ite_eq_right fun h' => h ((hc i).2 h')]; exact b1

attribute [local irreducible] N78_Mxv.val GapZero in
/-- **One measurable function on the values**: it is 1 on the values of almost all trials with the rays in the two sets, and where it is not 0 there is a trial in `G`. -/
theorem value_fun (hp : p.good) (hP : OrderedResampling p P) (hs : e.side false ≠ e.side true) (S : Source p P e) {κ : Kernel DirectedPair (Ray × Ray)}
    [hκm : IsMarkovKernel κ] (hκ : ∀ᵐ x ∂P, κ x = (auxLaw p e x false).prod (auxLaw p e x true))
    {G : Set (DirectedPair × (Ray × Ray))} (hG : ∀ᵐ ω ∂S.μ, (S.X ω, S.Γ ω) ∈ G) {T : Set (DirectedPair × (Ray × Ray))}
    (hT : T ⊆ TrisL e j sm sh (fun n => LndG (!n)) (fun n => LndG (!n))) (hTn0 : NullMeasurableSet T (P ⊗ₘ κ))
    (mV : AEMeasurable (fun z : DirectedPair × (Ray × Ray) => val e j sm sh z.1 z.2) ((P ⊗ₘ κ).restrict T)) :
    ∃ Φ : (Curve × (ℕ → Curve)) × Four → ℝ≥0∞, Measurable Φ ∧
      (∀ w, Φ w ≤ ⨆ (ω : S.Ω) (_ : ω ∈ {ω | (S.X ω, S.Γ ω) ∈ G ∧ GapZero e (S.X ω) (S.Γ ω)} ∧ val e j sm sh (S.X ω) (S.Γ ω) = w), 1) ∧
      ∫⁻ z in T, 1 - Φ (val e j sm sh z.1 z.2) ∂(P ⊗ₘ κ) = 0 := by
  have := hP.1
  have := N56_3Fin.borel_curve
  have hν : S.μ.map (fun ω => (S.X ω, S.Γ ω)) = P ⊗ₘ κ := E3.source_law S hκ
  have hXΓ : AEMeasurable (fun ω => (S.X ω, S.Γ ω)) S.μ := S.hX.prodMk S.hΓ
  have hr := reg_all (e := e) hp hP hκ
  rw [← hν] at mV hTn0 hr ⊢
  have hAn : NullMeasurableSet ((fun ω => (S.X ω, S.Γ ω)) ⁻¹' T) S.μ := N78_Muf.null_pull hXΓ hTn0
  have mv := aem_pull (g := fun z : DirectedPair × (Ray × Ray) => val e j sm sh z.1 z.2) hXΓ hTn0 mV
  have hin : ∀ᵐ ω ∂S.μ.restrict ((fun ω => (S.X ω, S.Γ ω)) ⁻¹' T), ω ∈ {ω | (S.X ω, S.Γ ω) ∈ G ∧ GapZero e (S.X ω) (S.Γ ω)} := by
    filter_upwards [ae_restrict_of_ae hG, ae_restrict_mem₀ hAn, ae_restrict_of_ae (ae_of_ae_map hXΓ hr)] with ω a1 a2 a3
    exact ⟨a1, gapZero_of hp hs (hT a2) a3⟩
  obtain ⟨Φ, hΦ, hle, hint⟩ := fibre_sup mv (f := fun _ => 1) aemeasurable_const hin
  refine ⟨Φ, hΦ, hle, ?_⟩
  have hΦ1 : ∀ w, Φ w ≤ 1 := fun w => (hle w).trans (iSup₂_le fun _ _ => le_rfl)
  have hΨ : Measurable fun w => 1 - Φ w := measurable_const.sub hΦ
  rw [← N78_Muf.lintegral_pull (f := fun ω => (S.X ω, S.Γ ω)) (g := fun z => 1 - Φ (val e j sm sh z.1 z.2)) hXΓ hTn0 (hΨ.comp_aemeasurable mV)]
  have hf : ∫⁻ ω in (fun ω => (S.X ω, S.Γ ω)) ⁻¹' T, (1 : ℝ≥0∞) ∂S.μ ≠ ⊤ := by
    rw [lintegral_one]; exact measure_ne_top _ _
  have h3 := lintegral_sub' (f := fun _ => 1) (hΦ.comp_aemeasurable mv) (hint.symm.trans_ne hf) (ae_of_all _ fun ω => hΦ1 _)
  refine h3.trans ?_
  refine tsub_eq_zero_of_le ?_
  exact hint.le

/-- **The covering for one pair of logarithms.** -/
theorem cover_logs (hPt : PointStep) (hp : p.good) (hP : OrderedResampling p P) (hs : e.side false ≠ e.side true) (hz : ∀ i, e.seed i ≠ 0) (S : Source p P e)
    {G : Set (DirectedPair × (Ray × Ray))} (hG : ∀ᵐ ω ∂S.μ, (S.X ω, S.Γ ω) ∈ G) (h1 : Complex.exp sm = e.seed (!j)) (h2 : Complex.exp sh = e.seed j) :
    ∀ᵐ x ∂P.restrict {x | Same (pr x j) sm sh}, ∀ᵐ h ∂(movingWord p j).field p.q, h ∈ FSet bothF p j (near e j (!j)) sm sh (pr x j) →
      ∃ (x' : DirectedPair) (γ : Ray × Ray), (x', γ) ∈ G ∧ Fits p e j x h x' γ ∧ GapZero e x' γ := by
  have := hP.1
  obtain ⟨κ, hκm, hκ⟩ := E3.kernel_of_source N78_TrlFin.halfRayConv hp S
  have hL : ∀ n, MeasurableSet (LndG (!n)) := fun n => lndG_meas (!n)
  have hTn := (hPt bothF (fun n => LndG (!n)) (fun n => LndG (!n)) hL hL back_both p P hp hP e κ hκm hκ j sm sh hs hz h1 h2).1
  have mV : AEMeasurable (fun z : DirectedPair × (Ray × Ray) => val e j sm sh z.1 z.2)
      ((P ⊗ₘ κ).restrict (TrisL e j sm sh (fun n => LndG (!n)) (fun n => LndG (!n)))) :=
    (piece_law (j := j) hp hP hκ hs hz h1 h2).1.mono_measure (Measure.restrict_mono (fun z hz => hz.1) le_rfl)
  obtain ⟨Φ, hΦ, hle, h0⟩ := value_fun hp hP hs S hκ hG Subset.rfl hTn mV
  have hN := null_pairs hPt (L₁ := fun n => LndG (!n)) (L₂ := fun n => LndG (!n)) hL hL back_both hp hP hκ hs hz h1 h2
    (Ψ := fun w => 1 - Φ w) (measurable_const.sub hΦ) h0
  filter_upwards [hN, ae_restrict_mem₀ (null_same hP j sm sh), ae_restrict_of_ae (ae_of_ae_map (measurable_sj j).aemeasurable (good_sj hP j))] with x a1 a2 a3
  filter_upwards [a1] with h b1 hh
  have b2 : (1 : ℝ≥0∞) ≤ Φ (rec j sm x, two p j (near e j (!j)) sm sh (pr x j) h) := tsub_eq_zero_iff_le.1 (b1 hh)
  by_contra hno
  have b3 : Φ (rec j sm x, two p j (near e j (!j)) sm sh (pr x j) h) ≤ 0 := (hle _).trans (iSup₂_le fun ω hω =>
    absurd ⟨S.X ω, S.Γ ω, hω.1.1, piece_fits hs a3 ⟨h1, h2, a2⟩ hω.2, hω.1.2⟩ hno)
  exact absurd (b2.trans b3) (by simp)

/-- The boundary line of almost every field is simple. -/
theorem ae_simple (hp : p.good) (j : Bool) : ∀ᵐ h ∂(movingWord p j).field p.q, (graphPath p.q (movingWord p j) h).Simple :=
  (N78_Mom.ae_chordX ⟨hp.1.1, hp.1.2⟩ (N78_Mpk.moving_legal hp j)).mono fun _ h => h.1

/-- **The covering**, from the law of the fields pair by pair. -/
theorem coverStepT_of (hPt : PointStep) : CoverStepT := by
  intro p P hp hP u _ δ _ _ _ e hs S j G hG
  have := hP.1
  by_cases hz : ∀ i, e.seed i ≠ 0
  swap
  · refine ae_of_all _ fun x hx => ?_
    obtain ⟨⟨s, a, -⟩, ⟨s', b, -⟩, -⟩ := hx
    refine absurd (fun i => ?_) hz
    by_cases hi : i = j
    · rw [hi, ← b]; exact Complex.exp_ne_zero _
    · rw [show i = !j by cases i <;> cases j <;> simp_all, ← a]; exact Complex.exp_ne_zero _
  have c1 := countable_logs (e.seed (!j))
  have c2 := countable_logs (e.seed j)
  have key : ∀ᵐ x ∂P, ∀ k : {s : ℂ // Complex.exp s = e.seed (!j)} × {s : ℂ // Complex.exp s = e.seed j}, Same (pr x j) k.1.1 k.2.1 →
      ∀ᵐ h ∂(movingWord p j).field p.q, h ∈ FSet bothF p j (near e j (!j)) k.1.1 k.2.1 (pr x j) →
        ∃ (x' : DirectedPair) (γ : Ray × Ray), (x', γ) ∈ G ∧ Fits p e j x h x' γ ∧ GapZero e x' γ :=
    ae_all_iff.2 fun k => (ae_restrict_iff'₀ (null_same hP j k.1.1 k.2.1)).1 (cover_logs hPt hp hP hs hz S hG k.1.2 k.2.2)
  filter_upwards [key, ae_of_ae_map (measurable_sj j).aemeasurable (good_sj hP j)] with x a1 a2 hx
  obtain ⟨hm, hh, hd⟩ := hx
  have e1 : Complex.exp (liftSeed (heldLift (pr x j)) (e.seed (!j))) = e.seed (!j) ∧ ∃ l, gapLensProp (heldLift (pr x j)) (liftSeed (heldLift (pr x j)) (e.seed (!j))) l :=
    Classical.epsilon_spec hm
  have e2 : Complex.exp (liftSeed (heldLift (pr x j)) (e.seed j)) = e.seed j ∧ ∃ l, gapLensProp (heldLift (pr x j)) (liftSeed (heldLift (pr x j)) (e.seed j)) l :=
    Classical.epsilon_spec hh
  have hS : Same (pr x j) (liftSeed (heldLift (pr x j)) (e.seed (!j))) (liftSeed (heldLift (pr x j)) (e.seed j)) := (same_iff (good_lifts a2)).2 ⟨e1.2, e2.2, hd⟩
  filter_upwards [a1 (⟨_, e1.1⟩, ⟨_, e2.1⟩) hS, ae_simple hp j] with h b1 b2 hb hsd
  refine b1 ⟨hsd, ⟨b2, hb.1⟩, ?_⟩
  have hl := hb.2
  unfold HeldLands at hl
  rw [flag_other hs]
  exact hl

end IGBlueprint.Lib.N78_Mzs
