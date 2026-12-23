import IGBlueprint.Lib.N27_1FinDsE
import IGBlueprint.Lib.N27_1FinDsF
import IGBlueprint.Lib.N27_1Q2
import IGBlueprint.Lib.N27_1Q15
import IGBlueprint.Lib.N27_1Q1
import IGBlueprint.Lib.N27_1Q10
import IGBlueprint.Lib.N27_3K13

/-!
# Node 27.1: the trials of the standard family of a disc

`open_disc`: for one fixed neighbourhood `O`, infinitely many of the chosen helpers of the standard family
make a trial inside `O`. The receiver's record is `F x`, the conditional law of the field with the receiver
given the record is `K`, and the conditional laws of the helpers given the field are `κ j`. `trials_top` gives
an infinite sum of chances under `K`, and `often_of_fibres` gives infinitely many trials.
`fixedDisc` is the statement `FixedDisc k`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal

namespace IGBlueprint.Lib.N27_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_2Fin (RayStd decR encR Fine measurable_decR measurable_encR decR_encR Std raysOf
  measurable_raysOf)
open IGBlueprint.Lib.N22_1Fin (rayCode Good good_absolute)
open IGBlueprint.Lib.N28_4Fin (cw)
open IGBlueprint.Lib.N27_1Q4 (rayKer)
open IGBlueprint.Lib.N27_1Q1 (Frz hist meas_hist history_eq good_addIndex)
open IGBlueprint.Lib.N21_2Fin (GivenL)

theorem hist_good {V : Window} {g : Ray} (h : ∀ n, g n ∈ Good) (q : ℝ) : ∀ n, hist V (q, g) n ∈ Good := fun n => by
  refine good_addIndex ?_ _
  rw [N27_1Q1.absT_eq (h n)]
  exact good_absolute (h n) q

theorem ray_congr {U : Window} {p : Seed} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {z : ℂ} {θ : ℝ}
    {h : Ω → Fld U} {γ γ' : Ω → Ray} (hU : U ≠ ⊤) (hs : RaySample (.proper U 0) p P z θ h γ) (he : γ =ᵐ[P] γ') :
    RaySample (.proper U 0) p P z θ h γ' := by
  obtain ⟨h1, h2, h3⟩ := hs
  have h4 := (ite_eq_right (show (Background.proper U 0).U ≠ ⊤ from hU) ▸ h3 : HasLawOn P _ _)
  refine ⟨h1, h2.congr he, ?_⟩
  have h5 : (fun x => (γ x, moveField (around U z) z (θ * p.σ) (h x))) =ᵐ[P]
      fun x => (γ' x, moveField (around U z) z (θ * p.σ) (h x)) := he.mono fun x hx => by simp only [hx]
  refine (ite_eq_right (show (Background.proper U 0).U ≠ ⊤ from hU)).symm ▸ ?_
  exact ⟨h4.1.congr h5, (Measure.map_congr h5).symm.trans h4.2⟩

/-- The properties of one helper from `z'` given the field `u`. -/
def Codes (k θ : ℝ) (hp : (Seed.flow k 0 0).good) (U : Window) (z' : ℂ) (κ : Kernel (Fld U) RayStd) (u : Fld U) :
    Prop :=
  (∀ᵐ c ∂κ u, Fine (around U z') (decR c)) ∧
    ∀ a b, (0 : ℂ) ∈ points (cw a) → IsConnected (points (cw a)) → insideCompactly (cw a) (cw b) →
      (∀ w ∈ closure (points (cw b)), w + z' ∈ points U) →
      (κ u).map (fun c => rayCode (Ray.stop (around U z') (cw a) (decR c))) =
        rayKer hp (cw a) (cw b) (moveField (cw b) z' (θ * chi k) u)

/-- Infinitely many of the chosen helpers make a trial inside `O`, if the receiver satisfies the conditions. -/
def Often (k θ : ℝ) (U : Window) (z : ℕ → ℂ) (q s : ℝ) (i : ℕ → ℕ) (d : Side) (O : Set ℂ) (x : Std U) : Prop :=
  Ray.live (around U (z 0)) (raysOf x 0) q → s < q →
    (Passage.ray U (z 0) (raysOf x 0) k θ).isolatedIn ((Passage.ray U (z 0) (raysOf x 0) k θ).I ∩ Iic q) s →
    Function.Injective (z ∘ i) → (∀ n, i n ≠ 0) →
    (Passage.ray U (z 0) (raysOf x 0) k θ).approaching s d (z ∘ i) →
    (Passage.ray U (z 0) (raysOf x 0) k θ).pos s ∈ O →
    ∃ᶠ n in atTop, (Passage.ray U (z 0) (raysOf x 0) k θ).trial
      (Passage.ray U (z (i n)) (raysOf x (i n)) k θ) k d q O

theorem open_disc {k : ℝ} (hk : flowing k) {U : Window} (hU : N27_3K1.Dom U 0) {P : Measure (Std U)} {z : ℕ → ℂ}
    {θ : ℝ} (hf : OrdinaryFamily (.proper U 0) k P z (fun _ => θ) Prod.fst raysOf) {q : ℝ} {s : Std U → ℝ}
    {i : Std U → ℕ → ℕ} {d : Side}
    (hRec : Recovers P (fun x => Ray.history (around U (z 0)) (raysOf x 0) q) fun x => (s x, i x)) {O : Set ℂ}
    (hO : IsOpen O) (hOU : closure O ⊆ points U) :
    ∀ᵐ x ∂P, Often k θ U z q (s x) (i x) d O x := by
  unfold Often
  have hp := N26_1Fin.flow_good k hk
  have hF0 : StandardBorelSpace (Fld U) := LQGMetric.standardBorelSpace_distOn U
  have hP1 : PolishSpace C(ℝ, ℝ) := LQGMetric.polishSpace_continuousMap _ _
  have hP2 : PolishSpace C(ℝ, ℂ) := LQGMetric.polishSpace_continuousMap _ _
  have hS0 : StandardBorelSpace RayStd := inferInstance
  have hN0 : Nonempty RayStd := ⟨encR default⟩
  have hN1 : Nonempty (Fld U) := ⟨0⟩
  obtain ⟨-, hfits, hPp, hlaw, hs, hind⟩ := hf
  have hl : P.map Prod.fst = gffLaw U 0 := hlaw.2.trans (ite_eq_right hU.2.2.1)
  have hV : around U (z 0) ≠ ⊤ := N27_1Q14.around_proper hU.2.2.1 _
  have hrg : ∀ j, ∀ᵐ x ∂P, N25_1Fin.Rg (.flow k 0 0) (around U (z j)) (raysOf x j) := fun j =>
    N43_1Fin.ae_rg_one hp hfits (hs j)
  have hn : ∀ j, ∀ᵐ x ∂P, Nice (around U (z j)) (raysOf x j) := fun j => by
    filter_upwards [N28_2Fin.ae_fine N22_1Fin.n22_1_of N23_1Fin.n23_1 hp
      (show (Seed.flow k 0 0).q < 4 from hk.2) hfits (hs j), hrg j] with x h1 h2
    exact ⟨h1, fun n => (h2.adm n).good⟩
  have hfrz : ∀ᵐ x ∂P, Frz (around U (z 0)) (raysOf x 0) := N27_1Q1.ae_frz hp hfits (hs 0)
  -- the codes of the rays
  let δ : Std U → ℕ → RayStd := fun x j => encR (raysOf x j)
  have hδ : Measurable δ := measurable_pi_iff.2 fun j =>
    measurable_encR.comp ((measurable_pi_apply j).comp measurable_raysOf)
  have hδj : ∀ j, Measurable fun x => δ x j := fun j => (measurable_pi_apply j).comp hδ
  have hδr : ∀ j, ∀ᵐ x ∂P, decR (δ x j) = raysOf x j := fun j => (hn j).mono fun x h => decR_encR h.good
  have hI : IndependentOver P Prod.fst δ := indep_code hind measurable_encR
  let κ : ℕ → Kernel (Fld U) RayStd := fun j => condDistrib (fun x => δ x (j + 1)) Prod.fst P
  have hκ : ∀ j, GivenL P Prod.fst (fun x => δ x (j + 1)) (κ j) := fun j =>
    N21_2Fin.givenL_of_map_eq measurable_fst.aemeasurable (hδj _).aemeasurable
      (compProd_map_condDistrib measurable_fst.aemeasurable (hδj _).aemeasurable).symm
  -- the record of the receiver
  let y : RayStd → RayStd := fun c => encR (hist (around U (z 0)) (q, decR c))
  have hy : Measurable y := measurable_encR.comp ((meas_hist _).comp (measurable_const.prodMk measurable_decR))
  let F : Std U → RayStd := fun x => y (δ x 0)
  have hF : Measurable F := hy.comp (hδj 0)
  let Gm : Std U → Fld U × RayStd := fun x => (x.1, δ x 0)
  have hG : Measurable Gm := measurable_fst.prodMk (hδj 0)
  let K : Kernel RayStd (Fld U × RayStd) := condDistrib Gm F P
  have hK : GivenL P F Gm K := N21_2Fin.givenL_of_map_eq hF.aemeasurable hG.aemeasurable
    (compProd_map_condDistrib hF.aemeasurable hG.aemeasurable).symm
  have hFh : ∀ᵐ x ∂P, F x = encR (Ray.history (around U (z 0)) (raysOf x 0) q) := by
    filter_upwards [hδr 0, hfrz] with x h1 h2
    show encR (hist _ (q, decR (δ x 0))) = _
    rw [h1, history_eq h2]
  have hdF : ∀ᵐ x ∂P, decR (F x) = Ray.history (around U (z 0)) (raysOf x 0) q := by
    filter_upwards [hFh, hfrz] with x h1 h2
    rw [h1, history_eq h2, decR_encR (hist_good h2.good q)]
  obtain ⟨hRm, f, hfm, hfe⟩ := hRec
  let i' : RayStd → ℕ → ℕ := fun v n => (f (decR v)).2 n - 1
  have hi' : Measurable i' := measurable_pi_iff.2 fun n =>
    (measurable_of_countable fun m : ℕ => m - 1).comp
      ((measurable_pi_apply n).comp (hfm.comp measurable_decR).snd)
  -- the field given the record
  let K₁ : Kernel Ray (Fld U) := (K.map Prod.fst).comap encR measurable_encR
  have hK₁ : IsMarkovKernel (K.map Prod.fst) := Kernel.IsMarkovKernel.map _ measurable_fst
  have hK₁F : ∀ᵐ x ∂P, K₁ (Ray.history (around U (z 0)) (raysOf x 0) q) = (K (F x)).map Prod.fst := by
    filter_upwards [hFh] with x h1
    show (K.map Prod.fst) (encR _) = _
    rw [← h1, Kernel.map_apply _ measurable_fst]
  have hKG : GivenL P (fun x => Ray.history (around U (z 0)) (raysOf x 0) q) Prod.fst K₁ := by
    refine ⟨hRm, measurable_fst.aemeasurable, fun w hw => ?_⟩
    have h1 := hK.test (fun p => w (decR p.1, p.2.1))
      (hw.comp ((measurable_decR.comp measurable_fst).prodMk measurable_snd.fst))
    refine (lintegral_congr_ae ?_).trans (h1.trans (lintegral_congr_ae ?_))
    · filter_upwards [hdF] with x h2
      show _ = w (decR (F x), x.1)
      rw [h2]
    · filter_upwards [hdF, hK₁F] with x h2 h3
      show ∫⁻ c, w (decR (F x), c.1) ∂K (F x) = _
      rw [h3, h2]
      exact (lintegral_map (hw.comp measurable_prodMk_left) measurable_fst).symm
  have hpost := N27_1Q14.posterior hk hU (hs 0) q hKG.given
  have hpl := N27_1Q15.ae_plane hk hU (hs 0)
  -- the trials as Borel sets
  let Q : ℕ → Measure (Ray × Ray) := fun j => P.map fun x => (decR (δ x 0), decR (δ x (j + 1)))
  have hQm : ∀ j, Measurable fun x => (decR (δ x 0), decR (δ x (j + 1))) := fun j =>
    (measurable_decR.comp (hδj 0)).prodMk (measurable_decR.comp (hδj _))
  have hQg : ∀ j, ∀ᵐ v ∂Q j, (∀ n, v.1 n ∈ Good) ∧ ∀ n, v.2 n ∈ Good := fun j => by
    have hgs : MeasurableSet {γ : Ray | ∀ n, γ n ∈ Good} := by
      rw [show {γ : Ray | ∀ n, γ n ∈ Good} = ⋂ n, (fun γ : Ray => γ n) ⁻¹' Good by ext; simp]
      exact MeasurableSet.iInter fun n => (measurable_pi_apply n) N22_1Fin.measurableSet_good
    refine (ae_map_iff (hQm j).aemeasurable ((measurable_fst hgs).inter (measurable_snd hgs))).2 ?_
    filter_upwards [hn 0, hn (j + 1), hδr 0, hδr (j + 1)] with x h1 h2 h3 h4
    rw [h3, h4]; exact ⟨h1.good, h2.good⟩
  have hQf : ∀ j, IsFiniteMeasure (Q j) := fun j => inferInstance
  choose B₀ hB₀ hB₀e using fun j => N27_1Q2.trial_pair (Q := Q j) (U := U) (z := z 0) (z' := z (j + 1)) k θ d q hO
    (hQg j)
  choose D₀ hD₀s hD₀m hD₀e using fun j => (hB₀ j).exists_measurable_subset_ae_eq
  let B : ℕ → Set (RayStd × RayStd) := fun j => Prod.map decR decR ⁻¹' D₀ j
  have hB : ∀ j, MeasurableSet (B j) := fun j => (measurable_decR.prodMap measurable_decR) (hD₀m j)
  -- the properties of the pair of the receiver and a helper
  let r : ℕ → RayStd → RayStd → Prop := fun j c₀ c => Nice (around U (z 0)) (decR c₀) ∧
    Nice (around U (z (j + 1))) (decR c) ∧ ((decR c₀, decR c) ∈ B₀ j → (c₀, c) ∈ B j)
  have hr : ∀ j, ∀ᵐ x ∂P, r j (δ x 0) (δ x (j + 1)) := fun j => by
    have h0 := ae_of_ae_map (hQm j).aemeasurable (hD₀e j)
    filter_upwards [hn 0, hn (j + 1), hδr 0, hδr (j + 1), h0] with x h1 h2 h3 h4 h5
    refine ⟨h3.symm ▸ h1, h4.symm ▸ h2, fun h6 => ?_⟩
    exact (iff_of_eq h5).2 h6
  have hpair : ∀ᵐ x ∂P, ∀ j, ∀ᵐ c ∂κ j x.1, r j (δ x 0) c := ae_all_iff.2 fun j =>
    ae_fibre' (F := Gm) hG (hδj (j + 1)) (pair_given measurable_fst hδ hI hκ j)
      (p := fun t => r j t.1.2 t.2) (hr j)
  have hcd : ∀ᵐ x ∂P, ∀ j, Codes k θ hp U (z (j + 1)) (κ j) x.1 := ae_all_iff.2 fun j =>
    ae_of_ae_map measurable_fst.aemeasurable (N27_1Q16.kernel_codes hk hp hU measurable_fst hl (hδj (j + 1))
      (ray_congr hU.2.2.1 (hs (j + 1)) ((hδr (j + 1)).mono fun x h => h.symm)) (hκ j))
  -- almost sure properties in the fibres of the record
  let p : RayStd × (Fld U × RayStd) → Prop := fun t => y t.2.2 = t.1 ∧
    decR (y t.2.2) = Ray.history (around U (z 0)) (decR t.2.2) q ∧
    N25_1Fin.Rg (.flow k 0 0) (around U (z 0)) (decR t.2.2) ∧ Nice (around U (z 0)) (decR t.2.2) ∧
    (∀ j, ∀ᵐ c ∂κ j t.2.1, r j t.2.2 c) ∧ ∀ j, Codes k θ hp U (z (j + 1)) (κ j) t.2.1
  have hfib : ∀ᵐ x ∂P, ∀ᵐ w ∂K (F x), p (F x, w) := by
    refine ae_fibre' hF hG hK (p := p) ?_
    filter_upwards [hδr 0, hdF, hrg 0, hn 0, hpair, hcd] with x h1 h2 h3 h4 h5 h6
    refine ⟨rfl, ?_, h1.symm ▸ h3, h1.symm ▸ h4, h5, h6⟩
    show decR (F x) = Ray.history _ (decR (δ x 0)) q
    rw [h1]; exact h2
  -- the event
  let gd : Std U → Prop := fun x => Ray.live (around U (z 0)) (raysOf x 0) q ∧ s x < q ∧
    (Passage.ray U (z 0) (raysOf x 0) k θ).isolatedIn ((Passage.ray U (z 0) (raysOf x 0) k θ).I ∩ Iic q) (s x) ∧
    Function.Injective (z ∘ i x) ∧ (∀ n, i x n ≠ 0) ∧
    (Passage.ray U (z 0) (raysOf x 0) k θ).approaching (s x) d (z ∘ i x) ∧
    (Passage.ray U (z 0) (raysOf x 0) k θ).pos (s x) ∈ O ∧ (f (decR (F x))).2 = i x
  have hii : ∀ x, gd x → ∀ n, i' (F x) n + 1 = i x n := fun x hx n => by
    show (f (decR (F x))).2 n - 1 + 1 = _
    rw [hx.2.2.2.2.2.2.2]
    have := hx.2.2.2.2.1 n
    omega
  have hinj : ∀ x, gd x → Function.Injective (i' (y (δ x 0))) := fun x hx a b hab => by
    have h1 : i x a = i x b := by rw [← hii x hx a, ← hii x hx b]; exact congrArg (· + 1) hab
    exact hx.2.2.2.1 (congrArg z h1)
  have hsum : ∀ᵐ x ∂P, gd x → ∀ᵐ w ∂K (y (δ x 0)),
      ∑' n, κ (i' (y (δ x 0)) n) w.1 {c | (w.2, c) ∈ B (i' (y (δ x 0)) n)} = ∞ := by
    filter_upwards [hpost, hpl, hrg 0, hn 0, hfib, hK₁F, hdF] with x h1 h2 h3 h4 h5 h6 h7 hgd
    have hii' := hii x hgd
    obtain ⟨hlive, hsq, hiso, -, -, happ, hpO, -⟩ := hgd
    obtain ⟨W, m, hW, hWz, hm, hlawW, hbank⟩ := h1 hlive
    obtain ⟨e, he, hclock⟩ := h2 q hlive
    have hR : Reads U (z 0) (raysOf x 0) e q := reads_of_clock h3 h4.fine hlive hclock
    have hbk : BankValue k (z 0) θ (Passage.ray U (z 0) (raysOf x 0) k θ) W m e q := hbank e he hclock
    let μ : Measure (Fld U) := (K (F x)).map Prod.fst
    have hμp : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
    have hμ : μ.map (restrictField W) = gffLaw W m := by
      rw [← hlawW, h6]
    have happ' : (Passage.ray U (z 0) (raysOf x 0) k θ).approaching (s x) d fun n => z (i' (F x) n + 1) := by
      have : (fun n => z (i' (F x) n + 1)) = z ∘ i x := funext fun n => congrArg z (hii' n)
      rw [this]; exact happ
    have hκ' : ∀ n, ∀ᵐ u ∂μ, Codes k θ hp U (z (i' (F x) n + 1)) (κ (i' (F x) n)) u := fun n =>
      N27_3Fin.ae_map_of_ae measurable_fst (h5.mono fun w hw => hw.2.2.2.2.2 _)
    have htop := trials_top hk hp hU.1.2 hU.2.2.1 hR he hsq hiso happ' hW hWz hm hbk hμ
      (κ := fun n => κ (i' (F x) n)) hκ' hO hOU hpO
    have htop' := ae_of_ae_map measurable_fst.aemeasurable htop
    filter_upwards [htop', h5] with w a1 a2
    obtain ⟨b1, b2, b3, b4, b5, -⟩ := a2
    have hRw : Reads U (z 0) (decR w.2) e q := by
      refine reads_of_history hV h3 b3 b4.fine ?_ hR
      rw [← b2, b1, h7]
    refine top_le_iff.1 (a1.symm.le.trans (ENNReal.tsum_le_tsum fun n => measure_mono_ae ?_))
    filter_upwards [b5 (i' (F x) n)] with c hc hmem
    exact hc.2.2 ((hB₀e _ (decR w.2, decR c) hc.1 hc.2.1).1 (hmem.2 _ hRw))
  have key := often_of_fibres measurable_fst hδ hI hκ hB hy hi' hK hinj hsum
  filter_upwards [key, hδr 0, ae_all_iff.2 hδr, ae_all_iff.2 hn, hdF, hfe] with x h1 h2 h3 h4 h5 h6 a1 a2 a3 a4 a5 a6 a7
  have hgd : gd x := ⟨a1, a2, a3, a4, a5, a6, a7, by rw [h5, h6]⟩
  refine (h1 hgd).mono fun n hmem => ?_
  have h7 := hD₀s _ hmem
  have h8 := (hB₀e (i' (F x) n) (decR (δ x 0), decR (δ x (i' (F x) n + 1))) (h2.symm ▸ h4 0) (by
    show Nice _ (decR (δ x (i' (F x) n + 1)))
    rw [h3]; exact h4 _)).2 h7
  rw [h2, h3, hii x hgd n] at h8
  exact h8

theorem trial_wider {a b : Passage} {k T : ℝ} {e : Side} {V V' : Set ℂ} (h : a.trial b k e T V) (hV : V ⊆ V') :
    a.trial b k e T V' := by
  obtain ⟨s, t, h1, h2, h3, h4⟩ := h
  exact ⟨s, t, h1, h2.trans hV, h3, h4⟩

/-- **The second clause of node 27.1 for the standard families of a disc.** -/
theorem fixedDisc {k : ℝ} (hk : flowing k) : FixedDisc k := by
  intro R hR P z θ hf q s i e V a hRec
  have hU := N27_3K13.dom_ball (q := 0) hR
  have h1 : ∀ᵐ x ∂P, ∀ m l : ℕ, closedBall (TopologicalSpace.denseSeq ℂ m) (1 / ((l : ℝ) + 1)) ⊆ points (ballWin 0 R) →
      Often k θ (ballWin 0 R) z q (s x) (i x) e (ball (TopologicalSpace.denseSeq ℂ m) (1 / ((l : ℝ) + 1))) x := by
    refine ae_all_iff.2 fun m => ae_all_iff.2 fun l => ?_
    by_cases h : closedBall (TopologicalSpace.denseSeq ℂ m) (1 / ((l : ℝ) + 1)) ⊆ points (ballWin 0 R)
    · exact (open_disc hk hU hf (d := e) hRec isOpen_ball (closure_ball_subset_closedBall.trans h)).mono
        fun x hx _ => hx
    · exact ae_of_all _ fun x h' => (h h').elim
  have hfine := N28_2Fin.ae_fine N22_1Fin.n22_1_of N23_1Fin.n23_1 (N26_1Fin.flow_good k hk)
    (show (Seed.flow k 0 0).q < 4 from hk.2) hf.2.1 (hf.2.2.2.2.1 0)
  filter_upwards [h1, hfine] with x h2 h3 a1 a2 a3 _ a5 a6 a7 O hO
  -- the visit is inside the disc
  have h4 : (a x 0).pos (s x) ∈ points (ballWin 0 R) := by
    have h5 : s x ∈ N25_6Fin.Alive (around (ballWin 0 R) (z 0)) (raysOf x 0) := N28_2Fin.low_alive a1 a2.le
    obtain ⟨n, hn⟩ := h5
    have h6 := h3.walks.inside n _ hn
    rw [← (h3.walks.read hn).2] at h6
    show (Passage.ray (ballWin 0 R) (z 0) (raysOf x 0) k θ).pos (s x) ∈ _
    have h7 : (Passage.ray (ballWin 0 R) (z 0) (raysOf x 0) k θ).pos (s x) = _ := h3.pos_eq ⟨n, hn⟩
    rw [h7]
    exact N25_1Fin.mem_around.1 h6
  obtain ⟨m, l, h5, h6⟩ := N27_1Q10.exists_disc
    (isOpen_interior.inter (ballWin 0 R).isOpen) ⟨mem_interior_iff_mem_nhds.2 hO, h4⟩
  refine (h2 m l (h6.trans inter_subset_right) a1 a2 a3 a5 a6 a7 h5).mono fun n hn => ?_
  exact trial_wider hn ((ball_subset_closedBall.trans h6).trans (inter_subset_left.trans interior_subset))

end IGBlueprint.Lib.N27_1Fin
