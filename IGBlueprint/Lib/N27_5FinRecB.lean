import IGBlueprint.Lib.N27_5FinRec
import IGBlueprint.Lib.N43_1FinExt

/-!
# Node 27.5: new stretches of sampled rays and of stopped rays

`ae_codesK`: almost surely in the field, almost every curve of the kernel `cl` stays in its window and has all
its new stretches represented (`HitsK`) by any dense list of seeds and any basis of windows. `RecvK`,
`ae_exitK`: the same for the stopped ray of an exit law.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N27_5Fin

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin
open IGBlueprint.Lib.N28_2Fin (Fine IsPath arc arc_eq injOn_fresh low_alive RayStd decR encR decR_encR
  measurable_encR measurable_decR)
open IGBlueprint.Lib.N25_6Fin (Alive posAt Walks)
open IGBlueprint.Lib.N43_1Fin (RepF RepW New Wit Reads Pair Basis pos ex Trk)

/-- The curve of a ray up to its exit stays in the closed window. -/
theorem trace_reads {U W : Window} {z : ℂ} {γ : Ray} {c : Curve} (hz : z ∈ points W) (h : Reads U z γ W c) :
    c.trace ⊆ pt '' closure (points W) := by
  obtain ⟨T, _, h1, _, h2, rfl⟩ := h
  rw [Trk.trace_crv]
  refine image_mono (insert_subset (subset_closure hz) ?_)
  rw [← closure_Iio]
  have hc : closure (Iio T) ⊆ Iic T := closure_minimal Iio_subset_Iic_self isClosed_Iic
  refine ((h2.cont.mono hc).image_closure).trans (closure_mono ?_)
  rintro _ ⟨t, ht, rfl⟩; exact h1 t ht

/-- All new stretches of the curve `e` are represented. -/
def NewK {ι : Type} (k c : ℝ) (N : Set ℂ) (q : ℕ → ℂ) (w : ι → Window × Window) {U : Window} (g : Fld U)
    (e : Curve) : Prop :=
  ∀ t t', 0 < t → t < t' → t' ≤ 1 → New e.rep t t' → ∀ O D : Set ℂ, IsOpen O → IsOpen D →
    e.run t ∈ pt '' O → (e.part t t').trace ⊆ pt '' D → D ⊆ N →
    HitsK (.flow k 0 0) c q w g O D (e.part t t')

theorem newK_of {ι : Type} {k θ c : ℝ} {V : Window} {z : ℂ} {γ : Ray} {h : Fld V} {q : ℕ → ℂ}
    {w : ι → Window × Window} {W : Window} {e : Curve} (hf : Fine (around V z) γ) (he : Reads V z γ W e)
    (H : ∀ r v, (Passage.ray V z γ k θ).freshInterval r v →
        ∀ O D : Set ℂ, IsOpen O → IsOpen D → pos V z γ r ∈ O → pos V z γ '' Icc r v ⊆ D → D ⊆ points V →
          HitsK (.flow k 0 0) c q w h O D (arc (pos V z γ) r v)) :
    NewK k c (points V) q w h e := by
  intro t t' ht htt ht' hN O D hOo hDo hrO hDv hDV
  obtain ⟨r, v, g1, g2, g3, g4⟩ := N43_1Fin.fresh_of_new (k := k) (θ := θ) hf he ht htt ht' hN
  have ipt : Function.Injective pt := OnePoint.coe_injective
  rw [g3]
  refine H r v g1 O D hOo hDo ?_ ?_ hDV
  · rw [g2] at hrO; exact (ipt.mem_set_image).1 hrO
  · rw [g3, N43_1Fin.trace_arc g1.1.le g4] at hDv
    exact (image_subset_image_iff ipt).1 hDv

section Codes

variable {k : ℝ}

/-- **New stretches of a sampled curve are represented by any dense list.** -/
theorem ae_codesK (hk : flowing k) (hS : ShortHelpers k) {V : Window} (hV : Greenian V) (hVt : V ≠ ⊤)
    (hVc : IsConnected (points V)) {m : ℂ → ℝ} (hm : Harmonic (points V) m) (θ : ℝ) {z : ℂ}
    {w₀ : Window × Window} (hw₀ : Pair (points V) w₀) (hz : z ∈ points w₀.1) {q : ℕ → ℂ}
    (hq : denseList V q) {ι : Type} [Countable ι] {w : ι → Window × Window} (hw : Basis (points V) w) :
    ∀ᵐ g ∂gffLaw V m, ∀ᵐ e ∂cl (.flow k 0 0) z (θ * (Seed.flow k 0 0).σ) w₀.1 w₀.2 (restrictField w₀.2 g),
      e.trace ⊆ pt '' closure (points w₀.1) ∧
        NewK k (θ * (Seed.flow k 0 0).σ) (points V) q w g e := by
  set z' : ℕ → ℂ := fun i => Nat.casesOn i z q with hz'
  have hzV : z ∈ points V := hw₀.sub (subset_closure (hw₀.ins.2 (subset_closure hz)))
  have hz'V : ∀ i, z' i ∈ points V := fun i => by
    cases i with
    | zero => exact hzV
    | succ i => exact hq.1 ⟨i, rfl⟩
  obtain ⟨Λ, hO, -⟩ := N43_1Fin.exists_familyM N22_1Fin.n22_1_of hk hV hVt hVc z' hz'V θ hm
  have hprob : IsProbabilityMeasure Λ := hO.2.2.1
  have hp : (Seed.flow k 0 0).good := N26_1Fin.flow_good k hk
  have hγ : ∀ i, Measurable fun x : Fld V × (ℕ → RayStd) => decR (x.2 i) := fun i =>
    measurable_decR.comp ((measurable_pi_apply i).comp measurable_snd)
  have hstd : StandardBorelSpace (Fld V) := LQGMetric.standardBorelSpace_distOn V
  have h1 := ae_receiverK hS hVt measurable_fst hγ hO (show denseList V fun i => z' (i + 1) from hq) hw
  obtain ⟨R, hR, h2, h3⟩ := fam_law hp hVt measurable_fst hγ hO.2 0 hw₀ hz
    (Y := fun _ => ()) measurable_const
  have hC : Measurable fun x : Fld V × (ℕ → RayStd) => R (decR (x.2 0)) := hR.comp (hγ 0)
  have hX : Measurable fun x : Fld V × (ℕ → RayStd) => (x.1, ()) := measurable_fst.prodMk measurable_const
  have h4 : ∀ᵐ y ∂Λ.map fun x => ((x.1, ()), R (decR (x.2 0))),
      y.2.trace ⊆ pt '' closure (points w₀.1) ∧ NewK k (θ * (Seed.flow k 0 0).σ) (points V) q w y.1.1 y.2 := by
    refine N27_3Fin.ae_map_of_ae (hX.prodMk hC) ?_
    filter_upwards [h1, h2] with x ⟨f1, _, f2⟩ f3
    exact ⟨trace_reads hz f3, newK_of f1 f3 f2⟩
  have := cl_markov hp hw₀ hz (θ * (Seed.flow k 0 0).σ)
  have h5 := Measure.ae_ae_of_ae_compProd (h3.2.ae_le h4)
  have h6 := ae_of_ae_map hX.aemeasurable h5
  rw [← N43_1Fin.fst_law hVt hO]
  exact N27_3Fin.ae_map_of_ae measurable_fst h6

/-- New stretches of the stopped ray `y.1` are represented, given the field behind `y.2`. -/
def RecvK {ι : Type} (k : ℝ) (U : Window) (z : ℂ) (q : ℕ → ℂ) (w : ι → Window × Window) (W : Window)
    (y : ExitPair (around U z)) : Prop :=
  ∃ h : Fld U, y.2 = moveField (around U z) z 0 h ∧ ∀ r v, r < v → v ≤ y.1.exitTime W →
    (∀ s ∈ Icc r v, ∀ t < s, y.1.η t = y.1.η s → ∀ x ∈ Icc t s, y.1.η x = y.1.η s) →
    ∀ O D : Set ℂ, IsOpen O → IsOpen D → y.1.η r + z ∈ O → (fun t => y.1.η t + z) '' Icc r v ⊆ D →
      D ⊆ points U → HitsK (.flow k 0 0) 0 q w h O D (arc (fun t => y.1.η t + z) r v)

theorem recvK_of {ι : Type} {U : Window} {z : ℂ} {q : ℕ → ℂ} {w : ι → Window × Window} {W : Window}
    {γ : Ray} {h : Fld U} (hf : Fine (around U z) γ) (hr : Rg (.flow k 0 0) (around U z) γ)
    (h0 : (0 : ℂ) ∈ points W) (hW : insideCompactly W (around U z))
    (H : ∀ r v, (Passage.ray U z γ k 0).freshInterval r v →
      ∀ O D : Set ℂ, IsOpen O → IsOpen D → pos U z γ r ∈ O → pos U z γ '' Icc r v ⊆ D → D ⊆ points U →
        HitsK (.flow k 0 0) (0 * (Seed.flow k 0 0).σ) q w h O D (arc (pos U z γ) r v)) :
    RecvK k U z q w W (Ray.stop (around U z) W γ, moveField (around U z) z (0 * (Seed.flow k 0 0).σ) h) := by
  obtain ⟨n, hn⟩ := exists_level hr.ex hW
  have hn' := subset_closure.trans hn
  have ha := hr.adm n
  have hw := N28_2Fin.walks_of_rg hr
  have hst := hr.stop_eq h0 hW hn'
  set T := (γ n).exitTime W with hTd
  have hT : T ≤ Ray.endTime (around U z) γ n := ha.le_exit h0 hn'
  have e1 : ((γ n).exitRay W).exitTime W = T := ha.exitTime_restrict h0 hn'
  refine ⟨h, by rw [zero_mul], fun r v hrv hv hnew O D hO hD hrO hvD hDU => ?_⟩
  change v ≤ (Ray.stop (around U z) W γ).exitTime W at hv
  change ∀ s ∈ Icc r v, ∀ t < s, (Ray.stop (around U z) W γ).η t = (Ray.stop (around U z) W γ).η s →
    ∀ x ∈ Icc t s, (Ray.stop (around U z) W γ).η x = (Ray.stop (around U z) W γ).η s at hnew
  change (Ray.stop (around U z) W γ).η r + z ∈ O at hrO
  change (fun t => (Ray.stop (around U z) W γ).η t + z) '' Icc r v ⊆ D at hvD
  change HitsK _ _ _ _ _ _ _ (arc (fun t => (Ray.stop (around U z) W γ).η t + z) r v)
  rw [hst] at hv hnew hrO hvD ⊢
  rw [e1] at hv
  have hp : ∀ t ≤ T, ((γ n).exitRay W).η t + z = pos U z γ t := fun t ht => by
    show (γ n).η (min T t) + z = posAt (around U z) γ t + z
    rw [min_eq_right ht, (hw.read (ht.trans hT)).2]
  have hp' : EqOn (fun t => ((γ n).exitRay W).η t + z) (pos U z γ) (Icc r v) := fun t ht =>
    hp t (ht.2.trans hv)
  rw [N43_1Fin.arc_congr hrv.le hp']
  rw [zero_mul] at H
  refine H r v (N43_1Fin.fresh_of_unseen hf hrv ⟨n, hv.trans hT⟩ fun s hs x hx he y hy => ?_) O D hO hD
    (by rw [← hp r (hrv.le.trans hv)]; exact hrO) (by rw [← image_congr hp']; exact hvD) hDU
  have hsT := hs.2.trans hv
  rw [← hp y (hy.2.trans hsT), ← hp s hsT, hnew s hs x hx (add_right_cancel (b := z) ?_) y hy]
  rw [hp x (hx.le.trans hsT), hp s hsT, he]

/-- **New arcs of a stopped flow line are represented.** -/
theorem ae_exitK (hk : flowing k) (hS : ShortHelpers k)
    {U : Window} (hU : Greenian U) (hUt : U ≠ ⊤) (hUc : IsConnected (points U)) {m : ℂ → ℝ}
    (hm : Harmonic (points U) m) {z : ℂ} (hz : z ∈ points U) {q : ℕ → ℂ} (hq : denseList U q)
    {ι : Type} [Countable ι] {w : ι → Window × Window} (hw : Basis (points U) w) {W : Window}
    (hW : exitWindow W (around U z)) :
    ∀ᵐ y ∂exitJoint (.flow k 0 0) (fun u => m (u + z) + 0) W (around U z), RecvK k U z q w W y := by
  have hp : (Seed.flow k 0 0).good := N26_1Fin.flow_good k hk
  have hdat := N30_2Around.properData_around (0 : ℝ) hU hUt hUc hm hz
  obtain ⟨Λ, hO, -⟩ := N43_1Fin.exists_familyM N22_1Fin.n22_1_of hk hU hUt hUc
    (fun n => Nat.casesOn n z q) (fun n => by
      cases n with
      | zero => exact hz
      | succ n => exact hq.1 ⟨n, rfl⟩) 0 hm
  have hprob : IsProbabilityMeasure Λ := hO.2.2.1
  have hγ : ∀ i, Measurable fun x : Fld U × (ℕ → RayStd) => decR (x.2 i) := fun i =>
    measurable_decR.comp ((measurable_pi_apply i).comp measurable_snd)
  have hstd : StandardBorelSpace (Fld U) := LQGMetric.standardBorelSpace_distOn U
  have h1 := ae_receiverK hS hUt measurable_fst hγ hO (z := fun n => Nat.casesOn n z q) hq hw
  have hs := hO.2.2.2.2.1 0
  obtain ⟨-, -, hs⟩ := hs
  have hs' : HasLawOn Λ (fun x => (decR (x.2 0), moveField (around U z) z (0 * (Seed.flow k 0 0).σ) x.1))
      (maximal (.flow k 0 0) (around U z) fun w => m (w + z) + 0 * (Seed.flow k 0 0).σ) := by
    have hs' := (ite_eq_right hUt ▸ hs : HasLawOn Λ _ _)
    exact hs'
  rw [show (fun w : ℂ => m (w + z) + 0 * (Seed.flow k 0 0).σ) = fun w => m (w + z) + 0 by
    funext w; rw [zero_mul]] at hs'
  have hE := exitLaws_of N22_1Fin.n22_1_of hp hdat
  have hl := law_stop hE hs' hW
  have h2 : ∀ᵐ x ∂Λ, RecvK k U z q w W (Ray.stop (around U z) W (decR (x.2 0)),
      moveField (around U z) z (0 * (Seed.flow k 0 0).σ) x.1) := by
    filter_upwards [h1] with x ⟨x1, x2, x3⟩
    exact recvK_of x1 x2 hW.1 hW.2.2 x3
  have hgood : ∀ᵐ y ∂exitJoint (.flow k 0 0) (fun u => m (u + z) + 0) W (around U z), y.1 ∈ Good :=
    (ae_adm (hE.pres _ hW)).mono fun x hx => hx.good
  rw [← hl.2, Measure.map_congr hl.1.ae_eq_mk]
  have hst : StdAe Λ := ⟨_, inferInstance, inferInstance, id, id, measurable_id, measurable_id,
    .of_forall fun _ => rfl⟩
  refine ae_map_of_ae' hl.1.measurable_mk hst ?_ ?_
  · rw [← Measure.map_congr hl.1.ae_eq_mk, hl.2]
    exact stdAe_pair hgood
  · filter_upwards [h2, hl.1.ae_eq_mk] with x h3 h4
    rw [← h4]; exact h3

end Codes

end IGBlueprint.Lib.N27_5Fin
