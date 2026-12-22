import IGBlueprint.Lib.N43_1FinNew
import IGBlueprint.Lib.N27_3FinReader

/-!
# Node 43.1: fresh arcs of a ray stopped at an exit

`Recv`: the arcs of the stopped ray which are new are represented by codes read from the field.
`ae_exit`: this holds almost surely for the exit law of a flow line of angle zero.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real ENNReal

namespace IGBlueprint.Lib.N43_1Fin

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin
open IGBlueprint.Lib.N28_2Fin (Fine IsPath arc arc_eq injOn_fresh low_alive RayStd decR fresh_of)
open IGBlueprint.Lib.N25_6Fin (Alive posAt Walks)

/-- A new stretch is a fresh interval. -/
theorem fresh_of_unseen {U : Window} {z : ℂ} {γ : Ray} {k θ : ℝ} (hf : Fine (around U z) γ) {r v : ℝ}
    (hrv : r < v) (hv : v ∈ Alive (around U z) γ)
    (hn : ∀ s ∈ Icc r v, ∀ x < s, pos U z γ x = pos U z γ s → ∀ y ∈ Icc x s, pos U z γ y = pos U z γ s) :
    (Passage.ray U z γ k θ).freshInterval r v := by
  have hpath : IsPath (Passage.ray U z γ k θ) := hf.isPath
  have hlow : ∀ x ≤ v, x ∈ Alive (around U z) γ := fun x hx => low_alive hv hx
  have ea : ∀ x ≤ v, (Passage.ray U z γ k θ).pos x = pos U z γ x := fun x hx => ray_pos_eq hf (hlow x hx)
  have hnew : ∀ s ∈ Icc r v, ∀ x < s, pos U z γ x ≠ pos U z γ s := fun s hs x hxs heq => by
    obtain ⟨d, hd, -, -, hi, -⟩ := hpath.arc s (hlow s hs.2)
    have h4 : max x (s - d) < s := max_lt hxs (by linarith)
    have h5 := hn s hs x hxs heq _ ⟨le_max_left _ _, h4.le⟩
    rw [← ea _ (h4.le.trans hs.2), ← ea s hs.2] at h5
    exact h4.ne (hi ⟨le_max_right _ _, by linarith⟩ ⟨by linarith, by linarith⟩ h5)
  refine ⟨hrv, fun x hx => hlow x hx.2, fun s hs => ?_⟩
  obtain ⟨d, hd, hdI, -, hi, -⟩ := hpath.arc s (hlow s hs.2)
  refine fresh_of hpath (r := s - d) (by linarith) (hdI ⟨le_rfl, by linarith⟩) (hlow s hs.2)
    (hi.mono (Icc_subset_Icc le_rfl (by linarith))) fun h1 => ?_
  have h2 := hf.earlier_subset (p := .flow k 0 0) (θ := θ) (j := 0)
    (hlow (s - d) (by linarith [hs.2])) h1
  change (Passage.ray U z γ k θ).pos s ∈ _ at h2
  rw [ea s hs.2] at h2
  rcases h2 with h2 | ⟨x, hx, h2⟩
  · have h3 : posAt (around U z) γ s = 0 := by
      have h4 : posAt (around U z) γ s + z = z := h2
      simpa using h4
    exact hf.ne_zero (hlow s hs.2) h3
  · have hxs : x < s := lt_of_le_of_lt hx (by linarith)
    exact hnew s hs x hxs ((ea x (hxs.le.trans hs.2)).symm.trans h2)

/-- New stretches of the stopped ray `y.1` are represented by codes of the field behind `y.2`. -/
def Recv {ι : Type} (k : ℝ) (U : Window) (z : ℂ) (q : ℕ → ℂ) (w : ι → Window × Window) (W : Window)
    (y : ExitPair (around U z)) : Prop :=
  ∃ h : Fld U, y.2 = moveField (around U z) z 0 h ∧ ∀ r v, r < v → v ≤ y.1.exitTime W →
    (∀ s ∈ Icc r v, ∀ t < s, y.1.η t = y.1.η s → ∀ x ∈ Icc t s, y.1.η x = y.1.η s) →
    ∀ O D : Set ℂ, IsOpen O → IsOpen D → y.1.η r + z ∈ O → (fun t => y.1.η t + z) '' Icc r v ⊆ D →
      D ⊆ points U → Hits RepF (.flow k 0 0) 0 q w h O D (arc (fun t => y.1.η t + z) r v)

theorem recv_of {ι : Type} {k : ℝ} {U : Window} {z : ℂ} {q : ℕ → ℂ} {w : ι → Window × Window} {W : Window}
    {γ : Ray} {h : Fld U} (hf : Fine (around U z) γ) (hr : Rg (.flow k 0 0) (around U z) γ)
    (h0 : (0 : ℂ) ∈ points W) (hW : insideCompactly W (around U z))
    (H : ∀ r v, (Passage.ray U z γ k 0).freshInterval r v →
      ∀ O D : Set ℂ, IsOpen O → IsOpen D → pos U z γ r ∈ O → pos U z γ '' Icc r v ⊆ D → D ⊆ points U →
        Hits RepF (.flow k 0 0) (0 * (Seed.flow k 0 0).σ) q w h O D (arc (pos U z γ) r v)) :
    Recv k U z q w W (Ray.stop (around U z) W γ, moveField (around U z) z (0 * (Seed.flow k 0 0).σ) h) := by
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
  change Hits RepF _ _ _ _ _ _ _ (arc (fun t => (Ray.stop (around U z) W γ).η t + z) r v)
  rw [hst] at hv hnew hrO hvD ⊢
  rw [e1] at hv
  have hp : ∀ t ≤ T, ((γ n).exitRay W).η t + z = pos U z γ t := fun t ht => by
    show (γ n).η (min T t) + z = posAt (around U z) γ t + z
    rw [min_eq_right ht, (hw.read (ht.trans hT)).2]
  have hp' : EqOn (fun t => ((γ n).exitRay W).η t + z) (pos U z γ) (Icc r v) := fun t ht =>
    hp t (ht.2.trans hv)
  rw [arc_congr hrv.le hp']
  rw [zero_mul] at H
  refine H r v (fresh_of_unseen hf hrv ⟨n, hv.trans hT⟩ fun s hs x hx he y hy => ?_) O D hO hD
    (by rw [← hp r (hrv.le.trans hv)]; exact hrO) (by rw [← image_congr hp']; exact hvD) hDU
  have hsT := hs.2.trans hv
  rw [← hp y (hy.2.trans hsT), ← hp s hsT, hnew s hs x hx (add_right_cancel (b := z) ?_) y hy]
  rw [hp x (hx.le.trans hsT), hp s hsT, he]

/-- **New arcs of a stopped flow line are represented.** -/
theorem ae_exit {k : ℝ} (hk : flowing k) (hS : ShortHelpers k) (hF : ∃ F, PlaneVersion (.flow k 0 0) F)
    {U : Window} (hU : Greenian U) (hUt : U ≠ ⊤) (hUc : IsConnected (points U)) {m : ℂ → ℝ}
    (hm : Harmonic (points U) m) {z : ℂ} (hz : z ∈ points U) {q : ℕ → ℂ} (hq : denseList U q)
    {ι : Type} [Countable ι] {w : ι → Window × Window} (hw : Basis (points U) w) {W : Window}
    (hW : exitWindow W (around U z)) :
    ∀ᵐ y ∂exitJoint (.flow k 0 0) (fun u => m (u + z) + 0) W (around U z), Recv k U z q w W y := by
  have hp : (Seed.flow k 0 0).good := N26_1Fin.flow_good k hk
  have hdat := N30_2Around.properData_around (0 : ℝ) hU hUt hUc hm hz
  obtain ⟨Λ, hO, -⟩ := exists_familyM N22_1Fin.n22_1_of hk hU hUt hUc
    (fun n => Nat.casesOn n z q) (fun n => by
      cases n with
      | zero => exact hz
      | succ n => exact hq.1 ⟨n, rfl⟩) 0 hm
  have hprob : IsProbabilityMeasure Λ := hO.2.2.1
  have h1 := ae_receiver hS hF hO (z := fun n => Nat.casesOn n z q) hq hw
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
  have h2 : ∀ᵐ x ∂Λ, Recv k U z q w W (Ray.stop (around U z) W (decR (x.2 0)),
      moveField (around U z) z (0 * (Seed.flow k 0 0).σ) x.1) := by
    filter_upwards [h1] with x ⟨x1, x2, x3⟩
    exact recv_of x1 x2 hW.1 hW.2.2 x3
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

end IGBlueprint.Lib.N43_1Fin
