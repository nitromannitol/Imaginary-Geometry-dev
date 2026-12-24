import IGBlueprint.Lib.N68_4FinRec
import IGBlueprint.Lib.N68_4FinCnf
import IGBlueprint.Lib.N5_3FinDisk
import IGBlueprint.Lib.N47_2FinPasClk

/-!
# Node 68.4: from the disc to each bounded chart

`crv A` is the curve `A` in the coordinate of the unit disc. `both_of`: if no two separate intervals of `crv A` wind around each other, both clauses of 68.4 hold for `A`
in each bounded Jordan chart. No probability is used here.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N68_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_3Fin (toRound ofRound)
open IGBlueprint.Lib.N62_7Fin (Clk Clocked exists_clocked)

/-- The curve in the coordinate of the unit disc. -/
def crv (A : Curve) (t : ℝ) : ℂ := cayley (A.run t)

variable {A : Curve} {a b c d : ℝ}

theorem run_cl (hA : A.trace ⊆ closure half) {t : ℝ} (ht : t ∈ unitInterval) : A.run t ∈ closure half := hA ⟨t, ht, rfl⟩

theorem crv_cont (hA : A.trace ⊆ closure half) : ContinuousOn (crv A) (Icc 0 1) :=
  N5_3Fin.continuousOn_toRound.comp (N59_2Fin.continuous_run A).continuousOn fun _ ht => run_cl hA ht

theorem crv_disc (hA : A.trace ⊆ closure half) {t : ℝ} (ht : t ∈ unitInterval) : ‖crv A t‖ ≤ 1 := N5_3Fin.norm_toRound (run_cl hA ht)

/-- A monotone clock on an interval. -/
theorem inc_mono {γ : ℝ → ℂ} {φ : ℝ → ℝ} (hab : a ≤ b) (hc : ContinuousOn φ (Icc a b)) (hm : MonotoneOn φ (Icc a b)) (hγ : Nz γ (φ a) (φ b)) :
    inc (fun t => γ (φ t)) a b = inc γ (φ a) (φ b) := by
  have ha := left_mem_Icc.2 hab
  have hb := right_mem_Icc.2 hab
  have hM : MapsTo φ (Icc a b) (Icc (φ a) (φ b)) := fun t ht => ⟨hm ha ht ht.1, hm ht hb ht.2⟩
  obtain ⟨L, hL⟩ := hγ.log (hm ha hb hab)
  rw [inc_eq hL (hm ha hb hab), inc_eq (L := fun t => L (φ t)) ⟨hL.1.comp hc hM, fun t ht => hL.2 _ (hM ht)⟩ hab]

/-- Another clock. -/
theorem nox_clk {w y : ℝ → ℂ} {φ : ℝ → ℝ} (h : Clk φ) (e : ∀ t ∈ Icc (0 : ℝ) 1, w (φ t) = y t) (hy : Nox y) : Nox w := by
  intro a b c d ha hbc hd g
  have hab := g.hab
  have hcd := g.hcd
  have next : ∀ x' ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (0 : ℝ) 1, φ x' ≤ z → ∃ z' ∈ Icc (0 : ℝ) 1, x' ≤ z' ∧ φ z' = z := fun x' hx' z hz hle => by
    rcases hle.eq_or_lt with rfl | hlt
    · exact ⟨x', hx', le_rfl, rfl⟩
    · obtain ⟨z', hz', e'⟩ := h.surj hz
      refine ⟨z', hz', le_of_not_gt fun hn => ?_, e'⟩
      have := h.mono hz' hx' hn.le
      rw [e'] at this; exact absurd this (not_le.2 hlt)
  obtain ⟨a', ha', rfl⟩ := h.surj (show a ∈ Icc (0 : ℝ) 1 from ⟨ha, by linarith⟩)
  obtain ⟨b', hb', ab, rfl⟩ := next a' ha' b ⟨by linarith, by linarith⟩ hab
  obtain ⟨c', hc', bc, rfl⟩ := next b' hb' c ⟨by linarith, by linarith⟩ hbc
  obtain ⟨d', hd', cd, rfl⟩ := next c' hc' d ⟨by linarith, by linarith⟩ hcd
  have s1 : Icc a' b' ⊆ Icc 0 1 := Icc_subset_Icc ha'.1 hb'.2
  have s2 : Icc c' d' ⊆ Icc 0 1 := Icc_subset_Icc hc'.1 hd'.2
  have m1 : ∀ s ∈ Icc a' b', φ s ∈ Icc (φ a') (φ b') := fun s hs => ⟨h.mono ha' (s1 hs) hs.1, h.mono (s1 hs) hb' hs.2⟩
  have m2 : ∀ s ∈ Icc c' d', φ s ∈ Icc (φ c') (φ d') := fun s hs => ⟨h.mono hc' (s2 hs) hs.1, h.mono (s2 hs) hd' hs.2⟩
  have g' : Gd (fun s => w (φ s)) a' b' (fun s => w (φ s)) c' d' := ⟨ab, cd, g.cP.comp (h.cont.mono s1) m1, g.cQ.comp (h.cont.mono s2) m2,
    fun t ht => g.p0 _ (m2 t ht), fun t ht => g.p1 _ (m2 t ht), fun s hs => g.q0 _ (m1 s hs), fun s hs => g.q1 _ (m1 s hs)⟩
  have b1 : box (fun s => w (φ s)) a' b' (fun s => w (φ s)) c' d' = box w (φ a') (φ b') w (φ c') (φ d') := by
    rw [box, box, inc_mono (γ := fun s => w s - w (φ c')) ab (h.cont.mono s1) (h.mono.mono s1) g.n1, inc_mono (γ := fun s => w (φ b') - w s) cd (h.cont.mono s2) (h.mono.mono s2) g.n2,
      inc_mono (γ := fun s => w s - w (φ d')) ab (h.cont.mono s1) (h.mono.mono s1) g.n3, inc_mono (γ := fun s => w (φ a') - w s) cd (h.cont.mono s2) (h.mono.mono s2) g.n4]
  obtain ⟨g2, b2⟩ := gd_congr g' (P' := y) (Q' := y) (fun s hs => (e s (s1 hs)).symm) fun s hs => (e s (s2 hs)).symm
  rw [← b1, ← b2]
  exact hy a' b' c' d' ha'.1 bc hd'.2 g2

theorem chart_fin {U : Window} {x y : Sph} {f : SphereMap} (hU : Bornology.IsBounded (points U)) (hf : StripChart f (onSphere U) x y) :
    ∀ p ∈ closure half, f p ≠ pole := by
  intro p hp e
  have h1 : f p ∈ closure (onSphere U) := (hf.1.1.1.2.2.1.mapsTo : MapsTo f half (onSphere U)).closure_of_continuousOn hf.1.1.2 hp
  obtain ⟨R, hR⟩ := hU.subset_closedBall 0
  have h2 : IsClosed (pt '' closedBall (0 : ℂ) R) := ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
  obtain ⟨z, -, e'⟩ := closure_minimal (image_mono hR) h2 h1
  exact OnePoint.coe_ne_infty z (e'.trans e)

/-- **Both clauses from the disc.** -/
theorem both_of (hA : A.trace ⊆ closure half) (hN : Nox (crv A)) {U : Window} {x y : Sph} {f : SphereMap} (hU : Bornology.IsBounded (points U))
    (hf : StripChart f (onSphere U) x y) : noRectangleCrossing (A.map f) ∧ noCrossingIntervals A f := by
  have hfin := chart_fin hU hf
  have hfc : ContinuousOn f (closure half) := hf.1.1.2
  have cv : ContinuousOn (fun p => value (f p)) (closure half) := fun p hp => (WindSwap.continuousAt_value (hfin p hp)).comp_continuousWithinAt (hfc p hp)
  set φ : ℂ → ℂ := fun z => value (f (ofRound z)) with hφ
  have mD : MapsTo ofRound (closedBall 0 1) (closure half) := fun z hz => N5_3Fin.ofRound_mem (mem_closedBall_zero_iff.1 hz)
  have cφ : ContinuousOn φ (closedBall 0 1) := cv.comp N5_3Fin.continuousOn_ofRound mD
  have iφ : InjOn φ (ball 0 1) := fun z hz w hw e => by
    have hz' := mD (ball_subset_closedBall hz)
    have hw' := mD (ball_subset_closedBall hw)
    have h1 : f (ofRound z) = f (ofRound w) := by
      rw [← N4_5.pt_value' (hfin _ hz'), ← N4_5.pt_value' (hfin _ hw')]; exact congrArg pt e
    have h2 := congrArg toRound (hf.2 hz' hw' h1)
    rwa [N5_3Fin.toRound_ofRound, N5_3Fin.toRound_ofRound] at h2
  have dφ : DifferentiableOn ℂ φ (ball 0 1) := fun z hz => by
    have hw := QuantumZipper.CA.cayleyInv_mem_H hz
    have hz1 : z ≠ 1 := fun e => by rw [e] at hz; simp at hz
    have k1 := hf.1.1.1.2.2.2.2 _ (mem_image_of_mem pt hw) (hfin _ (subset_closure (mem_image_of_mem pt hw)))
    have k2 : DifferentiableAt ℂ (localCoord f ∘ QuantumZipper.CA.cayleyInv) z := k1.comp z (QuantumZipper.CA.differentiableAt_cayleyInv hz1)
    refine (k2.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw'
    show value (f (ofRound w)) = value (f (pt (QuantumZipper.CA.cayleyInv w)))
    rw [N5_3Fin.ofRound_ball hw']
  have hy : Nox fun s => value (f (A.run s)) := by
    intro a b c d ha hbc hd g
    have e : ∀ t ∈ unitInterval, φ (crv A t) = value (f (A.run t)) := fun t ht => by
      show value (f (ofRound (toRound (A.run t)))) = _
      rw [N5_3Fin.ofRound_toRound (run_cl hA ht)]
    have hbd := hbc.trans g.hcd
    have s1 : Icc a b ⊆ unitInterval := Icc_subset_Icc ha (hbd.trans hd)
    have s2 : Icc c d ⊆ unitInterval := Icc_subset_Icc (ha.trans (g.hab.trans hbc)) hd
    obtain ⟨g1, b1⟩ := gd_congr g (P' := φ ∘ crv A) (Q' := φ ∘ crv A) (fun s hs => e s (s1 hs)) fun s hs => e s (s2 hs)
    have cc := crv_cont hA
    obtain ⟨g2, b2⟩ := box_conf dφ iφ cφ (cc.mono s1) (cc.mono s2) (fun s hs => mem_closedBall_zero_iff.2 (crv_disc hA (s1 hs)))
      (fun s hs => mem_closedBall_zero_iff.2 (crv_disc hA (s2 hs))) g1
    rw [← b1, b2]
    exact hN a b c d ha hbc hd g2
  have cy : ContinuousOn (fun s => f (A.run s)) unitInterval := hfc.comp (N59_2Fin.continuous_run A).continuousOn fun _ ht => run_cl hA ht
  refine ⟨?_, intervals_of A f (cv.comp (N59_2Fin.continuous_run A).continuousOn fun _ ht => run_cl hA ht) hy⟩
  have eB : A.map f = Curve.ofFun fun s => f (A.run s) := rfl
  obtain ⟨θ, hθ⟩ := exists_clocked cy
  rw [eB]
  refine rect_of _ (fun t ht => ?_) (nox_clk hθ.toClk (fun t ht => congrArg value (hθ.run t ht)) hy)
  obtain ⟨u, hu, rfl⟩ := hθ.surj ht
  rw [hθ.run u hu]; exact hfin _ (run_cl hA hu)

end IGBlueprint.Lib.N68_4Fin
