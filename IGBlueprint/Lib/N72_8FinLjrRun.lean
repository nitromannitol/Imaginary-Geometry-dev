import IGBlueprint.Lib.N72_8FinLstWal
import IGBlueprint.Lib.N72_4FinFlaFub

/-!
# Node 72.8, `CutRun`: a path from a cut follows the wall

`walk_cut`: a probe from the rational point `q` has joined the wall. A second sample starts at `ζ < q`, and the wall has a contact `y < ζ` after the probe has joined it. If the field of the
second sample, moved by `q - ζ`, is the field of the probe near the origin, and its path agrees with the line of its field from `q - ζ` after a common point, then the path of
the second sample follows the wall from this contact on.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Ljr

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_4Fin (TestFamily hb)
open IGBlueprint.Lib.N72_4Fin.Mg.Fla (Pt Jg fw goes_end)
open IGBlueprint.Lib.N62_8Fin (Sample Rigid)
open IGBlueprint.Lib.N65_1Fin (MarkSet)
open Lst (Wlk sites_adj)

theorem mono_cont {f : ℝ → ℝ} {a b c d : ℝ} (hm : StrictMonoOn f (Icc a b)) (hf : MapsTo f (Icc a b) (Icc c d)) (hs : SurjOn f (Icc a b) (Icc c d)) : ContinuousOn f (Icc a b) := by
  refine continuousOn_iff_continuous_domRestrict.2 ?_
  have h1 : Monotone (fun x : Icc a b => (⟨f x, hf x.2⟩ : Icc c d)) := fun x y hxy => hm.monotoneOn x.2 y.2 hxy
  have h2 : Function.Surjective (fun x : Icc a b => (⟨f x, hf x.2⟩ : Icc c d)) := fun y => by
    obtain ⟨x, hx, e⟩ := hs y.2
    exact ⟨⟨x, hx⟩, Subtype.ext e⟩
  exact continuous_subtype_val.comp (h1.continuous_of_surjective h2)

/-- A path to infinity has points far away. -/
theorem far_time {X : Curve} (hs : X.Simple) (h1 : X.run 1 = pole) (L : ℝ) : ∃ s ∈ Ico (0:ℝ) 1, ∃ β : ℂ, X.run s = pt β ∧ L < ‖β‖ := by
  by_contra hn
  push Not at hn
  have hM : IsClosed (pt '' closedBall (0:ℂ) L) := ((isCompact_closedBall (0:ℂ) L).image OnePoint.continuous_coe).isClosed
  have h2 : MapsTo X.run (Ico 0 1) (pt '' closedBall (0:ℂ) L) := fun s hs' => by
    have h3 : X.run s ≠ pole := fun e => hs'.2.ne (hs (Ico_subset_Icc_self hs') ⟨zero_le_one, le_rfl⟩ (e.trans h1.symm))
    obtain ⟨β, e⟩ := OnePoint.ne_infty_iff_exists.1 h3
    exact ⟨β, mem_closedBall_zero_iff.2 (hn s hs' β e.symm), e⟩
  have h3 := h2.closure (N17_2Window.continuous_run X)
  rw [closure_Ico zero_ne_one, hM.closure_eq] at h3
  obtain ⟨β, -, e⟩ := h3 ⟨zero_le_one, le_rfl⟩
  rw [h1] at e
  exact absurd e (OnePoint.coe_ne_infty β)

/-- **Two samples with one field near the origin**: the second path runs through the points of the first. -/
theorem run_on {k h : ℝ} {S : Set Sample} (hS : Rigid k S) {C D : Curve} {G g : HField} (m1 : (Word.adjacent h (-2-h), (C, G)) ∈ S) (m2 : (Word.adjacent h (-2-h), (D, g)) ∈ S) {r r' : ℝ}
    (hr' : 0 < r') (hr : r' < r) (hg : restrictField (hCap r) g = restrictField (hCap r) G) {c₂ : ℝ} (h0 : 0 ≤ c₂) (h1 : c₂ ≤ 1) (hsm : (C.part 0 c₂).trace ⊆ pt '' ball 0 r') :
    ∃ σ : ℝ → ℝ, ContinuousOn σ (Icc 0 c₂) ∧ StrictMonoOn σ (Icc 0 c₂) ∧ MapsTo σ (Icc 0 c₂) (Ico 0 1) ∧ ∀ u ∈ Icc 0 c₂, D.run (σ u) = C.run u := by
  obtain ⟨t₁, ht₁, σ, s0, sc, sm, smap, srun, ζ, e1, e2⟩ := hS _ _ _ _ _ _ m1 m2 rfl (fun z => z) (fun _ => 0) r (hr'.trans hr) (by fun_prop) (injOn_id _) rfl (fun z hz => hz.1)
    (by fun_prop) (fun z _ => by simp) (fun x _ => by simp) (fun s y hy _ => sites_adj _ _ s hy) (fun s y hy _ _ _ => sites_adj _ _ s hy) (by
      rw [← hg]
      unfold coordField
      exact (N4_6.pullAdd_id (V := hCap r) (by
        intro w hw
        have h1 : w ∈ points (hCap r) := hw
        rw [N27_1Q3.points_hCap] at h1; exact h1.1)
        _ (fun _ => by simp) g).symm) r' ⟨hr', hr⟩
  have hc2 : c₂ < t₁ := by
    by_contra hn
    have h1 : C.run t₁ ∈ (C.part 0 c₂).trace := by
      rw [N60_4Fin.part_tr C le_rfl h0 h1]; exact ⟨t₁, ⟨ht₁.1.le, not_lt.1 hn⟩, rfl⟩
    obtain ⟨y, hy, e⟩ := hsm h1
    rw [e1] at e
    obtain rfl : y = ζ := OnePoint.coe_injective e
    exact absurd (mem_ball_zero_iff.1 hy) (not_lt.2 e2)
  have hI : Icc 0 c₂ ⊆ Icc 0 t₁ := Icc_subset_Icc le_rfl hc2.le
  refine ⟨σ, sc.mono hI, sm.mono hI, smap.mono_left hI, fun u hu => ?_⟩
  obtain ⟨w, -, -, e3, e4⟩ := srun u (hI hu)
  rw [e4, e3]

theorem tr_tr (a b : ℝ) (w : Sph) : translate (a : ℂ) (translate (b : ℂ) w) = translate ((b + a : ℝ) : ℂ) w := by
  induction w using OnePoint.rec with
  | infty => rfl
  | coe x =>
    show pt (x + b + a) = pt (x + ((b + a : ℝ) : ℂ))
    push_cast; rw [add_assoc]

theorem tr_in {a e : ℝ} (ha : 0 ≤ a) {w : Sph} (h : w ∈ pt '' ball (0:ℂ) e) : translate (a : ℂ) w ∈ pt '' ball (0:ℂ) (e + a) := by
  obtain ⟨z, hz, rfl⟩ := h
  refine ⟨z + a, mem_ball_zero_iff.2 ?_, rfl⟩
  have h1 := norm_add_le z (a : ℂ)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha] at h1
  linarith [mem_ball_zero_iff.1 hz]

/-- A path to infinity stays near its start up to a point which is far away. -/
theorem first_far {X : Curve} (hs : X.Simple) (h1 : X.run 1 = pole) (L : ℝ) :
    ∃ s ∈ Ico (0:ℝ) 1, ∃ β : ℂ, X.run s = pt β ∧ L ≤ ‖β‖ ∧ ∀ o ∈ Ico (0:ℝ) s, X.run o ∈ pt '' ball (0:ℂ) L := by
  obtain ⟨s₁, hs₁, β₁, e₁, hβ₁⟩ := far_time hs h1 L
  have hop : IsOpen (pt '' ball (0:ℂ) L) := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
  have hK : IsCompact (Icc 0 s₁ ∩ X.run ⁻¹' (pt '' ball (0:ℂ) L)ᶜ) := isCompact_Icc.inter_right (hop.isClosed_compl.preimage (N17_2Window.continuous_run X))
  obtain ⟨s, hs0, hmin⟩ := hK.exists_isLeast ⟨s₁, ⟨hs₁.1, le_rfl⟩, by
    rintro ⟨w, hw, e⟩
    rw [e₁] at e
    obtain rfl := OnePoint.coe_injective e
    exact absurd (mem_ball_zero_iff.1 hw) (not_lt.2 hβ₁.le)⟩
  have hs2 : s < 1 := hs0.1.2.trans_lt hs₁.2
  have h3 : X.run s ≠ pole := fun e => hs2.ne (hs ⟨hs0.1.1, hs2.le⟩ ⟨zero_le_one, le_rfl⟩ (e.trans h1.symm))
  obtain ⟨β, e⟩ := OnePoint.ne_infty_iff_exists.1 h3
  refine ⟨s, ⟨hs0.1.1, hs2⟩, β, e.symm, not_lt.1 fun h => hs0.2 ⟨β, mem_ball_zero_iff.2 h, e⟩, fun o ho => ?_⟩
  by_contra hn
  exact absurd (hmin ⟨⟨ho.1, ho.2.le.trans hs0.1.2⟩, hn⟩) (not_le.2 ho.2)

/-- **The path from the cut follows the wall**, and up to then it stays near the cut. -/
theorem walk_stay {k h : ℝ} (hk : 0 < k) {U : TestFamily} (hU : MarkSet k U) (hS : Rigid k U) {T : TestFamily} {c : ℝ} (hc : 1 < c) {A : Curve} {t q R : ℝ} (hR : 0 < R) {f : Fld (hb q R)}
    {C : Curve} {G : HField} {B : Curve} {v b c₁ c₂ : ℝ} {θ : ℝ → ℝ} (hJ : N72_4Fin.Prb.Jn k h T c A t q R f C G B v b c₁ c₂ θ) (m1 : (fw h, (C, G)) ∈ U) {ζ r : ℝ} (hζ : ζ < q) {X : Curve}
    {g : HField} (m2 : (fw h, (X, g)) ∈ U) (hP : Pt k h U (q - ζ) (X, g)) (hr : R/c < r) (hg : restrictField (hCap r) (moveField hWin ((q - ζ : ℝ) : ℂ) 0 g) = restrictField (hCap r) G)
    {t' y : ℝ} (ht' : t' ∈ Ioo v t) (ey : A.run t' = realPt y) (hy : y < ζ) :
    ∃ ω, Wlk A ζ X t' b ω ∧ ∀ o ∈ Icc 0 (ω b), X.run o ∈ pt '' ball (0:ℂ) (R/c + (q - ζ)) := by
  have hvb : v < b := hJ.vt.trans hJ.tb
  have gC := (hU.good _ m1).1
  have gX := (hU.good _ m2).1
  have gD := (hU.good _ hP.1).1
  set D := Jg k h (q - ζ) g with hD
  have mt : t' ∈ Icc v b := ⟨ht'.1.le, (ht'.2.trans hJ.tb).le⟩
  have h02 : 0 ≤ c₂ := (hJ.mv.pos.trans hJ.lt).le
  obtain ⟨σ, sc, sm, smap, srun⟩ := run_on hS m1 hP.1 (div_pos hR (one_pos.trans hc)) hr hg h02 hJ.mv.lt.le hJ.small
  have mu : θ t' ∈ Icc c₁ c₂ := hJ.mv.mem mt
  have hu0 : 0 < θ t' := hJ.mv.pos.trans_le mu.1
  have hsub : C.run '' Icc 0 (θ t') ⊆ pt '' ball 0 (R/c) := by
    refine Subset.trans ?_ hJ.small
    rw [N60_4Fin.part_tr C le_rfl h02 hJ.mv.lt.le]
    exact image_mono (Icc_subset_Icc le_rfl mu.2)
  -- the crossing
  obtain ⟨s₁, hs₁, β, eβ, hβ, hnr⟩ := first_far gX.simple (goes_end hk gX) (R/c + (q - ζ))
  have qc : ∀ a : ℝ, Continuous (translate (a : ℂ)) := fun a => N5_2.continuous_translate _
  have hq0 : translate (q : ℂ) (C.run 0) = realPt q := by
    have e : C.run 0 = realPt 0 := gC.start
    rw [e, N5_2Fin.translate_realPt, zero_add]
  have hz0 : translate (ζ : ℂ) (X.run 0) = realPt ζ := by
    have e : X.run 0 = realPt 0 := gX.start
    rw [e, N5_2Fin.translate_realPt, zero_add]
  have cl : ∀ (a : ℝ) {Y : Curve}, Y.trace ⊆ closure half → ∀ s ∈ Icc (0:ℝ) 1, translate (a : ℂ) (Y.run s) ∈ closure half := fun a Y hY s hs =>
    N5_2L.translate_closure (Complex.ofReal_im a) (hY ⟨s, hs, rfl⟩)
  have np : ∀ (a : ℝ) {w : Sph}, w ≠ pole → translate (a : ℂ) w ≠ pole := fun a w hw e => hw (N5_2L.translate_injective (a : ℂ) (e.trans rfl))
  have h1u : θ t' ≤ 1 := mu.2.trans hJ.mv.lt.le
  obtain ⟨x, ⟨s, hs, e1⟩, u, hu, e2⟩ := N72_4Fin.Prb.cross_sph (J := (fun s => translate (q : ℂ) (C.run s)) '' Icc 0 (θ t')) (K := (fun s => translate (ζ : ℂ) (X.run s)) '' Icc 0 s₁)
    (isCompact_Icc.image ((qc q).comp (N17_2Window.continuous_run C))) (isPreconnected_Icc.image _ ((qc q).comp (N17_2Window.continuous_run C)).continuousOn)
    (by rintro _ ⟨s, hs, rfl⟩; exact cl q gC.upper s ⟨hs.1, hs.2.trans h1u⟩)
    (by
      rintro ⟨s, hs, e⟩
      obtain ⟨w, -, e'⟩ := hsub ⟨s, hs, rfl⟩
      exact np q (by rw [← e']; exact OnePoint.coe_ne_infty w) e)
    hy hζ ⟨θ t', ⟨hu0.le, le_rfl⟩, (hJ.mv.run t' mt).trans ey⟩ ⟨0, ⟨le_rfl, hu0.le⟩, hq0⟩
    (isPreconnected_Icc.image _ ((qc ζ).comp (N17_2Window.continuous_run X)).continuousOn)
    (by rintro _ ⟨s, hs, rfl⟩; exact cl ζ gX.upper s ⟨hs.1, hs.2.trans hs₁.2.le⟩)
    (by
      rintro ⟨s, hs, e⟩
      refine np ζ (fun e' => ?_) e
      exact (hs.2.trans_lt hs₁.2).ne (gX.simple ⟨hs.1, hs.2.trans hs₁.2.le⟩ ⟨zero_le_one, le_rfl⟩ (e'.trans (goes_end hk gX).symm)))
    ⟨0, ⟨le_rfl, hs₁.1⟩, hz0⟩ (β := β + ζ) ⟨s₁, ⟨hs₁.1, le_rfl⟩, by show translate (ζ : ℂ) (X.run s₁) = _; rw [eβ]; rfl⟩
    (by
      rintro z ⟨s, hs, e⟩
      obtain ⟨w, hw, e'⟩ := hsub ⟨s, hs, rfl⟩
      have e : translate (q : ℂ) (C.run s) = pt z := e
      rw [← e'] at e
      have e3 : w + q = z := OnePoint.coe_injective e
      have e4 : z - ζ = w + ((q - ζ : ℝ) : ℂ) := by rw [← e3]; push_cast; ring
      have e5 := norm_add_le w ((q - ζ : ℝ) : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.2 hζ)] at e5
      have e6 := mem_ball_zero_iff.1 hw
      rw [e4, add_sub_cancel_right]
      linarith)
  have e2 : translate (q : ℂ) (C.run u) = x := e2
  have e1 : translate (ζ : ℂ) (X.run s) = x := e1
  have mu' : u ∈ Icc 0 c₂ := ⟨hu.1, hu.2.trans mu.2⟩
  obtain ⟨φ, f1, f2, f3, -⟩ := N72_4Fin.Prb.clk_map gD.simple (qc (q - ζ)) (N5_2L.translate_injective _)
  have i1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have fI : ∀ {a}, a ∈ Ico (0:ℝ) 1 → φ a ∈ Ico (0:ℝ) 1 := fun {a} ha => ⟨(f2.maps (Ico_subset_Icc_self ha)).1, by rw [← f2.one]; exact f1 (Ico_subset_Icc_self ha) i1 ha.2⟩
  have eq : ∀ a ∈ Icc 0 c₂, translate (ζ : ℂ) ((D.map (translate ((q - ζ : ℝ) : ℂ))).run (φ (σ a))) = translate (q : ℂ) (C.run a) := fun a ha => by
    rw [f3 _ (Ico_subset_Icc_self (smap ha)), srun a ha, tr_tr, sub_add_cancel]
  have hsI : s ∈ Ico (0:ℝ) 1 := ⟨hs.1, hs.2.trans_lt hs₁.2⟩
  have hrI := fI (smap mu')
  have hag := hP.2 s hsI _ hrI (N5_2L.translate_injective (ζ : ℂ) (by
    show translate (ζ : ℂ) (X.run s) = _
    rw [e1, ← e2]; exact (eq u mu').symm))
  obtain ⟨l, hl⟩ := N6_5Fin.share (N72_4Fin.Prb.map_simple gD.simple (qc (q - ζ)) (N5_2L.translate_injective _)) gX.simple hrI.1 hrI.2 le_rfl hsI.1 hsI.2 le_rfl hag.symm
  have hlc := mono_cont hl.mono hl.mem hl.surj
  have mθ : ∀ w ∈ Icc t' b, θ w ∈ Icc (0:ℝ) c₂ ∧ u ≤ θ w := fun w hw => by
    have h3 : w ∈ Icc v b := ⟨mt.1.trans hw.1, hw.2⟩
    have h4 := hJ.mv.mono.monotoneOn mt h3 hw.1
    exact ⟨⟨hu0.le.trans h4, (hJ.mv.mem h3).2⟩, hu.2.trans h4⟩
  have mφ : ∀ w ∈ Icc t' b, φ (σ (θ w)) ∈ Icc (φ (σ u)) 1 := fun w hw =>
    ⟨f1.monotoneOn (Ico_subset_Icc_self (smap mu')) (Ico_subset_Icc_self (smap (mθ w hw).1)) (sm.monotoneOn mu' (mθ w hw).1 (mθ w hw).2), (fI (smap (mθ w hw).1)).2.le⟩
  have hmono : StrictMonoOn (fun w => l (φ (σ (θ w)))) (Icc t' b) := fun w hw w' hw' h =>
    hl.mono (mφ w hw) (mφ w' hw') (f1 (Ico_subset_Icc_self (smap (mθ w hw).1)) (Ico_subset_Icc_self (smap (mθ w' hw').1))
      (sm (mθ w hw).1 (mθ w' hw').1 (hJ.mv.mono ⟨mt.1.trans hw.1, hw.2⟩ ⟨mt.1.trans hw'.1, hw'.2⟩ h)))
  have hrun : ∀ w ∈ Icc t' b, translate (ζ : ℂ) (X.run (l (φ (σ (θ w))))) = A.run w := fun w hw => by
    rw [hl.run _ (mφ w hw), eq _ (mθ w hw).1]
    exact hJ.mv.run w ⟨mt.1.trans hw.1, hw.2⟩
  have m0 : t' ∈ Icc t' b := ⟨le_rfl, mt.2⟩
  have hpos : 0 < l (φ (σ (θ t'))) := lt_of_le_of_ne (hsI.1.trans (hl.mem _ (mφ t' m0)).1) fun e => by
    have h3 := hrun t' m0
    rw [← e, hz0, ey] at h3
    exact hy.ne' (N43_3Fin.realPt_injective h3)
  -- the path stays near the cut
  have hin : ∀ a ∈ Icc 0 c₂, ∀ {o : ℝ}, translate (ζ : ℂ) (X.run o) = translate (q : ℂ) (C.run a) → X.run o ∈ pt '' ball (0:ℂ) (R/c + (q - ζ)) := fun a ha o h => by
    have h3 : X.run o = translate ((q - ζ : ℝ) : ℂ) (C.run a) := N5_2L.translate_injective (ζ : ℂ) (h.trans (by rw [tr_tr, sub_add_cancel]))
    rw [h3]
    refine tr_in (sub_pos.2 hζ).le (hJ.small ?_)
    rw [N60_4Fin.part_tr C le_rfl h02 hJ.mv.lt.le]; exact ⟨a, ha, rfl⟩
  have hstay : ∀ o ∈ Icc 0 (l (φ (σ (θ b)))), X.run o ∈ pt '' ball (0:ℂ) (R/c + (q - ζ)) := fun o ho => by
    rcases le_or_gt o s with h3 | h3
    · rcases h3.lt_or_eq with h4 | h4
      · exact hnr o ⟨ho.1, h4.trans_le hs.2⟩
      · rw [h4]; exact hin u mu' (e1.trans e2.symm)
    · have hsub : Icc u c₂ ⊆ Icc 0 c₂ := Icc_subset_Icc hu.1 le_rfl
      have hm1 : ∀ a ∈ Icc u c₂, φ (σ a) ∈ Icc (φ (σ u)) 1 := fun a ha =>
        ⟨f1.monotoneOn (Ico_subset_Icc_self (smap mu')) (Ico_subset_Icc_self (smap (hsub ha))) (sm.monotoneOn mu' (hsub ha) ha.1), (fI (smap (hsub ha))).2.le⟩
      have hct : ContinuousOn (fun a => l (φ (σ a))) (Icc u c₂) :=
        hlc.comp (f2.cont.comp (sc.mono hsub) fun a ha => Ico_subset_Icc_self (smap (hsub ha))) hm1
      obtain ⟨a, ha, rfl⟩ := intermediate_value_Icc mu'.2 hct ⟨by show l (φ (σ u)) ≤ o; rw [hl.left]; exact h3.le, by rw [← hJ.mv.right]; exact ho.2⟩
      refine hin a (hsub ha) ?_
      show translate (ζ : ℂ) (X.run (l (φ (σ a)))) = _
      rw [hl.run _ (hm1 a ha)]; exact eq a (hsub ha)
  refine ⟨_, ⟨?_, hmono, fun w hw => ⟨hpos.trans_le (hmono.monotoneOn m0 hw hw.1), ?_⟩, hrun⟩, hstay⟩
  · exact (hlc.comp (f2.cont.comp (sc.comp ((hJ.mv.cont hvb.le).mono (Icc_subset_Icc mt.1 le_rfl)) fun w hw => (mθ w hw).1) fun w hw => Ico_subset_Icc_self (smap (mθ w hw).1)) fun w hw => mφ w hw)
  · rw [← hl.right]
    exact hl.mono (mφ w hw) ⟨hrI.2.le, le_rfl⟩ (fI (smap (mθ w hw).1)).2

theorem walk_cut {k h : ℝ} (hk : 0 < k) {U : TestFamily} (hU : MarkSet k U) (hS : Rigid k U) {T : TestFamily} {c : ℝ} (hc : 1 < c) {A : Curve} {t q R : ℝ} (hR : 0 < R) {f : Fld (hb q R)}
    {C : Curve} {G : HField} {B : Curve} {v b c₁ c₂ : ℝ} {θ : ℝ → ℝ} (hJ : N72_4Fin.Prb.Jn k h T c A t q R f C G B v b c₁ c₂ θ) (m1 : (fw h, (C, G)) ∈ U) {ζ r : ℝ} (hζ : ζ < q) {X : Curve}
    {g : HField} (m2 : (fw h, (X, g)) ∈ U) (hP : Pt k h U (q - ζ) (X, g)) (hr : R/c < r) (hg : restrictField (hCap r) (moveField hWin ((q - ζ : ℝ) : ℂ) 0 g) = restrictField (hCap r) G)
    {t' y : ℝ} (ht' : t' ∈ Ioo v t) (ey : A.run t' = realPt y) (hy : y < ζ) : ∃ ω, Wlk A ζ X t' b ω := by
  obtain ⟨ω, h, -⟩ := walk_stay hk hU hS hc hR hJ m1 hζ m2 hP hr hg ht' ey hy
  exact ⟨ω, h⟩

end IGBlueprint.Lib.N72_8Fin.Ljr
