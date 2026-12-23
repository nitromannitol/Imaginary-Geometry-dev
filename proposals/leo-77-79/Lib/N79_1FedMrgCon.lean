import IGBlueprint.Lib.N79_1FedMrgTwn
import IGBlueprint.Lib.N79_1FedMrgTrn
import IGBlueprint.Lib.N79_1FedMrgLin
import IGBlueprint.Lib.N79_1FedRepCrn
import IGBlueprint.Lib.N62_8FinPr
import IGBlueprint.Lib.N43_1Fin
import IGBlueprint.Lib.N43_2FinAsm

/-!
# `MergeStep` of node 79.1: the contact of a line and a ray

`Env k b z d G`: what is used of the field: the rays from `z` and from a dense list `d` are regular, have their flow line heights, and obey the local rule at a
contact without a common incoming arc. `common_arc`: a line which meets the last arc of the landing ray for the first time, and which has not been at the
landing point before, has a common outgoing arc with it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1FedMrg

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N79_1Fed (Lands FirstMeet Along)
open IGBlueprint.Lib.N62_8Fin (Banked)
open IGBlueprint.Lib.N66_1Fin (Seat)
open IGBlueprint.Lib.N28_2Fin (IsPath Twin Fine Fol Co)
open IGBlueprint.Lib.N43_1Fin (half_fits half_greenian)
open IGBlueprint.Lib.N43_2Fin (version isProb_law)

variable {k : ℝ} {b : Steps} {z : ℂ} {d : ℕ → ℂ} {G : HField}

/-- The ray from `z` as a passage. -/
def rayPass (k : ℝ) (b : Steps) (z : ℂ) (G : HField) : Passage := Passage.ray hWin z (halfRay k 0 b z G) k 0

/-- What is used of the field. -/
structure Env (k : ℝ) (b : Steps) (z : ℂ) (d : ℕ → ℂ) (G : HField) : Prop where
  fine : ∀ w, (w = z ∨ w ∈ range d) → Fine (around hWin w) (halfRay k 0 b w G)
  seat : ∀ w, (w = z ∨ w ∈ range d) → ∀ s ∈ (rayPass k b w G).I, Seat k G (rayPass k b w G) s
  rule : ∀ j, ∀ s ∈ (rayPass k b z G).I, ∀ t ∈ (rayPass k b (d j) G).I, (rayPass k b z G).pos s = (rayPass k b (d j) G).pos t →
    ¬ (rayPass k b z G).sameIn (rayPass k b (d j) G) s t → ∃ (A C : Passage) (s' t' : ℝ), Twin (rayPass k b z G) A s s' ∧ Twin (rayPass k b (d j) G) C t t' ∧ A.rule C k s' t'

theorem ae_env (hk : flowing k) (hb : b.valid) (hz : z ∈ H) (hd : denseList hWin d) : ∀ᵐ G ∂b.law, Env k b z d G := by
  have hdH : ∀ i, d i ∈ H := fun i => hd.1 ⟨i, rfl⟩
  let w : Option ℕ → ℂ := fun i => i.elim z d
  have hw : ∀ i, w i ∈ H := fun i => by cases i <;> [exact hz; exact hdH _]
  have hlaw : (Background.proper hWin b.mean).law = b.law := ite_eq_right half_greenian.2.1
  have hS : SameField (.proper hWin b.mean) k b.law w (fun _ => 0) id fun h i => halfRay k 0 b (w i) h :=
    ⟨hk, half_fits hb, isProb_law hk hb, ⟨aemeasurable_id, by rw [hlaw]; exact Measure.map_id⟩, fun i => (version hk hb (hw i)).2⟩
  filter_upwards [N66_1Fin.ray_seat hS, N62_8Fin.pairStepE hk _ _ _ _ _ _ hS (fun _ => univ) fun _ _ => Eventually.of_forall fun _ => trivial] with G g1 g2
  have hsel : ∀ v, (v = z ∨ v ∈ range d) → ∃ i, w i = v := by
    rintro v (rfl | ⟨j, rfl⟩)
    · exact ⟨none, rfl⟩
    · exact ⟨some j, rfl⟩
  refine ⟨fun v hv => ?_, fun v hv => ?_, fun j s hs t ht h1 h2 => ?_⟩
  · obtain ⟨i, rfl⟩ := hsel v hv; exact (g1 i).1
  · obtain ⟨i, rfl⟩ := hsel v hv; exact (g1 i).2
  · obtain ⟨-, -, g3⟩ := g2 none (some j)
    obtain ⟨A, C, s', t', O, -, -, T1, T2, -, hr, -⟩ := g3 s hs t ht h1 h2
    exact ⟨A, C, s', t', T1, T2, hr⟩

variable {v : Passage} {u t x₀ w y τ r : ℝ} {e : Side} {L : Curve} {S : ℝ → ℝ → ℝ}

/-- **The common arc after the first contact.** -/
theorem common_arc (hk : flowing k) (E : Env k b z d G) (hv : Lands k b G z v u t x₀ w e) (hL : Turns k G L y S)
    (hR : ∀ t ∈ Ioo (0:ℝ) 1, L.run t ∈ half → ∃ j τ, N62_6Fin.Ride (fun s => value (L.run s)) (N43_2Fin.Xr k 0 b (d j) G) (N43_2Fin.Lv k 0 b (d j) G) t τ)
    (hside : y - x₀ ∈ e.ray) (hf : FirstMeet L v u t τ r) (hoff : ∀ σ ∈ Ico 0 τ, L.run σ ≠ pt x₀) :
    Co v.pos (fun s => value (L.run s)) r τ := by
  obtain ⟨hτ, hr, hm, hfirst⟩ := hf
  have hχ : 0 < chi k := N43_1Fin.chi_pos hk
  obtain ⟨⟨f, f1, f2, f3⟩, hbk⟩ := hv.along
  set a := rayPass k b z G with ha
  have hF := E.fine z (.inl rfl)
  have pa : IsPath a := N28_2Fin.Fine.isPath (p := .flow k 0 0) (θ := 0) (j := 0) hF
  have oa : ∀ w', (rayPass k b w' G).offset = 0 := fun w' => by
    show -0 * (Seed.flow k 0 0).σ - ((0 : ℤ) : ℝ) * (Seed.flow k 0 0).r = 0; push_cast; ring
  have hfp : ∀ s ∈ Ico u t, f s ∈ a.I ∧ a.pos (f s) = v.pos s := fun s hs => by
    obtain ⟨h1, h2⟩ := f3 s hs
    exact ⟨h1, (h2.trans (hF.atPoint_eq (p := .flow k 0 0) (θ := 0) (j := 0) h1)).symm⟩
  have hvH : ∀ s ∈ Ico u t, 0 < (v.pos s).im := fun s hs => by
    have h1 := (hfp s hs).1
    have e1 : a.pos (f s) = _ := hF.pos_eq h1
    rw [← (hfp s hs).2, e1]
    exact N25_6Fin.mem_around_hWin.1 (hF.walks.pos_mem h1)
  -- the arc as a passage
  set x : Passage := ⟨Ioo u t, v.pos, v.arg, 0⟩ with hx
  have px : IsPath x := path_of (hv.cont.mono Ioo_subset_Icc_self) (N27_5.liftedSecants_mono Ioo_subset_Icc_self hv.lift)
  have i1 : Icc ((u + r) / 2) ((r + t) / 2) ⊆ Ioo u t := fun s hs => ⟨by linarith [hs.1, hr.1], by linarith [hs.2, hr.2]⟩
  have T1 : Twin x a r (f r) := by
    refine ride_twin (u := (u + r) / 2) (t := (r + t) / 2) hχ px pa (oa z).symm ⟨by linarith [hr.1], by linarith [hr.2]⟩ i1
      ⟨f2.mono (i1.trans Ioo_subset_Ico_self), f1.mono (i1.trans Ioo_subset_Ico_self), fun s hs => (hfp s (Ioo_subset_Ico_self (i1 hs))).2⟩
      (fun s hs => (hfp s (Ioo_subset_Ico_self (i1 hs))).1) (hvH r (Ioo_subset_Ico_self hr))
      (banked_cut (Ioo_subset_Icc_self.trans hv.sub) hv.zero (hbk r hr)) (E.seat z (.inl rfl) _ (hfp r (Ioo_subset_Ico_self hr)).1)
  -- the line as a passage
  have hLτ : value (L.run τ) = v.pos r := by rw [hm, N79_1Cross.value_pt]
  have hLH : 0 < (value (L.run τ)).im := by rw [hLτ]; exact hvH r (Ioo_subset_Ico_self hr)
  obtain ⟨j, ρ, ε, hε, σ, hσ, hFol, hσL⟩ := hR τ hτ (by rw [hm]; exact ⟨_, hvH r (Ioo_subset_Ico_self hr), rfl⟩)
  have hFj := E.fine (d j) (.inr ⟨j, rfl⟩)
  set c := rayPass k b (d j) G with hc
  have pc : IsPath c := N28_2Fin.Fine.isPath (p := .flow k 0 0) (θ := 0) (j := 0) hFj
  set x' := linePass L S with hx'
  have px' : IsPath x' := path_of (hL.cont.mono Ioo_subset_Ico_self) (N27_5.liftedSecants_mono Ioo_subset_Ico_self hL.secants)
  set δ := min ε (min (τ / 2) ((1 - τ) / 2)) with hδ
  have δ0 : 0 < δ := lt_min hε (lt_min (by linarith [hτ.1]) (by linarith [hτ.2]))
  have δ1 : δ ≤ ε := min_le_left _ _
  have δ2 : δ ≤ τ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have δ3 : δ ≤ (1 - τ) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have i2 : Icc (τ - δ) (τ + δ) ⊆ Icc (τ - ε) (τ + ε) := Icc_subset_Icc (by linarith) (by linarith)
  have T2 : Twin x' c τ (σ τ) := by
    refine ride_twin (u := τ - δ) (t := τ + δ) hχ px' pc (oa (d j)).symm ⟨by linarith, by linarith⟩
      (fun s hs => ⟨by linarith [hs.1, hτ.1], by linarith [hs.2, hτ.2]⟩)
      ⟨hFol.cont.mono i2, hFol.mono.mono i2, fun s hs => ?_⟩ (fun s hs => (hσL s (i2 hs)).1) hLH (hL.banked τ hτ hLH)
      (E.seat (d j) (.inr ⟨j, rfl⟩) _ (hσL τ (i2 ⟨by linarith, by linarith⟩)).1)
    have e1 : c.pos (σ s) = _ := hFj.pos_eq (hσL s (i2 hs)).1
    rw [e1]; exact hFol.pos s (i2 hs)
  have hsame : ¬ a.sameIn c (f r) (σ τ) := fun h => by
    obtain ⟨u₁, hu₁, v₁, hv₁, l1, l2, h3⟩ := N28_2Fin.sameIn_tr T1.symm T2.symm h
    have h4 := N28_2Fin.arc_start l1.le l2.le (α := v.pos) (β := fun s => value (L.run s)) (hv.cont.mono fun s hs => ⟨hu₁.1.le.trans hs.1, hs.2.trans hr.2.le⟩)
      (hL.cont.mono fun s hs => ⟨hv₁.1.le.trans hs.1, hs.2.trans_lt hτ.2⟩) h3
    refine hfirst v₁ ⟨hv₁.1.le, l2⟩ u₁ ⟨hu₁.1.le, l1.trans hr.2⟩ ?_
    rw [h4, N79_1Cross.pt_value (hL.finite v₁ ⟨hv₁.1.le, hv₁.2⟩)]
  obtain ⟨A, C, s', t', T3, T4, hrule⟩ := E.rule j (f r) (hfp r (Ioo_subset_Ico_self hr)).1 (σ τ) T2.hb
    (by rw [← ha, ← hc, T1.pos, T2.pos]; exact hLτ.symm) hsame
  obtain ⟨⟨e', D, hsig⟩, h2, -⟩ := hrule
  have hD0 : D = 0 := by
    obtain ⟨-, F, hF1, ⟨hF2, -⟩, m, n, ⟨hm1, hn1⟩, hD⟩ := N28_2Fin.signed_tr T1.symm T2.symm (N28_2Fin.signed_tr T3.symm T4.symm hsig)
    obtain ⟨hF3, hF4, N, hN, hF5, hF6⟩ := hF1
    have W : Two (fun s => value (L.run s)) v.pos S v.arg τ r t y x₀ e := by
      have i3 : Icc 0 τ ⊆ Ico (0:ℝ) 1 := fun s hs => ⟨hs.1, hs.2.trans_lt hτ.2⟩
      have i4 : Icc r t ⊆ Icc u t := Icc_subset_Icc_left hr.1.le
      refine ⟨hτ.1, hr.2, hL.cont.mono i3, hv.cont.mono i4, N27_5.liftedSecants_mono i3 hL.secants, N27_5.liftedSecants_mono i4 hv.lift, hLτ,
        fun s hs s' hs' h => ?_, by show value (L.run 0) = _; rw [hL.start, N79_1Cross.value_pt], hv.last, fun s hs => hL.upper s (i3 hs),
        fun s hs => hvH s ⟨hr.1.le.trans hs.1, hs.2⟩, fun s hs => hL.norm s ⟨hs.1, hs.2.trans_lt hτ.2⟩, hside, hv.turn r ⟨hr.1.le, hr.2⟩⟩
      have h5 : L.run s = pt (v.pos s') := by
        rw [← h]; exact (N79_1Cross.pt_value (hL.finite s (i3 ⟨hs.1, hs.2.le⟩))).symm
      rcases hs'.2.eq_or_lt with h6 | h6
      · rw [h6, hv.last] at h5; exact hoff s hs h5
      · exact hfirst s hs s' ⟨hr.1.le.trans hs'.1, h6⟩ h5
    have hrN := mem_of_mem_nhds hN
    have hnm := W.gap_zero hF3 hF4 (e' := e') (m := m) (n := n) (by
        filter_upwards [nhdsWithin_le_nhds hN, self_mem_nhdsWithin] with s h3 h4
        refine ⟨hF6 s h3, ?_⟩
        have h5 : (F.F (v.pos r)).re < (F.F (v.pos s)).re := hF5 hrN h3 h4
        rwa [show F.F (v.pos r) = 0 from hF4, Complex.zero_re] at h5) hF2 hm1 hn1
    rw [hD, hnm]
    show (0:ℝ) - 0 + ((m - m : ℤ) : ℝ) * period k = 0
    simp
  have hout := ((h2 e' D hsig).2.2.2.1).1 (by rw [hD0, mul_zero])
  have h3 := N28_2Fin.out_tr T1.symm T2.symm (N28_2Fin.out_tr T3.symm T4.symm hout)
  exact (N28_2Fin.sameOut_iff px px' hr hτ).1 (N27_5Fin.sameOut_of_matchedOut h3)

end IGBlueprint.Lib.N79_1FedMrg
