import IGBlueprint.Lib.N40_3FinRecOff
import IGBlueprint.Lib.N40_3FinRecFl
import IGBlueprint.Lib.N40_3FinSpl
import IGBlueprint.Lib.N28_1FinStop

/-!
# Node 40.3: `RecruitPart`

`recruitPart`: at some times arbitrarily soon after its last change a run follows an ordinary flow line.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped Real

namespace IGBlueprint.Lib.N40_3Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N40_2Rep (run runF Choice choice_jointDisk)
open IGBlueprint.Lib.N27_5Fin (HitsK sheetF)

/-- On a sheet with centre `0` the field is the field of the sheet. -/
theorem sheet_zero (p : Seed) {l : Sheet} (hl : l.z = 0) (B : Window) (f : PlaneField) (c : ℝ) :
    sheetF p l 0 B (shift f c) = shift (l.field B p f) c := by
  unfold sheetF
  rw [hl, neg_zero, N29_12Fin.move_zero le_top, N29_12Fin.restrict_shift le_top]
  have h1 : shift (shift (restrictField B f) c) 0 = shift (restrictField B f) c :=
    N25_2.fld_ext fun φ => by rw [N25_2Pin.shift_apply]; ring
  have h2 : regular B (fun _ : ℂ => ((0 : ℤ) : ℝ) * p.r) = 0 := by
    simp only [Int.cast_zero, zero_mul]
    exact N25_2.regular_zero B
  rw [h1, h2, add_zero, N29_12Fin.field_shift le_rfl]
  congr 1
  show restrictField B (restrictField B f) + _ = _
  rw [restrict_restrict le_rfl le_top]; rfl

/-- A compact part of a ray is before the exit of a large ball. -/
theorem exists_exit {e : PlaneRay} (h : N40_2RepGrm.Fl e) (v : ℝ) (B : Set ℂ) (hB : Bornology.IsBounded B) :
    ∃ n : ℕ, v ≤ e.exitTime (ballWin 0 (n + 1)) ∧ closure B ⊆ points (ballWin 0 (n + 1)) := by
  have hc := N24_5.continuous_η_of_generated h.gen
  obtain ⟨T, hT⟩ := (h.tendsto.eventually (ball_mem_nhds (0 : ℂ) one_pos)).exists_forall_of_atBot
  obtain ⟨R, hR⟩ := (isCompact_Icc (a := T) (b := v)).image hc |>.isBounded.exists_norm_le
  obtain ⟨R', hR'⟩ := hB.closure.exists_norm_le
  obtain ⟨n, hn⟩ := exists_nat_ge (max R R')
  have hcpt : IsCompact (closure (points (ballWin 0 (n + 1 : ℝ)))) := by
    rw [points_ball]; exact isBounded_ball.isCompact_closure
  have h0 : (0 : ℂ) ∈ points (ballWin 0 (n + 1 : ℝ)) := by
    rw [points_ball]; exact mem_ball_self (by positivity)
  refine ⟨n, ?_, fun x hx => ?_⟩
  · by_contra! hlt
    have h1 := (h.lv h0 hcpt).1
    refine h1 ?_
    rw [points_ball, mem_ball_zero_iff]
    set s := e.exitTime (ballWin 0 (n + 1 : ℝ))
    rcases le_total s T with h2 | h2
    · have := hT s h2
      rw [dist_zero_right] at this
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      linarith
    · have := hR _ ⟨s, ⟨h2, hlt.le⟩, rfl⟩
      linarith [le_max_left R R']
  · rw [points_ball, mem_ball_zero_iff]
    linarith [hR' x hx, le_max_right R R']

theorem recruitPart : RecruitPart := by
  intro K p u hp hu hk hG F hF w₀
  let G : CircleWord → DiskField → Radial := fun a h => IGBlueprint.jointDisk p.q p.b ((p.C, a), h)
  have hch : Choice p G := choice_jointDisk (p := p) hp.2.2.1.1
  have hw := N43_1Fin.ratW_basis (points (⊤ : Window))
  have h1 : ∀ᵐ x ∂wpField p.r, ∀ φ ∈ (insert u.first {x | x ∈ u.changes.map Prod.snd} : Set ℝ),
      OwnAll hk hG F φ w₀ (N43_1Fin.ratW (points (⊤ : Window))) x.rep :=
    (ae_ball_iff (angles_countable u)).2 fun φ _ => ae_conic_cl hp.2.2.1 hk hG hF φ w₀ hw
  have h2 : ∀ᵐ x ∂wpField p.r, ∀ (L : Lab) (n : ℕ) (q r v : ℚ), L.ok ⊤ → closure (bl L) ⊆ points (ballWin 0 (n + 1)) →
      (q : ℝ) < r → (r : ℝ) < v →
      (runF G u p x.rep).stages ≠ [] → (∀ i ∈ (runF G u p x.rep).stages, i.2 ≤ q) →
      Off ((runF G u p x.rep).marks q) → (runF G u p x.rep).e.η q ∈ bl L →
      L.sh.log ((runF G u p x.rep).e.η q) = (runF G u p x.rep).e.tipLog q →
        Arcs p L (ballWin 0 (n + 1)) (N43_1Fin.ratW (points (⊤ : Window))) q r v (runF G u p x.rep).e
          (shift x.rep ((runF G u p x.rep).angle * p.σ)) := by
    simp only [ae_all_iff]
    intro L n q r v hL hV hqr hrv
    refine run_arcs hp hk hch hu hL hw hV ?_ ?_ hqr hrv
    · rw [points_ball]; exact mem_ball_self (by positivity)
    · rw [points_ball]; exact isBounded_ball.isCompact_closure
  filter_upwards [h1, h2, run_off hp hch hu, ae_fl hp hch hu, ae_ln N40_2Rep.n40_2_rep hp hu] with x k1 k2 k3 k4 k5
  intro a ha hla ε hε
  have hk1 := k1 _ (angle_in (p := p) u x.rep)
  change ∃ t ∈ Ioo a (a + ε), Fl (U := ⊤) hk hG F (runF G u p x.rep).angle w₀ p x.rep (runF G u p x.rep).e.tipLog t
  change OwnAll hk hG F (runF G u p x.rep).angle w₀ _ x.rep at hk1
  change Ln (runF G u p x.rep) p u.first at k5
  change ∃ i ∈ (runF G u p x.rep).stages, i.2 = a at ha
  change ∀ i ∈ (runF G u p x.rep).stages, i.2 ≤ a at hla
  set c := runF G u p x.rep with hc
  have hne : c.stages ≠ [] := by obtain ⟨i, hi, -⟩ := ha; exact List.ne_nil_of_mem hi
  obtain ⟨q, hq1, hq2, hoff, hX⟩ := k3 hne a hla ε hε
  have hgp := goodPlane_of_nice k4.gen k4.ne k4.nice
  have hη := N24_5.continuous_η_of_generated k4.gen
  have hexp : ∀ t, Complex.exp (c.e.tipLog t) = c.e.η t := fun t => N29_1.exp_tipLog ((k4.gen t).2.2.2 t le_rfl).2.1 (k4.ne t)
  obtain ⟨L, hL, hx, hlog⟩ := lab_at (c.e.tipLog q)
  have hXc : ∀ᶠ y in 𝓝 (q : ℝ), c.e.X y ∈ Ioo 0 (2 * π) := (N28_1Fin.continuous_X hgp |>.continuousAt).eventually (isOpen_Ioo.mem_nhds hX)
  have h5 := (hXc.and (N29_12Fin.log_near k5.line.cont.continuousAt rfl hL.over hx hlog)).and (eventually_lt_nhds hq2)
  obtain ⟨δ, hδ, h6⟩ := Metric.eventually_nhds_iff.1 h5
  have h7 : ∀ y, (q : ℝ) ≤ y → y < q + δ → (c.e.X y ∈ Ioo 0 (2 * π) ∧ Complex.exp (c.e.tipLog y) ∈ points L.win ∧
      L.sh.log (Complex.exp (c.e.tipLog y)) = c.e.tipLog y) ∧ y < a + ε := fun y y1 y2 =>
    h6 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show (q : ℝ) < q + δ by linarith)
  obtain ⟨v, hv1, hv2⟩ := exists_rat_btwn hr2
  have hnr : ∀ s t, s < t → (q : ℝ) ≤ t → t < q + δ → c.e.η s ≠ c.e.η t := fun s t hst t1 t2 he => by
    have h8 := (h7 t t1 t2).1.1
    rcases N28_1Fin.collision_of_repeat hgp hst he with h9 | h9
    · exact h8.1.ne' h9
    · exact h8.2.ne h9
  obtain ⟨n, hn1, hn2⟩ := exists_exit k4 v (bl L) isBounded_ball
  have hbl : ∀ y, (q : ℝ) ≤ y → y < q + δ → c.e.η y ∈ bl L := fun y y1 y2 => by
    have := (h7 y y1 y2).1.2.1
    rwa [hexp, L.points_win] at this
  have hz : L.sh.z = 0 := rfl
  have h8 := k2 L n q r v hL hn2 hr1 hv1 hne (fun i hi => (hla i hi).trans hq1.le) hoff (hbl q le_rfl (by linarith))
    (by rw [← hexp]; exact hlog) hn1 (fun y hy => ⟨by rw [hz, sub_zero]; exact hbl y hy.1.le (hy.2.trans_lt hv2), by
      rintro (h0 | ⟨s, hs, he⟩)
      · exact k4.ne y h0
      · exact hnr s y (lt_of_le_of_lt hs hy.1) hy.1.le (hy.2.trans_lt hv2) he⟩)
    (by rw [hz, add_zero]; exact hbl r hr1.le hr2) (fun y hy => by
      rw [hz, add_zero]; exact hbl y (hr1.le.trans hy.1) (hy.2.trans_lt hv2))
  have h9 : HitsK (sd p.q) 0 rs (N43_1Fin.ratW (points (⊤ : Window))) (shift (L.sh.field L.win p x.rep) (c.angle * (sd p.q).σ))
      (bl L) (bl L) (arc (fun t => Complex.exp (c.e.tipLog t)) r v) := by
    have e1 : (fun t => Complex.exp (c.e.tipLog t)) = fun y => c.e.η y + L.sh.z := by
      funext t; rw [hexp, hz, add_zero]
    have e2 := sheet_zero p hz L.win x.rep (c.angle * p.σ)
    rw [e1]
    change HitsK (sd p.q) 0 rs _ (shift (L.sh.field L.win p x.rep) (c.angle * p.σ)) (bl L) (bl L) _
    rw [← e2]; exact h8
  obtain ⟨t, ht, h10⟩ := fl_of_hits hw hk1 hv1 hL (Complex.continuous_exp.comp k5.line.cont).continuousOn
    (fun s hs t ht he => by
      have he' : c.e.η s = c.e.η t := by rw [← hexp, ← hexp]; exact he
      by_contra hst
      rcases lt_or_gt_of_ne hst with h11 | h11
      · exact hnr s t h11 (hr1.le.trans ht.1) (ht.2.trans_lt hv2) he'
      · exact hnr t s h11 (hr1.le.trans hs.1) (hs.2.trans_lt hv2) he'.symm)
    (fun t ht => (h7 t (hr1.le.trans ht.1) (ht.2.trans_lt hv2)).1.2.2) (by rw [L.points_win])
    (fun t ht => by rw [hexp]; exact hbl t (hr1.le.trans ht.1) (ht.2.trans_lt hv2)) h9
  exact ⟨t, ⟨by linarith [ht.1], by linarith [ht.2, (h7 v (by linarith) hv2).2]⟩, h10⟩

end IGBlueprint.Lib.N40_3Fin

