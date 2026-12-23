import IGBlueprint.Lib.N40_3FinPerFlw
import IGBlueprint.Lib.N40_3FinPerArc
import IGBlueprint.Lib.N40_3FinRecruit

/-!
# Node 40.3: a run is a strand at its new points

`fl_at_hits`: a represented arc of the path is followed by one ordinary flow line through every time after the arc has left the
open set at its start. `run_new`: so after its last change a run follows an ordinary flow line at every time at which the
source does not collide.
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
open IGBlueprint.Lib.N43_1Fin (Pair Basis Reads RepF)

variable {p : Seed} {F : WPField (sd p.q).r → PlaneRay} {φ : ℝ} {w₀ : ℂ} {hk : flowing p.q} {hG : PlaneGraph (sd p.q)}

theorem fl_at_hits {ι : Type} {w : ι → Window × Window} (hw : Basis (points ⊤) w) {h : PlaneField}
    (H : OwnAll hk hG F φ w₀ w h) {u : ℝ → ℂ} {r v t₀ : ℝ} (ht₀ : t₀ ∈ Ioo r v) {L : Lab} (hL : L.ok ⊤)
    (hc : ContinuousOn (fun t => Complex.exp (u t)) (Icc r v)) (hi : InjOn (fun t => Complex.exp (u t)) (Icc r v))
    (hlog : ∀ t ∈ Icc r v, L.sh.log (Complex.exp (u t)) = u t) {O D : Set ℂ} (hDL : D ⊆ points L.win)
    (hO : ∀ t ∈ Icc t₀ v, Complex.exp (u t) ∉ O)
    (hh : HitsK (sd p.q) 0 rs w (shift (L.sh.field L.win p h) (φ * (sd p.q).σ)) O D
      (arc (fun t => Complex.exp (u t)) r v)) :
    Fl (U := ⊤) hk hG F φ w₀ p h u t₀ := by
  obtain ⟨j, l, hq, hcl, hn⟩ := hh
  have hwL : (w l).2 ≤ L.win := subset_closure.trans (hcl.trans hDL)
  obtain ⟨V, hLV, hae⟩ := H L hL j l (hcl.trans hDL) hq
  set y : Fld (w l).2 := restrictField (w l).2 (L.sh.field L.win p h) with hy
  have hsh : restrictField (w l).2 (shift (L.sh.field L.win p h) (φ * (sd p.q).σ)) = shift y (φ * (sd p.q).σ) :=
    N29_12Fin.restrict_shift hwL _ _
  rw [hsh, cl_shift] at hn
  obtain ⟨e, he, hO'⟩ : ∃ e, RepF (pt '' O) (arc (fun t => Complex.exp (u t)) r v) e ∧
      Own hk hG F φ w₀ V (rs j) (w l) y e := by
    by_contra! hno
    exact hn (hae.mono fun e he h1 => hno e h1 he)
  obtain ⟨f, γ, g, hP, hg, hfy, hfg, T, hT, h1, h2, h3, rfl⟩ := hO'
  have hw12 : ∀ x ∈ points (w l).1, x ∈ points (w l).2 := fun x hx => (hw.pair l).ins.2 (subset_closure hx)
  have hal : ∀ t < T, t ∈ N25_6Fin.Alive (around V (rs j)) γ := fun t ht => by
    obtain ⟨n, hn⟩ := hT; exact ⟨n, ht.le.trans hn⟩
  obtain ⟨r₁, hr₁, hr₁O, a, w', haw, hwT, σ, c1, c2, c3, c4, c5⟩ := fol_of_repO h3 (ht₀.1.trans ht₀.2) hc hi (fun t ht => by
    refine LocArc.shiftBy (hP.arc t (hal t ht)) (rs j) (Eventually.of_forall fun _ => rfl)) he
  have hr₁t : r₁ < t₀ := by
    by_contra! h4
    exact hO r₁ ⟨h4, hr₁.2.le⟩ hr₁O
  have hgm := germ_of_fol (x := fun t => Complex.exp (u t)) (y := fun t => N25_6Fin.posAt (around V (rs j)) γ t + rs j)
    (ς := σ) ⟨c1, c2, c5⟩ ⟨hr₁t, ht₀.2⟩
  set t := σ t₀ with ht'
  have ht : t < T := (c2 ⟨hr₁t.le, ht₀.2.le⟩ ⟨hr₁.2.le, le_rfl⟩ ht₀.2).trans_le (c4.le.trans hwT)
  obtain ⟨T₁, T', htT, -, e, he⟩ := start_proper hP (hg.rd (j + 1)) (hwL.trans hLV) (hfy ▸ hfg) (hw12 _ hq) (hal t ht)
    fun q hq => hw12 _ (h1 q (hq.trans_lt ht))
  have hgm2 := hgm.trans (germ_of_iso e he ⟨t, htT.le⟩ htT)
  set x := Complex.exp (u t₀) with hx
  have hsI : t₀ ∈ Icc r v := ⟨ht₀.1.le, ht₀.2.le⟩
  have hx1 : x ∈ points (w l).2 := by
    have h4 : _ = x := hgm.pos
    rw [← h4]; exact hw12 _ (h1 t ht)
  obtain ⟨L₂, hL₂, hxL, hEq⟩ := exists_lab (l := L.sh) rfl (over_mono hwL hL.over) hx1 (Complex.exp_ne_zero _)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 L₂.win.isOpen x hxL
  obtain ⟨i, q, q', hqq, -, hgm3, him⟩ := hg.cov (j + 1) _ ε hε
  have hpos : ln F φ (sk w₀ (j + 1)) g (e ⟨t, htT.le⟩ : ℝ) = x := hgm2.pos
  rw [hpos] at him
  refine ⟨L₂, g, i, q, q', hL₂.mono le_top, hg, ?_, hxL, ?_, hqq, fun a ha => hball (him ⟨a, ha, rfl⟩),
    hgm2.trans hgm3⟩
  · have h5 := fc_restrict hL₂.le hfg
    rw [hy, restrict_restrict hL₂.le hwL, restrict_restrict hL₂.le le_top,
      restrict_field (hL₂.le.trans hwL) hL.le hL.over, field_eq hEq] at h5
    exact h5
  · rw [← hEq hxL]; exact hlog t₀ hsI

/-- **A run is a strand at every time without a collision of the source.** -/
theorem run_new {K : ℝ} {u : StrictPlan} (hp : p.sector K) (hu : u.valid) (hF : PlaneVersion (sd p.q) F) (w₀ : ℂ) :
    ∀ᵐ x ∂wpField p.r, (run u p x.rep).stages ≠ [] → ∀ t, (∀ i ∈ (run u p x.rep).stages, i.2 < t) →
      (run u p x.rep).e.X t ∈ Ioo 0 (2 * π) →
        Fl (U := ⊤) hk hG F (run u p x.rep).angle w₀ p x.rep (run u p x.rep).e.tipLog t := by
  let G : CircleWord → DiskField → Radial := fun a h => IGBlueprint.jointDisk p.q p.b ((p.C, a), h)
  have hch : Choice p G := choice_jointDisk (p := p) hp.2.2.1.1
  have hw := N43_1Fin.ratW_basis (points (⊤ : Window))
  have h1 : ∀ᵐ x ∂wpField p.r, ∀ φ ∈ (insert u.first {x | x ∈ u.changes.map Prod.snd} : Set ℝ),
      OwnAll hk hG F φ w₀ (N43_1Fin.ratW (points (⊤ : Window))) x.rep :=
    (ae_ball_iff (angles_countable u)).2 fun φ _ => ae_conic_cl hp.2.2.1 hk hG hF φ w₀ hw
  have h2 : ∀ᵐ x ∂wpField p.r, ∀ (L : Lab) (n : ℕ) (q r v : ℚ) (c : ℚ × ℚ) (ρ : ℚ), L.ok ⊤ →
      closure (bl L) ⊆ points (ballWin 0 (n + 1)) → (q : ℝ) < r → (r : ℝ) < v →
      (runF G u p x.rep).stages ≠ [] → (∀ i ∈ (runF G u p x.rep).stages, i.2 ≤ q) →
      Off ((runF G u p x.rep).marks q) → (runF G u p x.rep).e.η q ∈ bl L →
      L.sh.log ((runF G u p x.rep).e.η q) = (runF G u p x.rep).e.tipLog q →
        ArcsO p L (ballWin 0 (n + 1)) (N43_1Fin.ratW (points (⊤ : Window))) (ball (ratC c) ρ) q r v (runF G u p x.rep).e
          (shift x.rep ((runF G u p x.rep).angle * p.σ)) := by
    simp only [ae_all_iff]
    intro L n q r v c ρ hL hV hqr hrv
    refine run_arcsO hp hk hch hu hL hw hV ?_ ?_ hqr hrv isOpen_ball
    · rw [points_ball]; exact mem_ball_self (by positivity)
    · rw [points_ball]; exact isBounded_ball.isCompact_closure
  filter_upwards [h1, h2, run_off hp hch hu, ae_fl hp hch hu, ae_ln N40_2Rep.n40_2_rep hp hu] with x k1 k2 k3 k4 k5
  intro hne t hla hXt
  have hk1 := k1 _ (angle_in (p := p) u x.rep)
  change Fl (U := ⊤) hk hG F (runF G u p x.rep).angle w₀ p x.rep (runF G u p x.rep).e.tipLog t
  change OwnAll hk hG F (runF G u p x.rep).angle w₀ _ x.rep at hk1
  change Ln (runF G u p x.rep) p u.first at k5
  change (runF G u p x.rep).stages ≠ [] at hne
  change ∀ i ∈ (runF G u p x.rep).stages, i.2 < t at hla
  change (runF G u p x.rep).e.X t ∈ Ioo 0 (2 * π) at hXt
  set c := runF G u p x.rep with hc
  have hgp := goodPlane_of_nice k4.gen k4.ne k4.nice
  have hη := N24_5.continuous_η_of_generated k4.gen
  have hexp : ∀ t, Complex.exp (c.e.tipLog t) = c.e.η t := fun t => N29_1.exp_tipLog ((k4.gen t).2.2.2 t le_rfl).2.1 (k4.ne t)
  obtain ⟨L, hL, hx, hlog⟩ := lab_at (c.e.tipLog t)
  have hXc : ∀ᶠ y in 𝓝 t, c.e.X y ∈ Ioo 0 (2 * π) := (N28_1Fin.continuous_X hgp |>.continuousAt).eventually (isOpen_Ioo.mem_nhds hXt)
  have hla' : ∀ᶠ y in 𝓝 t, ∀ i ∈ c.stages, i.2 < y := by
    have h3 : ∀ l : List (ℝ × ℝ), (∀ i ∈ l, i.2 < t) → ∀ᶠ y in 𝓝 t, ∀ i ∈ l, i.2 < y := by
      intro l
      induction l with
      | nil => intro _; exact Eventually.of_forall fun _ i hi => absurd hi List.not_mem_nil
      | cons a l ih =>
        intro h
        filter_upwards [ih fun i hi => h i (List.mem_cons_of_mem _ hi), eventually_gt_nhds (h a List.mem_cons_self)] with y y1 y2 i hi
        rcases List.mem_cons.1 hi with rfl | hi
        · exact y2
        · exact y1 i hi
    exact h3 _ hla
  have h5 := (hXc.and (N29_12Fin.log_near k5.line.cont.continuousAt rfl hL.over hx hlog)).and hla'
  obtain ⟨δ, hδ, h6⟩ := Metric.eventually_nhds_iff.1 h5
  have h7 : ∀ y, t - δ < y → y < t + δ → (c.e.X y ∈ Ioo 0 (2 * π) ∧ Complex.exp (c.e.tipLog y) ∈ points L.win ∧
      L.sh.log (Complex.exp (c.e.tipLog y)) = c.e.tipLog y) ∧ ∀ i ∈ c.stages, i.2 < y := fun y y1 y2 =>
    h6 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  obtain ⟨q, hq1, hq2, hoff, -⟩ := k3 hne (t - δ / 2) (fun i hi => ((h7 (t - δ / 2) (by linarith) (by linarith)).2 i hi).le)
    (δ / 2) (half_pos hδ)
  have hqt : (q : ℝ) < t := by linarith
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hqt
  obtain ⟨v, hv1, hv2⟩ := exists_rat_btwn (show t < t + δ by linarith)
  have hrv : (r : ℝ) < v := hr2.trans hv1
  have hnr : ∀ s t', s < t' → (q : ℝ) ≤ t' → t' < t + δ → c.e.η s ≠ c.e.η t' := fun s t' hst t1 t2 he => by
    have h8 := (h7 t' (by linarith) t2).1.1
    rcases N28_1Fin.collision_of_repeat hgp hst he with h9 | h9
    · exact h8.1.ne' h9
    · exact h8.2.ne h9
  obtain ⟨n, hn1, hn2⟩ := exists_exit k4 v (bl L) isBounded_ball
  have hbl : ∀ y, (q : ℝ) ≤ y → y < t + δ → c.e.η y ∈ bl L := fun y y1 y2 => by
    have := (h7 y (by linarith) y2).1.2.1
    rwa [hexp, L.points_win] at this
  have hz : L.sh.z = 0 := rfl
  -- a rational ball at the start of the arc
  have hK : IsClosed (c.e.η '' Icc t v) := (isCompact_Icc.image hη).isClosed
  have hrK : c.e.η r ∈ (c.e.η '' Icc t v)ᶜ := by
    rintro ⟨y, hy, he⟩
    exact hnr r y (hr2.trans_le hy.1) (hqt.le.trans hy.1) (hy.2.trans_lt hv2) he.symm
  obtain ⟨m, ρ, -, hB, -, hrB⟩ := exists_ratball hK.isOpen_compl hrK (z := c.e.η r + 1) (fun h => by simp at h)
  have h8 := k2 L n q r v m ρ hL hn2 hr1 hrv hne (fun i hi => ((h7 q (by linarith) (by linarith)).2 i hi).le) hoff
    (hbl q le_rfl (by linarith))
    (by rw [← hexp]; exact (h7 q (by linarith) (by linarith)).1.2.2) hn1 (fun y hy => ⟨by rw [hz, sub_zero]; exact hbl y hy.1.le (hy.2.trans_lt hv2), by
      rintro (h0 | ⟨s, hs, he⟩)
      · exact k4.ne y h0
      · exact hnr s y (lt_of_le_of_lt hs hy.1) hy.1.le (hy.2.trans_lt hv2) he⟩)
    (by rw [hz, add_zero]; exact hrB) (fun y hy => by
      rw [hz, add_zero]; exact hbl y (hr1.le.trans hy.1) (hy.2.trans_lt hv2))
  have h9 : HitsK (sd p.q) 0 rs (N43_1Fin.ratW (points (⊤ : Window))) (shift (L.sh.field L.win p x.rep) (c.angle * (sd p.q).σ))
      (ball (ratC m) ρ) (bl L) (arc (fun t => Complex.exp (c.e.tipLog t)) r v) := by
    have e1 : (fun t => Complex.exp (c.e.tipLog t)) = fun y => c.e.η y + L.sh.z := by
      funext t; rw [hexp, hz, add_zero]
    have e2 := sheet_zero p hz L.win x.rep (c.angle * p.σ)
    rw [e1]
    change HitsK (sd p.q) 0 rs _ (shift (L.sh.field L.win p x.rep) (c.angle * p.σ)) _ (bl L) _
    rw [← e2]; exact h8
  refine fl_at_hits hw hk1 ⟨hr2, hv1⟩ hL (Complex.continuous_exp.comp k5.line.cont).continuousOn
    (fun s hs t' ht' he => by
      have he' : c.e.η s = c.e.η t' := by rw [← hexp, ← hexp]; exact he
      by_contra hst
      rcases lt_or_gt_of_ne hst with h11 | h11
      · exact hnr s t' h11 (hr1.le.trans ht'.1) (ht'.2.trans_lt hv2) he'
      · exact hnr t' s h11 (hr1.le.trans hs.1) (hs.2.trans_lt hv2) he'.symm)
    (fun t' ht' => (h7 t' (by linarith [ht'.1]) (ht'.2.trans_lt hv2)).1.2.2) (by rw [L.points_win])
    (fun t' ht' h10 => hB h10 ⟨t', ht', (hexp t').symm⟩) h9

end IGBlueprint.Lib.N40_3Fin
