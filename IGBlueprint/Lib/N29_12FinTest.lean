import IGBlueprint.Lib.N29_12FinFlow
import IGBlueprint.Lib.N29_12FinGrid

/-!
# Node 29.12: conic rays below the threshold

`ht`: the helper test, the stopped traces are read by the plane maps and the field of the helper
agrees with a good plane field on every rational window. It is typical (`typical_ht`). Hence the
frozen 28.2 recruits a strand at every time of a conic ray (`fl_of_helper`, `ae_conic_fl`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N29_12Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N25_1Fin (Rg mem_around)

variable {k : ℝ}

/-- The field of a helper, moved back to its window. -/
def bkf {V : Window} {z : ℂ} (c : ℝ) (y : Fld (around V z)) : Fld V := moveField V (-z) (-c) y

/-- Every rational window sees a good plane field. -/
def Seen (k : ℝ) (Q : PlaneField → Prop) {V : Window} (f : Fld V) : Prop :=
  ∀ b, insideCompactly (cw b) V → (points (cw b)).Nonempty →
    ∃ g, Q g ∧ fieldCongr (sd k).r (restrictField (cw b) f) (restrictField (cw b) g)

theorem ae_seen (hk : flowing k) {Q : PlaneField → Prop} (hQ : ∀ᵐ g ∂plaw (sd k), Q g)
    {V : Window} (hV : Greenian V) : ∀ᵐ f ∂gffLaw V 0, Seen k Q f := by
  refine ae_all_iff.2 fun b => ?_
  by_cases h : insideCompactly (cw b) V ∧ (points (cw b)).Nonempty
  swap
  · exact ae_of_all _ fun _ h1 h2 => absurd ⟨h1, h2⟩ h
  let q : Fld (cw b) → Prop :=
    fun H => ∃ g, Q g ∧ fieldCongr (sd k).r H (restrictField (cw b) g)
  have h1 : ∀ᵐ g ∂plaw (sd k), q (pf k (cw b) g) :=
    hQ.mono fun g hg => ⟨g, hg, fc_symm (pf_congr hk h.2 g)⟩
  have h2 := ae_local hk hV (m := 0) (fun _ _ => InnerProductSpace.harmonicAt_const 0) h.1 h.2 h1
  exact h2.mono fun f ⟨g, a, c⟩ _ _ => ⟨g, a, fc_trans (pf_congr hk h.2 f) c⟩

/-- The helper test. -/
def ht (hk : flowing k) (hG : PlaneGraph (sd k)) (Q : ℝ → PlaneField → Prop) : HelperTest :=
  fun V w θ => {y | IsCompact (closure (points V)) →
    y ∈ hb hk hG V w θ ∧ Seen k (Q θ) (bkf (θ * chi k) y.2)}

theorem typical_ht (hk : flowing k) (hG : PlaneGraph (sd k)) {Q : ℝ → PlaneField → Prop}
    (hQ : ∀ θ, ∀ᵐ g ∂plaw (sd k), Q θ g) : typicalHelper k (ht hk hG Q) := by
  intro V w θ hw hV hVc
  by_cases hcpt : IsCompact (closure (points V))
  swap
  · exact ae_of_all _ fun _ h => absurd h hcpt
  have hVt : V ≠ ⊤ := by
    rintro rfl
    rw [show points (⊤ : Window) = univ from rfl, closure_univ] at hcpt
    exact noncompact_univ ℂ hcpt
  have h1 := typical_hb hk hG V w θ hw hV hVc
  have hm : Harmonic (points V) (0 : ℂ → ℝ) := fun _ _ => InnerProductSpace.harmonicAt_const 0
  have hU := N30_2Around.properData_around (m := 0) (z := w) (θ * chi k) hV hVt hVc hm hw
  have em : (fun u : ℂ => (0 : ℂ → ℝ) (u + w) + θ * chi k) = fun _ => θ * chi k := by
    funext u; exact zero_add _
  have E := N25_1Fin.exitLaws_of N22_1Fin.n22_1_of (good hk) hU
  rw [em] at E
  have h2 : ∀ᵐ f ∂gffLaw V 0, Seen k (Q θ) f := ae_seen hk (hQ θ) hV
  have hs1 : StandardBorelSpace (Fld V) := LQGMetric.standardBorelSpace_distOn V
  have hs2 : StandardBorelSpace (Fld (around V w)) := LQGMetric.standardBorelSpace_distOn _
  have hprob : IsProbabilityMeasure (gffLaw V 0) := N25_2.isProbabilityMeasure_gffLaw hV.2
    (continuousOn_const.locallyIntegrableOn V.isOpen.measurableSet)
  have h3 : ∀ᵐ y ∂(gffLaw V 0).map (moveField (around V w) w (θ * chi k)),
      Seen k (Q θ) (bkf (θ * chi k) y) :=
    ae_map_of_ae (measurable_moveField around_maps)
      (p := fun y => Seen k (Q θ) (bkf (θ * chi k) y)) (h2.mono fun f hf => by
        show Seen k (Q θ) (moveField V (-w) (-(θ * chi k)) (moveField (around V w) w (θ * chi k) f))
        rw [move_back_self]; exact hf)
  rw [moveField_law (m := 0) hV continuousOn_const, em, ← maximal_snd E] at h3
  filter_upwards [h1, ae_of_ae_map measurable_snd.aemeasurable h3] with y y1 y2 _
  exact ⟨y1, y2⟩

variable {F : WPField (sd k).r → PlaneRay} {hk : flowing k} {hG : PlaneGraph (sd k)}

/-- The data of a helper which passes the test. -/
theorem pd_of_ht {V : Window} {z : ℂ} {θ : ℝ} {y : MaxPair (around V z)}
    (h : y ∈ hb hk hG V z θ) (hV : IsCompact (closure (points V))) :
    Pd hk hG θ z (bkf (θ * chi k) y.2 : Fld V) y.1 := by
  obtain ⟨h1, h2, h3⟩ := h hV
  refine ⟨h1, h2, fun a b hP hb => ?_⟩
  have : moveField (around V z) z (θ * (sd k).σ) (bkf (θ * chi k) y.2 : Fld V) = y.2 := move_forth _
  rw [this]; exact h3 a b hP hb

theorem restrict_moveField {U V O : Window} {z : ℂ} {c : ℝ} (hOV : O ≤ V)
    (hV : ∀ w ∈ points V, w + z ∈ points U) (h : Fld U) :
    restrictField O (moveField V z c h) = moveField O z c h := by
  rw [← move_restrict le_rfl hOV hV fun w hw => hV w (hOV hw), restrict_self]

/-- A label around a point of a sheet. -/
theorem exists_lab {N : Window} {l : Sheet} (hlz : l.z = 0) (hl : l.over N) {x : ℂ}
    (hx : x ∈ points N) (hx0 : x ≠ 0) :
    ∃ L : Lab, L.ok N ∧ x ∈ points L.win ∧ EqOn l.log L.sh.log (points L.win) := by
  obtain ⟨q, ρ, hρ, h1, h2, h3⟩ := exists_ratball4 N.isOpen hx hx0
  have hρ2 : (0 : ℝ) < ((ρ / 2 : ℚ) : ℝ) := by push_cast; linarith
  have hρ3 : ((ρ / 2 : ℚ) : ℝ) < ρ := by push_cast; linarith
  have hsub : Metric.closedBall (ratC q) ((ρ / 2 : ℚ) : ℝ) ⊆ Metric.ball (ratC q) ρ :=
    Metric.closedBall_subset_ball hρ3
  have hw : ballWin (ratC q) ((ρ / 2 : ℚ) : ℝ) ≤ N := fun w hw => by
    have hw' : w ∈ points (ballWin (ratC q) ((ρ / 2 : ℚ) : ℝ)) := hw
    rw [points_ball] at hw'
    exact h1 (Metric.ball_subset_closedBall (hsub (Metric.ball_subset_closedBall hw')))
  obtain ⟨n, hn⟩ := exists_label (q := ratC q) hρ2
    (fun h => h2 (hsub (Metric.ball_subset_closedBall h))) hlz (over_mono hw hl)
  refine ⟨⟨q, ρ / 2, n⟩, ⟨hρ2, fun w hw' => ⟨h1 (Metric.ball_subset_closedBall (hsub hw')),
    fun h => h2 (h ▸ hsub hw')⟩⟩, ?_, hn⟩
  show x ∈ points (ballWin (ratC q) ((ρ / 2 : ℚ) : ℝ))
  rw [points_ball]
  exact Metric.ball_subset_ball (by push_cast; linarith) h3

theorem Lab.ok.mono {L : Lab} {N U : Window} (h : L.ok N) (hN : N ≤ U) : L.ok U :=
  ⟨h.1, fun _ hw => ⟨hN (h.2 hw).1, (h.2 hw).2⟩⟩

/-- **A recruited helper is a strand.** -/
theorem fl_of_helper {p : Seed} {hk : flowing p.q} {hG : PlaneGraph (sd p.q)}
    {F : WPField (sd p.q).r → PlaneRay} {w : ℂ} {H : PlaneField} {α : ℝ} {m : ℤ} {γ : Ray}
    {e : PlaneRay} {j : ℤ} (hn : Nice e) (hγ : γ = (e.addIndex j).sequence) {s : ℝ}
    (Hh : helperAt (U := ⊤) H γ p α s m rs (ht hk hG fun θ g => Gd hk hG F θ w g)) :
    Fl hk hG F (α + m * p.r / p.σ) w p H (line e (j + m)) s := by
  obtain ⟨V, O, l, i, hV, hVc, hVU, hOV, hOc, hlz, hl, hm, hzi, y, hy, hfield, r, t, u, v, hrs, hst,
    hI, hfr, hear, hag⟩ := Hh
  set β := α + m * p.r / p.σ with hβ
  obtain ⟨hyb, hseen⟩ := hy hVU.1
  have hPd := pd_of_ht hyb hVU.1
  set f : Fld V := bkf (β * chi p.q) y.2 with hf
  have hOVle : O ≤ V := subset_closure.trans hOV.2
  have hfO : restrictField O f = l.field O p H := by
    rw [← hfield, hf, bkf, neg_mul]
    exact restrict_moveField hOVle maps_around _
  set c := Passage.ray V (rs i) y.1 p.q β with hc
  have hfi := hPd.fine
  have hvI : v ∈ c.I := hfr.2.1 ⟨hfr.1.le, le_rfl⟩
  have hvA : v ∈ N25_6Fin.Alive (around V (rs i)) y.1 := hvI
  have hcpos : ∀ q ∈ c.I, c.pos q = N25_6Fin.posAt (around V (rs i)) y.1 q + rs i := fun q hq =>
    hfi.pos_eq hq
  obtain ⟨n, hvn, -, hpos⟩ := hfi.at_live hvA
  -- a rational window around the past of the helper
  set K : Set ℂ := (fun q => q + rs i) '' (y.1 n).trace v with hK
  have hKO : K ⊆ points O := by
    rintro _ ⟨_, rfl | ⟨q, hq, rfl⟩, rfl⟩
    · show 0 + rs i ∈ points O
      rwa [zero_add]
    · have hqI : q ∈ c.I := low_alive hvA hq
      have : c.pos q ∈ points O := hear (subset_closure ⟨q, ⟨hqI, hq⟩, rfl⟩)
      rw [hcpos q hqI, hpos q hq] at this
      exact this
  have hadd : Continuous fun q : ℂ => q + rs i := continuous_id.add continuous_const
  obtain ⟨a, ha1, -, ha3⟩ := exists_cw (((hPd.rg.adm n).compact_trace v).image hadd)
    ((connected_trace (hPd.rg.adm n).tendsto (hPd.rg.adm n).continuous_η v).image _
      hadd.continuousOn) O.isOpen hKO
  have hNO : cw a ≤ O := subset_closure.trans ha3
  have hNV : cw a ≤ V := hNO.trans hOVle
  have hzN : rs i ∈ points (cw a) := ha1 ⟨0, mem_insert _ _, zero_add _⟩
  obtain ⟨g, hg, hgf⟩ := hseen a ⟨compact_cw a, ha3.trans hOVle⟩ ⟨_, hzN⟩
  have hpast : ∀ q ≤ v, N25_6Fin.posAt (around V (rs i)) y.1 q + rs i ∈ points (cw a) :=
    fun q hq => ha1 ⟨_, mem_insert_of_mem _ ⟨q, hq, rfl⟩, by rw [hpos q hq]⟩
  obtain ⟨T, T', hvT, hTa, e', he'⟩ := start_proper hPd (hg.rd (i + 1)) hNV hgf hzN hvA hpast
  have hTI : ∀ q ≤ T, q ∈ c.I := fun q hq => low_alive hTa hq
  have he2 : ∀ q : Iic T, ln F β (rs i) g (e' q) = c.pos q := fun q => by
    rw [hcpos q (hTI q q.2)]; exact he' q
  -- the piece of the conic ray follows the helper
  have hap : (Passage.fromRay ⊤ 0 γ p α m).pos = pos e 0 := by
    rw [hγ]; exact funext hn.pos_eq
  have hpiece : arc (pos e 0) r t = arc c.pos u v := by
    have := hag.1
    rw [piece_arc, piece_arc, hap] at this
    exact this
  have hcL : ∀ q ∈ c.I, LocArc c.pos q := fun q hq => locArc_of (hfi.isPath.arc q hq)
  obtain ⟨τ, h1, h2, hτ⟩ := fol_of_piece (hrs.trans hst) hfr.1 (fun q _ => (hn.ridge 0).arc q)
    (fun q hq => hcL q (hfr.2.1 hq)) hpiece
  have hw2 : τ s < v := by
    rw [← h2]; exact hτ.mono ⟨hrs.le, hst.le⟩ ⟨(hrs.trans hst).le, le_rfl⟩ hst
  have hwT : τ s ≤ T := (hw2.trans hvT).le
  have hg1 := (germ_of_fol hτ ⟨hrs, hst⟩).trans (germ_of_iso e' he2 ⟨τ s, hwT⟩ (hw2.trans hvT))
  -- the common point
  have hx0 : Complex.exp (line e (j + m) s) = pos e 0 s := by
    have := congrFun (prj_line hn (j + m) 0) s
    rwa [prj_zero] at this
  have hxc : c.pos (τ s) = pos e 0 s := hτ.pos s ⟨hrs.le, hst.le⟩
  set x := pos e 0 s with hx
  have hxN : x ∈ points (cw a) := by
    rw [← hxc, hcpos _ (hTI _ hwT)]; exact hpast _ hw2.le
  have hxne : x ≠ 0 := by rw [← hx0]; exact Complex.exp_ne_zero _
  obtain ⟨L, hL, hxL, hlog⟩ := exists_lab hlz (over_mono hNV hl) hxN hxne
  have hLt : L.ok ⊤ := hL.mono le_top
  have hLN : L.win ≤ cw a := hL.le
  have hfit : Fits p.q p H L g := by
    show fieldCongr _ (L.sh.field L.win p H) _
    rw [← field_eq hlog, ← restrict_field (hLN.trans hNO) le_top (over_mono hOVle hl), ← hfO,
      restrict_restrict (hLN.trans hNO) hOVle, ← restrict_restrict hLN hNV,
      ← restrict_restrict hLN (le_top : cw a ≤ ⊤)]
    exact fc_restrict hLN hgf
  obtain ⟨ε, hε, hεL⟩ := Metric.isOpen_iff.1 L.win.isOpen x hxL
  obtain ⟨j', u₁, u₁', hu, -, hg2, hball⟩ := hg.cov (i + 1) (e' ⟨τ s, hwT⟩) ε hε
  have hxg : ln F β (sk w (i + 1)) g (e' ⟨τ s, hwT⟩) = x := (he2 ⟨τ s, hwT⟩).trans hxc
  rw [hxg] at hball
  refine ⟨L, g, j', u₁, u₁', hLt, hg, hfit, by rw [hx0]; exact hxL, ?_, hu,
    fun q hq => hεL (hball ⟨q, hq, rfl⟩), ?_⟩
  · rw [hx0]
    refine (hlog hxL).symm.trans ?_
    have h5 := hm
    unfold Sheet.marked at h5
    rw [hlz, N29_1.around_top_zero, hγ, N29_1.atPoint_sequence (logProps hn).toTipProps,
      N29_1.logPath_sequence (logProps hn).toTipProps] at h5
    have h6 : x = e.η s := add_zero _
    rw [h6]
    refine h5.trans ?_
    show deck m (deck j _) = deck (j + m) _
    unfold deck; push_cast; ring
  · have h7 : (fun r => Complex.exp (line e (j + m) r)) = pos e 0 := by
      have := prj_line hn (j + m) 0
      rwa [prj_zero] at this
    rw [h7]
    exact hg1.trans hg2

end IGBlueprint.Lib.N29_12Fin
