import IGBlueprint.Lib.N46_1CarriedFit
import IGBlueprint.Lib.N46_1ArmSimple
import IGBlueprint.Lib.N43_2FinCopy
import IGBlueprint.Lib.N29_16FinMap
import IGBlueprint.Lib.N27_5_RestrictSheet
import IGBlueprint.Lib.N27_1PrefixState

/-!
# Node 46.1: a regular arm lies on the plane code of a window

`arm_on_ray`: if the field of a sector, with its singular terms, agrees on a window `V` with a
good plane field
`g`, then an arm from `w`, until it first leaves a window compactly inside `V`, lies on the ray of
`g` from `w`.
`ae_lift_win`: such a `g` exists almost surely, with any property which plane fields have almost
surely.
`plane_codes_arm`: the two together, over a countable family of windows and logarithms.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N46_1

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
  IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N43_1Fin (codeO Pair gr)

/-- Almost surely the field of a background, with the terms of a logarithm, is on a window the
restriction of
a plane field with any given almost sure property, up to the period. -/
theorem ae_lift_win {k : ℝ} (hk : flowing k) {b : Background} {p : Seed} (hp : p.good) (hb :
    b.fits p)
    {Q : PlaneField → Prop} (hQ : ∀ᵐ g ∂plaw (sd k), Q g) {Wn V : Window} (hW : Greenian Wn)
    (hWU : Wn ≤ b.U) (hne : (points V).Nonempty) (hVc : IsCompact (closure (points V)))
    (hVW : closure (points V) ⊆ points Wn) {l : Sheet} (hl : l.over Wn) :
    ∀ᵐ h ∂b.law, ∃ g, Q g ∧ fieldCongr (sd k).r (l.field V p h) (restrictField V g) := by
  have hin : insideCompactly V Wn := ⟨hVc, hVW⟩
  have hVW' : V ≤ Wn := subset_closure.trans hVW
  let q : Fld V → Prop := fun H => ∃ g, Q g ∧ fieldCongr (sd k).r H (restrictField V g)
  have h1 : ∀ᵐ h ∂plaw (sd k), q (pf k V h) :=
    hQ.mono fun g hg => ⟨g, hg, fc_symm (pf_congr hk hne g)⟩
  have h2 := ae_local hk hW (m := 0) (fun _ _ => InnerProductSpace.harmonicAt_const 0) hin hne h1
  have h3 : ∀ᵐ T ∂gffLaw Wn 0, q (restrictField V T) :=
    h2.mono fun T ⟨g, a, c⟩ => ⟨g, a, fc_trans (pf_congr hk hne T) c⟩
  have hs1 : StandardBorelSpace (Fld Wn) := LQGMetric.standardBorelSpace_distOn Wn
  have hs2 : StandardBorelSpace (Fld V) := LQGMetric.standardBorelSpace_distOn V
  have hprob : IsProbabilityMeasure (gffLaw Wn 0) := N25_2.isProbabilityMeasure_gffLaw hW.2
    (continuousOn_const.locallyIntegrableOn Wn.isOpen.measurableSet)
  have h4 := ae_map_of_ae (N25_2.measurable_restrictField hVW') h3
  have hid : HasLawOn b.law (id : Fld b.U → Fld b.U) b.law := ⟨aemeasurable_id, Measure.map_id⟩
  have h5 := (field_ac hp hb hid hW hWU hne hVc hVW (l := l) hl).ae_le h4
  have hm : AEMeasurable (fun h : Fld b.U => l.field V p (id h)) b.law :=
    ((N25_2.measurable_add_fld _).comp (N25_2.measurable_restrictField (hVW'.trans
        hWU))).aemeasurable
  exact ae_of_ae_map hm h5

/-- **The arm follows the plane ray** until it leaves a window. -/
theorem arm_on_ray {p : Seed} {hk : flowing p.q} {hG : PlaneGraph (sd p.q)}
    {F : WPField (sd p.q).r → PlaneRay} {φ v : ℝ} {u : ℂ} {h : PlaneField} {a : OffRay}
    (hv : φ * (sd p.q).σ = v) (hh : Gh hk hG F φ (Complex.exp u) (U := ⊤) h)
    (ha : a.continuation (U := ⊤) p u v h) {W V : Window} (hWc : IsCompact (closure (points W)))
    (hWV : closure (points W) ⊆ points V) (hV0 : (0 : ℂ) ∉ points V) (hw : Complex.exp u ∈ points W)
    {l : Sheet} (hz : l.z = 0) (hl : l.over V) (hlw : l.log (Complex.exp u) = u) {g : PlaneField}
    (hg : Gd hk hG F φ (Complex.exp u) g)
    (hfit : fieldCongr (sd p.q).r (l.field V p h) (restrictField V g)) {T : ℝ}
    (hbef : ∀ q < T, ln F φ (Complex.exp u) g q ∈ points W)
    (hexit : ln F φ (Complex.exp u) g T ∉ points W) :
    ∃ S : ℝ, 0 < S ∧ (∀ t ∈ Ico 0 S, a.pos t ∈ points W) ∧ a.pos S ∈ frontier (points W) ∧
      a.pos '' Icc 0 S ⊆ insert (Complex.exp u) (ln F φ (Complex.exp u) g '' Iic T) := by
  set w := Complex.exp u with hwdef
  have hreg : Reg hk hG F φ w (U := ⊤) h u a.u := reg_of_cont hv hh ha
  have hwV : w ∈ points V := hWV (subset_closure hw)
  -- a disc about `w` inside the window
  obtain ⟨d, -, hdV, hin, -, -, -, -⟩ := exists_travel (U := V) (c := u) hwV hwdef.symm
  have hdU : d.allowed ⊤ := ⟨hdV.1, hdV.2.1, hdV.2.2.1, fun x hx => ⟨trivial, (hdV.2.2.2 hx).2⟩⟩
  have hcV : d.collar ≤ V := fun x hx => by
    have h1 : x ∈ points d.outer := by
      have hx' : x ∈ points (ballWin d.z (2 * d.r)) := hx
      rw [points_ball] at hx'
      show x ∈ points (ballWin d.z (3 * d.r))
      rw [points_ball]
      exact Metric.ball_subset_ball (by linarith [hdV.1]) hx'
    exact (hdV.2.2.2 (subset_closure h1)).1
  have hlc : l.over d.collar := over_mono hcV hl
  obtain ⟨s, hs, hfront⟩ := ha.2.1 d hdU hin l hz hlc hlw
  obtain ⟨L, g', hL, hg', hf', hwin, hlogs, hread⟩ := reading (hk := hk) (hG := hG) hv hh hdU hz hlc
  obtain ⟨T', H⟩ := hread 0 hin
  change Rdg hk hG F φ w (U := ⊤) h d l w (d.read p w v l h) L g' T' at H
  have hwc : w ∈ points d.collar := inside_sub_collar d hdV.1 (subset_closure hin)
  -- the two plane fields agree on the collar
  have hNg : fieldCongr (sd p.q).r (restrictField d.collar g) (restrictField d.collar g') := by
    have h1 := fc_restrict hcV hfit
    rw [N27_5.restrict_sheet l p hl le_top hcV h, N21_2.restrictField_trans hcV le_top] at h1
    have h2 : fieldCongr (sd p.q).r (L.sh.field L.win p h) (restrictField L.win g') := hf'
    have h3 : L.sh.field L.win p h = l.field L.win p h := by
      unfold Sheet.field
      rw [regular_congr (N := L.win) (f := L.sh.insertion p) (f' := l.insertion p) fun x hx => by
        have := hlogs (hwin ▸ hx)
        unfold Sheet.insertion
        rw [this]]
    rw [h3, hwin] at h2
    exact fc_trans (fc_symm h1) h2
  have hR : Ridge (ln F φ w g) w := (hg.rd 0).ridge
  have hR' : Ridge (ln F φ w g') w := (hg'.rd 0).ridge
  obtain ⟨S₀, hS₀⟩ := eventually_atBot.1 (hR.bot.eventually (d.collar.isOpen.mem_nhds hwc))
  obtain ⟨A, A', -, e, he⟩ := start_same (hg.rd 0) (hg'.rd 0) hNg hwc (t := S₀) (fun q hq => hS₀ q
      hq)
  change ∀ r : Iic A, ln F φ w g' (e r : ℝ) = ln F φ w g (r : ℝ) at he
  obtain ⟨q₀, hq₀, hq₁⟩ : ∃ q₀ : Iic A, (q₀ : ℝ) ≤ T ∧ ((e q₀ : Iic A') : ℝ) ≤ T' := by
    let a₁ : Iic A := ⟨min A T, mem_Iic.2 (min_le_left _ _)⟩
    let a₂ : Iic A' := ⟨min A' T', mem_Iic.2 (min_le_left _ _)⟩
    refine ⟨min a₁ (e.symm a₂), ?_, ?_⟩
    · have h1 : min a₁ (e.symm a₂) ≤ a₁ := min_le_left _ _
      exact (show ((min a₁ (e.symm a₂) : Iic A) : ℝ) ≤ min A T from h1).trans (min_le_right _ _)
    · have h1 : e (min a₁ (e.symm a₂)) ≤ a₂ :=
        (e.monotone (min_le_right a₁ (e.symm a₂))).trans (e.apply_symm_apply a₂).le
      exact (show ((e (min a₁ (e.symm a₂)) : Iic A') : ℝ) ≤ min A' T' from h1).trans (min_le_right
          _ _)
  obtain ⟨ψ, hψ0, hψ1, hψ⟩ := fol_ini_iso (z := w) (x := ln F φ w g) (y := ln F φ w g') e he T T' q₀
  set s₀ := Real.exp ((q₀ : ℝ) - T) with hs₀
  have hs₀0 : 0 < s₀ := Real.exp_pos _
  have hs₀1 : s₀ ≤ 1 := by rw [hs₀, Real.exp_le_one_iff]; linarith
  have hψs : ψ s₀ ≤ 1 := by rw [hψ1, Real.exp_le_one_iff]; linarith
  -- the two stopped rays and their logarithms
  set c : ℝ → ℂ := ini w (ln F φ w g) T with hc
  set c' : ℝ → ℂ := ini w (ln F φ w g') T' with hc'
  have hcc : Continuous c := ini_continuous hR T
  have hcc' : Continuous c' := ini_continuous hR' T'
  have hc0 : c 0 = w := ini_nonpos le_rfl
  have hcW : ∀ s ∈ Ico (0 : ℝ) 1, c s ∈ points W := fun s hs => by
    rcases hs.1.lt_or_eq with h0 | h0
    · rw [hc, ini_pos h0]
      exact hbef _ (by have := Real.log_neg h0 hs.2; linarith)
    · rw [← h0, hc0]; exact hw
  have hcV' : ∀ s ∈ Icc (0 : ℝ) 1, c s ∈ points V := fun s hs => by
    have h2 : c '' closure (Ico (0 : ℝ) 1) ⊆ closure (points W) :=
      (image_closure_subset_closure_image hcc).trans
        (closure_mono (image_subset_iff.2 fun s hs => hcW s hs))
    exact hWV (h2 ⟨s, by rwa [closure_Ico zero_ne_one], rfl⟩)
  have hcd : ∀ s ∈ Icc (0 : ℝ) 1, c' s ∈ points d.collar := fun s hs => by
    have h1 : ∀ s ∈ Ico (0 : ℝ) 1, c' s ∈ points d.inside := fun s hs => by
      rcases hs.1.lt_or_eq with h0 | h0
      · rw [hc', ini_pos h0]
        exact H.before _ (by have := Real.log_neg h0 hs.2; linarith)
      · rw [hc', ← h0, ini_nonpos le_rfl]; exact hin
    have h2 : c' '' closure (Ico (0 : ℝ) 1) ⊆ closure (points d.inside) :=
      (image_closure_subset_closure_image hcc').trans
        (closure_mono (image_subset_iff.2 fun s hs => h1 s hs))
    exact inside_sub_collar d hdV.1 (h2 ⟨s, by rwa [closure_Ico zero_ne_one], rfl⟩)
  let X : ℝ → ℂ := fun s => l.log (c s)
  let X' : ℝ → ℂ := fun s => l.log (c' s)
  have hXe : ∀ s ∈ Icc (0 : ℝ) 1, Complex.exp (X s) = c s := fun s hs => by
    show Complex.exp (l.log (c s)) = _
    rw [hl.2 _ (hcV' s hs), hz, sub_zero]
  have hXe' : ∀ s ∈ Icc (0 : ℝ) 1, Complex.exp (X' s) = c' s := fun s hs => by
    show Complex.exp (l.log (c' s)) = _
    rw [hlc.2 _ (hcd s hs), hz, sub_zero]
  have hgerm : ∀ (y : ℝ → ℂ) (x : ℝ → ℂ) (T₁ : ℝ), (∀ s ∈ Icc (0 : ℝ) 1, Complex.exp (y s) = ini w
      x T₁ s) →
      ∀ t ∈ Ioo (0 : ℝ) 1, Germ (fun r => Complex.exp (y r)) x t (T₁ + Real.log t) :=
    fun y x T₁ hy t ht => (germ_of_eq (by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr using
        (hy r (Ioo_subset_Icc_self hr)).symm)).trans (germ_ini ht.1)
  have hXf : ∀ t ∈ Ioo (0 : ℝ) 1, Fl hk hG F φ w p (U := ⊤) h X t := fun t ht => by
    have h1 := hXe t (Ioo_subset_Icc_self ht)
    have hct := hcV' t (Ioo_subset_Icc_self ht)
    obtain ⟨M, hM, hMx, hMe⟩ := exists_lab hz hl hct (fun h0 => hV0 (h0 ▸ hct))
    have hMV : M.win ≤ V := fun x hx => by
      have hx' : x ∈ Metric.ball (ratC M.q) M.ρ := (points_ball _ _).subset hx
      exact (hM.2 (Metric.ball_subset_closedBall hx')).1
    have hMf : Fits p.q p h M g := by
      have h2 := fc_restrict hMV hfit
      rw [N27_5.restrict_sheet l p hl le_top hMV h, N21_2.restrictField_trans hMV le_top] at h2
      have h3 : M.sh.field M.win p h = l.field M.win p h := by
        unfold Sheet.field
        rw [regular_congr (N := M.win) (f := M.sh.insertion p) (f' := l.insertion p) fun x hx => by
          unfold Sheet.insertion
          rw [hMe hx]]
      show fieldCongr (sd p.q).r (M.sh.field M.win p h) (restrictField M.win g)
      rw [h3]; exact h2
    refine fl_first hg (hM.mono le_top) hMf ?_ ?_ (hgerm X _ T hXe t ht)
    · rw [h1]; exact hMx
    · rw [h1]; exact (hMe hMx).symm
  have hXf' : ∀ t ∈ Ioo (0 : ℝ) 1, Fl hk hG F φ w p (U := ⊤) h X' t := fun t ht => by
    have h1 := hXe' t (Ioo_subset_Icc_self ht)
    have hct : c' t ∈ points L.win := by rw [hwin]; exact hcd t (Ioo_subset_Icc_self ht)
    refine fl_first hg' hL hf' ?_ ?_ (hgerm X' _ T' hXe' t ht)
    · rw [h1]; exact hct
    · rw [h1]; exact (hlogs (hcd t (Ioo_subset_Icc_self ht))).symm
  -- the arm and the second ray have the same first arc
  have hXc' : ContinuousOn (fun r => Complex.exp (X' r)) (Icc 0 1) := hcc'.continuousOn.congr hXe'
  have harc : arc (fun r => Complex.exp (X' r)) 0 1 = arc (fun r => Complex.exp (a.u r)) 0 s := by
    have h1 : arc (fun r => Complex.exp (X' r)) 0 1 = arc c' 0 1 :=
      N17_2Chart.ofFun_congr fun q => by
        show pt (Complex.exp (X' (0 + (1 - 0) * q))) = pt (c' (0 + (1 - 0) * q))
        rw [hXe' _ (by simp)]
    exact h1.trans (H.read.symm.trans hfront.symm)
  obtain ⟨ς, hς0, -, hς⟩ := fol_of_arcs zero_lt_one hs hXc' (fun q hq => (hXf' q hq).locArc)
    hreg.pos_cont.continuousOn (fun q hq => (hreg.fl q hq.1).locArc) harc
  have hfol : Fol (fun r => Complex.exp (X r)) (fun r => Complex.exp (a.u r)) 0 s₀ (ς ∘ ψ) := by
    have h1 : Fol c (fun r => Complex.exp (a.u r)) 0 s₀ (ς ∘ ψ) := by
      refine fol_trans hψ ?_
      rw [hψ0]
      have h2 := hς.mono' le_rfl hψs
      refine ⟨h2.cont, h2.mono, fun r hr => ?_⟩
      rw [h2.pos r hr, hXe' r ⟨hr.1, hr.2.trans hψs⟩]
    exact ⟨h1.cont, h1.mono, fun r hr => by
      rw [hXe r ⟨hr.1, hr.2.trans hs₀1⟩]; exact h1.pos r hr⟩
  have hX0 : X 0 = u := by
    show l.log (c 0) = u
    rw [hc0, hlw]
  have hXc : ContinuousOn X (Icc 0 1) := hl.1.continuousOn.comp hcc.continuousOn hcV'
  obtain ⟨τ, hτ0, hτ⟩ := follow_all (hk := hk) (hG := hG) (F := F) (φ := φ) (w := w) (U := ⊤) (h
      := h)
    (x := X) (y := a.u) (B := 1) (s₀ := s₀) hXc hreg.cont (hX0.trans (hreg.zero 0 le_rfl).symm)
        hXf hreg.fl
    (fun r _ => hreg.nolim _ ⟨trivial, Complex.exp_ne_zero _⟩) hs₀0 hs₀1
    (by show ς (ψ 0) = 0; rw [hψ0, hς0]) hfol
  have hm0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hm1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  set S₁ := τ 1 with hS₁
  have hS₁0 : 0 < S₁ := by rw [← hτ0]; exact hτ.mono hm0 hm1 zero_lt_one
  -- the arm up to `S₁` is on the stopped ray
  have hon : ∀ r ∈ Icc 0 S₁, ∃ q ∈ Icc (0 : ℝ) 1, a.pos r = c q := fun r hr => by
    have h1 := intermediate_value_Icc zero_le_one hτ.cont
    rw [hτ0] at h1
    obtain ⟨q, hq, rfl⟩ := h1 hr
    exact ⟨q, hq, (hτ.pos q hq).trans (hXe q hq)⟩
  have hpc : Continuous a.pos := hreg.pos_cont
  have hend : a.pos S₁ ∉ points W := by
    have h1 : a.pos S₁ = ln F φ w g T := by
      refine (hτ.pos 1 hm1).trans ((hXe 1 hm1).trans ?_)
      rw [hc, ini_pos zero_lt_one, Real.log_one, add_zero]
    rw [h1]; exact hexit
  have h00 : a.pos 0 = w := by
    show Complex.exp (a.u 0) = w
    rw [hreg.zero 0 le_rfl]
  set E : Set ℝ := Icc 0 S₁ ∩ a.pos ⁻¹' (points W)ᶜ with hE
  have hEc : IsCompact E := isCompact_Icc.inter_right (W.isOpen.isClosed_compl.preimage hpc)
  have hEne : E.Nonempty := ⟨S₁, ⟨hS₁0.le, le_rfl⟩, hend⟩
  set S := sInf E with hS
  have hSE : S ∈ E := hEc.sInf_mem hEne
  have hS0 : 0 < S := by
    refine lt_of_le_of_ne hSE.1.1 fun h0 => hSE.2 ?_
    rw [← h0, h00]; exact hw
  have hin' : ∀ t ∈ Ico 0 S, a.pos t ∈ points W := fun t ht => by
    by_contra hcon
    exact absurd (csInf_le hEc.bddBelow ⟨⟨ht.1, ht.2.le.trans hSE.1.2⟩, hcon⟩) (not_le.2 ht.2)
  refine ⟨S, hS0, hin', ?_, ?_⟩
  · have hfr : frontier (points W) = closure (points W) \ points W := W.isOpen.frontier_eq
    rw [hfr]
    refine ⟨?_, hSE.2⟩
    have h2 : a.pos '' closure (Ico (0 : ℝ) S) ⊆ closure (points W) :=
      (image_closure_subset_closure_image hpc).trans
        (closure_mono (image_subset_iff.2 fun t ht => hin' t ht))
    exact h2 ⟨S, by rw [closure_Ico hS0.ne]; exact ⟨hS0.le, le_rfl⟩, rfl⟩
  · rintro _ ⟨r, hr, rfl⟩
    obtain ⟨q, hq, hqe⟩ := hon r ⟨hr.1, hr.2.trans hSE.1.2⟩
    rw [hqe]
    rcases hq.1.lt_or_eq with h0 | h0
    · rw [hc, ini_pos h0]
      refine mem_insert_of_mem _ (mem_image_of_mem _ (mem_Iic.2 ?_))
      have := Real.log_nonpos h0.le hq.2
      linarith
    · rw [← h0, hc0]; exact mem_insert _ _

/-! ### The countable family of logarithms -/

/-- A rational disc, as a set. -/
def rball (i : ℚ × ℚ × ℚ) : Set ℂ := Metric.ball (ratC (i.1, i.2.1)) i.2.2

/-- A finite union of rational discs. -/
def uwin (t : Finset (ℚ × ℚ × ℚ)) : Window :=
  ⟨⋃ i ∈ t, rball i, isOpen_biUnion fun _ _ => Metric.isOpen_ball⟩

/-- Some logarithm on the union, turned `n` times. -/
def usheet (t : Finset (ℚ × ℚ × ℚ)) (n : ℤ) : Sheet :=
  ⟨0, fun z => (Classical.epsilon fun f : ℂ → ℂ => (Sheet.mk 0 f).over (uwin t)) z + n * (2 * π *
      Complex.I)⟩

theorem uwin_greenian {t : Finset (ℚ × ℚ × ℚ)} (hne : (points (uwin t)).Nonempty) : Greenian (uwin
    t) := by
  refine ⟨hne, LQGMetric.zbAdmissible_of_isBounded ?_⟩
  show Bornology.IsBounded (⋃ i ∈ t, rball i)
  exact (Bornology.isBounded_biUnion_finset t).2 fun i _ => Metric.isBounded_ball

/-- A compact connected set of an open set of the punctured plane lies in a connected finite union
of rational
discs inside the open set. -/
theorem exists_uwin {E C : Set ℂ} (hE : IsOpen E) (h0 : (0 : ℂ) ∉ E) (hC : IsCompact C)
    (hCc : IsConnected C) (hCE : C ⊆ E) :
    ∃ t, C ⊆ points (uwin t) ∧ points (uwin t) ⊆ E ∧ IsPreconnected (points (uwin t)) := by
  have hb : ∀ v : C, ∃ i : ℚ × ℚ × ℚ, (v : ℂ) ∈ rball i ∧ rball i ⊆ E := fun v => by
    obtain ⟨q, ρ, hρ, h1, -, h3⟩ := exists_ratball4 hE (hCE v.2) (fun h => h0 (h ▸ hCE v.2))
    exact ⟨(q.1, q.2, ρ), Metric.ball_subset_ball (by linarith) h3,
        Metric.ball_subset_closedBall.trans h1⟩
  choose b hbm hbE using hb
  obtain ⟨s, hs⟩ := hC.elim_finite_subcover (fun v : C => rball (b v)) (fun _ => Metric.isOpen_ball)
    (fun v hv => mem_iUnion.2 ⟨⟨v, hv⟩, hbm ⟨v, hv⟩⟩)
  have hu : points (uwin (s.image b)) = ⋃ v ∈ s, rball (b v) := by
    show (⋃ i ∈ s.image b, rball i) = _
    exact Finset.set_biUnion_finset_image
  have hsub : C ⊆ ⋃ v ∈ s, rball (b v) := hs
  refine ⟨s.image b, hu ▸ hsub, ?_, ?_⟩
  · rw [hu]; exact iUnion₂_subset fun v _ => hbE v
  · rw [hu]
    obtain ⟨c₀, hc₀⟩ := hCc.nonempty
    have he : (⋃ v ∈ s, rball (b v)) = ⋃₀ ((fun v : C => C ∪ rball (b v)) '' (s : Set C)) := by
      rw [sUnion_image]
      refine Subset.antisymm (iUnion₂_mono fun v _ => subset_union_right) (iUnion₂_subset fun v hv
          => ?_)
      exact union_subset hsub (subset_biUnion_of_mem (u := fun v : C => rball (b v)) hv)
    rw [he]
    refine isPreconnected_sUnion c₀ _ (fun _ h => ?_) fun _ h => ?_
    · obtain ⟨v, -, rfl⟩ := h
      exact Or.inl hc₀
    · obtain ⟨v, -, rfl⟩ := h
      exact IsPreconnected.union (v : ℂ) v.2 (hbm v) hCc.isPreconnected (convex_ball _
          _).isPreconnected

/-! ### The piece -/

/-- The logarithm of the strip is a logarithm on the plane image. -/
theorem sheetLog_facts (l : Lens) (hv : l.valid) (hexp : InjOn Complex.exp (points l.dom)) :
    points (planeWindow l) = Complex.exp '' points l.dom ∧ (Sheet.mk 0 (sheetLog l)).over
        (planeWindow l) ∧
      (∀ v ∈ points (planeWindow l), sheetLog l v ∈ points l.dom) ∧ l.project '' H = Complex.exp
          '' points l.dom := by
  have himg : l.project '' H = Complex.exp '' points l.dom := by
    rw [← N29_8Lens.dom_image hv, image_image]
    rfl
  have hE : points (planeWindow l) = Complex.exp '' points l.dom := by
    show interior (l.project '' H) = _
    rw [himg]
    exact (Complex.isOpenMap_exp _ l.dom.isOpen).interior_eq
  have hlog : ∀ v ∈ points (planeWindow l), sheetLog l v ∈ points l.dom ∧ Complex.exp (sheetLog l
      v) = v := by
    intro v hv'
    have h1 : ∃ a ∈ H, l.project a = v := by
      have : v ∈ l.project '' H := interior_subset hv'
      exact this
    have h2 : Function.invFunOn l.project H v ∈ H := Function.invFunOn_mem h1
    have h3 : l.project (Function.invFunOn l.project H v) = v := Function.invFunOn_eq h1
    exact ⟨(N29_8Lens.dom_image hv).subset (mem_image_of_mem _ h2), h3⟩
  refine ⟨hE, ⟨fun v0 hv0 => ?_, fun v hv' => by rw [sub_zero]; exact (hlog v hv').2⟩,
    fun v hv' => (hlog v hv').1, himg⟩
  obtain ⟨m1, m2⟩ := hlog v0 hv0
  set u0 := sheetLog l v0 with hu0
  set G : ℂ → ℂ := fun v => u0 + Complex.log (v / Complex.exp u0) with hG
  have hG0 : G v0 = u0 := by
    simp only [hG, ← m2, div_self (Complex.exp_ne_zero u0), Complex.log_one, add_zero]
  have hGd : DifferentiableAt ℂ G v0 := by
    refine (differentiableAt_const u0).add ((differentiableAt_id.div_const _).clog ?_)
    show v0 / Complex.exp u0 ∈ Complex.slitPlane
    rw [← m2, div_self (Complex.exp_ne_zero u0)]
    exact Complex.one_mem_slitPlane
  have h1 : ∀ᶠ v in 𝓝 v0, G v ∈ points l.dom := by
    refine hGd.continuousAt.preimage_mem_nhds (l.dom.isOpen.mem_nhds ?_)
    rw [hG0]; exact m1
  have h2 : ∀ᶠ v in 𝓝 v0, sheetLog l v = G v := by
    filter_upwards [h1, (planeWindow l).isOpen.mem_nhds hv0] with v a b
    have h0 : v ≠ 0 := fun h => by
      have := (hlog v b).2
      rw [h] at this
      exact Complex.exp_ne_zero _ this
    refine hexp (hlog v b).1 a ?_
    rw [(hlog v b).2]
    simp only [hG, Complex.exp_add]
    rw [Complex.exp_log (div_ne_zero h0 (Complex.exp_ne_zero _)),
      mul_div_cancel₀ _ (Complex.exp_ne_zero _)]
  exact (hGd.congr_of_eventuallyEq h2).differentiableWithinAt

/-- **T2**: the regular arm of the side `s`, until it first leaves the window `(W m).1`, lies on
the plane code. -/
theorem plane_codes_arm (K : ℝ) (p : Seed) (hK : 8 ≤ K) (hp : p.sector K) (u : ℂ)
    (W : ℕ → Window × Window)
    (hshape : ∀ᵐ x ∂wpField p.r, sectorShape K p (sectorWalls p x.rep)) :
    ∀ᵐ x ∂wpField p.r, stripInside p u x.rep → ∀ m,
      Pair ((stripLens p x.rep).project '' H) (W m) → Complex.exp u ∈ points (W m).1 → ∀ s : Side,
        let a := s.select (regularArms p x.rep u).1 (regularArms p x.rep u).2
        ∃ T : ℝ, 0 < T ∧ (∀ t ∈ Ico 0 T, a.pos t ∈ points (W m).1) ∧ a.pos T ∈ frontier (points (W
            m).1) ∧
          (fun t => pt (a.pos t)) '' Icc 0 T ⊆
            (planeCode p (stripLens p x.rep) u x.rep s (W m).1 (W m).2).trace := by
  have hgood : p.good := hp.2.2.1
  have hq : p.q ≤ 2 := by
    rw [hp.2.1]
    show 16 / K ≤ 2
    rw [div_le_iff₀ (by linarith)]; linarith
  have hk : flowing p.q := ⟨hgood.1, by linarith⟩
  have hr := N21_2.seed_r_pos hgood
  have h28 : Frozen28_2 := N28_2Proof.n28_2
  obtain ⟨hG, ⟨F, hF⟩, -⟩ := graph28_3 frozen27_5 h28 hk
  have hfits : (Background.plane p.r).fits p := by
    refine ⟨Or.inr ⟨rfl, rfl, hr⟩, ?_, fun _ => rfl⟩
    change IsConnected (univ : Set ℂ)
    exact isConnected_univ
  have hrep : ∀ {P : PlaneField → Prop}, (∀ᵐ h ∂(Background.plane p.r).law, P h) →
      ∀ᵐ x ∂wpField p.r, P x.rep := fun {P} h => by
    change ∀ᵐ h : PlaneField ∂(Background.plane p.r).law, P h at h
    rw [N28_3.plane_background_law hgood] at h
    exact ae_of_ae_map (N21_2.measurable_rep hr).aemeasurable h
  -- the facts on plane fields at the two angles
  have hgh : ∀ᵐ x ∂wpField p.r, ∀ s : Side, Gh hk hG F s.θ (Complex.exp u) (U := ⊤) x.rep := by
    have h1 : ∀ s : Side, ∀ᵐ x ∂wpField p.r, Gh hk hG F s.θ (Complex.exp u) (U := ⊤) x.rep := fun
        s =>
      hrep (ae_gh frozen27_3 frozen27_5 h28 hgood hk hfits hG hF s.θ (Complex.exp u))
    exact (h1 .left).and (h1 .right) |>.mono fun x hx s => by
      cases s
      · exact hx.1
      · exact hx.2
  have hcopy : ∀ᵐ x ∂wpField p.r, ∀ (s : Side) (m : ℕ) (t : Finset (ℚ × ℚ × ℚ)) (n : ℤ),
      Complex.exp u ∈ points (W m).1 → insideCompactly (W m).1 (W m).2 →
      IsCompact (closure (points (W m).2)) → closure (points (W m).2) ⊆ points (uwin t) →
      (usheet t n).over (uwin t) → ∃ g,
        (Gd hk hG F s.θ (Complex.exp u) g ∧ Nice (ray F s.θ (Complex.exp u) g) ∧
          N43_2Fin.rd p.q s.θ (Complex.exp u) (W m).1 (W m).2 (restrictField (W m).2 g) =
            (ray F s.θ (Complex.exp u) g).exitPath (around (W m).1 (Complex.exp u))) ∧
        fieldCongr (sd p.q).r ((usheet t n).field (W m).2 p x.rep) (restrictField (W m).2 g) := by
    have hside : ∀ s : Side, ∀ᵐ x ∂wpField p.r, ∀ (m : ℕ) (t : Finset (ℚ × ℚ × ℚ)) (n : ℤ),
        Complex.exp u ∈ points (W m).1 → insideCompactly (W m).1 (W m).2 →
        IsCompact (closure (points (W m).2)) → closure (points (W m).2) ⊆ points (uwin t) →
        (usheet t n).over (uwin t) → ∃ g,
          (Gd hk hG F s.θ (Complex.exp u) g ∧ Nice (ray F s.θ (Complex.exp u) g) ∧
            N43_2Fin.rd p.q s.θ (Complex.exp u) (W m).1 (W m).2 (restrictField (W m).2 g) =
              (ray F s.θ (Complex.exp u) g).exitPath (around (W m).1 (Complex.exp u))) ∧
          fieldCongr (sd p.q).r ((usheet t n).field (W m).2 p x.rep) (restrictField (W m).2 g) := by
      intro s
      refine ae_all_iff.2 fun m => ae_all_iff.2 fun t => ae_all_iff.2 fun n => ?_
      by_cases hc : Complex.exp u ∈ points (W m).1 ∧ insideCompactly (W m).1 (W m).2 ∧
          IsCompact (closure (points (W m).2)) ∧ closure (points (W m).2) ⊆ points (uwin t) ∧
          (usheet t n).over (uwin t)
      swap
      · exact ae_of_all _ fun x a b c d e => absurd ⟨a, b, c, d, e⟩ hc
      obtain ⟨c1, c2, c3, c4, c5⟩ := hc
      have hne : (points (W m).2).Nonempty := ⟨_, c2.2 (subset_closure c1)⟩
      have hQ : ∀ᵐ g ∂plaw (sd p.q), Gd hk hG F s.θ (Complex.exp u) g ∧
          Nice (ray F s.θ (Complex.exp u) g) ∧
          N43_2Fin.rd p.q s.θ (Complex.exp u) (W m).1 (W m).2 (restrictField (W m).2 g) =
            (ray F s.θ (Complex.exp u) g).exitPath (around (W m).1 (Complex.exp u)) :=
        (ae_gd frozen27_3 frozen27_5 h28 hk hG hF s.θ (Complex.exp u)).and
          ((ae_ray hk hF s.θ (Complex.exp u)).and (N43_2Fin.plane_code hk hF c1 c2))
      have h1 := ae_lift_win hk hgood hfits hQ (uwin_greenian (hne.mono (subset_closure.trans c4)))
        (show uwin t ≤ (Background.plane p.r).U from fun _ _ => trivial) hne c3 c4 c5
      exact (hrep h1).mono fun x hx _ _ _ _ _ => hx
    exact (hside .left).and (hside .right) |>.mono fun x hx s => by
      cases s
      · exact hx.1
      · exact hx.2
  have harms := ae_arms_continuation p hgood (by linarith) u IGBlueprint.n29_12
  filter_upwards [hshape, hgh, hcopy, harms] with x hs hghx hc harm hin m hpair hu s
  intro a
  set l := stripLens p x.rep with hl
  obtain ⟨hv, -, hdom⟩ := strip_spec K p hK _ hs
  have hexp : InjOn Complex.exp (points l.dom) := by
    have h1 : InjOn Complex.exp (sectorInterior p (sectorWalls p x.rep)) := hs.2.2.2.1
    rwa [← hdom] at h1
  obtain ⟨hE, hover, hmem, himg⟩ := sheetLog_facts l hv hexp
  set w := Complex.exp u with hw
  set W1 := (W m).1
  set V := (W m).2
  have h12 : closure (points W1) ⊆ points V := hpair.ins.2
  have hVE : closure (points V) ⊆ points (planeWindow l) := by
    rw [hE, ← himg]; exact hpair.sub
  have h0E : (0 : ℂ) ∉ points (planeWindow l) := by
    rw [hE]
    rintro ⟨y, -, hy⟩
    exact Complex.exp_ne_zero _ hy
  have hwV : w ∈ points V := h12 (subset_closure hu)
  have hwE : w ∈ points (planeWindow l) := hVE (subset_closure hwV)
  have hlw : sheetLog l w = u := by
    have hud : u ∈ points l.dom := by
      have h1 : u ∈ sectorInterior p (sectorWalls p x.rep) := hin
      rwa [← hdom] at h1
    refine hexp (hmem w hwE) hud ?_
    rw [← hw]
    have := hover.2 w hwE
    rwa [sub_zero] at this
  -- the deterministic window and logarithm
  obtain ⟨t, t1, t2, t3⟩ := exists_uwin (planeWindow l).isOpen h0E hpair.cpt hpair.c2.closure hVE
  have hover' : (Sheet.mk 0 (sheetLog l)).over (uwin t) := over_mono t2 hover
  have heps : (Sheet.mk 0 (Classical.epsilon fun f : ℂ → ℂ => (Sheet.mk 0 f).over (uwin t))).over
      (uwin t) :=
    Classical.epsilon_spec (p := fun f : ℂ → ℂ => (Sheet.mk 0 f).over (uwin t)) ⟨_, hover'⟩
  have hwt : w ∈ points (uwin t) := t1 (subset_closure hwV)
  obtain ⟨n, hn⟩ : ∃ n : ℤ, sheetLog l w = (usheet t n).log w := by
    have h1 : Complex.exp (sheetLog l w) =
        Complex.exp ((Classical.epsilon fun f : ℂ → ℂ => (Sheet.mk 0 f).over (uwin t)) w) := by
      rw [show Complex.exp (sheetLog l w) = w - 0 from hover'.2 w hwt]
      exact (heps.2 w hwt).symm
    exact Complex.exp_eq_exp_iff_exists_int.1 h1
  have hovern : (usheet t n).over (uwin t) := by
    refine ⟨heps.1.add_const _, fun z hz => ?_⟩
    show Complex.exp (_ + (n : ℂ) * (2 * π * Complex.I)) = z - 0
    rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    exact heps.2 z hz
  have heq : EqOn (sheetLog l) (usheet t n).log (points (uwin t)) :=
    sheet_eqOn (l := Sheet.mk 0 (sheetLog l)) (l' := usheet t n) rfl hover' hovern t3 hwt hn
  have hVt : V ≤ uwin t := fun z hz => t1 (subset_closure hz)
  obtain ⟨g, ⟨hg, hnice, hrd⟩, hfit⟩ := hc s m t n hu hpair.ins hpair.cpt t1 hovern
  have hlV : (usheet t n).over V := over_mono hVt hovern
  -- the exit of the plane ray
  have hbd : Bornology.IsBounded (points W1) :=
    (hpair.cpt.isBounded.subset (h12.trans subset_closure)).subset subset_closure
  obtain ⟨hbef, hex⟩ := exit_facts hnice (z := w) hu hbd
  set T := (ray F s.θ w g).exitTime (around W1 w) with hT
  have hWc : IsCompact (closure (points W1)) :=
    hpair.cpt.of_isClosed_subset isClosed_closure (h12.trans subset_closure)
  -- the arm is a continuation at the angle of the code
  have hσ : s.θ * (sd p.q).σ = s.θ * chi p.q := rfl
  have hcont : a.continuation (U := ⊤) p u (s.θ * chi p.q) x.rep := by
    have hsq : 0 < Real.sqrt p.q := Real.sqrt_pos.2 hgood.1
    have hsq2 := Real.sq_sqrt hgood.1.le
    have hper : (sd p.q).r = period p.q := by
      show (2 - p.q + fullTurn * 0 / lam p.q + 2) * (π / Real.sqrt p.q) =
        2 * π * (2 / Real.sqrt p.q - Real.sqrt p.q / 2)
      rw [mul_zero, zero_div, add_zero]
      field_simp
      linear_combination hsq2
    cases s
    · have e : Side.left.θ * chi p.q = period p.q / 4 := by
        show -(-1) * π / 2 * chi p.q = 2 * π * chi p.q / 4
        ring
      rw [e]; exact harm.1
    · have e : Side.right.θ * chi p.q + ((1 : ℤ) : ℝ) * (sd p.q).r = 3 * period p.q / 4 := by
        rw [hper]
        show -(1) * π / 2 * chi p.q + ((1 : ℤ) : ℝ) * (2 * π * chi p.q) = 3 * (2 * π * chi p.q) / 4
        push_cast; ring
      refine (N29_16Fin.cont_period (1 : ℤ)).1 ?_
      rw [e]; exact harm.2
  have h0V : (0 : ℂ) ∉ points V := fun h => h0E (hVE (subset_closure h))
  obtain ⟨S, hS0, hSin, hSfr, hSsub⟩ := arm_on_ray (hk := hk) (hG := hG) (F := F) hσ (hghx s)
      hcont hWc h12
    h0V hu (l := usheet t n) rfl hlV (by rw [← hn]; exact hlw) hg hfit (T := T) hbef hex
  refine ⟨S, hS0, hSin, hSfr, ?_⟩
  -- the code is the stopped ray
  have hfield : restrictField V (planeSide p l x.rep) = (usheet t n).field V p x.rep := by
    have h1 : V ≤ planeWindow l := fun z hz => hVE (subset_closure hz)
    have h2 : planeSide p l x.rep = (Sheet.mk 0 (sheetLog l)).field (planeWindow l) p x.rep := rfl
    rw [h2, N27_5.restrict_sheet _ p hover le_top h1]
    unfold Sheet.field
    rw [regular_congr (N := V) (f := (Sheet.mk 0 (sheetLog l)).insertion p)
      (f' := (usheet t n).insertion p) fun z hz => by
        unfold Sheet.insertion
        rw [show (Sheet.mk 0 (sheetLog l)).log z = (usheet t n).log z from heq (hVt hz)]]
  have hcode : planeCode p l u x.rep s W1 V =
      ((ray F s.θ w g).exitPath (around W1 w)).map (translate w) := by
    rw [← hrd]
    show (gr (Seed.flow p.q 0 0) (around W1 w) (around V w) (reduceField (Seed.flow p.q 0 0).r
      (moveField (around V w) w (s.θ * chi p.q) (restrictField V (planeSide p l x.rep))))).map
        (translate w) = _
    rw [hfield]
    have h3 := fc_move (U := V) (W := around V w) (z := w) (c := s.θ * chi p.q) (r := (sd p.q).r)
      (fun z hz => N25_1Fin.mem_around.1 hz) hfit
    exact congrArg (fun f => (gr (sd p.q) (around W1 w) (around V w) f).map (translate w))
      h3
  rw [hcode, N30_2Trace.trace_map _ (N30_2Trace.continuous_translate w)]
  change _ ⊆ translate w '' ((ray F s.θ w g).prefixTo T).trace
  rw [IGBlueprint.Lib.N27_1.PrefixState.trace_prefixTo (fun T => (hnice.full.can.2 T).1)]
  rintro _ ⟨r, hr', rfl⟩
  have hsub : a.pos r ∈ insert w (ln F s.θ w g '' Iic T) := hSsub (mem_image_of_mem _ hr')
  rcases mem_insert_iff.1 hsub with h | ⟨q, hq, h⟩
  · refine ⟨pt 0, ⟨0, mem_insert _ _, rfl⟩, ?_⟩
    show translate w (pt 0) = pt (a.pos r)
    rw [h]
    show pt (0 + w) = pt w
    rw [zero_add]
  · refine ⟨pt ((ray F s.θ w g).η q), ⟨_, mem_insert_of_mem _ (mem_image_of_mem _ hq), rfl⟩, ?_⟩
    show translate w (pt ((ray F s.θ w g).η q)) = pt (a.pos r)
    rw [← h]
    rfl

end IGBlueprint.Lib.N46_1
