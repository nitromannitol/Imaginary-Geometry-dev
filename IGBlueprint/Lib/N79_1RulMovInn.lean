import IGBlueprint.Lib.N79_1RulMovDsk
import IGBlueprint.Lib.N79_1RulRdgFin
import IGBlueprint.Lib.N79_1RulGau
import IGBlueprint.Lib.N79_1RulBay
import IGBlueprint.Lib.N79_1PosIns
import IGBlueprint.Lib.N79_1PosOpnPts
import IGBlueprint.Lib.N22_1AdmissibleBall
import IGBlueprint.Lib.N8_1FinMart

/-!
# Step 1b of 79.1: `InnerStep`

`innerStep_of : NeatStep → InnerStep`. In a small disc of the open disk the chord is a ray of the field of the strip (`ae_cover`, `disc_strip`), the line is
one too, and two such rays do not branch (`ae_apart`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1RulMov

open IGBlueprint IGBlueprint.Lib N79_1Rul
open IGBlueprint.Lib.N79_1Pos (Common Further run_common ApartRays Cov discRay stripRead turn corr harmonic_corr ae_apart ae_cover disc_strip
  further_of_rays conf_window)
open IGBlueprint.Lib.N79_1PosSta (map_facts maps_window E)
open IGBlueprint.Lib.N79_1Rul.Law (NeatStep Neat)

variable {p : PairParameters} {I : AnnularCut} {A : Curve} {second : Bool} {D : Chamber}

/-- **Times of the rest of a line.** Around an inner time of the rest there are pieces of the rest inside given pieces of the line. -/
theorem onward_loc {L : Curve} (hL : L.Simple) (hf : D.first L ∈ Ico (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ s ∈ Ioo (D.first L) 1, L.run s = (onward D L).run t ∧ ∀ a b, a < s → s < b → b ≤ 1 →
      ∃ x y, 0 ≤ x ∧ x < t ∧ t < y ∧ y ≤ 1 ∧ ((onward D L).part x y).subarc (L.part a b) := by
  set f := D.first L with hfd
  have hf1 : 0 < 1 - f := by linarith [hf.2]
  obtain ⟨κ, k0, k1, ks, kma, kmo, hk⟩ := N63_1Fin.sub_clock L f 1
  obtain ⟨r, hr, hrt⟩ := ks ⟨ht.1.le, ht.2.le⟩
  have hr0 : 0 < r := lt_of_le_of_ne hr.1 fun e => by rw [← e, k0] at hrt; exact ht.1.ne hrt
  have hr1 : r < 1 := lt_of_le_of_ne hr.2 fun e => by rw [e, k1] at hrt; exact ht.2.ne' hrt
  have run_eq : ∀ v ∈ Icc (0 : ℝ) 1, (onward D L).run (κ v) = L.run (f + (1 - f) * v) := fun v hv => by
    have h1 := congrArg Curve.finish (hk 0 v le_rfl hv.1 hv.2)
    rwa [N60_4Fin.part_finish, N60_4Fin.part_finish] at h1
  have time : ∀ v ∈ Icc (0 : ℝ) 1, f + (1 - f) * v ∈ Icc (0 : ℝ) 1 := fun v hv =>
    ⟨add_nonneg hf.1 (mul_nonneg hf1.le hv.1), by nlinarith [hv.2]⟩
  have inj : ∀ v ∈ Icc (0 : ℝ) 1, κ v = t → v = r := fun v hv e => by
    have h1 := run_eq v hv
    rw [e, ← hrt, run_eq r hr] at h1
    have h2 := hL (time r hr) (time v hv) h1
    have h3 : (1 - f) * r = (1 - f) * v := by linarith
    exact (mul_left_cancel₀ hf1.ne' h3).symm
  refine ⟨f + (1 - f) * r, ⟨by nlinarith, by nlinarith⟩, by rw [← run_eq r hr, hrt], fun a b ha hb hb1 => ?_⟩
  have hinv : ∀ v : ℝ, f + (1 - f) * ((v - f) / (1 - f)) = v := fun v => by rw [mul_div_cancel₀ _ hf1.ne']; ring
  set a' := max a f with ha'
  have haf : a' < f + (1 - f) * r := max_lt ha (by nlinarith)
  set u := (a' - f) / (1 - f) with hu
  set v := (b - f) / (1 - f) with hv
  have hu0 : 0 ≤ u := div_nonneg (by linarith [le_max_right a f]) hf1.le
  have hur : u < r := by rw [hu, div_lt_iff₀ hf1]; linarith
  have hrv : r < v := by rw [hv, lt_div_iff₀ hf1]; linarith
  have hv1 : v ≤ 1 := (div_le_one hf1).2 (by linarith)
  have hum : u ∈ Icc (0 : ℝ) 1 := ⟨hu0, (hur.trans hr1).le⟩
  have hvm : v ∈ Icc (0 : ℝ) 1 := ⟨(hr0.trans hrv).le, hv1⟩
  refine ⟨κ u, κ v, (kma hum).1, lt_of_le_of_ne (hrt ▸ kmo hum hr hur.le) fun e => hur.ne (inj u hum e),
    lt_of_le_of_ne (hrt ▸ kmo hr hvm hrv.le) fun e => hrv.ne' (inj v hvm e.symm), (kma hvm).2, ?_⟩
  have h1 := hk u v hu0 (hur.trans hrv).le hv1
  rw [hinv, hinv] at h1
  unfold onward
  rw [h1]
  exact N79_1Pos.part_subarc L (le_max_left _ _) (haf.trans hb).le le_rfl (ha.trans hb)

/-- The disk as a window of the strip. -/
def dwin (hD : D ∈ I.disks A second) : Window :=
  ⟨pt ⁻¹' D.U, (chart_strip hD.2.1).1.1.1.2.1.1.preimage OnePoint.continuous_coe⟩

theorem dwin_sphere (hD : D ∈ I.disks A second) : onSphere (dwin hD) = D.U := by
  refine Subset.antisymm (by rintro _ ⟨w, hw, rfl⟩; exact hw) fun x hx => ?_
  obtain ⟨w, -, rfl⟩ := disk_sub hD hx
  exact ⟨w, hx, rfl⟩

theorem dwin_strip (hD : D ∈ I.disks A second) : points (dwin hD) ⊆ I.openStrip := Rdg.disk_strip hD

/-- **The field read in the chart, sent back to the disk, is the field of the strip.** -/
theorem read_back (hI : I.marked) (hD : D ∈ I.disks A second) (hi : InjOn (E I) (pt ⁻¹' D.U)) {a : ℂ → ℝ} (ha : Lift H (localCoord D.chart) a)
    (h : Fld I.window) :
    pullAdd (dwin hD) (localCoord (InverseOn D.chart half)) (fun v => chi p.q * a (localCoord (InverseOn D.chart half) v))
      (readDisk p I second D a h) = stripRead p I second (dwin hD) h := by
  have hf : IsUniformization D.chart half (onSphere (dwin hD)) := by rw [dwin_sphere]; exact (chart_strip hD.2.1).1.1.1
  obtain ⟨-, C⟩ := conf_window hf ha
  have hc := Rdg.chart_conf hD
  have h1 : DifferentiableOn ℂ (fun z => E I (localCoord D.chart z)) (points hWin) :=
    ((map_facts hI).1.mono (Rdg.disk_strip hD)).comp hc.1 hc.2.mapsTo
  have h2 : InjOn (fun z => E I (localCoord D.chart z)) (points hWin) := hi.comp hc.2.injOn hc.2.mapsTo
  have h3 : MapsTo (fun z => E I (localCoord D.chart z)) (points hWin) (points I.window) :=
    ((maps_window hI).mono_left (Rdg.disk_strip hD)).comp hc.2.mapsTo
  have h4 := Rdg.cont_of (Rdg.add_harm (p := p) (second := second) hI hD ha)
  have hgc : ContinuousOn (fun v => chi p.q * a (localCoord (InverseOn D.chart half) v)) (points (dwin hD)) :=
    continuousOn_const.mul (C.acont.comp C.gd.continuousOn C.gmaps)
  refine (N4_6FieldCompose.pullAdd_comp (U := I.window) (V := hWin) (W := dwin hD) h1 h2 h3 h4 C.gd C.gi C.gmaps hgc h).trans ?_
  have hcor : ContinuousOn (corr p I) (points (dwin hD)) := (N25_2.continuousOn_of_harmonic (harmonic_corr p hI)).mono (dwin_strip hD)
  have e1 := N21_2Fin.pullAdd_shift (U := I.window) (V := dwin hD) (f := E I) (g := corr p I) (g' := fun z => corr p I z - -turn p second)
    ((map_facts hI).1.mono (dwin_strip hD)) hi ((maps_window hI).mono_left (dwin_strip hD)) hcor 0 (-turn p second) (fun z _ => rfl) h
  rw [N25_2Pin.shift_zero, zero_sub, neg_neg] at e1
  refine Eq.trans ?_ e1
  refine N14_1.pullAdd_congrOn (fun v hv => ?_) (fun v hv => ?_) h
  · show E I (localCoord D.chart (localCoord (InverseOn D.chart half) v)) = E I v
    rw [C.inv.2 hv]
  · show Rdg.add p I second D a (localCoord (InverseOn D.chart half) v) + _ = _
    unfold Rdg.add
    simp only [C.inv.2 hv]
    unfold corr turn
    ring

/-- Rational points of a window. -/
theorem exists_rat_dense (W : Window) (hW : (points W).Nonempty) : ∃ z : ℕ → ℂ, denseList W z ∧ ∀ i, ratPoint (z i) := by
  set S : Set ℂ := {c | c ∈ points W ∧ ratPoint c} with hS
  have hd : points W ⊆ closure S := fun w hw => by
    refine Metric.mem_closure_iff.2 fun r hr => ?_
    obtain ⟨c, δ, η, ε, h1, h2, h3, h4, h5⟩ := N79_1Pos.exists_disc (D := points W ∩ ball w r) (W.isOpen.inter isOpen_ball) ⟨hw, mem_ball_self hr⟩
    have h6 : c ∈ points W ∩ ball w r := h5 (mem_closedBall_self (((pos_of_mem_ball h2).trans h3).trans h4).le)
    exact ⟨c, ⟨h6.1, h1⟩, by rw [dist_comm]; exact h6.2⟩
  have hc : S.Countable := by
    refine (countable_range fun q : ℚ × ℚ => (q.1 : ℂ) + (q.2 : ℂ) * Complex.I).mono ?_
    rintro c ⟨-, u, v, h⟩
    exact ⟨(u, v), h.symm⟩
  have hne : S.Nonempty := by
    obtain ⟨w, hw⟩ := hW
    exact closure_nonempty_iff.1 ⟨w, hd hw⟩
  obtain ⟨z, hz⟩ := hc.exists_eq_range hne
  exact ⟨z, ⟨by rw [← hz]; exact fun c hc => hc.1, by rw [← hz]; exact hd⟩, fun i => (hz.symm.subset ⟨i, rfl⟩ : z i ∈ S).2⟩

/-- **The chord is locally a ray of the strip.** -/
theorem chord_cover (hp : p.good) (hI : I.marked) (hD : D ∈ I.disks A second) (hi : InjOn (E I) (pt ⁻¹' D.U)) {Q : Measure (Fld I.window)}
    {a : ℂ → ℝ} {w : Word} (ha : Lift H (localCoord D.chart) a) (hw : w.ready) (hl : HasLawOn Q (readDisk p I second D a) (w.field p.q))
    {z : ℕ → ℂ} (hz : denseList (dwin hD) z) :
    ∀ᵐ h ∂Q, (chordIn p I second D a w h).Simple → Cov p.q (dwin hD) z (stripRead p I second (dwin hD) h) (chordIn p I second D a w h) := by
  have hq : flowing p.q := hp.1
  have hf : Extended D.chart half (onSphere (dwin hD)) := by rw [dwin_sphere]; exact (chart_strip hD.2.1).1.1
  have hfar : Disjoint (points (dwin hD)) (ball (-1 : ℂ) 1) := Set.disjoint_left.2 fun v hv hb => by
    have h1 : 0 < v.re := (dwin_strip hD hv).1
    have h2 := (Complex.abs_re_le_norm (v - -1)).trans_lt (mem_ball_iff_norm.1 hb)
    have h3 := (abs_lt.1 h2).2
    simp at h3
    linarith
  have hadm := N22_1.zbAdmissible_of_disjoint_ball one_pos hfar
  have hWt : dwin hD ≠ ⊤ := fun e => Set.disjoint_left.1 hfar (show (-1 : ℂ) ∈ points (dwin hD) by rw [e]; trivial) (mem_ball_self one_pos)
  have h1 := ae_cover hq hw hf ha hadm hWt hz
  have h2 : ∀ᵐ x ∂paired p.q w, ((graphPath p.q w x.2).map D.chart).Simple → Cov p.q (dwin hD) z
      (pullAdd (dwin hD) (localCoord (InverseOn D.chart half)) (fun v => chi p.q * a (localCoord (InverseOn D.chart half) v)) x.2)
      ((graphPath p.q w x.2).map D.chart) := by
    filter_upwards [h1, (N15_6.fieldGraph_graphPath hq.1 hw.1).2] with x h3 h4
    rw [h4]; exact h3
  have hP := N18_1Fin.isProb_paired hq.1 hw.1
  have h3 := N79_1Image.ae_map_of_standard (f := Prod.snd) measurable_snd.aemeasurable (P := fun k : HField =>
    ((graphPath p.q w k).map D.chart).Simple → Cov p.q (dwin hD) z
      (pullAdd (dwin hD) (localCoord (InverseOn D.chart half)) (fun v => chi p.q * a (localCoord (InverseOn D.chart half) v)) k)
      ((graphPath p.q w k).map D.chart)) h2
  rw [N4_1.paired_snd' hq.1 hw.1, ← hl.2] at h3
  filter_upwards [ae_of_ae_map hl.1 h3] with h h4 h5
  have h6 := h4 h5
  rwa [read_back hI hD hi ha h] at h6

/-- All pairs of rational rays of one line do not branch. -/
def Apart (p : PairParameters) (I : AnnularCut) (j : Bool) (h : Fld I.window) : Prop :=
  ∀ (e f u v u' v' a b δ η₁ ε δ' η' ε' : ℚ),
    let c : ℂ := (u:ℂ) + (v:ℂ) * Complex.I
    let c' : ℂ := (u':ℂ) + (v':ℂ) * Complex.I
    let w : ℂ := (a:ℂ) + (b:ℂ) * Complex.I
    let z : ℂ := (e:ℂ) + (f:ℂ) * Complex.I
    w ∈ ball c (δ:ℝ) → (δ:ℝ) < η₁ → (η₁:ℝ) < ε → 2 * (ε:ℝ) < π → ball c (ε:ℝ) ⊆ I.openStrip →
    z ∈ ball c' (δ':ℝ) → (δ':ℝ) < η' → (η':ℝ) < ε' → 2 * (ε':ℝ) < π → ball c' (ε':ℝ) ⊆ I.openStrip →
    ApartRays (I.localRay p j (win (ball c δ)) (win (ball c η₁)) (win (ball c ε)) w h)
      (I.localRay p j (win (ball c' δ')) (win (ball c' η')) (win (ball c' ε')) z h)

theorem apart_ae (hp : p.good) (hI : I.marked) (j : Bool) : ∀ᵐ h ∂I.gaussian p, Apart p I j h := by
  simp only [Apart, ae_all_iff]
  intro e f u v u' v' a b δ η₁ ε δ' η' ε' b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
  exact ae_apart hp hI j b1 b2 b3 b4 b5 b6 b7 b8 b9 b10

/-- **`InnerStep`.** The disks are read once in the annulus (`NeatStep`). -/
theorem innerStep_of (hNe : NeatStep) : InnerStep := by
  intro p hp hL I hI hs hm second K hK
  have hprob : IsProbabilityMeasure (I.gaussian p) := gaussStep p I hp hI
  have hfin' : IsFiniteMeasure (onHeld p I second) := by unfold onHeld; infer_instance
  have t1 := push (T := fun A => ∀ᵐ h ∂K A, Apart p I second h) hK.1
    (N8_1Fin.given_ae hK (p := fun z => Apart p I second z.2) (ae_restrict_of_ae (apart_ae hp hI second)))
  have t2 := push (T := fun A => Neat I A second) hK.1 (hNe p hp hL I hI hs hm second)
  filter_upwards [t1, t2] with A a1 a2 D hD a w ha hw hl
  have hDd : D ∈ I.disks A second := hD.elim (fun h => h.1) fun h => h.1
  have hi : InjOn (E I) (pt ⁻¹' D.U) := (a2.1 D hDd).1
  have hne : (points (dwin hDd)).Nonempty := ⟨_, (Rdg.chart_conf hDd).2.mapsTo (show Complex.I ∈ H by show 0 < Complex.I.im; simp)⟩
  obtain ⟨z, hz, hzr⟩ := exists_rat_dense (dwin hDd) hne
  filter_upwards [a1, chord_cover hp hI hDd hi ha hw.1 hl hz, chord_facts hp hD hw hl] with h h1 h2 h3 L hL1 hL2 hL3 t u ht hu hc hst
  have hG := h3.2.1
  have hcov := h2 hG
  obtain ⟨f1, f2⟩ := N17_2Step.firstTime_spec hL2
  have hf : D.first L ∈ Ico (0 : ℝ) 1 := ⟨f1.1, lt_of_le_of_ne f1.2 fun e => hL3 (by rw [← f2, show L.firstTime {D.enter} = 1 from e]; rfl)⟩
  have hL' : (onward D L).Simple := N4_5B.simple_part hL1.1 hf.1 hf.2 le_rfl
  have ht' : t ∈ Ioo (0:ℝ) 1 := ⟨ht, hc.1.2⟩
  have hu' : u ∈ Ioo (0:ℝ) 1 := ⟨hu, hc.2.1.2⟩
  have hrun : (onward D L).run t = (chordIn p I second D a w h).run u := by
    have := run_common ⟨ht.le, ht'.2.le⟩ ⟨hu.le, hu'.2.le⟩ hc.2.2 (s := 1) ⟨zero_le_one, le_rfl⟩
    simpa using this
  obtain ⟨v₀, hv₀, hv₀'⟩ := disk_sub hDd hst
  have hv₀m : v₀ ∈ points (dwin hDd) := by show pt v₀ ∈ D.U; rw [hv₀']; exact hst
  obtain ⟨i, c', δ', η', ε', ⟨u', v', rfl⟩, g2, g3, g4, g5, x, y, g7, g8, g9, g10, g11⟩ := hcov u hu' (points (dwin hDd) ∩ ball v₀ 1)
    ((dwin hDd).isOpen.inter isOpen_ball) inter_subset_left v₀ ⟨hv₀m, mem_ball_self one_pos⟩ (hrun ▸ hv₀'.symm)
  obtain ⟨s, hs1, hs2, hs3⟩ := onward_loc hL1.1 hf ht'
  have hst' : L.run s ∈ I.strip := by rw [hs2]; exact disk_sub hDd hst
  obtain ⟨c, w', δ, η₁, ε, a', b', ⟨u₁, v₁, rfl⟩, ⟨a₁, b₁, rfl⟩, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10⟩ :=
    hL1.2.2.2.2.1 s ⟨hf.1.trans_lt hs1.1, hs1.2⟩ hst'
  obtain ⟨x', y', q1, q2, q3, q4, q5⟩ := hs3 a' b' k7 k8 k9.le
  rw [N79_1.points_disc] at k4
  have k5' : ball ((u₁:ℂ) + (v₁:ℂ) * Complex.I) (ε:ℝ) ⊆ I.openStrip := by
    intro v hv
    obtain ⟨v', hv', e⟩ := k5 ⟨v, by rw [N79_1.points_disc]; exact hv, rfl⟩
    rw [← OnePoint.coe_injective e]; exact hv'
  have hε : (0:ℝ) < ε' := ((pos_of_mem_ball g2).trans g3).trans g4
  have g6' : ball ((u':ℂ) + (v':ℂ) * Complex.I) (ε':ℝ) ⊆ I.openStrip :=
    (ball_subset_closedBall.trans (g5.trans inter_subset_left)).trans (dwin_strip hDd)
  rw [disc_strip hp.1 hI second (dwin_strip hDd) hi
    (((ball_subset_ball g4.le).trans ball_subset_closedBall).trans (g5.trans inter_subset_left))] at g11
  obtain ⟨e, f, hef⟩ := hzr i
  rw [hef] at g2 g11
  exact further_of_rays hL' hG ht' hu' hc.2.2 q1 q2 q3 q4 g7 g8 g9 g10 (N63_1Fin.subarc_trans q5 k10) g11
    (h1 e f u₁ v₁ u' v' a₁ b₁ δ η₁ ε δ' η' ε' k4 (by exact_mod_cast k1) (by exact_mod_cast k2) k3 k5' g2 g3 g4
      (N79_1Pos.small_ball hε (g5.trans inter_subset_right)) g6')

end IGBlueprint.Lib.N79_1RulMov
