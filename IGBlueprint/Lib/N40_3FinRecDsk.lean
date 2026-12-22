import IGBlueprint.Lib.N40_3FinRecTip
import IGBlueprint.Lib.N25_6FinPla
import IGBlueprint.Lib.N25_6FinDisk
import IGBlueprint.Lib.N40_2RepGrmRay

/-!
# Node 40.3: the tip chart of a disk pair of a general word

`TipO`: a tip chart of the ray `e` at the time `s`, and the opening `o'` of a general word at the same tip. `TipO.chord`:
almost every disk pair of the general word is read, in the chart, from a chord without forces. `TipO.matched`: then so is
every ray which continues `e` by the path of the disk pair, with a plane field that has the disk field in its chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N40_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_1Fin IGBlueprint.Lib.N25_6Fin IGBlueprint.Lib.N27_5Fin
open IGBlueprint.Lib.N4_1Chain (clos)
open IGBlueprint.Lib.N22_1Fin (Leaves SamePast)
open IGBlueprint.Lib.N27_1Fin (Clear inest lch phys)
open IGBlueprint.Lib.N29_1 (cutExteriorField)
open IGBlueprint.Lib.N27_3Fin (word_ready trace_of_past)

variable {e : PlaneRay} {s : ℝ} {p : Seed} {V : Window} {o o' : Opening} {G k₀ : ℂ → ℂ} {δ : ℝ}
  {ℓ₁ ℓ₂ ℓ₃ : ℂ → ℂ} {a : ℝ}

/-- A tip chart and the opening of a general word at the tip. -/
structure TipO (e : PlaneRay) (s : ℝ) (p : Seed) (V : Window) (o o' : Opening) (G k₀ : ℂ → ℂ) (δ : ℝ)
    (ℓ₁ ℓ₂ ℓ₃ : ℂ → ℂ) (a : ℝ) : Prop where
  X : TipX e s p V o G k₀ δ ℓ₁ ℓ₂ ℓ₃ a 1
  hw : o'.a.w = o.a.w
  hz : o'.z = o.z
  val : o'.valid
  cal : o'.calibration p.q p.b p.C = 0
  str : o'.a.strength p.q = o.a.strength p.q
  clr : ∃ c > 0, Clear o'.word c ∧ ∀ z ∈ ball (0 : ℂ) 1, ‖k₀ z‖ < c

/-- The disk pair is read from the chord `w`, and its path stays in the window up to the edge. -/
structure Rdd (p : Seed) (o : Opening) (G k₀ : ℂ → ℂ) (δ : ℝ) (ℓ₃ : ℂ → ℂ) (a : ℝ) (y : DiskPair) (w : Curve × HField) :
    Prop where
  edge : o.toEdge (inest G k₀ a 1) y.1 = (lch Word.bare G k₀ δ ℓ₃).segment (inest G k₀ a 1) w.1
  fld : pullAdd (inest G k₀ a 1).middle.inside o.f (o.windowTerm (inest G k₀ a 1) p.q p.b) y.2 =
    (lch Word.bare G k₀ δ ℓ₃).localField (inest G k₀ a 1) p.q w.2
  hit : pt (o.inv (y.1.tip (o.exitClock (inest G k₀ a 1) y.1))) ∈ (inest G k₀ a 1).inner.edge.trace
  tips : ∀ v ≤ o.exitClock (inest G k₀ a 1) y.1, y.1.tip v ≠ o.poleImage ∧
    o.inv (y.1.tip v) ∈ closure (points (inest G k₀ a 1).outer.inside)

/-- The window term is continuous on the middle cap. -/
theorem cont_win {N : Nest} (hu : o.usable N) (p : Seed) :
    ContinuousOn (o.windowTerm N p.q p.b) (points N.middle.inside) := by
  obtain ⟨l, hl, h0, hw⟩ := exists_branch hu
  have hN := hu.2.1
  have hO := hN.2.2.1
  have hV := middle_le hN
  have hmO : points N.middle.inside ⊆ clos N.outer := fun z hz =>
    clos_mono hN.2.2.2.2 (subset_closure ⟨z, hz, rfl⟩)
  have hFm := (continuousOn_prof hl (o.a.strength p.q) p.b).mono (hmO.trans (clos_sub_dbl hO))
  have hhar : ContinuousOn (fun z => o.a.harmonic p.q p.C (o.f z)) (points N.middle.inside) := by
    refine (N21_3.harmonicOnNhd_harmonic o.a p.q p.C).continuousOn.comp (opening_conf hu).1.continuousOn fun z hz => ?_
    have := f_mid hu hz
    rw [PlaneTurn.points_punctured] at this
    exact this.1
  refine ((((N2_2Integrand.continuousOn_mean o.word p.q).mono hV).add hFm).sub hhar |>.add_const
    (o.calibration p.q p.b p.C)).congr fun z hz => ?_
  have h1 := windowTerm_eq hu hl h0 hw p.q p.b p.C (hmO hz) (hV hz)
  show _ = o.word.mean p.q z + prof l (o.a.strength p.q) p.b z - o.a.harmonic p.q p.C (o.f z) + _
  linarith

namespace TipO

variable (Y : TipO e s p V o o' G k₀ δ ℓ₁ ℓ₂ ℓ₃ a)
include Y

theorem usable : o'.usable (inest G k₀ a 1) := usable_eq Y.hz Y.val Y.X.usable

theorem equiv (hq : 0 < p.q) : Equivalent (o'.model.experiment (inest G k₀ a 1) p.q)
    ((lch Word.bare G k₀ δ ℓ₃).experiment (inest G k₀ a 1) p.q) := by
  obtain ⟨c, hc0, hcl, hc⟩ := Y.clr
  exact ((N4_1Final.n4_1 p.q hq).1 _ _ _ Y.X.nst.valid (N5_2L.launch_valid_id Y.X.nst.valid (word_ready Y.val hc0 hcl))
    Y.X.launch (Y.X.nst.launch_matches Y.X.L.d3 Y.X.L.e3 Y.X.L.n3 (bare_clear 1) hcl hc p.q)).1

/-- **From the chord to the disk pair of the general word.** -/
theorem chord (hp : p.good) {L : CircleWord → Measure DiskPair} (hL : DiskKernels p.q p.b p.C L)
    {Q : Curve × HField → Prop} (hQ : ∀ᵐ w ∂paired p.q Word.bare, Q w) :
    ∀ᵐ y ∂L o'.a, ∃ w, Q w ∧ Rdd p o G k₀ δ ℓ₃ a y w := by
  have hu := Y.usable
  have hS : Surv (geo_of_valid hu.1) p.q p.b p.C (L o'.a) := surv_of_kernels hp.1 _ Y.val.1 hL
  obtain ⟨hr, -, hAE, hE⟩ := window_law hp.1 hu hS
  have hm := N4_1.experiment_aemeasurable Y.X.nst.valid Y.X.launch hp.1
  have hpr : IsProbabilityMeasure (paired p.q Word.bare) := N4_1.isProbabilityMeasure_paired hp.1 bare_ready.1
  have hpr' : IsFiniteMeasure (paired p.q (lch Word.bare G k₀ δ ℓ₃).word) := by
    show IsFiniteMeasure (paired p.q Word.bare); infer_instance
  have h1 : ∀ᵐ u ∂(lch Word.bare G k₀ δ ℓ₃).experiment (inest G k₀ a 1) p.q, ∃ w, Q w ∧
      u = ((lch Word.bare G k₀ δ ℓ₃).segment (inest G k₀ a 1) w.1,
        (lch Word.bare G k₀ δ ℓ₃).localField (inest G k₀ a 1) p.q w.2) :=
    N27_3Fin.ae_map_ae hm (hQ.mono fun w hw => ⟨w, hw, rfl⟩)
  have h2 := hE.1.ae_le ((Y.equiv hp.1).1.ae_le h1)
  obtain ⟨⟨t, ht, hg, hEt, hKt, hRg⟩, -⟩ := exists_tub_ae hp.1 hu hS
  have hinv : t.inv = o.inv := by rw [ht]; exact inv_eq' Y.hw Y.hz
  filter_upwards [ae_of_ae_map hAE h2, hRg] with y ⟨w, hw, he⟩ hy
  have hT : t.time y.1 = o.exitClock (inest G k₀ a 1) y.1 := by
    unfold Tube.Tub.time Opening.exitClock
    rw [hEt, hinv]; rfl
  refine ⟨w, hw, ?_, ?_, ?_, fun v hv => ?_⟩
  · rw [← toEdge_eq Y.hw Y.hz]; exact congrArg Prod.fst he
  · have h3 : pullAdd (inest G k₀ a 1).middle.inside o'.f (fun z => o'.windowTerm (inest G k₀ a 1) p.q p.b z -
        o'.calibration p.q p.b p.C) y.2 = _ := congrArg Prod.snd he
    rw [Y.cal, f_eq Y.hw Y.hz, windowTerm_eq' Y.hw Y.hz _ Y.str] at h3
    simp only [sub_zero] at h3
    exact h3
  · obtain ⟨-, -, hin, -⟩ := hy.exit_spec hg
    rw [hT, hEt, hinv] at hin
    exact hin
  · obtain ⟨h3, h4⟩ := hy.tips hg le_rfl v (hT ▸ hv)
    have hpole : t.poleImage = o.poleImage := by
      rw [ht]; unfold Opening.poleImage; rw [Y.hw, Y.hz]
    rw [hKt, hinv] at h4
    refine ⟨hpole ▸ h3, ?_⟩
    have hN := Y.X.nst.valid
    rw [← clos_eq_closure]
    exact clos_mono hN.2.2.2.2 (clos_mono hN.2.2.2.1 h4)

variable {T : ℝ}

/-- **A ray which continues `e` by the path of the disk pair is read from the chord.** -/
theorem matched (hp : p.good) (hg : e.geometricTo T) (hs : s ≤ T) {y : DiskPair} {w : Curve × HField}
    (hy : Rdd p o G k₀ δ ℓ₃ a y w) {b : PlaneRay} {h : PlaneField} (hb : b.generated) (hl : Leaves V b)
    (hsb : s ≤ b.exitTime V) (hpast : SamePast b e s) (htip : ∀ v, y.1.tip v = (b.inward s).tip v)
    (hcut : cutExteriorField p b s h = restrictField punctured y.2) :
    Matched (U := ⊤) e s p o G k₀ δ ℓ₁ ℓ₂ ℓ₃ a 1 (b.exitRay V, h) w := by
  set N := inest G k₀ a 1 with hN
  have hz : 0 < o.z.im := Y.X.C.hz
  have htr : b.trace s = e.trace s := hpast.trace le_rfl
  have hinv : b.inv s = e.inv s := hpast.inv le_rfl
  have hphys : (localCoord (e.inv s) ∘ o.f) = phys (e.trace s) o := funext fun z => N27_3Fin.inv_eq hg hs _
  refine ⟨?_, Tip.read_id Y.X.C Y.X.L Y.X.ha Y.X.hD Y.X.hδ hg hs rfl hp Y.X.w Word.bare (V := ⊤)
    (fun _ _ => mem_univ _) ?_⟩
  · show o.toEdge N ((b.exitRay V).inward s) = _
    rw [← hy.edge]
    set T0 : ℝ≥0 := ⟨b.exitTime V - s, sub_nonneg.2 hsb⟩ with hT0
    have hsT : s + (T0 : ℝ) = b.exitTime V := by show s + (b.exitTime V - s) = _; ring
    have hle : o.exitClock N y.1 ≤ T0 := by
      by_contra hlt
      obtain ⟨hne, hmem⟩ := hy.tips T0 (not_le.1 hlt).le
      have hstep := ((hb (s + T0)).2.2.2 s (by linarith [T0.coe_nonneg])).2.2.2 T0 le_rfl
      have h1 : b.inv s (pt ((b.inward s).tip T0)) = pt (b.η (s + T0)) := hstep.2.1
      have h2 := Y.X.maps hmem
      rw [← hphys] at h2
      have h3 : (localCoord (e.inv s) ∘ o.f) (o.inv (y.1.tip T0)) = b.η (s + T0) := by
        show value (e.inv s (pt (o.f (o.inv (y.1.tip T0))))) = _
        rw [f_inv hz hne, ← hinv, htip, h1]; rfl
      rw [h3, hsT] at h2
      exact hl.1 h2
    refine (toEdge_congr (T := T0) (fun v hv => ?_) hy.hit hle).symm
    rw [htip]
    have h4 := tip_stopped (a := b) 0 (s := s) (T := b.exitTime V) (t := v) (by
      have : (v : ℝ) ≤ T0 := NNReal.coe_le_coe.2 hv
      linarith)
    have h5 : b.addIndex 0 = b := by
      show (⟨fun s => b.U s + (0 : ℤ) * fullTurn, b.X, b.η⟩ : PlaneRay) = b
      simp
    rwa [h5] at h4
  · rw [← hy.fld]
    have hch : b.chartTerm p s = e.chartTerm p s := N21_2Fin.chartTerm_past htr p
    have hu := Y.X.usable
    obtain ⟨c1, c2⟩ := opening_conf hu
    have c3 := f_mid hu
    have hgen := hb s
    obtain ⟨d1, d2, d3⟩ := N21_2Fin.chart_conf hb s
    have hbt := N21_2Fin.contOn_chart_back hb p s
    have hct : ContinuousOn (o.windowTerm N p.q p.b) (points N.middle.inside) := cont_win hu p
    have e1 := (pullAdd_restr c1 c2 c3 punctured_le hct y.2).symm
    rw [e1, ← hcut]
    unfold cutExteriorField
    rw [N4_6FieldCompose.pullAdd_comp d1 d2 (fun _ _ => mem_univ _) hbt c1 c2 c3 hct]
    refine N4_6FieldRead.pullAdd_congr_on _ (fun u _ => ?_) fun u _ => ?_
    · show localCoord (e.inv s) (o.f u) = localCoord (b.inv s) (o.f u); rw [hinv]
    · show o.windowTerm N p.q p.b u - e.chartTerm p s (localCoord (e.inv s) (o.f u)) =
        -b.chartTerm p s (localCoord (b.inv s) (o.f u)) + _
      rw [hinv, hch]; ring

end TipO

end IGBlueprint.Lib.N40_3Fin
