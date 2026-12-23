import IGBlueprint.Lib.N50_2FinUlw

/-!
# Node 50.2, `LenStep`: the other lenses are read from the rays and the field off the lens

`uns_loc`: the field of a lens depends on the plane field in the window of the lens only. `oth_low`: on the event `EL`, the field of a lens of `m` other
than the lens of `q a` is read from the four rays and the field off the lens of `q a`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped Real Classical

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N32_1Fin hiding CodeStep
open IGBlueprint.Lib.N32_3Fin (ctr gfld Reads Ker)
open IGBlueprint.Lib.N34_5Fin (wls len sec act Geo Sites)
open IGBlueprint.Lib.N36_2Fin (swp prj arl)
open IGBlueprint.Lib.N48_2Fin (Env lE off4 rc rec_ac reads_ac prj_diff prj_lift read_plane cls points_cls)
open IGBlueprint.Lib.N48_3Fin (lQ Zd zd_meas zd_q mp_swp rec_map)

/-- **The field of a lens depends on the plane field in its window only.** -/
theorem uns_loc {k : ℝ} {l : Lens} {z : ℂ} (hk : 0 < k) (hv : l.valid) (hin : InjOn l.project H) {T T' : PlaneField}
    (h : ∀ ψ : PlaneTest, tsupport ψ ⊆ points (l.window z) → T ψ = T' ψ) : l.unsigned k z T = l.unsigned k z T' := by
  have hj : InjOn (prj l z) H := fun x hx y hy e => hin hx hy (add_right_cancel (b := z) e)
  have hd : DifferentiableOn ℂ (prj l z) H := prj_diff hv
  have hc : ContinuousOn (fun w => -chi k * arl l w) H := continuousOn_const.mul (prj_lift (z := z) hv).1
  rw [N36_2Fin.uns_eq hk hv hin, N36_2Fin.uns_eq hk hv hin]
  refine N25_2.fld_ext fun φ => ?_
  obtain ⟨ψ, p1, p2⟩ := N21_2Fin.exists_push (U := (⊤ : Window)) (V := hWin) hd hj (fun _ _ => mem_univ _) φ
  rw [p1.apply hd hj (fun _ _ => mem_univ _) hc, p1.apply hd hj (fun _ _ => mem_univ _) hc]
  congr 1
  refine h ψ (p2.trans ?_)
  rintro _ ⟨w, hw, rfl⟩
  have h1 : w ∈ H := φ.tsupport_subset hw
  rw [N34_5FinPrj.points_window, ← N34_5FinPrj.project_image hv]
  exact ⟨_, mem_image_of_mem _ h1, rfl⟩

variable {K : ℝ} {G : HGraph} {F : WPField (sd (dual K)).r → PlaneRay} {q : ℕ → ℂ} {L R : ℕ → PlaneField → Ray}

/-- The field of the lens of `m` at the mark `q c`. -/
abbrev Lw (K : ℝ) (q : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) (m c : ℕ) (h : PlaneField) : HField :=
  (lp K q L R m c h).lowerField (dual K) (q m) (sec (dual K) L m h)

/-- The same field if the lens is not the one of `q a`. -/
def Lo (K : ℝ) (q : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) (m a c : ℕ) (h : PlaneField) : HField :=
  if h ∈ Oth K q L R m a c then Lw K q L R m c h else 0

/-- The sections at two marks. -/
theorem sec_gfld (k : ℝ) (L : ℕ → PlaneField → Ray) (i m : ℕ) (h : PlaneField) :
    sec k L m h = shift (gfld k (L i) h) (((L m h).groundIndex - (L i h).groundIndex : ℤ) * (sd k).r) := by
  show shift h (((L m h).groundIndex : ℝ) * (sd k).r) = shift (shift h (((L i h).groundIndex : ℝ) * (sd k).r)) _
  rw [N25_2Pin.shift_shift]
  congr 1; push_cast; ring

variable (E : Env K G F q L R) {i m : ℕ} {Y : Type} [MeasurableSpace Y] {Q : PlaneField → Y}
include E

/-- The field of a lens is measurable. -/
theorem lw_meas (i m a c : ℕ) (hO : NullMeasurableSet (Oth K q L R m a c) (PL K q L R i m a)) : AEMeasurable (Lo K q L R m a c) (PL K q L R i m a) := by
  have h1 : AEMeasurable (fun h => signedIn (dual K) (N36_2Fin.Fie.rw' (dual K) (q c) q L R m (swp (dual K) h)))
      ((plaw (sd (dual K))).restrict {h | swp (dual K) h ∈ act (dual K) (q c) q m}) :=
    (N48_1Fin.meas_in _).comp_aemeasurable ((N36_2Fin.Fie.cell (E.base c) m).2.1.comp_quasiMeasurePreserving
      ((mp_swp E).quasiMeasurePreserving.restrict fun h hh => hh))
  have hU := ugm_ae E i m
  have h2 : AEMeasurable (Lw K q L R m c) ((PL K q L R i m a).restrict (Oth K q L R m a c)) := by
    have hsub : (PL K q L R i m a).restrict (Oth K q L R m a c) ≤ (plaw (sd (dual K))).restrict {h | swp (dual K) h ∈ act (dual K) (q c) q m} :=
      (Measure.restrict_mono_measure Measure.restrict_le_self _).trans (Measure.restrict_mono_ae (hU.mono fun h g hE => (g.iff c).1 hE.1))
    refine (h1.mono_measure hsub).congr ?_
    filter_upwards [ae_restrict_mem₀ hO, ae_restrict_of_ae (ae_restrict_of_ae hU)] with h h3 g
    exact (g.low c h3.1).symm
  exact (aemeasurable_indicator_iff₀ hO).2 h2

/-- **The field of another lens** is read from the rays and the field off the lens. -/
theorem oth_low (a c : ℕ) (hQ : Reads (plaw (sd (dual K))) Q (rc K F q L R i m)) :
    Recovers (PL K q L R i m a) (Zd K L i Q (Dl K q L R i m a)) (Lo K q L R m a c) := by
  have := E.prob
  have i1 : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have i2 : Nonempty HField := ⟨0⟩
  have hac := pl_ac (K := K) (q := q) (L := L) (R := R) i m a
  have hD := dl_rec E a hQ
  let en : Walls → N28_2Fin.RayStd × N28_2Fin.RayStd := fun w => (N28_2Fin.encR w.1, N28_2Fin.encR w.2)
  have hen : Measurable en := (N28_2Fin.measurable_encR.comp measurable_fst).prodMk (N28_2Fin.measurable_encR.comp measurable_snd)
  have hZ := (zd_meas E (i := i) hD).mono_ac hac
  have hq := zd_q E (i := i) hD
  have r1 : Recovers (PL K q L R i m a) (Zd K L i Q (Dl K q L R i m a)) fun h => en (N34_5Fin.wal L R m h) :=
    rec_ac (rec_map (N30_4Fin.Recovers.trans hq (E.wal_m hQ)) hen) hac
  have r2 := N30_4Fin.Recovers.trans (rec_ac hq hac) (oth_rec E a c hQ)
  have r3 := rec_ac (N30_4Fin.Recovers.trans hq (E.gi_rec hQ)) hac
  have r4 : Recovers (PL K q L R i m a) (Zd K L i Q (Dl K q L R i m a)) fun h => N2_3.pcode (Zd K L i Q (Dl K q L R i m a) h).2 :=
    ⟨hZ, fun p => N2_3.pcode p.2, N2_3.measurable_pcode.comp measurable_snd, ae_of_all _ fun _ => rfl⟩
  have r5 := N30_4Fin.Recovers.pair (N30_4Fin.Recovers.pair r1 r2) (N30_4Fin.Recovers.pair r3 r4)
  have hX := r5
  obtain ⟨a1, g, hg, hge⟩ := hX
  have hstd : N22_1Fin.StdAe (PL K q L R i m a) := by
    obtain ⟨S, x, y, c, d, h1, h2, h3⟩ := N32_3Fin.std_plaw (dual K)
    exact ⟨S, x, y, c, d, h1, h2, hac.ae_le h3⟩
  refine N30_4Fin.Recovers.trans r5 (N32_3Fin.recovers_std hstd ((hg.comp_aemeasurable a1).congr hge)
    (lw_meas E i m a c (N48_3Fin.null_of (oth_rec E a c hQ)))
    (D := {h | ((∀ n, (N34_5Fin.wal L R m h).1 n ∈ N22_1Fin.Good) ∧ ∀ n, (N34_5Fin.wal L R m h).2 n ∈ N22_1Fin.Good) ∧ (h ∈ Oth K q L R m a c →
      ((lp K q L R m c h).valid ∧ InjOn (lp K q L R m c h).project H) ∧
        points ((lp K q L R m c h).window (q m)) ⊆ points (cls (Dl K q L R i m a h)))}) ?_ ?_)
  · filter_upwards [hac.ae_le (E.wal_good m), hac.ae_le (ugm_ae E i m), ae_restrict_mem₀ (el_null E i m a)] with h h1 g hE
    refine ⟨h1, fun hO => ⟨g.val c hO.1, fun p hp => ?_⟩⟩
    rw [points_cls, show Dl K q L R i m a h = (lp K q L R m a h).window (q m) from ite_eq_left hE]
    intro hc
    obtain ⟨p', h6, h7⟩ := mem_closure_iff.1 hc _ ((lp K q L R m c h).window (q m)).isOpen hp
    exact hO.2 (TopologicalSpace.Opens.ext (comp_eq (g.comp c hO.1) (g.comp a hE.2.1) h6 h7))
  · rintro x ⟨⟨x1, x2⟩, x3⟩ y ⟨⟨y1, y2⟩, y3⟩ hxy
    obtain ⟨e1, e2⟩ := Prod.mk.inj hxy
    obtain ⟨e3, e4⟩ := Prod.mk.inj e1
    obtain ⟨e5, e6⟩ := Prod.mk.inj e2
    obtain ⟨e7, e8⟩ := Prod.mk.inj e3
    have hw : N34_5Fin.wal L R m x = N34_5Fin.wal L R m y := by
      refine Prod.ext ?_ ?_
      · have := congrArg N28_2Fin.decR e7
        rwa [N28_2Fin.decR_encR x1, N28_2Fin.decR_encR y1] at this
      · have := congrArg N28_2Fin.decR e8
        rwa [N28_2Fin.decR_encR x2, N28_2Fin.decR_encR y2] at this
    have hl : lp K q L R m c x = lp K q L R m c y := by unfold lp; rw [hw]
    have hO : x ∈ Oth K q L R m a c ↔ y ∈ Oth K q L R m a c := decide_eq_decide.1 e4
    have hp : (Zd K L i Q (Dl K q L R i m a) x).2 = (Zd K L i Q (Dl K q L R i m a) y).2 := by
      rw [← N2_3.pdec_pcode (Zd K L i Q (Dl K q L R i m a) x).2, e6, N2_3.pdec_pcode]
    unfold Lo
    by_cases h1 : x ∈ Oth K q L R m a c
    · have h2 := hO.1 h1
      rw [ite_eq_left h1, ite_eq_left h2]
      obtain ⟨⟨v1, v2⟩, v3⟩ := x3 h1
      have w3 := (y3 h2).2
      unfold Lw
      rw [← hl] at w3 ⊢
      refine congrArg (fun T : HField => signedIn (dual K) (shift T (π * chi (dual K)))) (uns_loc (N17_1Fin.dual_pos' E.pos) v1 v2 fun ψ hψ => ?_)
      rw [sec_gfld _ L i m x, sec_gfld _ L i m y, N25_2Pin.shift_apply, N25_2Pin.shift_apply, e5]
      have h3 := read_plane (gfld (dual K) (L i) x) (hψ.trans v3)
      have h4 := read_plane (gfld (dual K) (L i) y) (hψ.trans w3)
      rw [← h3, ← h4]
      congr 1
      exact congrArg (fun p : Patch => p.read ψ) hp
    · rw [ite_eq_right h1, ite_eq_right (hO.not.1 h1)]

end IGBlueprint.Lib.N50_2Fin
