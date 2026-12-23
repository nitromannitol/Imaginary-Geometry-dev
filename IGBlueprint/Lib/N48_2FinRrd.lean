import IGBlueprint.Lib.N48_2FinRdt

/-!
# Node 48.2: the boundary data are read from the exterior and the piece

`od`: the order of the marks off the disk. `det_od`: the walls, this order and the piece determine the rays at the mark. `rr_det`: they determine the
boundary data. `rr_read`: the boundary data are read from the walls, the past, the field off the disk and the piece.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped Real Classical

namespace IGBlueprint.Lib.N48_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N32_1Fin hiding CodeStep
open IGBlueprint.Lib.N32_3Fin (ctr Smp codeStep good_ae Good Ker Reads gfld)
open IGBlueprint.Lib.N34_5Fin
open IGBlueprint.Lib.N36_2Fin (swp)
open IGBlueprint.Lib.N36_2Fin.Fie (bas ordE plc ord_read)
open IGBlueprint.Lib.N48_1Fin (Turn turn_ae)

variable {K : ℝ} {G : HGraph} {F : WPField (sd (dual K)).r → PlaneRay} {q : ℕ → ℂ} {L R : ℕ → PlaneField → Ray}

/-- The order of the marks off the disk. -/
def od (K : ℝ) (b : ℕ) (q : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) (i : ℕ) (h : PlaneField) : ℕ → ℕ → Bool :=
  fun a a' => decide (h ∈ ordE (dual K) (q b) q L R i (q a) (q a'))

namespace Env
variable (E : Env K G F q L R)
include E

/-- **The walls, the order off the disk and the piece determine the rays at the mark.** -/
theorem det_od (b i m : ℕ) : ∃ D : Set PlaneField, (∀ᵐ h ∂plaw (sd (dual K)), h ∈ D) ∧
    ∀ x ∈ D, ∀ y ∈ D, x ∈ EE K b q L R i m → y ∈ EE K b q L R i m →
      wal L R i x = wal L R i y → od K b q L R i x = od K b q L R i y → AA K G b q L R i m x = AA K G b q L R i m y →
        wal L R m x = wal L R m y ∧ wal L R m (swp (dual K) x) = wal L R m (swp (dual K) y) ∧
        (L m x).groundIndex - (L i x).groundIndex = (L m y).groundIndex - (L i y).groundIndex ∧
        (R m x).groundIndex - (L i x).groundIndex = (R m y).groundIndex - (L i y).groundIndex := by
  have B := E.base b
  have hbd : ∀ {p : PlaneField → Prop}, (∀ᵐ h ∂lawAt (dual K) (q b) q i, p h) → ∀ᵐ h ∂plaw (sd (dual K)), h ∈ act (dual K) (q b) q i → p h := fun {p} hp =>
    ae_imp_of_ae_restrict hp
  obtain ⟨D₁, d1, d2⟩ := idx_ae B E.ver i m
  have o2 := hbd (E.sc_ae b i)
  have o3 := hbd (E.tw_ae b i)
  have o4 : ∀ᵐ h ∂plaw (sd (dual K)), Geo (dual K) q (L · (swp (dual K) h)) (R · (swp (dual K) h)) (ctr (dual K) (swp (dual K) h)) := by
    have o1 := B.geo
    rw [← N36_2Fin.law_swp E.flow] at o1
    exact ae_of_ae_map (N36_2Fin.measurable_swp E.flow).aemeasurable o1
  refine ⟨{h | h ∈ D₁ ∧ (h ∈ act (dual K) (q b) q i → ∀ m, q m ∈ points ((lE K b q L R i h).window (q i)) →
        Sc (dual K) q (q b) (L · h) (R · h) (ctr (dual K) h) i m (lE K b q L R i h) (cB K G b q L R i h) (lb (lE K b q L R i h) (q i) (q m))) ∧
      Good (dual K) F (q i) (L i) (R i) h ∧ Good (dual K) F (q m) (L m) (R m) h ∧ Turn (dual K) (q m) (L m) (R m) h ∧
      Geo (dual K) q (L · (swp (dual K) h)) (R · (swp (dual K) h)) (ctr (dual K) (swp (dual K) h)) ∧
      (h ∈ act (dual K) (q b) q i → ∀ m, q m ∈ points ((lE K b q L R i h).window (q i)) →
        ∃ l : Lens, l.atWalls (dual K) (wls (L m (swp (dual K) h)) (R m (swp (dual K) h))) .right)}, ?_, ?_⟩
  · filter_upwards [d1, o2, E.good i, E.good m, E.turn m, o4, o3] with h a1 a3 a4 a5 a6 a7 a8
    refine ⟨a1, fun h0 => (a3 h0).2, a4, a5, a6, a7, fun h0 m hm => ?_⟩
    have S := (a3 h0).2 m hm
    obtain ⟨p, hp⟩ : (Dm (lE K b q L R i h) (q i) (AA K G b q L R i m h)).Nonempty := ⟨_, _, I_H, rfl⟩
    have ho : IsOpen (Dm (lE K b q L R i h) (q i) (AA K G b q L R i m h)) := S.dm_open
    obtain ⟨a, h1⟩ := B.sites.dense.1.exists_mem_open ho ⟨p, hp⟩
    exact ⟨_, ((a8 h0).2 m hm a h1).2.fit'.1⟩
  · rintro x ⟨x1, x3, x4, x5, x6, x7, x8⟩ y ⟨y1, y3, y4, y5, y6, y7, y8⟩ ⟨hx, hxm⟩ ⟨hy, hym⟩ hw hC hA
    have hl := lE_eq (K := K) (b := b) (q := q) hw
    have S := x3 hx m hxm
    have S₁ := y3 hy m hym
    unfold AA at hA
    rw [← hl] at S₁ hA hym
    have hc : (ctr (dual K) x).side (q m) .right = (ctr (dual K) y).side (q m) .right := by
      refine side_det S.geo S₁.geo B.sites.dy m (order_eq S S₁ hA (j := b) ?_ fun a a' ha ha' => ?_)
      · exact (N34_5Fin.mark_lens B.sites S.geo hx).2
      · have h1 := congrFun (congrFun hC a) a'
        have h2 : x ∈ ordE (dual K) (q b) q L R i (q a) (q a') ↔ y ∈ ordE (dual K) (q b) q L R i (q a) (q a') := decide_eq_decide.1 h1
        have p1 : x ∈ plc (dual K) (q b) q L R i (q a) (q a') := ⟨hx, ha, ha'.imp id (congrArg q)⟩
        have p2 : y ∈ plc (dual K) (q b) q L R i (q a) (q a') := by
          refine ⟨hy, ?_, ha'.imp (fun h => ?_) (congrArg q)⟩
          · show q a ∉ points ((lE K b q L R i y).window (q i)); rwa [← hl]
          · show q a' ∉ points ((lE K b q L R i y).window (q i)); rwa [← hl]
        exact ⟨fun h => (h2.1 ⟨h, p1⟩).1, fun h => (h2.2 ⟨h, p2⟩).1⟩
    have hs : (ctr (dual K) (swp (dual K) x)).side (q m) .left = (ctr (dual K) (swp (dual K) y)).side (q m) .left := by
      rw [x6.right, y6.right] at hc
      have := congrArg Curve.rev hc
      rwa [N14_1.rev_rev_curve, N14_1.rev_rev_curve] at this
    have w1 : wls (L m (swp (dual K) y)) (R m (swp (dual K) y)) = wls (L m (swp (dual K) x)) (R m (swp (dual K) x)) :=
      same_wls B.sites.dy x7 y7 m hs (x8 hx m hxm) (y8 hy m (hl ▸ hym))
    have w2 := (turn_iff x6 y6).1 w1.symm
    obtain ⟨r1, r2, r3⟩ := (wls_iff x5 y5).1 w2
    obtain ⟨s1, s2, s3⟩ := (wls_iff x4 y4).1 hw
    have e1 := d2 x x1 y y1 s1 r1
    exact ⟨w2, w1.symm, e1, by omega⟩

/-- The walls are rays with codes. -/
theorem wal_good (i : ℕ) : ∀ᵐ h ∂plaw (sd (dual K)), (∀ n, (wal L R i h).1 n ∈ N22_1Fin.Good) ∧ ∀ n, (wal L R i h).2 n ∈ N22_1Fin.Good := by
  filter_upwards [E.turn i] with h t
  obtain ⟨A, B, N, hA, hB, h1, -⟩ := t.walls
  have e1 : (wal L R i h).1 = A.sequence := congrArg Prod.fst h1
  have e2 : (wal L R i h).2 = (B.addIndex N).sequence := congrArg Prod.snd h1
  rw [e1, e2]
  exact ⟨fun n => N29_7Fin.good_seq hA n, fun n => N32_3Fin.good_seq hB N n⟩

/-- **The walls, the order off the disk and the piece determine the boundary data.** -/
theorem rr_det (b i m : ℕ) : ∃ D : Set PlaneField, (∀ᵐ h ∂plaw (sd (dual K)), h ∈ D) ∧
    ∀ x ∈ D, ∀ y ∈ D, x ∈ EE K b q L R i m → y ∈ EE K b q L R i m →
      wal L R i x = wal L R i y → od K b q L R i x = od K b q L R i y → AA K G b q L R i m x = AA K G b q L R i m y →
        RR K G b q L R i m x = RR K G b q L R i m y := by
  obtain ⟨D, h1, h2⟩ := E.det_od b i m
  refine ⟨D, h1, fun x hx y hy ex ey hw hC hA => ?_⟩
  obtain ⟨-, w2, -, w4⟩ := h2 x hx y hy ex ey hw hC hA
  have hl := lE_eq (K := K) (b := b) (q := q) hw
  have hD : Dw K G b q L R i m x = Dw K G b q L R i m y := by
    unfold Dw; rw [ite_eq_left ex, ite_eq_left ey, hl, hA]
  have hi : ix K G b q L R i m x = ix K G b q L R i m y := by unfold ix; rw [hD]
  have hp : lp K G b q L R i m x = lp K G b q L R i m y := by
    unfold lp; rw [hi]
    show diskAt _ _ _ _ = diskAt _ _ _ _
    rw [w2]
  have hb : bb K G b q L R i m x = bb K G b q L R i m y := by unfold bb; rw [hl, hp, hA]
  have ha : al K G b q L R i m x = al K G b q L R i m y := by unfold al; rw [hl, hp, hA, hb]
  have h0 : i0 L R i m x = i0 L R i m y := by unfold i0; omega
  have hW : Wn K G b q L R i m x = Wn K G b q L R i m y := by unfold Wn xe; rw [hb, ha, h0, hA]
  unfold RR xe; rw [hW, hA]

/-- **The boundary data are read from the exterior and the piece.** -/
theorem rr_read (hq : ∀ a, q a ∈ dyadicSeeds ⊤) (b i m : ℕ) (hR : AEMeasurable (RR K G b q L R i m) (PE K b q L R i m)) :
    Recovers (PE K b q L R i m) (fun h => (bas (dual K) (q b) q L R i h, AA K G b q L R i m h)) (RR K G b q L R i m) := by
  have B := E.base b
  have := E.prob
  have hac : PE K b q L R i m ≪ plaw (sd (dual K)) := Measure.restrict_le_self.absolutelyContinuous
  have hb : AEMeasurable (bas (dual K) (q b) q L R i) (PE K b q L R i m) := (N36_2Fin.Fie.cell B i).1.mono_ac (pe_ac b i m)
  have r1 : Recovers (PE K b q L R i m) (bas (dual K) (q b) q L R i) (od K b q L R i) :=
    N30_4FinJoi.recovers_pi hb fun a => N30_4FinJoi.recovers_pi hb fun a' => rec_ac (ord_read B E.ver (E.fine_ae b) i (hq a) (hq a')) (pe_ac b i m)
  let en : Walls → N28_2Fin.RayStd × N28_2Fin.RayStd := fun w => (N28_2Fin.encR w.1, N28_2Fin.encR w.2)
  have hen : Measurable en := (N28_2Fin.measurable_encR.comp measurable_fst).prodMk (N28_2Fin.measurable_encR.comp measurable_snd)
  have r2 : Recovers (PE K b q L R i m) (fun h => (bas (dual K) (q b) q L R i h, AA K G b q L R i m h))
      (fun h => (en (wal L R i h), od K b q L R i h, AA K G b q L R i m h)) := by
    obtain ⟨-, g, hg, hge⟩ := r1
    refine ⟨hb.prodMk (E.aa_meas b i m), fun p => (en p.1.1, g p.1, p.2), (hen.comp measurable_fst.fst).prodMk ((hg.comp measurable_fst).prodMk measurable_snd), ?_⟩
    filter_upwards [hge] with h h1
    show (en (wal L R i h), g (bas (dual K) (q b) q L R i h), _) = _
    rw [h1]
  obtain ⟨D, h1, h2⟩ := E.rr_det b i m
  have hX : AEMeasurable (fun h => (en (wal L R i h), od K b q L R i h, AA K G b q L R i m h)) (PE K b q L R i m) := by
    obtain ⟨a1, g, hg, hge⟩ := r2
    exact (hg.comp_aemeasurable a1).congr hge
  have hstd : N22_1Fin.StdAe (PE K b q L R i m) := by
    obtain ⟨S, x, y, c, d, h1, h2, h3⟩ := N32_3Fin.std_plaw (dual K)
    exact ⟨S, x, y, c, d, h1, h2, hac.ae_le h3⟩
  refine N30_4Fin.Recovers.trans r2 (N32_3Fin.recovers_std hstd hX hR
    (D := D ∩ (EE K b q L R i m ∩ {h | (∀ n, (wal L R i h).1 n ∈ N22_1Fin.Good) ∧ ∀ n, (wal L R i h).2 n ∈ N22_1Fin.Good})) ?_ ?_)
  · filter_upwards [hac.ae_le h1, E.pe_mem b i m, hac.ae_le (E.wal_good i)] with h a1 a2 a3 using ⟨a1, a2, a3⟩
  · rintro x ⟨x1, x2, x3, x4⟩ y ⟨y1, y2, y3, y4⟩ hxy
    obtain ⟨e1, e2⟩ := Prod.mk.inj hxy
    obtain ⟨e3, e4⟩ := Prod.mk.inj e2
    obtain ⟨e5, e6⟩ := Prod.mk.inj e1
    refine h2 x x1 y y1 x2 y2 (Prod.ext ?_ ?_) e3 e4
    · have := congrArg N28_2Fin.decR e5
      rwa [N28_2Fin.decR_encR x3, N28_2Fin.decR_encR y3] at this
    · have := congrArg N28_2Fin.decR e6
      rwa [N28_2Fin.decR_encR x4, N28_2Fin.decR_encR y4] at this

end Env
end IGBlueprint.Lib.N48_2Fin
