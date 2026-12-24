import IGBlueprint.Lib.N11_4CrlLift

/-! # Node 11.4: `RedrawPieces` with the junctions tied to the copy

`RedrawPieces` ties the junctions `J₀`, `J₁` to the copy `C` by the middle LABEL and one height. The index `J₀.h` of the shield
label and the second offset stay free, but `RedrawnMiddle` asks (`MidChord.OK.flanks₀`) that the shields of `C` use the shield
label of `J₀` at the height `J₀.deep D₀`. `null_of_unused`: if no chord uses that label, `RedrawPieces` forces the departure of the
redrawn chord to have mass zero.

* `RedrawPiecesT`: the same words with the ties (indices of the middle and of the shield, height of the shields, the test of the
  middle not empty). `RedrawPieces` implies it (`tied_of`).
* `redraw_record_of_wallsT`: it is enough for the record, since the junctions are taken from the copy there.

The two long proofs are those of `S2_WallChangeA.redrawn_data` and `N11_4CrlLift.redraw_record_of_walls`. -/

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.R11w.Jn
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Protected
open IGBlueprint.Lib.N11_4ProtectedStroke IGBlueprint.Lib.N11_4Gate IGBlueprint.Lib.N11_3Fin
open IGBlueprint.R11w.Redrawn IGBlueprint.R11w.Rec IGBlueprint.R11w.Wall IGBlueprint.Root11_4Redraw

/-- The obstruction: a shield label of `J₀` which no chord uses. -/
theorem null_of_unused {k : ℝ} {J₀ J₁ : Junction} {d : ChordData} {c : Side → Curve} {D₀ D₁ : ℝ} {r₀ r₁ : Side → ℝ}
    {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ} (h : RedrawnMiddle k J₀ J₁ d c D₀ D₁ r₀ r₁ ρ N₀ B₀) {s : Side}
    (hs : J₀.e.wallValue (J₀.p.wall s) ≠ 0) (hu : ∀ c, ¬ Uses (J₀.A.edge J₀.h s) J₀.e c) : fr k J₀ d D₀ = 0 := by
  rw [← ae_eq_bot, ← eventually_false_iff_eq_bot]
  refine Eventually.mono h fun u ok => ?_
  have f := ok.flanks₀ s
  have e : J₀.flank .redraw s = some (J₀.edgePiece s) := ite_eq_left hs
  rw [e] at f
  exact hu _ f.1

/-- `RedrawPieces` with the junctions tied to the copy. OPEN. -/
def RedrawPiecesT (k : ℝ) (p : Profile) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Admissible0 p L A → ∀ J₀ J₁ : Junction,
    MidChord.Ends J₀ J₁ → J₀.e = .bottom → J₁.e = .top → J₀.p = p → J₀.L = L → J₀.A = A .bottom → J₁.A = A .top →
    ∃ Dmin : ℝ, ∀ C : Copy A, C.compatible → ∀ D : ℝ, p.clearEnds (D - 40*L) → ∀ out, ∀ D₀ D₁ : ℝ,
      Dmin ≤ D₀ → Dmin ≤ D₁ →
      C.label out .bottom = J₀.A.mid J₀.i → C.label out .top = J₁.A.mid J₁.i →
      C.height L D out .bottom = h₀ J₀ D₀ → C.height L D out .top = h₁ J₁ D₁ →
      (C.mTest L D out false).Nonempty →
      (Crl.midIndex C out .bottom : ℕ) = J₀.i → (Crl.midIndex C out .top : ℕ) = J₁.i →
      (C.h .bottom : ℕ) = J₀.h → (C.h .top : ℕ) = J₁.h →
      C.shieldHeight L D .bottom = J₀.deep D₀ → C.shieldHeight L D .top = J₁.deep D₁ →
      ∀ w ∈ C.wTest p L D,
        ∃ (r₀ r₁ : Side → ℝ) (ρ : Side → Sph → ℝ) (N₀ : ℕ) (B₀ : ℝ),
          (∀ s, -2 < r₀ s) ∧ (∀ s, -2 < r₁ s) ∧ (∀ s, Measurable (ρ s)) ∧
          RedrawnMiddle k J₀ J₁ (redrawData k p (shields w)) (flanks w) D₀ D₁ r₀ r₁ ρ N₀ B₀ ∧
          ReadUpR k J₀ J₁ (redrawData k p (shields w)) (flanks w) D₀ D₁ (p.redraw k (shields w))
            (C.mTest L D out false) (C.middle L D out)

theorem tied_of {k : ℝ} {p : Profile} (h : RedrawPieces k p) : RedrawPiecesT k p := by
  filter_upwards [h] with L h A hA J₀ J₁ e a b c d f g
  obtain ⟨Dm, h⟩ := h A hA J₀ J₁ e a b c d f g
  exact ⟨Dm, fun C hC D hD out D₀ D₁ h0 h1 l0 l1 t0 t1 _ _ _ _ _ _ _ => h C hC D hD out D₀ D₁ h0 h1 l0 l1 t0 t1⟩

/-- The height of the shields over the common height. -/
theorem deep_eq {A : Scheme} (C : Copy A) {L : ℝ} (hL : 0 < L) (D : ℝ) (e : End) :
    C.shieldHeight L D e = D + ((min (C.x e) (C.y e) : ℕ) : ℝ) * L +
      ((max (C.x e - min (C.x e) (C.y e)) (C.y e - min (C.x e) (C.y e)) : ℕ) : ℝ) * L := by
  show max (D + (C.x e : ℝ) * L) (D + (C.y e : ℝ) * L) = _
  rcases le_total (C.x e) (C.y e) with h | h
  · have h' : (C.x e : ℝ) * L ≤ (C.y e : ℝ) * L := mul_le_mul_of_nonneg_right (by exact_mod_cast h) hL.le
    rw [max_eq_right (by linarith), min_eq_left h, Nat.sub_self, max_eq_right (Nat.zero_le _), Nat.cast_sub h]
    ring
  · have h' : (C.y e : ℝ) * L ≤ (C.x e : ℝ) * L := mul_le_mul_of_nonneg_right (by exact_mod_cast h) hL.le
    rw [max_eq_left (by linarith), min_eq_right h, Nat.sub_self, max_eq_left (Nat.zero_le _), Nat.cast_sub h]
    ring

/-- `redrawn_data` from the tied statement: its proof, with the ties read off the copy. -/
theorem redrawn_dataT {k : ℝ} (hk : ordinary k) (p : Profile) (hp : p.valid) (hdep : DepartureStmt)
    (hmid : MiddleStmt) (hP : RedrawPiecesT k p) :
    ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Admissible0 p L A →
      ∀ Q : Copy A → ℝ → Bool → Junction → Junction → ℝ → ℝ → Prop, Eventual p L A Q → ∃ D₀ : ℝ, 40*L < D₀ ∧
      ∀ C : Copy A, C.compatible → ∀ D : ℝ, D₀ ≤ D → p.clearEnds (D - 40*L) → ∀ out,
        (C.mTest L D out false).Nonempty → ∀ w ∈ C.wTest p L D,
          ∃ X : XData k p L A w (C.mTest L D out false) (C.middle L D out),
            Q C D out X.J₀ X.J₁ X.D₀ X.D₁ := by
  filter_upwards [hP, eventually_gt_atTop (0:ℝ)] with L hPL hL
  intro A hA Q hQ
  choose Nm Hm δm σm midm edgem midKm edgeKm hm hc using hA.2
  let Idx : End → Type := fun e =>
    {q : Fin (A e).m × Fin (A e).w × Fin (A e).m × Fin 2 × Fin 2 //
      (A e).fits q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 ∧ min (q.2.2.2.1 : ℕ) q.2.2.2.2 = 0 ∧
        ∃ c, Uses ((A e).mid q.1) e c}
  let J : (e : End) → Idx e → Junction := fun e q =>
    ⟨A e, p, e, L, Nm e, Hm e, δm e, σm e, midm e, edgem e, midKm e, edgeKm e, q.1.1, q.1.2.1, q.1.2.2.1,
      q.1.2.2.2.1, q.1.2.2.2.2⟩
  have Jok : ∀ e q, (J e q).OK := fun e q =>
    ⟨hL, hA.1 e, hm e, hc e, ⟨by show (q.1.2.2.2.1 : ℕ) ≤ 1; omega, by show (q.1.2.2.2.2 : ℕ) ≤ 1; omega, q.2.2.1⟩,
      q.2.1⟩
  have ends : ∀ x : Idx .bottom × Idx .top, MidChord.Ends (J .bottom x.1) (J .top x.2) := fun x =>
    ⟨Jok _ _, Jok _ _, rfl, rfl, show End.bottom ≠ End.top by decide⟩
  choose Dm hchord using fun x : Idx .bottom × Idx .top =>
    hPL A hA (J .bottom x.1) (J .top x.2) (ends x) rfl rfl rfl rfl rfl rfl
  choose Dq hq using fun x : Idx .bottom × Idx .top =>
    hQ (J .bottom x.1) (J .top x.2) (ends x) rfl rfl rfl rfl rfl rfl
  set D₀ : ℝ := 40*L + 1 + ∑ x, (max (Dm x) 0 + max (Dq x) 0) with hD₀
  have Dle : ∀ x, Dm x ≤ D₀ ∧ Dq x ≤ D₀ := by
    intro x
    have h := Finset.single_le_sum (f := fun x => max (Dm x) 0 + max (Dq x) 0)
      (fun y _ => add_nonneg (le_max_right _ _) (le_max_right _ _)) (Finset.mem_univ x)
    have := le_max_left (Dm x) 0; have := le_max_right (Dm x) 0
    have := le_max_left (Dq x) 0; have := le_max_right (Dq x) 0
    exact ⟨by linarith, by linarith⟩
  have Dbig : 40*L < D₀ := by
    have : 0 ≤ ∑ x, (max (Dm x) 0 + max (Dq x) 0) :=
      Finset.sum_nonneg fun y _ => add_nonneg (le_max_right _ _) (le_max_right _ _)
    linarith
  refine ⟨D₀, Dbig, ?_⟩
  intro C hC D hD hclear out hne w hw
  -- the record of the copy
  have rcd : ∀ e, ∃ q : Idx e, C.label out e = (A e).mid q.1.1 ∧ q.1.2.1 = C.h e ∧
      ∃ D' : ℝ, D ≤ D' ∧ C.height L D out e = D' + (q.1.2.2.2.1 : ℕ) * L ∧
        (Crl.midIndex C out e : ℕ) = q.1.1 ∧
        C.shieldHeight L D e = D' + ((max (q.1.2.2.2.1 : ℕ) (q.1.2.2.2.2 : ℕ) : ℕ) : ℝ) * L := by
    intro e
    have deep := deep_eq C hL D e
    obtain ⟨x, hx⟩ := hne
    obtain ⟨cu, hcu⟩ := uses_zoom hx.1 (hx.2 e)
    obtain ⟨h1, h2, h3⟩ := hC e
    set m := min (C.x e) (C.y e) with hm'
    have nn : 0 ≤ (m : ℝ) * L := mul_nonneg (Nat.cast_nonneg _) hL.le
    cases out with
    | false =>
      have a2 : C.x e - m < 2 := by omega
      have b2 : C.y e - m < 2 := by omega
      refine ⟨⟨(C.i e, C.h e, C.j e, ⟨C.x e - m, a2⟩, ⟨C.y e - m, b2⟩), h3, ?_, cu, ?_⟩, rfl, rfl, D + m * L,
        by linarith, ?_, rfl, deep⟩
      · show min (C.x e - m) (C.y e - m) = 0
        omega
      · exact hcu
      · show D + (C.x e : ℝ) * L = D + m * L + ((C.x e - m : ℕ) : ℝ) * L
        rw [Nat.cast_sub (by omega : m ≤ C.x e)]
        ring
    | true =>
      have a2 : C.y e - m < 2 := by omega
      have b2 : C.x e - m < 2 := by omega
      refine ⟨⟨(C.j e, C.h e, C.i e, ⟨C.y e - m, a2⟩, ⟨C.x e - m, b2⟩), ((hA.1 e).2.2 _ _ _ _ _).1 h3, ?_, cu, ?_⟩,
        rfl, rfl, D + m * L, by linarith, ?_, rfl, deep.trans (by rw [max_comm])⟩
      · show min (C.y e - m) (C.x e - m) = 0
        omega
      · exact hcu
      · show D + (C.y e : ℝ) * L = D + m * L + ((C.y e - m : ℕ) : ℝ) * L
        rw [Nat.cast_sub (by omega : m ≤ C.y e)]
        ring
  obtain ⟨qb, lb, eb, Db, hDb, htb, ib, sb⟩ := rcd .bottom
  obtain ⟨qt, lt, et, Dt, hDt, htt, it, st⟩ := rcd .top
  set x : Idx .bottom × Idx .top := (qb, qt) with hx
  have le_b : Dm x ≤ Db := (Dle x).1.trans (hD.trans hDb)
  have le_t : Dm x ≤ Dt := (Dle x).1.trans (hD.trans hDt)
  obtain ⟨r₀, r₁, ρ, N₀, B₀, hr₀, hr₁, hρ, Sx, up⟩ :=
    hchord x C hC D hclear out Db Dt le_b le_t lb lt htb htt hne ib it
      (congrArg Fin.val eb).symm (congrArg Fin.val et).symm sb st w hw
  obtain ⟨hd₀, hl₀, hla, hgo⟩ := redraw_good hk hp hw.1.1
  have hQx := hq x C hC D hclear out Db Dt ((Dle x).2.trans (hD.trans hDb)) ((Dle x).2.trans (hD.trans hDt))
    hDb hDt lb lt htb htt
  have used : ∀ e (q : Idx e), q.1.2.1 = C.h e → ∀ s, e.wallValue (p.wall s) ≠ 0 →
      ∃ c, Uses ((A e).edge q.1.2.1 s) e c := by
    intro e q eq s hs
    rw [eq]
    have hu := (hw.2 e).2 s hs
    exact ⟨zoomEnd e (C.shieldHeight L D e) (walkArc w s false),
      N6_5.halfChord_map_dilation (hw.1.2 s false).2 (Real.exp_pos _),
      simple_zoom e _ (hw.1.2 s false).1, hu⟩
  -- the box of the departure and the reading of the middle
  obtain ⟨N1, B1, δ1, H1, -, -, -, hF1, -⟩ :=
    hdep (J .bottom x.1) (Jok _ _) .free trivial x.1.2.2.2 r₀ hr₀ N₀ B₀
  obtain ⟨-, -, -, -, -, Cm, -, -, -, hker, -⟩ :=
    hmid (J .bottom x.1) (J .top x.2) (ends x) .redraw trivial trivial r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀
  set N : ℕ := N1 + ((A .bottom).mid x.1.1.1).longer.n + ((A .top).mid x.2.1.1).longer.n with hN
  have fix : ∀ (D : BoxData), Inner D → D.fixed.launch ∈ D.box.F '' {z ∈ EndBox.frame | 2 < z.re} := by
    intro D hD
    obtain ⟨r, hr, hl, -⟩ := hD.fixed
    refine ⟨⟨r, 0⟩, ⟨?_, ?_⟩, hl.symm⟩
    · refine ⟨⟨?_, ?_⟩, ?_⟩
      · show (-4:ℝ) ≤ r; linarith [hr.1]
      · show r ≤ 5; linarith [hr.2]
      · show |(0:ℝ)| ≤ 4; norm_num
    · show (2:ℝ) < r; linarith [hr.1]
  have bv : IGBlueprint.Lib.N11_4R.boxValid (box₀ (J .bottom x.1)) N H1 :=
    boxValid_monoR (by omega) le_rfl hF1
  have nar : ∀ e (q : Idx e), ((A e).mid q.1.1).longer.n ≤ N →
      Narrower (box₀ (J e q)) ((A e).mid q.1.1).longer N := by
    intro e q hn
    refine ⟨(((hA.1 e).1 q.1.1).2.2.2.2.2.2 rfl).1, hn, fun c hc => ?_⟩
    have e1 : (box₀ (J e q)).outer = ((A e).mid q.1.1).broad := ((hm e).midBox q.1.1).outer
    rw [e1]
    exact (hm e).narrower q.1.1 c hc
  have nar₀ := nar .bottom x.1 (by omega)
  have nar₁ := nar .top x.2 (by omega)
  obtain ⟨Rm, rdm, physm, Kpm, -, m2, m3, m4, mx⟩ := hker k hk
  have M : ReadingR k (J .bottom x.1) (J .top x.2) r₀ r₁ ρ N₀ B₀ rdm physm Kpm :=
    { meas_rd := m2
      meas_phys := m3
      meas_Kp := m4
      arc := fun y hy => (mx y hy).2.2.1
      pre := fun y hy => (mx y hy).2.2.2.1
      ae := fun y hy => (mx y hy).2.2.2.2.1
      stop := fun y hy => (mx y hy).2.2.2.2.2 }
  have mK : MeasurableSet (box₀ (J .bottom x.1)).K := bv.2.2.2.2.2.2.1.1
  have arcs : N11_3Fin.Arcs (box₀ (J .bottom x.1)).box.w {c | (box₀ (J .bottom x.1)).front c} :=
    front_arcsR bv
  obtain ⟨⟨Rec, mRec, hRec, hRecN⟩, -⟩ :=
    read_up hk hd₀ hl₀ hla hgo (show (J .bottom x.1).e = .bottom from rfl) Sx bv.1 mK arcs rdm physm Kpm M
      (redrawData_law k p (shields w)) up (meas_mTest hA C D out)
  exact ⟨{
    J₀ := J .bottom x.1, J₁ := J .top x.2, ends := ends x, bottom := rfl, top := rfl, prof := rfl, len := rfl,
    labels₀ := rfl, labels₁ := rfl, D₀ := Db, D₁ := Dt, r₀ := r₀, r₁ := r₁, ρ := ρ, N₀ := N₀, B₀ := B₀,
    N := N, rd := rdm, phys := physm, Kp := Kpm, reading := M, mid := Sx, up := up, mE := meas_mTest hA C D out, good := hd₀, legal := hl₀, launch := hla, goal := hgo,
    box₀ok := bv.1, box₀K := mK, arcs₀ := arcs,
    far₀ := fix _ ((hm _).midInner _), far₁ := fix _ ((hm _).midInner _),
    ok₀ := Jok _ _, ok₁ := Jok _ _, used_mid₀ := x.1.2.2.2, used_mid₁ := x.2.2.2.2,
    used₀ := fun s hs => used .bottom x.1 eb s hs, used₁ := fun s hs => used .top x.2 et s hs,
    narrow₀ := nar₀, narrow₁ := nar₁, Rec := Rec, mRec := mRec, hRec := hRec, hRecN := hRecN }, hQx⟩

/-- `Crl.redraw_record_of_walls` from the tied statement; the proof is the same. -/
theorem redraw_record_of_wallsT (hdep : DepartureStmt) (harr : ArrivalLocalStmt) (hmid : MiddleStmt)
    (h1 : N11_1W) (h3 : R.N11_3WR) (k : ℝ) (hk : ordinary k) (p : Profile) (hp : p.valid) (hw : p.one = none)
    (hP : RedrawPiecesT k p) (hS : PastPieces k p) (hR : ReadPieces0 k p) (hWC : WallChangeStmt) :
    ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Admissible0 p L A →
      ∃ D₀ : ℝ, 40*L < D₀ ∧
        ∀ C : Copy A, C.compatible → ∀ D : ℝ, D₀ ≤ D → p.clearEnds (D-40*L) → ∀ out,
          ∀ w ∈ C.wTest p L D, ∀ S : Set Curve, MeasurableSet S →
            p.reference k (C.mTest L D out false ∩ C.middle L D out ⁻¹' S) = 0 →
            p.redraw k (shields w) (C.mTest L D out false ∩ C.middle L D out ⁻¹' S) = 0 := by
  obtain ⟨hgood, hlegal, c, r₀, r₁, ρ, N₀, B₀, hr₀, hr₁, hρ, hPL⟩ := hS
  filter_upwards [redrawn_dataT hk p hp hdep hmid hP, hPL, hR c, hWC h1 hk hp hw] with L hX hPL hR hC A hA
  let Q : Copy A → ℝ → Bool → Junction → Junction → ℝ → ℝ → Prop := fun C D out J₀ J₁ D₀ D₁ =>
    p.clearEnds (D₀ - 40*L) ∧
    ReadUp k J₀ J₁ (base k p) c D₀ D₁ (p.reference k) (C.mTest L D out false) (C.middle L D out) ∧
    ReadDown k J₀ J₁ (base k p) c D₀ D₁ (J₀.A.mid J₀.i).longer (J₁.A.mid J₁.i).longer (p.reference k)
      (C.mTest L D out false) (C.mTest L D out true) (C.middle L D out) ∧
    ChordAt k J₀ J₁ (base k p) c D₀ D₁ r₀ r₁ ρ N₀ B₀ ∧
    ∀ w ∈ C.wTest p L D, PastOK k p J₀ J₁ w c D₀ D₁ r₀ r₁ ρ N₀ B₀ ∧ WallChange k p J₀ J₁ w c D₀ D₁
  have hQ : Eventual p L A Q := by
    intro J₀ J₁ ends e0 e1 ep eL eA eB
    obtain ⟨D1, hD1⟩ := hPL A hA J₀ J₁ ends e0 e1 ep eL eA eB
    obtain ⟨D2, hD2⟩ := hR A hA J₀ J₁ ends e0 e1 ep eL eA eB
    obtain ⟨D3, hD3⟩ := hC A hA J₀ J₁ ends e0 e1 ep eL eA eB
    refine ⟨max D1 (max D2 D3), fun C hc D hcl out Da Db ha hb hDa hDb lb lt htb htt => ?_⟩
    have a1 := (le_max_left _ _).trans ha
    have b1 := (le_max_left _ _).trans hb
    have a2 := ((le_max_left _ _).trans (le_max_right _ _)).trans ha
    have b2 := ((le_max_left _ _).trans (le_max_right _ _)).trans hb
    have a3 := ((le_max_right _ _).trans (le_max_right _ _)).trans ha
    have b3 := ((le_max_right _ _).trans (le_max_right _ _)).trans hb
    have ca := clearEnds_mono (p := p) (show D - 40*L ≤ Da - 40*L by linarith) hcl
    obtain ⟨Sx, py⟩ := hD1 Da Db a1 b1 ca (clearEnds_mono (by linarith) hcl)
    obtain ⟨up, down⟩ := hD2 C hc D hcl out Da Db a2 b2 lb lt htb htt
    exact ⟨ca, up, down, Sx, fun w hwt => ⟨py C hc D hcl out lb lt htb htt w hwt,
      hD3 Da Db a3 b3 C hc D hcl out lb lt htb htt w hwt c⟩⟩
  obtain ⟨D₀, hD, h⟩ := hX A hA Q hQ
  refine ⟨D₀, hD, fun C hc D hD' hcl out w hwt S mS h0 => ?_⟩
  by_cases hne : (C.mTest L D out false).Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty.1 hne, Set.empty_inter, measure_empty]
  obtain ⟨X, ca, up, down, Sx, walls⟩ := h C hc D hD' hcl out hne w hwt
  obtain ⟨py, wc⟩ := walls w hwt
  have sub : C.mTest L D out true ⊆ C.mTest L D out false := by
    intro x hx
    refine ⟨hx.1, fun e => ?_⟩
    have huse : ∀ c, (C.label out e).uses e true c → (C.label out e).uses e false c :=
      (((hA.1 e).1 _).2.2.2.2.2.2 rfl).2.2.2
    exact huse _ (hx.2 e)
  exact redraw_of_data hk hgood hlegal hdep harr hmid h1 h3 X hr₀ hr₁ hρ Sx (meas_mTest hA C D out) up down sub
    (fun G hG Z mZ _ => compare_of_parts h1 hmid hk X.ends hr₀ hr₁ hρ Sx py
      (Crl.lift_of_data hdep hk hp hwt.1.1 X ca) wc G hG Z mZ) S mS h0

end IGBlueprint.R11w.Jn
