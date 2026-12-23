import RedrawnUp
import IGBlueprint.Lib.N9_4FinStat
import IGBlueprint.Lib.N9_3FinBetween
import IGBlueprint.Lib.N13_1FinFrame
import IGBlueprint.Lib.N37_3Opening

/-!
# The redrawn chord of 11.4: the data of one pair of shields

`redrawn_data` takes the departure statement (for the box only, at the shape `free`), the middle
statement (for the reading of the record) and one named statement on the redrawn chord and its two
shields (`RedrawPieces`), and returns for each pair of shields of the test the data which the comparison
with the protected chord may use. No departure or arrival comparison of the redrawn chord enters.
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.R11w.Redrawn

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4Protected
open IGBlueprint.Lib.N11_4Gate IGBlueprint.Lib.N11_4ProtectedStroke

noncomputable section

/-- The admissibility of the statement `redraw_record` (no condition on unused shield labels). -/
def Admissible0 (p : Profile) (L : ℝ) (A : Scheme) : Prop :=
  (∀ e, (A e).valid p e L) ∧ ∀ e, Modelled (A e) p e L

/-- The tube test is an event. -/
theorem meas_mTest {p : Profile} {L : ℝ} {A : Scheme} (hA : Admissible0 p L A) (C : Copy A) (D : ℝ)
    (out : Bool) : MeasurableSet (C.mTest L D out false) := by
  have h : ∀ e : End, MeasurableSet {x : Curve | (C.label out e).fits e (C.height L D out e) false x} := by
    intro e
    have m : MeasurableSet {c : Curve | (C.label out e).uses e false c} :=
      (((hA.1 e).1 (if out then C.j e else C.i e)).2.2.2.2.1).1
    exact m.preimage (meas_zoom e (C.height L D out e))
  have e0 : C.mTest L D out false = {x : Curve | Middle x} ∩
      ({x | (C.label out .bottom).fits .bottom (C.height L D out .bottom) false x} ∩
        {x | (C.label out .top).fits .top (C.height L D out .top) false x}) := by
    ext x
    exact ⟨fun hx => ⟨hx.1, hx.2 .bottom, hx.2 .top⟩, fun hx => ⟨hx.1, fun e => by
      cases e
      exacts [hx.2.1, hx.2.2]⟩⟩
  rw [e0]
  exact N9_4Fin.measurableSet_middle.inter ((h .bottom).inter (h .top))

/-- The data of the redrawn chord between the shields `S`. -/
def redrawData (k : ℝ) (p : Profile) (S : Shields) : ChordData :=
  ⟨.adjacent (p.redrawWeight k .left) (p.redrawWeight k .right), betweenChart S.1 S.2⟩

theorem redrawData_law (k : ℝ) (p : Profile) (S : Shields) : (redrawData k p S).law k = p.redraw k S := rfl

/-- The two shields, as the flanks of the chord. -/
def flanks (w : Walks) : Side → Curve := fun s => s.select (shields w).1 (shields w).2

/-- The redrawn chord between usable shields is a chord of the kind the domain Markov property takes: it is good,
its word is legal, it starts at `0` and it ends at infinity. -/
theorem redraw_good {k : ℝ} (hk : ordinary k) {p : Profile} (hp : p.valid) {S : Shields} (hS : usable S) :
    (redrawData k p S).good ∧ (redrawData k p S).w.legal ∧ (redrawData k p S).launch = pt 0 ∧
      (redrawData k p S).goal = pole := by
  have hw : ∀ s, -2 < p.redrawWeight k s := by
    intro s
    unfold Profile.redrawWeight
    split_ifs with h
    · unfold avoid
      linarith [hk.1]
    · refine hp.2 fun e => h (Or.inl e)
  have B := IGBlueprint.Lib.N13_1Fin.btw_of_usable hS
  have T := B.emb.strip B.zero
  have ready : (Word.adjacent (p.redrawWeight k .left) (p.redrawWeight k .right)).ready :=
    IGBlueprint.Lib.N37_3.adjacent_ready (hw _) (hw _)
  refine ⟨⟨ready, T.1.1, B.emb.up.image_subset⟩, ⟨ready.1, ?_⟩, B.zero, B.emb.inf⟩
  intro s r hr
  have h0 : ∀ i : Fin ((Word.adjacent (p.redrawWeight k .left) (p.redrawWeight k .right)).atSide s).length,
      ((Word.adjacent (p.redrawWeight k .left) (p.redrawWeight k .right)).atSide s).get i =
        (0, p.redrawWeight k s) := by
    intro i
    cases s <;> exact List.mem_singleton.1 (List.get_mem _ i)
  have len : ((Word.adjacent (p.redrawWeight k .left) (p.redrawWeight k .right)).atSide s).length = 1 := by
    cases s <;> rfl
  show -2 < (Word.adjacent (p.redrawWeight k .left) (p.redrawWeight k .right)).cum s r
  unfold Word.cum
  dsimp only
  simp only [h0, abs_zero, if_pos hr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, len, one_smul]
  exact hw s

/-- NAMED STATEMENT on the redrawn chord between the shields of the test: after almost every departure it satisfies
the hypotheses of the middle statement, and on the tube test it is read at the first hit of `w` of the first box. -/
def RedrawPieces (k : ℝ) (p : Profile) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Admissible0 p L A → ∀ J₀ J₁ : Junction,
    MidChord.Ends J₀ J₁ → J₀.e = .bottom → J₁.e = .top → J₀.p = p → J₀.L = L → J₀.A = A .bottom → J₁.A = A .top →
    ∃ Dmin : ℝ, ∀ C : Copy A, C.compatible → ∀ D : ℝ, p.clearEnds (D - 40*L) → ∀ out, ∀ D₀ D₁ : ℝ,
      Dmin ≤ D₀ → Dmin ≤ D₁ →
      C.label out .bottom = J₀.A.mid J₀.i → C.label out .top = J₁.A.mid J₁.i →
      C.height L D out .bottom = h₀ J₀ D₀ → C.height L D out .top = h₁ J₁ D₁ →
      ∀ w ∈ C.wTest p L D,
        ∃ (r₀ r₁ : Side → ℝ) (ρ : Side → Sph → ℝ) (N₀ : ℕ) (B₀ : ℝ),
          (∀ s, -2 < r₀ s) ∧ (∀ s, -2 < r₁ s) ∧ (∀ s, Measurable (ρ s)) ∧
          RedrawnMiddle k J₀ J₁ (redrawData k p (shields w)) (flanks w) D₀ D₁ r₀ r₁ ρ N₀ B₀ ∧
          ReadUpR k J₀ J₁ (redrawData k p (shields w)) (flanks w) D₀ D₁ (p.redraw k (shields w))
            (C.mTest L D out false) (C.middle L D out)

/-- A further statement `Q` about the two junctions and the two heights which holds for large heights. -/
def Eventual (p : Profile) (L : ℝ) (A : Scheme)
    (Q : Copy A → ℝ → Bool → Junction → Junction → ℝ → ℝ → Prop) : Prop :=
  ∀ J₀ J₁ : Junction, MidChord.Ends J₀ J₁ → J₀.e = .bottom → J₁.e = .top → J₀.p = p → J₀.L = L →
    J₀.A = A .bottom → J₁.A = A .top →
    ∃ Dmin : ℝ, ∀ C : Copy A, C.compatible → ∀ D : ℝ, p.clearEnds (D - 40*L) → ∀ out, ∀ D₀ D₁ : ℝ,
      Dmin ≤ D₀ → Dmin ≤ D₁ → D ≤ D₀ → D ≤ D₁ →
      C.label out .bottom = J₀.A.mid J₀.i → C.label out .top = J₁.A.mid J₁.i →
      C.height L D out .bottom = h₀ J₀ D₀ → C.height L D out .top = h₁ J₁ D₁ → Q C D out J₀ J₁ D₀ D₁

/-- The redrawn chord at one pair of shields, with the reading of its middle. `E` is the tube test and
`R` the record between the cuts. -/
structure XData (k : ℝ) (p : Profile) (L : ℝ) (A : Scheme) (w : Walks) (E : Set Curve) (R : Curve → Curve) where
  J₀ : Junction
  J₁ : Junction
  ends : MidChord.Ends J₀ J₁
  bottom : J₀.e = .bottom
  top : J₁.e = .top
  prof : J₀.p = p
  len : J₀.L = L
  labels₀ : J₀.A = A .bottom
  labels₁ : J₁.A = A .top
  D₀ : ℝ
  D₁ : ℝ
  r₀ : Side → ℝ
  r₁ : Side → ℝ
  ρ : Side → Sph → ℝ
  N₀ : ℕ
  B₀ : ℝ
  N : ℕ
  rd : ((ℝ × ℝ) × Key) × Curve → Curve
  phys : ((ℝ × ℝ) × Key) × Curve → Curve
  Kp : Set (((ℝ × ℝ) × Key) × Curve)
  reading : ReadingR k J₀ J₁ r₀ r₁ ρ N₀ B₀ rd phys Kp
  mid : RedrawnMiddle k J₀ J₁ (redrawData k p (shields w)) (flanks w) D₀ D₁ r₀ r₁ ρ N₀ B₀
  up : ReadUpR k J₀ J₁ (redrawData k p (shields w)) (flanks w) D₀ D₁ (p.redraw k (shields w)) E R
  mE : MeasurableSet E
  good : (redrawData k p (shields w)).good
  legal : (redrawData k p (shields w)).w.legal
  launch : (redrawData k p (shields w)).launch = pt 0
  goal : (redrawData k p (shields w)).goal = pole
  box₀ok : (box₀ J₀).box.valid
  box₀K : MeasurableSet (box₀ J₀).K
  arcs₀ : N11_3Fin.Arcs (box₀ J₀).box.w {c | (box₀ J₀).front c}
  far₀ : (box₀ J₀).fixed.launch ∈ (box₀ J₀).box.F '' {z ∈ EndBox.frame | 2 < z.re}
  far₁ : (box₁ J₁).fixed.launch ∈ (box₁ J₁).box.F '' {z ∈ EndBox.frame | 2 < z.re}
  ok₀ : J₀.OK
  ok₁ : J₁.OK
  used_mid₀ : ∃ c, Uses (J₀.A.mid J₀.i) J₀.e c
  used_mid₁ : ∃ c, Uses (J₁.A.mid J₁.i) J₁.e c
  used₀ : ∀ s, J₀.e.wallValue (J₀.p.wall s) ≠ 0 → ∃ c, Uses (J₀.A.edge J₀.h s) J₀.e c
  used₁ : ∀ s, J₁.e.wallValue (J₁.p.wall s) ≠ 0 → ∃ c, Uses (J₁.A.edge J₁.h s) J₁.e c
  narrow₀ : Narrower (box₀ J₀) (J₀.A.mid J₀.i).longer N
  narrow₁ : Narrower (box₁ J₁) (J₁.A.mid J₁.i).longer N
  Rec : Set Curve
  mRec : MeasurableSet Rec
  hRec : ∀ r ∈ Rec, ∃ x ∈ E, R x = r
  hRecN : p.redraw k (shields w) (E ∩ R ⁻¹' Recᶜ) = 0

theorem redrawn_data {k : ℝ} (hk : ordinary k) (p : Profile) (hp : p.valid) (hdep : DepartureStmt)
    (hmid : MiddleStmt) (hP : RedrawPieces k p) :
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
      ∃ D' : ℝ, D ≤ D' ∧ C.height L D out e = D' + (q.1.2.2.2.1 : ℕ) * L := by
    intro e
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
        by linarith, ?_⟩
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
        rfl, rfl, D + m * L, by linarith, ?_⟩
      · show min (C.y e - m) (C.x e - m) = 0
        omega
      · exact hcu
      · show D + (C.y e : ℝ) * L = D + m * L + ((C.y e - m : ℕ) : ℝ) * L
        rw [Nat.cast_sub (by omega : m ≤ C.y e)]
        ring
  obtain ⟨qb, lb, eb, Db, hDb, htb⟩ := rcd .bottom
  obtain ⟨qt, lt, et, Dt, hDt, htt⟩ := rcd .top
  set x : Idx .bottom × Idx .top := (qb, qt) with hx
  have le_b : Dm x ≤ Db := (Dle x).1.trans (hD.trans hDb)
  have le_t : Dm x ≤ Dt := (Dle x).1.trans (hD.trans hDt)
  obtain ⟨r₀, r₁, ρ, N₀, B₀, hr₀, hr₁, hρ, Sx, up⟩ :=
    hchord x C hC D hclear out Db Dt le_b le_t lb lt htb htt w hw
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

end

end IGBlueprint.R11w.Redrawn

#print axioms IGBlueprint.R11w.Redrawn.redrawn_data
