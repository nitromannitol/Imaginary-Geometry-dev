import IGBlueprint.Lib.N11_4ArvEnd
import IGBlueprint.Lib.N11_4JnuStk

/-!
# Node 11.4, the join with the repaired rear clause `beyondU`: the comparison with the longer tubes

From `S2_N11_4Protected` and `S2_N11_4ProtectedStroke`. `carried_of` reads `strokes_of_rec` in place of `strokes_of`, so that `strokes_of` need not be copied.
Copies with these replacements: `openRoute` becomes `openRouteU`, `Supported` becomes `SupportedU`, `DepartureStmt` becomes
`DepartureStmtU`, `SingleW` becomes `SingleWU`. The names are the old ones, the name space is new.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.R11w.Jnu

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4Protected
open IGBlueprint.Lib.N11_4Gate IGBlueprint.Lib.N11_4ProtectedStroke
open IGBlueprint.Lib.N11_3Rmu (DepartureStmtU openRouteU_mono SingleWU N11_3WU)


/-- What the protected chord has to supply, for one chord event pair. `Pc` is the protected chord law, `R` the record
between the cuts, `E` the broad and `E'` the longer chord test, `X` and `Y` the longer tubes at the two ends. -/
def Carried (Pc : Measure Curve) (R : Curve → Curve) (E E' : Set Curve) (F G : BoxData) (X Y : Tube) (k : ℝ)
    (r r' : Side → ℝ) (N n : ℕ) (B δ H : ℝ) : Prop :=
  ∃ T : Stroke n, T.ValidW F G k r r' N B δ H ∧
    ∀ S : Set Curve, MeasurableSet S → ∃ Z : Set (Curve × Curve), MeasurableSet Z ∧
      (narrowStroke T Y).SupportedU (narrowBox F X) (narrowBox G Y) k r r' δ Z ∧
      Pc (E ∩ R ⁻¹' S) ≤ T.law F k Z ∧ (narrowStroke T Y).law (narrowBox F X) k Z ≤ Pc (E' ∩ R ⁻¹' S)

/-- NAMED STATEMENT (open).  Finitely many boxes (one for each choice of labels and end), chosen before the copy and
the level, so that the constant does not depend on them. -/
def ProtectedStrokeStmt (k : ℝ) (p : Profile) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Admissible p L A →
    ∃ (ι : Type) (_ : Finite ι) (F G : ι → BoxData) (X Y : ι → Tube) (N n : ℕ) (B δ H D₀ : ℝ) (r r' : Side → ℝ),
      0 < B ∧ 0 < δ ∧ 0 < H ∧ 40*L < D₀ ∧ (∀ s, -2 < r s) ∧ (∀ s, -2 < r' s) ∧
      (∀ x, BoxOK (F x) N H ∧ BoxOK (G x) N H ∧ Narrower (F x) (X x) N ∧ Narrower (G x) (Y x) N) ∧
      ∀ C : Copy A, C.compatible → ∀ D : ℝ, D₀ ≤ D → p.clearEnds (D-40*L) → ∀ out,
        (C.mTest L D out false).Nonempty →
          ∃ x : ι, Carried (p.reference k) (C.middle L D out) (C.mTest L D out false) (C.mTest L D out true)
            (F x) (G x) (X x) (Y x) k r r' N n B δ H

/-- One member of the family: the constant depends on the boxes, the tubes and the bounds only. -/
theorem one_box (hS : SingleWU) (k δ B H : ℝ) (hk : ordinary k) (hd : 0 < δ) (hB : 0 < B)
    (hH : 0 < H) (N n : ℕ) (r r' : Side → ℝ) (hr : ∀ s, -2 < r s) (hr' : ∀ s, -2 < r' s) (F G : BoxData) (X Y : Tube) (hF : BoxOK F N H)
    (hG : BoxOK G N H) (hX : Narrower F X N) (hY : Narrower G Y N) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (Pc : Measure Curve) (R : Curve → Curve) (E E' : Set Curve),
      Carried Pc R E E' F G X Y k r r' N n B δ H → ∀ S : Set Curve, MeasurableSet S →
        Pc (E ∩ R ⁻¹' S) ≤ ENNReal.ofReal M * Pc (E' ∩ R ⁻¹' S) := by
  have hF' := boxOK_narrow hF hX
  have hG' := boxOK_narrow hG hY
  obtain ⟨M, hM, h⟩ := hS k δ B H hk hd hB hH N n r r' hr hr' F G hF.1 hG.1 hF.2 hG.2
  obtain ⟨M', hM', h'⟩ := hS k δ B H hk hd hB hH N n r r' hr hr' _ _ hF'.1 hG'.1 hF'.2 hG'.2
  refine ⟨M * M', (mul_pos hM hM').le, fun Pc R E E' ⟨T, hT, hZ⟩ S hS => ?_⟩
  obtain ⟨Z, Zm, Zr, up, low⟩ := hZ S hS
  have hT' := validW_narrow hk hT hF.1 hX hY
  have a : T.law F k Z ≤ ENNReal.ofReal M * T.reference F k Z := by
    have := (h T hT).2.1 Z
    rwa [Measure.smul_apply, smul_eq_mul] at this
  have b : (narrowStroke T Y).reference (narrowBox F X) k Z ≤
      ENNReal.ofReal M' * (narrowStroke T Y).law (narrowBox F X) k Z := by
    have := (h' _ hT').2.2 Z Zm Zr Z
    rwa [Measure.restrict_apply Zm, inter_self, Measure.smul_apply, smul_eq_mul] at this
  have href : T.reference F k = (narrowStroke T Y).reference (narrowBox F X) k := rfl
  calc Pc (E ∩ R ⁻¹' S) ≤ T.law F k Z := up
    _ ≤ ENNReal.ofReal M * T.reference F k Z := a
    _ ≤ ENNReal.ofReal M * (ENNReal.ofReal M' * (narrowStroke T Y).law (narrowBox F X) k Z) := by
        rw [href]; exact mul_le_mul_right b _
    _ ≤ ENNReal.ofReal (M * M') * Pc (E' ∩ R ⁻¹' S) := by
        rw [ENNReal.ofReal_mul hM.le, mul_assoc]
        exact mul_le_mul_right (mul_le_mul_right low _) _

/-- The comparison with the middle reference. -/
theorem protected_longer (hS : SingleWU) (k : ℝ) (hk : ordinary k) (p : Profile) (hstroke : ProtectedStrokeStmt k p) :
    ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Admissible p L A →
      ∃ M D₀ : ℝ, 0 < M ∧ 40*L < D₀ ∧
        ∀ C : Copy A, C.compatible → ∀ D : ℝ, D₀ ≤ D → p.clearEnds (D-40*L) → ∀ out,
          ∀ S : Set Curve, MeasurableSet S →
            p.reference k (C.mTest L D out false ∩ C.middle L D out ⁻¹' S) ≤
              ENNReal.ofReal M * p.reference k (C.mTest L D out true ∩ C.middle L D out ⁻¹' S) := by
  filter_upwards [hstroke] with L hL A hA
  obtain ⟨ι, hι, F, G, X, Y, N, n, B, δ, H, D₀, r, r', hB, hd, hH, hD, hr, hr', hbox, hC⟩ := hL A hA
  have one := fun x => one_box hS k δ B H hk hd hB hH N n r r' hr hr' (F x) (G x) (X x) (Y x)
    (hbox x).1 (hbox x).2.1 (hbox x).2.2.1 (hbox x).2.2.2
  choose M hM0 hM using one
  have := Fintype.ofFinite ι
  have tot : ∀ x, M x ≤ ∑ y, M y := fun x => Finset.single_le_sum (fun y _ => hM0 y) (Finset.mem_univ x)
  refine ⟨(∑ y, M y) + 1, D₀, add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun y _ => hM0 y) one_pos, hD,
    fun C hc D hD' hclear out S hS => ?_⟩
  rcases (C.mTest L D out false).eq_empty_or_nonempty with he | hne
  · simp [he]
  obtain ⟨x, hx⟩ := hC C hc D hD' hclear out hne
  refine (hM x _ _ _ _ hx S hS).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  exact (tot x).trans (le_add_of_nonneg_right zero_le_one)

theorem carried_of {k : ℝ} (hk : ordinary k) {J₀ J₁ : Junction} {d₀ : ChordData} (hd₀ : d₀.good)
    (hl₀ : d₀.w.legal) (hbot : J₀.e = .bottom) {c : Side → Curve} {D₀ D₁ : ℝ} {r₀ r₁ : Side → ℝ}
    {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ} (S : ChordAt k J₀ J₁ d₀ c D₀ D₁ r₀ r₁ ρ N₀ B₀)
    {X Y : Tube} {N : ℕ} {B δ H : ℝ}
    (hF : BoxOK (box₀ J₀) N H) (hG : BoxOK (box₁ J₁) N H) (hX : Narrower (box₀ J₀) X N) (hY : Narrower (box₁ J₁) Y N)
    (A : Comparison 1) (hA : departureW (box₀ J₀) A r₀ N B δ H) (hAd : A.before.d = dz J₀ d₀ D₀)
    (hopen : ∀ cr ∈ (box₀ J₀).K, (narrowBox (box₀ J₀) X).openRouteU A r₀ δ cr)
    (alt₂ : Key → ChordData)
    (harr : ∀ y : ArrChord, y.OK J₁ .free r₁ N₀ B₀ → ∃ A₂ : Comparison 2,
      arrivalW (box₁ J₁) A₂ r₁ N B δ H ∧ A₂.before.d = y.zoomed J₁ .free ∧
        A₂.alt.d = alt₂ (y.key J₁ .free) ∧ Y.room A₂.alt.d r₁ δ)
    (C : MidChord → Comparison 3) (Rm : Kernel ((ℝ × ℝ) × Key) Curve)
    (rdm physm : ((ℝ × ℝ) × Key) × Curve → Curve) (Kpm : Set (((ℝ × ℝ) × Key) × Curve))
    (M : MidFacts k J₀ J₁ r₀ r₁ ρ N₀ B₀ N B δ C Rm rdm physm Kpm)
    {Pc : Measure Curve} (hPc : d₀.law k = Pc) {E E' : Set Curve} {Rc : Curve → Curve} (mE : MeasurableSet E)
    (up : ReadUp k J₀ J₁ d₀ c D₀ D₁ Pc E Rc) (down : ReadDown k J₀ J₁ d₀ c D₀ D₁ X Y Pc E E' Rc) :
    Carried Pc Rc E E' (box₀ J₀) (box₁ J₁) X Y k r₀ r₁ N 3 B δ H := by
  obtain ⟨T, g, Rec, -, hT, -, mg, -, mW, -, -, -, hsup, hup, hlow⟩ :=
    strokes_of_rec hk hd₀ hl₀ hbot S hF hG hX hY A hA hAd hopen alt₂ harr C Rm rdm physm Kpm M hPc mE up down ∅ MeasurableSet.empty (fun _ h => absurd h (notMem_empty _))
  exact ⟨T, hT, fun Sm mS => ⟨_, mW.inter (mS.preimage mg),
    ⟨fun z hz => hsup.1 z hz.1, hsup.2.mono fun u hu => hu.mono fun m hm hz => hm hz.1⟩, hlow Sm mS, hup Sm mS⟩⟩

/-- The protected stroke from the departure, arrival and middle statements of the frames and from the named
statements on the paper's chords. -/
theorem protected_stroke {k : ℝ} (hk : ordinary k) (p : Profile) (hdep : DepartureStmtU)
    (hmid : MiddleStmt) (hP : Pieces k p) (hR : ReadPieces k p) : ProtectedStrokeStmt k p := by
  obtain ⟨hd₀, hl₀, c, r₀, r₁, ρ, N₀, B₀, hr₀, hr₁, hρ, hPL⟩ := hP
  filter_upwards [hPL, hR c, eventually_gt_atTop (0:ℝ)] with L hPL hR hL
  intro A hA
  choose Nm Hm δm σm midm edgem midKm edgeKm hm hc using hA.2.1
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
  let ι := Idx .bottom × Idx .top
  have ends : ∀ x : ι, MidChord.Ends (J .bottom x.1) (J .top x.2) := fun x =>
    ⟨Jok _ _, Jok _ _, rfl, rfl, show End.bottom ≠ End.top by decide⟩
  have hsh : ∀ e (q : Idx e), ∀ s, (J e q).e.wallValue ((J e q).p.wall s) ≠ 0 →
      ∃ c, Uses ((J e q).A.edge (J e q).h s) (J e q).e c := fun e q s hs =>
    hA.2.2 e _ _ _ _ _ q.2.1 s hs
  -- the three statements at every record
  have dep := fun x : ι => hdep (J .bottom x.1) (Jok _ _) .free trivial x.1.2.2.2 r₀ hr₀ N₀ B₀
  choose N1 B1 δ1 H1 hB1 hδ1 hH1 hF1 hdep1 using dep
  have arr := fun x : ι => IGBlueprint.Lib.N11_4Arv.arrivalAt_free (J .top x.2) (Jok _ _) trivial x.2.2.2.2 r₁ hr₁ N₀ B₀
  choose N2 B2 δ2 H2 hB2 hδ2 hH2 hF2 alt₂ place₂ _ harr2 using arr
  have md := fun x : ι => hmid (J .bottom x.1) (J .top x.2) (ends x) .free trivial trivial r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀
  choose N3 B3 δ3 hB3 hδ3 Cm alt₃ place₃ _ hker hval _ using md
  choose Dm1 hchord using fun x : ι => hPL (J .bottom x.1) (J .top x.2) (ends x) rfl rfl rfl rfl
  choose Dm2 hread using fun x : ι => hR A hA (J .bottom x.1) (J .top x.2) (ends x) rfl rfl rfl rfl rfl rfl
  -- uniform bounds
  set F : ι → BoxData := fun x => box₀ (J .bottom x.1) with hF
  set G : ι → BoxData := fun x => box₁ (J .top x.2) with hG
  set X : ι → Tube := fun x => ((A .bottom).mid x.1.1.1).longer with hX
  set Y : ι → Tube := fun x => ((A .top).mid x.2.1.1).longer with hY
  set N : ℕ := ∑ x, (N1 x + N2 x + N3 x + (X x).n + (Y x).n) with hN
  set B : ℝ := 1 + ∑ x, (B1 x + B2 x + B3 x) with hB
  set H : ℝ := 1 + ∑ x, (H1 x + H2 x) with hH
  set S : ℝ := ∑ x, ((δ1 x)⁻¹ + (δ2 x)⁻¹ + (δ3 x)⁻¹) with hS
  set D₀ : ℝ := 40*L + 1 + ∑ x, (max (Dm1 x) 0 + max (Dm2 x) 0) with hD₀
  have Nle : ∀ x, N1 x ≤ N ∧ N2 x ≤ N ∧ N3 x ≤ N ∧ (X x).n ≤ N ∧ (Y x).n ≤ N := by
    intro x
    have : N1 x + N2 x + N3 x + (X x).n + (Y x).n ≤ N :=
      Finset.single_le_sum (f := fun x => N1 x + N2 x + N3 x + (X x).n + (Y x).n) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ x)
    omega
  have Bpos : ∀ x, 0 ≤ B1 x + B2 x + B3 x := fun x => by
    have := hB1 x; have := hB2 x; have := hB3 x; positivity
  have Ble : ∀ x, B1 x ≤ B ∧ B2 x ≤ B ∧ B3 x ≤ B := by
    intro x
    have h := Finset.single_le_sum (f := fun x => B1 x + B2 x + B3 x) (fun y _ => Bpos y) (Finset.mem_univ x)
    have := hB1 x; have := hB2 x; have := hB3 x
    exact ⟨by linarith, by linarith, by linarith⟩
  have Hpos : ∀ x, 0 ≤ H1 x + H2 x := fun x => by
    have := hH1 x; have := hH2 x; positivity
  have Hle : ∀ x, H1 x ≤ H ∧ H2 x ≤ H := by
    intro x
    have h := Finset.single_le_sum (f := fun x => H1 x + H2 x) (fun y _ => Hpos y) (Finset.mem_univ x)
    have := hH1 x; have := hH2 x
    exact ⟨by linarith, by linarith⟩
  have Spos : ∀ x, 0 ≤ (δ1 x)⁻¹ + (δ2 x)⁻¹ + (δ3 x)⁻¹ := fun x => by
    have := hδ1 x; have := hδ2 x; have := hδ3 x; positivity
  have S0 : 0 ≤ S := Finset.sum_nonneg fun x _ => Spos x
  set δ : ℝ := (1 + S)⁻¹ with hδd
  have hδ : 0 < δ := by rw [hδd]; positivity
  have δle : ∀ x, δ ≤ δ1 x ∧ δ ≤ δ2 x ∧ δ ≤ δ3 x := by
    intro x
    have h := Finset.single_le_sum (f := fun x => (δ1 x)⁻¹ + (δ2 x)⁻¹ + (δ3 x)⁻¹) (fun y _ => Spos y)
      (Finset.mem_univ x)
    have key : ∀ d : ℝ, 0 < d → d⁻¹ ≤ 1 + S → δ ≤ d := fun d hd hle => by
      rw [hδd]
      exact inv_le_of_inv_le₀ hd hle
    have := inv_pos.2 (hδ1 x); have := inv_pos.2 (hδ2 x); have := inv_pos.2 (hδ3 x)
    exact ⟨key _ (hδ1 x) (by linarith), key _ (hδ2 x) (by linarith), key _ (hδ3 x) (by linarith)⟩
  have Dle : ∀ x, Dm1 x ≤ D₀ ∧ Dm2 x ≤ D₀ := by
    intro x
    have h := Finset.single_le_sum (f := fun x => max (Dm1 x) 0 + max (Dm2 x) 0)
      (fun y _ => add_nonneg (le_max_right _ _) (le_max_right _ _)) (Finset.mem_univ x)
    have := le_max_left (Dm1 x) 0; have := le_max_right (Dm1 x) 0
    have := le_max_left (Dm2 x) 0; have := le_max_right (Dm2 x) 0
    exact ⟨by linarith, by linarith⟩
  have Dbig : 40*L < D₀ := by
    have : 0 ≤ ∑ x, (max (Dm1 x) 0 + max (Dm2 x) 0) :=
      Finset.sum_nonneg fun y _ => add_nonneg (le_max_right _ _) (le_max_right _ _)
    linarith
  have boxes : ∀ x : ι, BoxOK (F x) N H ∧ BoxOK (G x) N H ∧ Narrower (F x) (X x) N ∧ Narrower (G x) (Y x) N := by
    intro x
    have fix : ∀ (D : BoxData), Inner D → D.fixed.launch ∈ D.box.F '' {z ∈ EndBox.frame | 2 < z.re} := by
      intro D hD
      obtain ⟨r, hr, hl, -⟩ := hD.fixed
      refine ⟨⟨r, 0⟩, ⟨?_, ?_⟩, hl.symm⟩
      · refine ⟨⟨?_, ?_⟩, ?_⟩
        · show (-4:ℝ) ≤ r; linarith [hr.1]
        · show r ≤ 5; linarith [hr.2]
        · show |(0:ℝ)| ≤ 4; norm_num
      · show (2:ℝ) < r; linarith [hr.1]
    have nar : ∀ e (q : Idx e), ((A e).mid q.1.1).longer.n ≤ N →
        Narrower (box₀ (J e q)) ((A e).mid q.1.1).longer N := by
      intro e q hn
      refine ⟨(((hA.1 e).1 q.1.1).2.2.2.2.2.2 rfl).1, hn, fun c hc => ?_⟩
      have e1 : (box₀ (J e q)).outer = ((A e).mid q.1.1).broad := ((hm e).midBox q.1.1).outer
      rw [e1]
      exact (hm e).narrower q.1.1 c hc
    refine ⟨⟨boxValid_monoR (Nle x).1 (Hle x).1 (hF1 x), fix _ ((hm _).midInner _)⟩,
      ⟨boxValid_monoR (Nle x).2.1 (Hle x).2 (hF2 x), fix _ ((hm _).midInner _)⟩,
      nar .bottom x.1 (Nle x).2.2.2.1, nar .top x.2 (Nle x).2.2.2.2⟩
  refine ⟨ι, inferInstance, F, G, X, Y, N, 3, B, δ, H, D₀, r₀, r₁, ?_, hδ, ?_, Dbig, hr₀, hr₁, boxes, ?_⟩
  · have : 0 ≤ ∑ x, (B1 x + B2 x + B3 x) := Finset.sum_nonneg fun y _ => Bpos y
    linarith
  · have : 0 ≤ ∑ x, (H1 x + H2 x) := Finset.sum_nonneg fun y _ => Hpos y
    linarith
  intro C hC D hD hclear out hne
  -- the record of the copy
  have rcd : ∀ e, ∃ q : Idx e, C.label out e = (A e).mid q.1.1 ∧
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
      refine ⟨⟨(C.i e, C.h e, C.j e, ⟨C.x e - m, a2⟩, ⟨C.y e - m, b2⟩), h3, ?_, cu, ?_⟩, rfl, D + m * L,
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
        rfl, D + m * L, by linarith, ?_⟩
      · show min (C.y e - m) (C.x e - m) = 0
        omega
      · exact hcu
      · show D + (C.y e : ℝ) * L = D + m * L + ((C.y e - m : ℕ) : ℝ) * L
        rw [Nat.cast_sub (by omega : m ≤ C.y e)]
        ring
  obtain ⟨qb, lb, Db, hDb, htb⟩ := rcd .bottom
  obtain ⟨qt, lt, Dt, hDt, htt⟩ := rcd .top
  set x : ι := (qb, qt) with hx
  refine ⟨x, ?_⟩
  have le_b : Dm1 x ≤ Db ∧ Dm2 x ≤ Db := ⟨(Dle x).1.trans (hD.trans hDb), (Dle x).2.trans (hD.trans hDb)⟩
  have le_t : Dm1 x ≤ Dt ∧ Dm2 x ≤ Dt := ⟨(Dle x).1.trans (hD.trans hDt), (Dle x).2.trans (hD.trans hDt)⟩
  have Sx := hchord x Db Dt le_b.1 le_t.1 (clearEnds_mono (by linarith) hclear)
    (clearEnds_mono (by linarith) hclear)
  obtain ⟨mE, up, down⟩ := hread x C hC D hclear out Db Dt le_b.2 le_t.2 lb lt htb htt
  obtain ⟨Ac, hAc, hAd, -, hopen⟩ := hdep1 x ⟨Db, base k p, c⟩ Sx.depart
  obtain ⟨Rm, rdm, physm, Kpm, m1, m2, m3, m4, mx⟩ := hker x k hk
  have M : MidFacts k (J .bottom x.1) (J .top x.2) r₀ r₁ ρ N₀ B₀ N B δ (Cm x) Rm rdm physm Kpm :=
    { fin := m1
      meas_rd := m2
      meas_phys := m3
      meas_Kp := m4
      valid := fun y hy => validW_mono (Nle x).2.2.1 (Ble x).2.2 (δle x).2.2 (hval x y hy).1
      ref := fun y hy => (mx y hy).1
      law := fun y hy => (mx y hy).2.1
      arc := fun y hy => (mx y hy).2.2.1
      pre := fun y hy => (mx y hy).2.2.2.1
      ae := fun y hy => (mx y hy).2.2.2.2.1
      stop := fun y hy => (mx y hy).2.2.2.2.2 }
  refine carried_of hk hd₀ hl₀ (show (J .bottom x.1).e = .bottom from rfl) Sx (boxes x).1 (boxes x).2.1
    (boxes x).2.2.1 (boxes x).2.2.2 Ac
    (departureW_mono (Nle x).1 (Ble x).1 hδ (δle x).1 (Hle x).1 hAc) hAd
    (fun cr hcr => openRouteU_mono (δle x).1 (hopen rfl (hsh .bottom x.1) cr hcr))
    (alt₂ x) (fun y hy => ?_) (Cm x) Rm rdm physm Kpm M (base_law k p) mE up down
  obtain ⟨A₂, a1, a2, a3, a4, -⟩ := harr2 x y hy
  exact ⟨A₂, arrivalW_mono (Nle x).2.1 (Ble x).2.1 (δle x).2.1 (Hle x).2 a1, a2, a3,
    room_mono (δle x).2.1 (a4 rfl (hsh .top x.2))⟩

end IGBlueprint.R11w.Jnu
