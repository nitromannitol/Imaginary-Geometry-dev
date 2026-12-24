import IGBlueprint.Lib.N11_4LrcRdd
import IGBlueprint.Lib.N11_4LrcFre
import IGBlueprint.Lib.N11_4JnsPrt

/-! # Node 11.4: the comparison with the longer tubes, for labels with room

`ProtectedStrokeL`, `protected_longerL` are `ProtectedStrokeStmt`, `protected_longer` (`N11_4JnuPrt`) for labels with room, and `protected_strokeL` is
`N11_4Jns.protected_stroke` for them.
The proofs are the same as there; copy made by a script. -/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Lrc
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4Protected
open IGBlueprint.Lib.N11_4Gate IGBlueprint.Lib.N11_4ProtectedStroke
open IGBlueprint.Lib.N11_3Rmu (DepartureStmtU openRouteU_mono SingleWU N11_3WU)
open IGBlueprint.R11w
open IGBlueprint.Lib.N11_4Jns

/-- `ProtectedStrokeStmt`, for labels with room. -/
def ProtectedStrokeL (k : ℝ) (p : Profile) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, N11_4Protected.Admissible p L A → (∀ e, Roomed (A e) p e L) →
    ∃ (ι : Type) (_ : Finite ι) (F G : ι → BoxData) (X Y : ι → Tube) (N n : ℕ) (B δ H D₀ : ℝ) (r r' : Side → ℝ),
      0 < B ∧ 0 < δ ∧ 0 < H ∧ 40*L < D₀ ∧ (∀ s, -2 < r s) ∧ (∀ s, -2 < r' s) ∧
      (∀ x, BoxOK (F x) N H ∧ BoxOK (G x) N H ∧ Narrower (F x) (X x) N ∧ Narrower (G x) (Y x) N) ∧
      ∀ C : Copy A, C.compatible → ∀ D : ℝ, D₀ ≤ D → p.clearEnds (D-40*L) → ∀ out,
        (C.mTest L D out false).Nonempty →
          ∃ x : ι, Jnu.Carried (p.reference k) (C.middle L D out) (C.mTest L D out false) (C.mTest L D out true)
            (F x) (G x) (X x) (Y x) k r r' N n B δ H

theorem protected_longerL (hS : SingleWU) (k : ℝ) (hk : ordinary k) (p : Profile) (hstroke : ProtectedStrokeL k p) :
    ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, N11_4Protected.Admissible p L A → (∀ e, Roomed (A e) p e L) →
      ∃ M D₀ : ℝ, 0 < M ∧ 40*L < D₀ ∧
        ∀ C : Copy A, C.compatible → ∀ D : ℝ, D₀ ≤ D → p.clearEnds (D-40*L) → ∀ out,
          ∀ S : Set Curve, MeasurableSet S →
            p.reference k (C.mTest L D out false ∩ C.middle L D out ⁻¹' S) ≤
              ENNReal.ofReal M * p.reference k (C.mTest L D out true ∩ C.middle L D out ⁻¹' S) := by
  filter_upwards [hstroke] with L hL A hA hRm
  obtain ⟨ι, hι, F, G, X, Y, N, n, B, δ, H, D₀, r, r', hB, hd, hH, hD, hr, hr', hbox, hC⟩ := hL A hA hRm
  have one := fun x => Jnu.one_box hS k δ B H hk hd hB hH N n r r' hr hr' (F x) (G x) (X x) (Y x)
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

/-- The protected stroke, from the middle comparison between the walls. -/
theorem protected_strokeL {k : ℝ} (hk : ordinary k) (p : Profile) (hdep : DepartureStmtU)
    (hmid : MiddleAtUL .free) (hP : PiecesH k p) (hR : ReadPieces k p) : ProtectedStrokeL k p := by
  obtain ⟨hd₀, hl₀, c, hcf, r₀, r₁, ρ, N₀, B₀, hr₀, hr₁, hρ, hPL⟩ := hP
  filter_upwards [hPL, hR c, eventually_gt_atTop (0:ℝ)] with L hPL hR hL
  intro A hA hRm
  choose Nm Hm δm σm midm edgem midKm edgeKm hm hc hroom using hRm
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
  have md := fun x : ι => hmid (J .bottom x.1) (J .top x.2) (ends x) (hsh .bottom x.1) (hsh .top x.2) trivial trivial
    (roomOf_mk (Jok _ x.1) x.1.2.2.2 (hroom _ _ _ _ _ _ (Jok _ x.1) x.1.2.2.2)).2 (roomOf_mk (Jok _ x.2) x.2.2.2.2 (hroom _ _ _ _ _ _ (Jok _ x.2) x.2.2.2.2)).2 r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀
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
  have M : MidFactsAt k (J .bottom x.1) (J .top x.2) c r₀ r₁ ρ N₀ B₀ N B δ (Cm x) Rm rdm physm Kpm :=
    facts_of hcf m1 m2 m3 m4 (fun y hy hs => validW_mono (Nle x).2.2.1 (Ble x).2.2 (δle x).2.2 (hval x y hy hs).1) mx
  refine carried_of hk hd₀ hl₀ (show (J .bottom x.1).e = .bottom from rfl) Sx (boxes x).1 (boxes x).2.1
    (boxes x).2.2.1 (boxes x).2.2.2 Ac
    (departureW_mono (Nle x).1 (Ble x).1 hδ (δle x).1 (Hle x).1 hAc) hAd
    (fun cr hcr => openRouteU_mono (δle x).1 (hopen rfl (hsh .bottom x.1) cr hcr))
    (alt₂ x) (fun y hy => ?_) (Cm x) Rm rdm physm Kpm M (base_law k p) mE up down
  obtain ⟨A₂, a1, a2, a3, a4, -⟩ := harr2 x y hy
  exact ⟨A₂, arrivalW_mono (Nle x).2.1 (Ble x).2.1 (δle x).2.1 (Hle x).2 a1, a2, a3,
    room_mono (δle x).2.1 (a4 rfl (hsh .top x.2))⟩

end IGBlueprint.Lib.N11_4Lrc
