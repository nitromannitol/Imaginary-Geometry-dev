import IGBlueprint.Lib.N11_4LrcDefs
import IGBlueprint.Lib.N11_4TgaWrd
import IGBlueprint.Lib.N11_4RdlRoot

/-! # Node 11.4, the redrawn chord with the room clause: the junctions with room, and the middle for them

`exists_tiedL`: the junctions of `exists_tied` made of the models of `Roomed`, so that they have room. `MidPartL`, `MidPartAL`, `MidPartSL` are `MidPart`,
`MidPartA`, `MidPartS` for junctions with room, and `midPartL_of_ana`, `MidPartSL.mid` the passages between them.
The proofs are the same as there; copy made by a script. -/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Lrc
open IGBlueprint IGBlueprint.Lib IGBlueprint.R11w IGBlueprint.R11w.Redrawn IGBlueprint.R11w.Wall IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4ProtectedStroke
open IGBlueprint.Lib.N11_4Geo IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.N11_4Rdl

/-- The junction has room, beside the shields and beside the walls. -/
def RoomOf (J : Junction) : Prop := J.Room .redraw ∧ J.Room .free

/-- `RoomOf` from the clause on the labels, where the first middle is used. -/
theorem roomOf_mk {J : Junction} (_ : J.OK) (_ : ∃ c, Uses (J.A.mid J.i) J.e c) (h : J.LabelRoom .redraw ∧ J.LabelRoom .free) : RoomOf J :=
  ⟨Junction.room_of h.1, Junction.room_of h.2⟩

/-- The junctions of a scheme: finitely many, all with room, and every copy whose test is not empty is tied to a pair of them. -/
theorem exists_tiedL {p : Profile} {L : ℝ} (hL : 0 < L) {A : Scheme}
    (hA : Root11_4R.Admissible p L A) (hR : ∀ e, Roomed (A e) p e L) :
    ∃ (ι : Type) (_ : Fintype ι) (J₀ J₁ : ι → Junction), (∀ x, Based p L A (J₀ x) (J₁ x)) ∧ (∀ x, RoomOf (J₀ x) ∧ RoomOf (J₁ x)) ∧
      ∀ C : Copy A, C.compatible → ∀ D : ℝ, p.clearEnds (D - 40*L) → (C.mTest L D true false).Nonempty →
        ∃ (x : ι) (D₀ D₁ : ℝ), Tied p L (J₀ x) (J₁ x) C D D₀ D₁ := by
  have hA1 : ∀ e, (A e).valid p e L := hA.1
  choose Nm Hm δm σm midm edgem midKm edgeKm hm hc hroom using hR
  let Idx : End → Type := fun e =>
    {q : Fin (A e).m × Fin (A e).w × Fin (A e).m × Fin 2 × Fin 2 //
      (A e).fits q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 ∧ min (q.2.2.2.1 : ℕ) q.2.2.2.2 = 0 ∧
        ∃ c, Uses ((A e).mid q.1) e c}
  let J : (e : End) → Idx e → Junction := fun e q =>
    ⟨A e, p, e, L, Nm e, Hm e, δm e, σm e, midm e, edgem e, midKm e, edgeKm e, q.1.1, q.1.2.1, q.1.2.2.1,
      q.1.2.2.2.1, q.1.2.2.2.2⟩
  have Jok : ∀ e q, (J e q).OK := fun e q =>
    ⟨hL, hA1 e, hm e, hc e, ⟨by show (q.1.2.2.2.1 : ℕ) ≤ 1; omega, by show (q.1.2.2.2.2 : ℕ) ≤ 1; omega, q.2.2.1⟩,
      q.2.1⟩
  refine ⟨Idx .bottom × Idx .top, inferInstance, fun x => J .bottom x.1, fun x => J .top x.2, fun x =>
    ⟨⟨Jok _ _, Jok _ _, rfl, rfl, show End.bottom ≠ End.top by decide⟩, rfl, rfl, rfl, rfl, rfl, rfl, x.1.2.2.2, x.2.2.2.2⟩,
    fun x => ⟨roomOf_mk (Jok _ x.1) x.1.2.2.2 (hroom _ _ _ _ _ _ (Jok _ x.1) x.1.2.2.2), roomOf_mk (Jok _ x.2) x.2.2.2.2 (hroom _ _ _ _ _ _ (Jok _ x.2) x.2.2.2.2)⟩, fun C hC D hcl hne => ?_⟩
  have rcd : ∀ e, ∃ q : Idx e, C.label true e = (A e).mid q.1.1 ∧ q.1.2.1 = C.h e ∧
      ∃ D' : ℝ, D ≤ D' ∧ C.height L D true e = D' + (q.1.2.2.2.1 : ℕ) * L ∧
        (Crl.midIndex C true e : ℕ) = q.1.1 ∧
        C.shieldHeight L D e = D' + ((max (q.1.2.2.2.1 : ℕ) (q.1.2.2.2.2 : ℕ) : ℕ) : ℝ) * L := by
    intro e
    have deep := Jn.deep_eq C hL D e
    obtain ⟨x, hx⟩ := hne
    obtain ⟨cu, hcu⟩ := uses_zoom hx.1 (hx.2 e)
    obtain ⟨h1, h2, h3⟩ := hC e
    set m := min (C.x e) (C.y e) with hm'
    have nn : 0 ≤ (m : ℝ) * L := mul_nonneg (Nat.cast_nonneg _) hL.le
    have a2 : C.y e - m < 2 := by omega
    have b2 : C.x e - m < 2 := by omega
    refine ⟨⟨(C.j e, C.h e, C.i e, ⟨C.y e - m, a2⟩, ⟨C.x e - m, b2⟩), ((hA1 e).2.2 _ _ _ _ _).1 h3, ?_, cu, ?_⟩,
      rfl, rfl, D + m * L, by linarith, ?_, rfl, deep.trans (by rw [max_comm])⟩
    · show min (C.y e - m) (C.x e - m) = 0
      omega
    · exact hcu
    · show D + (C.y e : ℝ) * L = D + m * L + ((C.y e - m : ℕ) : ℝ) * L
      rw [Nat.cast_sub (by omega : m ≤ C.y e)]
      ring
  obtain ⟨qb, lb, eb, Db, hDb, htb, ib, sb⟩ := rcd .bottom
  obtain ⟨qt, lt, et, Dt, hDt, htt, it, st⟩ := rcd .top
  exact ⟨(qb, qt), Db, Dt, hC, hcl, hDb, hDt, lb, lt, htb, htt, hne, ib, it, (congrArg Fin.val eb).symm,
    (congrArg Fin.val et).symm, sb, st⟩

/-- `MidPart`, for junctions with room. -/
def MidPartL (Adm : Profile → ℝ → Scheme → Prop) (k : ℝ) (p : Profile) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Adm p L A → ∀ J₀ J₁ : Junction, Based p L A J₀ J₁ → RoomOf J₀ → RoomOf J₁ →
    ∃ (M Dm : ℝ) (Q : Copy A → ℝ → MidData), 0 < M ∧
      (∀ (C : Copy A) (D D₀ D₁ : ℝ), Dm ≤ D → Tied p L J₀ J₁ C D D₀ D₁ → MidHolds (Q C D) C p k L D J₀ J₁ D₀ D₁ M) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ (C : Copy A) (D D₀ D₁ : ℝ), Dm ≤ D → Tied p L J₀ J₁ C D D₀ D₁ →
        p.clearEnds (D - 2*R) → MidNear (Q C D) C p L D J₀ D₀ R ε

/-- `MidPartA`, for junctions with room. -/
def MidPartAL (Adm : Profile → ℝ → Scheme → Prop) (k : ℝ) (p : Profile) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Adm p L A → ∀ J₀ J₁ : Junction, Based p L A J₀ J₁ → RoomOf J₀ → RoomOf J₁ →
    ∃ (M Dm : ℝ) (Q : Copy A → ℝ → MidDataA), 0 < M ∧
      (∀ (C : Copy A) (D D₀ D₁ : ℝ), Dm ≤ D → Tied p L J₀ J₁ C D D₀ D₁ → MidHoldsA (Q C D) C p k L D J₀ J₁ D₀ D₁ M) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ (C : Copy A) (D D₀ D₁ : ℝ), Dm ≤ D → Tied p L J₀ J₁ C D D₀ D₁ →
        p.clearEnds (D - 2*R) → MidNearA (Q C D) C p L D J₀ D₀ R ε

/-- `MidPartS`, for junctions with room. -/
def MidPartSL (Adm : Profile → ℝ → Scheme → Prop) (k : ℝ) (p : Profile) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Adm p L A → ∀ J₀ J₁ : Junction, Based p L A J₀ J₁ → RoomOf J₀ → RoomOf J₁ →
    ∃ (M Dm : ℝ) (Q : Copy A → ℝ → MidDataA), 0 < M ∧
      (∀ (C : Copy A) (D D₀ D₁ : ℝ), Dm ≤ D → Tied p L J₀ J₁ C D D₀ D₁ →
        MidHoldsOn (liveS C p k L D) (Q C D) C p k L D J₀ J₁ D₀ D₁ M) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ (C : Copy A) (D D₀ D₁ : ℝ), Dm ≤ D → Tied p L J₀ J₁ C D D₀ D₁ →
        p.clearEnds (D - 2*R) → MidNearA (Q C D) C p L D J₀ D₀ R ε

variable {Adm Adm' : Profile → ℝ → Scheme → Prop} {k : ℝ} {p : Profile}

theorem MidPartSL.mid (h : MidPartSL Adm k p) : MidPartAL Adm k p := by
  filter_upwards [h] with L h A hA J₀ J₁ hB hR₀ hR₁
  obtain ⟨M, Dm, Q, hM, H, N⟩ := h A hA J₀ J₁ hB hR₀ hR₁
  refine ⟨M, Dm, Q, hM, fun C D D₀ D₁ hD ht => ?_, N⟩
  obtain ⟨a, b, c⟩ := H C D D₀ D₁ hD ht
  exact ⟨a, fun w hw => b w (live_sub _ _ _ _ _ hw), fun w hw => c w (live_sub _ _ _ _ _ hw)⟩

/-- **`MidPart` from its version with an analytic good set.** -/
theorem midPartL_of_ana {Adm : Profile → ℝ → Scheme → Prop} {k : ℝ} {p : Profile} (h : MidPartAL Adm k p) : MidPartL Adm k p := by
  filter_upwards [h] with L hL A hA J₀ J₁ hB hR₀ hR₁
  obtain ⟨M, Dm, Q, hM, H, N⟩ := hL A hA J₀ J₁ hB hR₀ hR₁
  have hv : (box₀ J₀).box.valid := (box_valid hB.ends.ok₀ (κ := .free) trivial).1
  choose ρ hρ using fun j : ℕ => eventually_atTop.1 (N (1/((j:ℝ)+1)) (by positivity))
  -- the log factor cut off at `M`
  let g' : Copy A → ℝ → (Rec × Curve) × Curve → ℝ := fun C D z => max (-M) (min M ((Q C D).g z))
  have hg' : ∀ C D, Measurable (g' C D) := fun C D => measurable_const.max (measurable_const.min (Q C D).meas)
  have heq : ∀ C D z, |(Q C D).g z| ≤ M → g' C D z = (Q C D).g z := fun C D z hz => by
    have := abs_le.1 hz
    show max (-M) (min M _) = _
    rw [min_eq_right this.2, max_eq_right this.1]
  have key : ∀ (C : Copy A) (D : ℝ), ∃ T : Set ((Rec × Curve) × Curve), MeasurableSet T ∧ (Q C D).G ⊆ T ∧
      ∀ (j : ℕ) (D₀ D₁ : ℝ), Dm ≤ D → Tied p L J₀ J₁ C D D₀ D₁ → p.clearEnds (D - 2*ρ j) →
        ∀ x ∈ T, ∀ y ∈ T, (x, y) ∈ rel C p L D J₀ D₀ (ρ j) → |g' C D x - g' C D y| ≤ 3 * (1/((j:ℝ)+1)) := by
    intro C D
    by_cases ht : Dm ≤ D ∧ ∃ D₀ D₁, Tied p L J₀ J₁ C D D₀ D₁
    · obtain ⟨hD, D₀, D₁, ht⟩ := ht
      have hb := (H C D D₀ D₁ hD ht).bdd
      obtain ⟨T, h1, h2, h3⟩ := exists_hull_ana (Q C D).ana (hg' C D)
        (r := fun j => {x | p.clearEnds (D - 2*ρ j) ∧ x ∈ rel C p L D J₀ D₀ (ρ j)}) (fun j => by
          by_cases hc : p.clearEnds (D - 2*ρ j)
          · simpa [hc] using ana_rel C p L D hv D₀ (ρ j)
          · simpa [hc] using (MeasurableSet.empty (α := ((Rec × Curve) × Curve) × ((Rec × Curve) × Curve))).ana)
        (ε := fun j => 1/((j:ℝ)+1)) (fun j => by positivity) (by
          rintro j ⟨⟨⟨S, b⟩, u⟩, m⟩ hx ⟨⟨⟨S', b'⟩, u'⟩, m'⟩ hy ⟨hc, ⟨h1, h2⟩, h3⟩
          obtain rfl : b = b' := h1
          obtain rfl : u = u' := h2
          rw [heq C D _ (hb _ hx), heq C D _ (hb _ hy)]
          exact hρ j (ρ j) le_rfl C D D₀ D₁ hD ht hc S S' b u m m' hx hy h3)
      refine ⟨T, h1, h2, fun j D₀' D₁' _ ht' hc x hx y hy hxy => h3 j x hx y hy ⟨hc, ?_⟩⟩
      rwa [ht.unique ht']
    · exact ⟨univ, MeasurableSet.univ, subset_univ _, fun j D₀ D₁ hD h => (ht ⟨hD, D₀, D₁, h⟩).elim⟩
  choose T m1 m2 m3 using key
  refine ⟨M, Dm, fun C D => ⟨(Q C D).R, g' C D, T C D, (Q C D).fin, hg' C D, m1 C D⟩, hM, fun C D D₀ D₁ hD ht => ?_, fun ε hε => ?_⟩
  · obtain ⟨hb, hl, hf⟩ := H C D D₀ D₁ hD ht
    refine ⟨fun z => abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩, fun w hw => ?_, fun w hw => ?_⟩
    · filter_upwards [hl w hw, hf w hw] with u h1 h2
      rw [h1]
      unfold weight
      refine withDensity_congr_ae ?_
      filter_upwards [h2] with m hm
      show ENNReal.ofReal (Real.exp ((Q C D).g _)) = ENNReal.ofReal (Real.exp (g' C D _))
      rw [heq C D _ (hb _ hm)]
    · exact (hf w hw).mono fun u hu => hu.mono fun m hm => m2 C D hm
  · obtain ⟨j, hj⟩ := exists_nat_one_div_lt (show 0 < ε/3 by positivity)
    filter_upwards [eventually_ge_atTop (ρ j)] with R hR C D D₀ D₁ hD ht hc S S' b u m m' hx hy hm
    have hc' : p.clearEnds (D - 2*ρ j) := ⟨hc.1.trans_le (by linarith), fun s i => (hc.2 s i).trans_le (by linarith)⟩
    have := m3 C D j D₀ D₁ hD ht hc' _ hx _ hy ⟨⟨rfl, rfl⟩, matchEnds_anti hR hm⟩
    exact this.trans (by linarith)

/-! ### Fewer labels -/

theorem depPartS_anti (h : ∀ {p L A}, Adm' p L A → Adm p L A) (H : DepPartS Adm k p) : DepPartS Adm' k p :=
  Filter.Eventually.mono H fun _ g A hA => g A (h hA)

theorem midPartSL_anti (h : ∀ {p L A}, Adm' p L A → Adm p L A) (H : MidPartSL Adm k p) : MidPartSL Adm' k p :=
  Filter.Eventually.mono H fun _ g A hA => g A (h hA)

theorem arrPartS_anti (h : ∀ {p L A}, Adm' p L A → Adm p L A) (H : ArrPartS Adm k p) : ArrPartS Adm' k p :=
  Filter.Eventually.mono H fun _ g A hA => g A (h hA)

theorem walkFor_anti (h : ∀ {p L A}, Adm' p L A → Adm p L A) (H : Jn.WalkFor Adm) : Jn.WalkFor Adm' :=
  fun a b k hk p hp hw => (H a b k hk p hp hw).mono fun _ g A hA => g A (h hA)

end IGBlueprint.Lib.N11_4Lrc
