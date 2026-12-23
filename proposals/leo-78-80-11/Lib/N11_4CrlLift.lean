import IGBlueprint.Lib.N11_4CrlCore
import IGBlueprint.Lib.S2_WallChange

/-! # 11.4: the crossing lift where the chain uses it

* `lift_of_data`: `CrossingLift` holds at every `XData` whose lower height is beyond the marks. The
  junction of `XData` has the shields of the walks as flanks (the clause `flanks₀` of the middle).
* `crossingLift_tied`: `CrossingLiftStmt` with two more hypotheses on the copy: the middle at the lower
  end has the INDEX `J₀.i` (not only the same label), and some middle passes the test.
* `redraw_record_of_walls`: the conclusion of `redraw_record_of_parts` from `PastPieces` and
  `WallChangeStmt` alone. `ChordCompare` and `CrossingLiftStmt` are not needed. -/

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.R11w.Crl
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Protected
open IGBlueprint.Lib.N11_4ProtectedStroke IGBlueprint.Lib.N11_4Gate
open IGBlueprint.R11w.Redrawn IGBlueprint.R11w.Rec IGBlueprint.R11w.Wall IGBlueprint.Root11_4Redraw

/-- **The crossing lift at the junctions of the redrawn chord.** -/
theorem lift_of_data (hdep : DepartureStmt) {k : ℝ} (hk : ordinary k) {p : Profile} (hp : p.valid)
    {L : ℝ} {A : Scheme} {w : Walks} (hw : usable (shields w)) {E : Set Curve} {R : Curve → Curve}
    (X : XData k p L A w E R) (hclear : p.clearEnds (X.D₀ - 40 * L)) :
    CrossingLift k p X.J₀ w X.D₀ := by
  intro G hG
  have hL : 0 < L := X.len ▸ X.ok₀.pos
  have h := lift_core hdep hk hp X.ok₀ X.bottom X.prof X.used_mid₀ (by linarith [hclear.1])
    (by rw [X.len]; exact hclear) hw X.used₀ (fun hne => ?_) hG
  · exact h.mono fun u hu _ => hu
  have : (ae (fr k X.J₀ (redrawData k p (shields w)) X.D₀)).NeBot := ae_neBot.2 hne
  obtain ⟨u, hu⟩ := X.mid.exists
  exact hu.flanks₀

/-! ### The tied statement -/

/-- The index of the label `C.label out e`. -/
def midIndex {A : Scheme} (C : Copy A) (out : Bool) (e : End) : Fin (A e).m :=
  if out then C.j e else C.i e

/-- `ForShields` for the copies whose middle at the lower end is the one of the junction, by index, and
whose tube test is passed by some middle. -/
def ForShieldsTied (p : Profile) (L : ℝ) (A : Scheme) (J₀ J₁ : Junction) (D₀ D₁ : ℝ) (Q : Walks → Prop) : Prop :=
  ∀ C : Copy A, C.compatible → ∀ D : ℝ, p.clearEnds (D - 40*L) → ∀ out,
    (midIndex C out .bottom : ℕ) = J₀.i → (C.mTest L D out false).Nonempty →
    C.label out .bottom = J₀.A.mid J₀.i → C.label out .top = J₁.A.mid J₁.i →
    C.height L D out .bottom = h₀ J₀ D₀ → C.height L D out .top = h₁ J₁ D₁ → ∀ w ∈ C.wTest p L D, Q w

/-- `CrossingLiftStmt` with `ForShieldsTied` for `ForShields`. -/
def CrossingLiftTiedStmt : Prop :=
  ∀ (hdep : DepartureStmt) {k : ℝ} (hk : ordinary k) {p : Profile} (hp : p.valid)
    (hw : p.one = none),
    ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Admissible0 p L A → ∀ J₀ J₁ : Junction,
      MidChord.Ends J₀ J₁ → J₀.e = .bottom → J₁.e = .top → J₀.p = p → J₀.L = L → J₀.A = A .bottom → J₁.A = A .top →
      ∃ Dmin : ℝ, ∀ D₀ D₁ : ℝ, Dmin ≤ D₀ → Dmin ≤ D₁ →
        ForShieldsTied p L A J₀ J₁ D₀ D₁ (fun w => CrossingLift k p J₀ w D₀)

/-- The triple of a copy at the lower end, with the middle `out` first. -/
theorem triple {A : Scheme} {p : Profile} {L : ℝ} (hv : (A .bottom).valid p .bottom L) (C : Copy A)
    (hC : C.compatible) (D : ℝ) (out : Bool) :
    ∃ (j : Fin (A .bottom).m) (a b : ℕ) (D' : ℝ), a ≤ 1 ∧ b ≤ 1 ∧ min a b = 0 ∧
      (A .bottom).fits (midIndex C out .bottom) (C.h .bottom) j a b ∧
      D' = D + (min (C.x .bottom) (C.y .bottom) : ℕ) * L ∧
      C.height L D out .bottom = D' + a * L ∧
      (0 < L → C.shieldHeight L D .bottom = D' + ((max a b : ℕ) : ℝ) * L) := by
  obtain ⟨h1, h2, h3⟩ := hC .bottom
  set x := C.x .bottom with hx
  set y := C.y .bottom with hy
  set m := min x y with hm
  have ex : (x : ℝ) = m + (x - m : ℕ) := by rw [Nat.cast_sub (by omega)]; ring
  have ey : (y : ℝ) = m + (y - m : ℕ) := by rw [Nat.cast_sub (by omega)]; ring
  have deep : 0 < L → C.shieldHeight L D .bottom =
      D + (m : ℝ) * L + ((max (x - m) (y - m) : ℕ) : ℝ) * L := by
    intro hL
    show max (D + (x : ℝ) * L) (D + (y : ℝ) * L) = _
    rw [Nat.cast_max, max_mul_of_nonneg _ _ hL.le, ← max_add_add_left]
    congr 1 <;> [nth_rw 1 [ex]; nth_rw 1 [ey]] <;> ring
  cases out with
  | false =>
    refine ⟨C.j .bottom, x - m, y - m, _, by omega, by omega, by omega, h3, rfl, ?_, deep⟩
    show D + (x : ℝ) * L = _
    nth_rw 1 [ex]; ring
  | true =>
    refine ⟨C.i .bottom, y - m, x - m, _, by omega, by omega, by omega, (hv.2.2 _ _ _ _ _).1 h3, rfl, ?_, ?_⟩
    · show D + (y : ℝ) * L = _
      nth_rw 1 [ey]; ring
    · rw [max_comm]; exact deep

theorem crossingLift_tied : CrossingLiftTiedStmt := by
  intro hdep k hk p hp _
  refine Eventually.of_forall fun L A hA J₀ J₁ ends e0 _ ep eL eA _ => ⟨0, ?_⟩
  intro D₀ D₁ _ _ C hC D hcl out hi hne _ _ hht _ w hwt G hG
  have ok := ends.ok₀
  obtain ⟨A₀, p₀, e₀, L₀, N, H, δ, σ, mid, edge, midK, edgeK, i, h, j, a, b⟩ := J₀
  dsimp only at e0 ep eL eA hi
  subst e0 ep eL eA
  have hL : 0 < L₀ := ok.pos
  obtain ⟨j', a', b', D', ha, hb, hab, hf, hD', hh, hs⟩ := triple (hA.1 .bottom) C hC D out
  have ei : midIndex C out .bottom = i := Fin.ext hi
  rw [ei] at hf
  let J : Junction := ⟨A .bottom, p₀, .bottom, L₀, N, H, δ, σ, mid, edge, midK, edgeK, i, C.h .bottom, j', a', b'⟩
  have hJ : J.OK := ⟨ok.pos, ok.valid, ok.models, ok.central, ⟨ha, hb, hab⟩, hf⟩
  have hDD : D ≤ D' := by
    rw [hD']
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hL.le)
  have hU : ∃ c, Uses (J.A.mid J.i) J.e c := by
    obtain ⟨x, hx⟩ := hne
    have : ∃ c, Uses ((A .bottom).mid (midIndex C out .bottom)) .bottom c := uses_zoom hx.1 (hx.2 .bottom)
    rw [ei] at this
    exact this
  have same : ∀ d : ChordData, fr k J d D' = fr k
      ⟨A .bottom, p₀, .bottom, L₀, N, H, δ, σ, mid, edge, midK, edgeK, i, h, j, a, b⟩ d D₀ := by
    intro d
    have e : h₀ J D' = h₀ ⟨A .bottom, p₀, .bottom, L₀, N, H, δ, σ, mid, edge, midK, edgeK, i, h, j, a, b⟩ D₀ :=
      hh.symm.trans hht
    unfold fr dz
    rw [e]
    rfl
  have hfit : J.A.shieldOK p₀ .bottom J.L J.h (J.deep D') w := by
    have := hwt.2 .bottom
    rw [hs hL] at this
    exact this
  rw [← same] at hG
  have := lift_walks hdep hk hp hJ rfl rfl hU (by linarith [hcl.1]) (clearEnds_mono (by linarith) hcl) hwt.1 hfit hG
  rw [same] at this
  exact this.mono fun u hu _ => hu

/-! ### The record without `CrossingLiftStmt` -/

theorem redraw_record_of_walls (hdep : DepartureStmt) (harr : ArrivalLocalStmt) (hmid : MiddleStmt)
    (h1 : N11_1W) (h3 : R.N11_3WR) (k : ℝ) (hk : ordinary k) (p : Profile) (hp : p.valid) (hw : p.one = none)
    (hP : RedrawPieces k p) (hS : PastPieces k p) (hR : ReadPieces0 k p) (hWC : WallChangeStmt) :
    ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Admissible0 p L A →
      ∃ D₀ : ℝ, 40*L < D₀ ∧
        ∀ C : Copy A, C.compatible → ∀ D : ℝ, D₀ ≤ D → p.clearEnds (D-40*L) → ∀ out,
          ∀ w ∈ C.wTest p L D, ∀ S : Set Curve, MeasurableSet S →
            p.reference k (C.mTest L D out false ∩ C.middle L D out ⁻¹' S) = 0 →
            p.redraw k (shields w) (C.mTest L D out false ∩ C.middle L D out ⁻¹' S) = 0 := by
  obtain ⟨hgood, hlegal, c, r₀, r₁, ρ, N₀, B₀, hr₀, hr₁, hρ, hPL⟩ := hS
  filter_upwards [redrawn_data hk p hp hdep hmid hP, hPL, hR c, hWC h1 hk hp hw] with L hX hPL hR hC A hA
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
      (lift_of_data hdep hk hp hwt.1.1 X ca) wc G hG Z mZ) S mS h0

end IGBlueprint.R11w.Crl

#print axioms IGBlueprint.R11w.Crl.lift_of_data
#print axioms IGBlueprint.R11w.Crl.crossingLift_tied
#print axioms IGBlueprint.R11w.Crl.redraw_record_of_walls
