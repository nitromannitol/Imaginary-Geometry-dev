import MoT.S13R3I
import MoT.S13R3J
import MoT.S13C2J
import MoT.S05M5B

/-!
# 12.E3, part K: the clauses `outer` and `inner` are universally measurable

The pieces are Borel functions of the chord (`S13C2.exists_sel`, `exists_field`), and one chart of each piece is enough (part J).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint LQGMetric IGBlueprint.Lib.CurveBorel
open scoped NNReal ENNReal Real Classical

namespace MoT.S13R3

open MoT.Anc MoT.S12E1 MoT.S13C2

attribute [local instance] sphMetric sph_secondCountable std_field std_curve std_cod

local instance bsph : BorelSpace Sph := ⟨rfl⟩

variable {γ : ℝ} {s t : Side}

theorem meas_wl (s t : Side) : Measurable fun c : GC => wl s c.1 t :=
  have h : Measurable fun c : GC => fun _ : Fin 1 => c.1 := measurable_pi_iff.2 fun _ => measurable_subtype_coe
  (measurable_walls (n := 1) (sideOf s) t).comp h

theorem gap_ne (B : Side → Curve) : points (gap hWin B) ≠ univ := fun h => by
  have h0 : (0 : ℂ) ∈ points (gap hWin B) := h ▸ mem_univ _
  have h1 : 0 < (0 : ℂ).im := h0.1
  simp at h1

/-- The bank points of a Borel choice of charts are Borel. -/
theorem meas_bank_set {D : Set GC} (hD : MeasurableSet D) {σ : GC → Code} (hσ : Measurable σ) {z : ℂ}
    (h : ∀ c ∈ D, IsCode hWin (wl s c.1) z (σ c)) (t : Side) :
    MeasurableSet {q : ℂ × (GC × ℝ × ℝ × ℝ) | q.2.1 ∈ D ∧ 0 < q.2.2.2.1 ∧
      q.1 ∈ bankImage ((σ q.2.1).map ∘ dilation (Real.exp q.2.2.1)) t (Icc q.2.2.2.1 q.2.2.2.2)} := by
  let P : Type := GC × ℝ × ℝ × ℝ
  have hS : MeasurableSet {q : ℝ × P | (q.2.1 ∈ D ∧ 0 < q.2.2.2.1) ∧ q.2.2.2.1 ≤ q.1 ∧ q.1 ≤ q.2.2.2.2} :=
    ((measurable_snd.fst hD).inter (measurableSet_lt measurable_const measurable_snd.snd.snd.fst)).inter
      ((measurableSet_le measurable_snd.snd.snd.fst measurable_fst).inter (measurableSet_le measurable_fst measurable_snd.snd.snd.snd))
  let ρ : ℝ → closure half := fun r => ⟨realPt r, Lib.N34_4.OfChordMeas.real_mem_cl r⟩
  have hρ : Continuous ρ := (OnePoint.continuous_coe.comp Complex.continuous_ofReal).subtype_mk _
  have hf : Measurable fun q : ℝ × P => ((σ q.2.1).2.2.1 (ρ (Real.exp q.2.2.1 * (t.sign * q.1))), q.2) := by
    refine Measurable.prodMk ?_ measurable_snd
    have h1 : Measurable fun q : ℝ × P => (σ q.2.1).2.2.1 := (hσ.comp measurable_snd.fst).snd.snd.fst
    have h2 : Measurable fun q : ℝ × P => ρ (Real.exp q.2.2.1 * (t.sign * q.1)) :=
      hρ.measurable.comp ((Real.measurable_exp.comp measurable_snd.snd.fst).mul (measurable_fst.const_mul _))
    exact (continuous_eval (F := C(closure half, Sph))).measurable.comp (h1.prodMk h2)
  have hmap : ∀ (c : GC) (x r : ℝ), ((σ c).map ∘ dilation (Real.exp x)) (realPt (t.sign * r)) = (σ c).2.2.1 (ρ (Real.exp x * (t.sign * r))) := by
    intro c x r
    rw [Function.comp_apply, dil_real]
    exact (σ c).map_eq _
  have him := hS.image_of_measurable_injOn hf ?_
  · have hp : Measurable fun q : ℂ × P => (pt q.1, q.2) := (emb_pt.measurable.comp measurable_fst).prodMk measurable_snd
    convert hp him using 1
    ext ⟨w, c, x, a, b⟩
    constructor
    · rintro ⟨h1, h2, _, ⟨_, ⟨r, hr, rfl⟩, rfl⟩, e⟩
      exact ⟨(r, c, x, a, b), ⟨⟨h1, h2⟩, hr.1, hr.2⟩, Prod.ext ((hmap c x r).symm.trans e) rfl⟩
    · rintro ⟨⟨r, c', x', a', b'⟩, ⟨⟨h1, h2⟩, h3, h4⟩, e⟩
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      have e3 : ((c', x', a', b') : GC × ℝ × ℝ × ℝ) = (c, x, a, b) := e2
      rw [Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at e3
      obtain ⟨rfl, rfl, rfl, rfl⟩ := e3
      exact ⟨h1, h2, _, ⟨_, ⟨r, ⟨h3, h4⟩, rfl⟩, rfl⟩, (hmap _ _ r).trans e1⟩
  · rintro ⟨r, a⟩ ⟨⟨h1, h2⟩, h3, -⟩ ⟨r', a'⟩ ⟨⟨h1', h2'⟩, h3', -⟩ e
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    obtain rfl : a = a' := e2
    refine Prod.ext ?_ rfl
    have hp := piece_dil (x := ⟨0, a.1.1, 0, 0⟩) (Real.exp_pos a.2.1) (h a.1 h1).isPiece
    refine bp_inj a.1.2 hp t (h2.trans_le h3) (h2.trans_le h3') (congrArg value ?_)
    exact (hmap _ _ r).trans (e1.trans (hmap _ _ r').symm)

/-- The length of an interval of a bank is Borel in all data. -/
theorem meas_len_Icc {A : Type} [MeasurableSpace A] {g : A → HField} (hg : Measurable g) {a b : A → ℝ} (ha : Measurable a) (hb : Measurable b) (t : Side) :
    Measurable fun q => bankLen γ (g q) t (Icc (a q) (b q)) := by
  have hm : Measurable fun x : ℝ => t.sign * x := measurable_const_mul _
  have h1 : Measurable fun p : ℝ × A => t.sign * p.1 := measurable_fst.const_mul _
  have hS : MeasurableSet {p : ℝ × A | (a p.2 ≤ t.sign * p.1 ∧ t.sign * p.1 ≤ b p.2) ∧ 0 < t.sign * p.1} :=
    ((measurableSet_le (ha.comp measurable_snd) h1).inter (measurableSet_le h1 (hb.comp measurable_snd))).inter (measurableSet_lt measurable_const h1)
  have h2 := meas_sec isOpen_compl_singleton ((S12N.meas_len γ).comp hg) (fun q => S12N.loc_len γ {0}ᶜ (g q)) hS
  have e : (fun q => bankLen γ (g q) t (Icc (a q) (b q))) = fun q => qLen γ (g q) ((fun x => t.sign * x) ⁻¹' (Icc (a q) (b q) ∩ Ioi 0)) := funext fun q => by
    rw [bankLen, Measure.restrict_apply measurableSet_Icc, Measure.map_apply hm (measurableSet_Icc.inter measurableSet_Ioi)]
  rw [e]; exact h2

/-- The clause for the Borel choice of one chart of each piece. -/
theorem bnk_code (c : GC) {κ : Measure ℂ} (hκ : S12N.Loc univ κ) {h : HField} {D : ℕ → Set GC} {q : ℕ → Code} {Φ : ℕ → HField}
    (hc : ∀ j, c ∈ D j → IsCode hWin (wl s c.1) (TopologicalSpace.denseSeq ℂ j) (q j))
    (hall : ∀ j, (∃ q, IsCode hWin (wl s c.1) (TopologicalSpace.denseSeq ℂ j) q) → c ∈ D j)
    (hΦ : ∀ j, c ∈ D j → Φ j = chg γ hWin (localCoord (q j).map) h) :
    Bnk γ κ h c.1 s t ↔ ∀ j, ∀ y : ℝ × ℝ × ℝ, c ∈ D j ∧ 0 < y.2.1 → y.2.1 ≤ y.2.2 →
      bankLen γ (chg γ hWin (mulChart ((Real.exp y.1 : ℝ) : ℂ)) (Φ j)) t (Icc y.2.1 y.2.2) =
        κ {w | c ∈ D j ∧ 0 < y.2.1 ∧ w ∈ bankImage ((q j).map ∘ dilation (Real.exp y.1)) t (Icc y.2.1 y.2.2)} := by
  let P : ℕ → Piece := fun j => (q j).piece hWin (wl s c.1) (TopologicalSpace.denseSeq ℂ j)
  have hP : ∀ j, (P j).F = (q j).map := fun _ => rfl
  have hset : ∀ j (y : ℝ × ℝ × ℝ), c ∈ D j → 0 < y.2.1 → {w | c ∈ D j ∧ 0 < y.2.1 ∧ w ∈ bankImage ((q j).map ∘ dilation (Real.exp y.1)) t (Icc y.2.1 y.2.2)} =
      bankImage ((q j).map ∘ dilation (Real.exp y.1)) t (Icc y.2.1 y.2.2) := fun j y h1 h2 => Set.ext fun w => ⟨fun h => h.2.2, fun h => ⟨h1, h2, h⟩⟩
  rw [bnk_iff c.2 hκ (L := {p | ∃ j, c ∈ D j ∧ p = P j})]
  · constructor
    · intro H j y hy hab
      have h1 := H _ ⟨j, hy.1, rfl⟩ y.1 y.2.1 y.2.2 hy.2 hab
      rw [hP] at h1
      rw [hset j y hy.1 hy.2, hΦ j hy.1]; exact h1
    · rintro H _ ⟨j, hj, rfl⟩ x a b ha hab
      have h1 := H j (x, a, b) ⟨hj, ha⟩ hab
      rw [hset j (x, a, b) hj ha, hΦ j hj] at h1
      rw [hP]; exact h1
  · rintro _ ⟨j, hj, rfl⟩
    exact (hc j hj).isPiece
  · intro p hp
    obtain ⟨j, -, hjU⟩ := piece_lead (V := hWin) (TopologicalSpace.denseRange_denseSeq ℂ) hp
    exact ⟨_, ⟨j, hall j (exists_code hp hjU (gap_ne _)), rfl⟩, piece_dom hp hjU⟩

def cc (z : GD) : GC := ⟨(wd z.1).c, z.2⟩
theorem meas_cc : Measurable cc := meas_c

theorem meas_dil' (γ : ℝ) {A : Type} [MeasurableSpace A] {g : A → HField} (hg : Measurable g) {x : A → ℝ} (hx : Measurable x) :
    Measurable fun q => chg γ hWin (mulChart ((Real.exp (x q) : ℝ) : ℂ)) (g q) := by
  have h := S05M5.measurable_mulDec (γ := γ) (n := 0) (Real.measurable_exp.comp hx) (fun _ => Real.exp_pos _)
    (hg.prodMk (measurable_const (a := (Fin.elim0 : Fin 0 → Curve))))
  exact h.fst

/-- **The clause for the banks is universally measurable.** -/
theorem um_bnk (γ : ℝ) {κ : GD → Measure ℂ} (hκ : Measurable κ) (hL : ∀ z, S12N.Loc univ (κ z)) (s t : Side) :
    UMeasurableSet {z : GD | Bnk γ (κ z) (wd z.1).h (wd z.1).c s t} := by
  choose D σ hD hσ hc hall using fun j : ℕ => exists_sel (S := GC) (V := hWin) (A := fun c => wl s c.1) (G := univ) (meas_wl s) MeasurableSet.univ
    (fun c _ => wl_good c.2 s) (TopologicalSpace.denseSeq ℂ j)
  choose Φ hΦ hΦe using fun j => exists_field γ (hD j) (hσ j) (hc j)
  have e : ∀ z : GD, Bnk γ (κ z) (wd z.1).h (wd z.1).c s t ↔ ∀ j, ∀ y : ℝ × ℝ × ℝ, cc z ∈ D j ∧ 0 < y.2.1 → y.2.1 ≤ y.2.2 →
      bankLen γ (chg γ hWin (mulChart ((Real.exp y.1 : ℝ) : ℂ)) (Φ j ((wd z.1).h, cc z))) t (Icc y.2.1 y.2.2) =
        κ z {w | cc z ∈ D j ∧ 0 < y.2.1 ∧ w ∈ bankImage ((σ j (cc z)).map ∘ dilation (Real.exp y.1)) t (Icc y.2.1 y.2.2)} := fun z =>
    bnk_code (cc z) (hL z) (fun j => hc j (cc z)) (fun j => hall j (cc z) (mem_univ _)) (fun j h => hΦe j _ _ h)
  have e' : {z : GD | Bnk γ (κ z) (wd z.1).h (wd z.1).c s t} = ⋂ j, {z : GD | ∀ y : ℝ × ℝ × ℝ, cc z ∈ D j ∧ 0 < y.2.1 → y.2.1 ≤ y.2.2 →
      bankLen γ (chg γ hWin (mulChart ((Real.exp y.1 : ℝ) : ℂ)) (Φ j ((wd z.1).h, cc z))) t (Icc y.2.1 y.2.2) =
        κ z {w | cc z ∈ D j ∧ 0 < y.2.1 ∧ w ∈ bankImage ((σ j (cc z)).map ∘ dilation (Real.exp y.1)) t (Icc y.2.1 y.2.2)}} := by
    ext z; rw [mem_iInter]; exact e z
  rw [e']
  refine UMeasurableSet.iInter fun j => ?_
  have m1 : Measurable fun q : GD × ℝ × ℝ × ℝ => cc q.1 := meas_cc.comp measurable_fst
  have m2 : Measurable fun q : GD × ℝ × ℝ × ℝ => chg γ hWin (mulChart ((Real.exp q.2.1 : ℝ) : ℂ)) (Φ j ((wd q.1.1).h, cc q.1)) := by
    have h1 : Measurable fun q : GD × ℝ × ℝ × ℝ => Φ j ((wd q.1.1).h, cc q.1) := (hΦ j).comp ((meas_h.comp measurable_fst).prodMk m1)
    exact meas_dil' γ (g := fun q : GD × ℝ × ℝ × ℝ => Φ j ((wd q.1.1).h, cc q.1)) h1 (x := fun q => q.2.1) measurable_snd.fst
  have m3 : Measurable fun q : ℂ × (GD × ℝ × ℝ × ℝ) => (q.1, (cc q.2.1, q.2.2)) := measurable_fst.prodMk ((m1.comp measurable_snd).prodMk measurable_snd.snd)
  have s1 : MeasurableSet {q : GD × ℝ × ℝ × ℝ | cc q.1 ∈ D j ∧ 0 < q.2.2.1} := (m1 (hD j)).inter (measurableSet_lt measurable_const measurable_snd.snd.fst)
  have s2 : MeasurableSet {q : GD × ℝ × ℝ × ℝ | q.2.2.1 ≤ q.2.2.2} := measurableSet_le measurable_snd.snd.fst measurable_snd.snd.snd
  have f1 : Measurable fun q : GD × ℝ × ℝ × ℝ => bankLen γ (chg γ hWin (mulChart ((Real.exp q.2.1 : ℝ) : ℂ)) (Φ j ((wd q.1.1).h, cc q.1))) t
      (Icc q.2.2.1 q.2.2.2) := meas_len_Icc m2 measurable_snd.snd.fst measurable_snd.snd.snd t
  have s3 : MeasurableSet {q : ℂ × (GD × ℝ × ℝ × ℝ) | cc q.2.1 ∈ D j ∧ 0 < q.2.2.2.1 ∧
      q.1 ∈ bankImage ((σ j (cc q.2.1)).map ∘ dilation (Real.exp q.2.2.1)) t (Icc q.2.2.2.1 q.2.2.2.2)} := m3 (meas_bank_set (hD j) (hσ j) (hc j) t)
  have hκ' : Measurable fun q : GD × ℝ × ℝ × ℝ => κ q.1 := hκ.comp measurable_fst
  have f2 := meas_sec isOpen_univ hκ' (fun q => hL q.1) s3
  exact um_all (s1.imp (s2.imp (measurableSet_eq_fun f1 f2)))

end MoT.S13R3
