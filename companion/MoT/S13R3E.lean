import IGBlueprint.Lib.N79_1FedConCrv
import IGBlueprint.Lib.N8_2ArcCloseSet
import MoT.S13R3D
import MoT.S12E1E
import MoT.S12E1F

/-!
# 12.E3, part E: the two chains of a configuration are functions of their codes

The bank `t` of every piece follows the dilations and is finite, continuous and strictly increasing (`ruled_piece`); by the
formula (eq:contact) the sums before a piece are finite. So `code_spec` applies to both chains (`sides_code`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S13R3

open MoT.S05M5 MoT.Anc MoT.S12E1
open MoT.S13C0 (single_eq weld_chain)

variable {γ : ℝ} {R : Measure ℂ → HField} {x : Weld} {s : Side} {p : Piece}

theorem total_bank (h : HField) (t : Side) : bankTotal γ h t = bankLen γ h t (Ioi 0) := by
  unfold bankTotal bankLen
  rw [Measure.restrict_apply MeasurableSet.univ, Measure.restrict_apply measurableSet_Ioi, univ_inter, inter_self]

/-- The mass of the open arc between two times is a difference of lengths. -/
theorem arc_lt {K : Measure Sph} {C : Curve} (h : Arc K C) {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b < c) (hc : c ≤ 1) :
    K (C.run '' Ioo a b) < K (C.run '' Ioo a c) := by
  have h1 := len_mono h ⟨ha.trans hab, hbc.le.trans hc⟩ ⟨ha.trans (hab.trans hbc.le), hc⟩ hbc
  rw [len_add h ha hab (hbc.le.trans hc), len_add h ha (hab.trans hbc.le) hc] at h1
  exact lt_of_add_lt_add_left h1

/-- **The rule of dilations for the banks of the pieces.** -/
theorem ruled_piece (hx : Weldable γ R x) (hp : PieceOf x s p) (t : Side) : Ruled γ t (chg γ hWin (localCoord p.F) x.h) := by
  have hA := arc_all hx (arcOf s t)
  obtain ⟨h0, h1, h2⟩ := mem_times (t := t) hp
  obtain ⟨-, -, -, hc, hm, hi, -⟩ := (hp.2 t).2
  have hu : ∀ r, 0 < r → p.u t r ∈ Ioo (p.a t) (p.b t) := fun r hr => hi ▸ mem_image_of_mem _ (show r ∈ Ioi (0 : ℝ) from hr)
  refine ⟨fun a ha r hr => ?_, fun a ha => ?_, fun a b ha hab => ?_, fun l hl hl' => ?_⟩
  · unfold upto
    rw [← field_dil ha hp, bank_part hx (piece_dil ha hp) t hr, bank_part hx hp t (mul_pos ha hr)]; rfl
  · rw [total_bank, total_bank, ← field_dil ha hp, bank_total hx (piece_dil ha hp) t, bank_total hx hp t]; rfl
  · unfold upto
    have hb := ha.trans_lt hab
    rw [bank_part hx hp t hb]
    rcases ha.eq_or_lt with rfl | ha
    · rw [Ioo_self, measure_empty]
      exact hA.pos _ _ h0 (hu b hb).1 ((hu b hb).2.le.trans h2)
    · rw [bank_part hx hp t ha]
      exact arc_lt hA h0 (hu a ha).1.le (hm ha hb hab) ((hu b hb).2.le.trans h2)
  · rw [total_bank, bank_total hx hp t] at hl'
    set K := N x (arcOf s t); set C := G x (arcOf s t)
    have ha1 : p.a t < 1 := h1.trans_le h2
    have hf : len K C (p.a t) ≠ ⊤ := (len_fin hA ha1).ne
    have hle : len K C (p.a t) + l < len K C (p.b t) := by
      rw [len_add hA h0 h1.le h2]; exact ENNReal.add_lt_add_left hf hl'
    have hbm : p.b t ∈ Icc (0 : ℝ) 1 := ⟨h0.trans h1.le, h2⟩
    have ham : p.a t ∈ Icc (0 : ℝ) 1 := ⟨h0, ha1.le⟩
    obtain ⟨v, hv, e⟩ := len_surj hA (hle.le.trans ((len_mono hA).monotoneOn hbm ⟨zero_le_one, le_rfl⟩ h2))
    have hv1 : p.a t < v := ((len_mono hA).lt_iff_lt ham hv).1 (by rw [e]; exact ENNReal.lt_add_right hf hl.ne')
    have hv2 : v < p.b t := ((len_mono hA).lt_iff_lt hv hbm).1 (by rw [e]; exact hle)
    obtain ⟨a, ha, rfl⟩ : v ∈ p.u t '' Ioi 0 := hi ▸ ⟨hv1, hv2⟩
    refine ⟨a, ha, ?_⟩
    unfold upto
    rw [bank_part hx hp t ha]
    rw [len_add hA h0 hv1.le hv.2] at e
    exact (ENNReal.add_right_inj hf).1 e

/-- **A list of the pieces satisfies the hypotheses of `code_spec`.** -/
theorem list_code (hx : Weldable γ R x) (t : Side) {d : CutData} (hd : d.Of γ half (walls (sideOf s)) x.raw) :
    plainBeads γ (code γ t (plainBeads γ d.out)) = plainBeads γ d.out := by
  have info : ∀ i : Occ d.out, d.idx i = 0 ∧ PieceOf x s (d.piece i) ∧ ob d.out i = chg γ hWin (localCoord (d.piece i).F) x.h := by
    intro i
    obtain ⟨l', h', c, h1, h2, h3⟩ := hd.1 _ _ _ (eq_some d.out i)
    obtain ⟨i0, e⟩ := single_eq h1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact ⟨i0, h2, h3⟩
  have ord : ∀ i j : Occ d.out, lab d.out i < lab d.out j ↔ (d.piece i).a s.opp < (d.piece j).a s.opp := by
    intro i j
    rw [hd.2.2.2 i j i.2 j.2, (info i).1, (info j).1, ← piece_order hx (info i).2.1 (info j).2.1 .left]
    simp
  have inj : InjOn (fun m => (d.piece m).U) {m | (d.out m).isSome} := fun m hm m' hm' h =>
    hd.2.1 m m' hm hm' ((info ⟨m, hm⟩).1.trans (info ⟨m', hm'⟩).1.symm) h
  refine code_spec (fun i => (info i).2.2 ▸ ruled_piece hx (info i).2.1 t) (fun i => ?_) fun i j hij => ?_
  · have h := contact_sum hx (J := {m | (d.out m).isSome}) (P := d.piece) (s := s) (fun m hm => (info ⟨m, hm⟩).2.1) (fun p' hp' => ?_) inj
      (contact_a (info i).2.1) t
    · have h1 : len (N x (arcOf s t)) (G x (arcOf s t)) ((d.piece i).a t) < ⊤ :=
        len_fin (arc_all hx _) ((mem_times (info i).2.1).2.1.trans_le (mem_times (info i).2.1).2.2)
      rw [h] at h1
      refine lt_of_eq_of_lt ?_ h1
      rw [pre_occ, ← tsum_subtype_eq_of_support_subset (s := {j : Occ d.out | (d.piece j).a s.opp < (d.piece i).a s.opp}) fun j hj => ?_]
      · refine tsum_congr fun j => ?_
        rw [ite_eq_left ((ord j.1 i).2 j.2), total_bank, (info j.1).2.2, bank_total hx (info j.1).2.1 t]
      · by_contra h2
        exact hj (ite_eq_right fun h3 => h2 ((ord j i).1 h3))
    · obtain ⟨m, hm, -, e⟩ := hd.2.2.1 0 0 x.h (fun _ => x.c) rfl p' hp'
      exact ⟨m, hm, e⟩
  · have h1 := (ord i j).not.1 (by rw [hij]; exact lt_irrefl _)
    have h2 := (ord j i).not.1 (by rw [hij]; exact lt_irrefl _)
    have h3 := le_antisymm (not_lt.1 h2) (not_lt.1 h1)
    have hi := mem_times (t := s.opp) (info i).2.1
    have hj := mem_times (t := s.opp) (info j).2.1
    obtain ⟨v, hv1, hv2⟩ := exists_between (lt_min hi.2.1 (h3 ▸ hj.2.1))
    refine Subtype.ext (inj i.2 j.2 (piece_overlap hx (info i).2.1 (info j).2.1 ⟨hv1, hv2.trans_le (min_le_left _ _)⟩
      ⟨h3 ▸ hv1, hv2.trans_le (min_le_right _ _)⟩))

/-- **The two chains of a configuration are functions of their codes.** -/
theorem sides_code (hx : Weldable γ R x) (t : Side) : plainBeads γ (code γ t (x.sides γ).1) = (x.sides γ).1 ∧
    plainBeads γ (code γ t (x.sides γ).2) = (x.sides γ).2 := by
  obtain ⟨⟨d, hd⟩, h, -⟩ := weld_chain hx
  rw [h d hd]
  exact ⟨list_code hx t (hd .left), list_code hx t (hd .right)⟩

end MoT.S13R3
