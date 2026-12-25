import MoT.S15A52B
import MoT.S15A51C
import MoT.S15A4Def

/-!
# 15.A52, part F: the banks near the root can be read in the model

`Sk15.n15_A42` needs that the lengths on both banks of the small pieces exist as limits (`S15A4.BanksRead`; see `S15A4`). For the wedge of weight
`k + 2` with an independent arm this is the clause `diffuse` of 13.3. The last-zero chart of this wedge is `G` on the unit half-disk
(`S11ZA2.ae_couple`), and `BanksRead` sees only this.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S15A52

open MoT.Anc MoT.Sk15 MoT.S11ZA2 MoT.S04L4
open MoT.S15A51 (arm flow prob_arm one_law ae_arm measurable_one)

variable {γ w : ℝ}

/-! ## The last-zero chart represents the wedge of weight `k + 2` -/

theorem single_beads {h h' : HField} (e : Bead.of γ h = Bead.of γ h') : plainBeads γ (RawChain.single h) = plainBeads γ (RawChain.single h') := by
  have : (RawChain.single h).map (Bead.of γ) = (RawChain.single h').map (Bead.of γ) := by
    funext i
    by_cases hi : i = 0 <;> simp [RawChain.map, RawChain.single, hi, e]
  exact congrArg Chain.mk this

theorem wt_Q (hγ : γ ∈ Ioo 0 2) : wt γ (Q γ) = γ ^ 2 + 2 := by
  have := hγ.1.ne'
  unfold wt Q QuantumZipper.Qc; field_simp; ring

theorem Q_pos (hγ : γ ∈ Ioo 0 2) : 0 < Q γ := by
  have := hγ.1
  unfold Q QuantumZipper.Qc; positivity

/-- The law of the last-zero chart. -/
abbrev Lz (γ : ℝ) : Measure HField := Smp.map (lzF γ (Q γ))

instance : IsProbabilityMeasure (Lz γ) := (Measure.isProbabilityMeasure_map_iff (measurable_lzF γ _).aemeasurable).2 inferInstance

theorem lz_represents (hγ : γ ∈ Ioo 0 2) : Represents γ (γ ^ 2 + 2) ((Lz γ).map RawChain.single) := by
  have hQ := Q_pos hγ
  have hS := RawChain.measurable_single (X := HField)
  have hP := measurable_plainBeads γ
  refine ⟨hP.aemeasurable, ?_⟩
  have hW : γ ^ 2 / 2 ≤ γ ^ 2 + 2 := by nlinarith [sq_nonneg γ]
  rw [(MoT.Sk13.text_13_1 hγ).1 _ hW]
  unfold wedge rawWedge
  rw [ite_eq_left hW, ← wt_Q hγ, thick_eq hγ, ← (mp_back hQ).map_eq, show muZ (Q γ) = _ from (mp_lz (Q γ)).map_eq.symm]
  have m1 := (mp_lz (Q γ)).measurable
  have m2 := (mp_back hQ).measurable
  have m3 := S04L4.measurable_fieldOf (U := hWin) γ
  rw [Measure.map_map m2 m1, Measure.map_map m3 (m2.comp m1), Measure.map_map hS (m3.comp (m2.comp m1)),
    Measure.map_map hP (hS.comp (m3.comp (m2.comp m1))), Measure.map_map hS (measurable_lzF γ _), Measure.map_map hP (hS.comp (measurable_lzF γ _))]
  refine Measure.map_congr ?_
  filter_upwards [(mp_lz (Q γ)).quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst.ae (ae_tme_Z 2 (Q γ)))] with p hp
  refine single_beads ?_
  show Bead.of γ (lzF γ (Q γ) p) = Bead.of γ (fieldOf γ (back (two (hz 2 (Q γ) p.1), p.2)))
  rw [fieldOf_back hp, S04L4.bead_chart]
  rfl

/-! ## The approximants converge on every piece of the wedge -/

/-- On every piece on the left of `c`, in every chart, the length of `h` exists as a limit on both banks. -/
def AllRead (γ : ℝ) (h : HField) (c : Curve) : Prop :=
  ∀ p, IsPiece half (lw c) p → ∃ ν, QuantumZipper.IsVagueLimitOnR {0}ᶜ (lenSeq γ (chg γ hWin (localCoord p.F) h)) ν

/-- One piece of a list may be put in another chart. -/
theorem of_swap {c : Curve} {h : HField} (hg : S13C0.GoodWalls (lw c)) {d : CutData} (hd : d.Of γ half (walls 0) (one h c)) {p : Piece}
    (hp : IsPiece half (lw c) p) : ∃ (d' : CutData) (m : ℕ) (l : ℝ), d'.Of γ half (walls 0) (one h c) ∧
      d'.out m = some (l, chg γ hWin (localCoord p.F) h) := by
  obtain ⟨h1, h2, h3, h4⟩ := hd
  obtain ⟨m, hm, hi, hU⟩ := h3 0 0 h (fun _ => c) rfl p hp
  let P : ℕ → Piece := Function.update d.piece m p
  let O : RawChain HField := Function.update d.out m (some (lab d.out m, chg γ hWin (localCoord p.F) h))
  have hPU : ∀ n, (P n).U = (d.piece n).U := fun n => by
    by_cases e : n = m
    · subst e; simp only [P, Function.update_self]; exact hU.symm
    · simp only [P, Function.update_of_ne e]
  have hOs : ∀ n, (O n).isSome ↔ (d.out n).isSome := fun n => by
    by_cases e : n = m
    · subst e; simp only [O, Function.update_self, Option.isSome_some, hm]
    · simp only [O, Function.update_of_ne e]
  have hOl : ∀ n, lab O n = lab d.out n := fun n => by
    by_cases e : n = m
    · subst e; simp [O, lab, Function.update_self]
    · simp only [O, lab, Function.update_of_ne e]
  have hPa : ∀ n, (P n).a = (d.piece n).a := fun n => by
    by_cases e : n = m
    · subst e
      simp only [P, Function.update_self]
      obtain ⟨⟨l', g⟩, hg'⟩ := Option.isSome_iff_exists.1 hm
      obtain ⟨l, k, e, he, hq, -⟩ := h1 _ _ _ hg'
      obtain ⟨-, e'⟩ := S13C0.single_eq he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
      obtain ⟨α, -, -, -, -, h5, -⟩ := S13C0.determined hg hp hq hU.symm S13C1.pole_notMem_half
      exact h5
    · simp only [P, Function.update_of_ne e]
  refine ⟨⟨d.idx, P, O⟩, m, lab d.out m, ⟨fun n l' g hn => ?_, fun n n' hn hn' e e' => ?_, fun i l k e he q hq => ?_, fun n n' hn hn' => ?_⟩, ?_⟩
  · by_cases e : n = m
    · subst e
      simp only [O, Function.update_self, Option.some.injEq, Prod.mk.injEq] at hn
      refine ⟨0, h, fun _ => c, by show one h c (d.idx n) = _; rw [hi]; rfl, ?_, ?_⟩
      · simp only [P, Function.update_self]; exact hp
      · simp only [P, Function.update_self]; exact hn.2.symm
    · simp only [O, Function.update_of_ne e] at hn
      simp only [P, Function.update_of_ne e]
      exact h1 n l' g hn
  · exact h2 n n' ((hOs n).1 hn) ((hOs n').1 hn') e (by rw [← hPU n, ← hPU n']; exact e')
  · obtain ⟨n, a, b, e'⟩ := h3 i l k e he q hq
    exact ⟨n, (hOs n).2 a, b, (hPU n).trans e'⟩
  · show lab O n < lab O n' ↔ _ ∨ (_ ∧ (P n).a .left < (P n').a .left)
    rw [hOl, hOl, hPa, hPa]
    exact h4 n n' ((hOs n).1 hn) ((hOs n').1 hn')
  · simp only [O, Function.update_self]

theorem exists_lim {h : HField} {s : Side} (H : diffuseSupport (Ioi 0) (bankLen γ h s)) :
    ∃ ν, QuantumZipper.IsVagueLimitOnR {0}ᶜ (lenSeq γ h) ν := by
  by_contra hc
  have h0 : qLen γ h = 0 := by unfold qLen qLenOn; rw [dite_eq_right hc]
  have := H.2 (Ioi 0) Subset.rfl isOpen_Ioi ⟨1, mem_Ioi.2 one_pos⟩
  unfold bankLen at this
  rw [h0] at this
  simp at this

/-- **13.3 for the last-zero chart.** -/
theorem ae_allRead (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) : ∀ᵐ q ∂(Lz γ).prod (arm γ w), AllRead γ q.1 q.2 := by
  have := prob_arm hγ w
  have hr : Represents γ (w + (γ ^ 2 + 2 - w)) ((Lz γ).map RawChain.single) := by
    rw [show w + (γ ^ 2 + 2 - w) = γ ^ 2 + 2 by ring]; exact lz_represents hγ
  have h1 := (MoT.Sk13.text_13_3 hγ hw (b := γ ^ 2 + 2 - w) (by nlinarith [sq_nonneg γ]) hr).2.1
  have e : cutAux γ w (γ ^ 2 + 2 - w) ((Lz γ).map RawChain.single) = ((Lz γ).prod (arm γ w)).map fun q => S15A51.one q.1 q.2 := by
    unfold cutAux
    rw [show γ ^ 2 + 2 - w - 2 = γ ^ 2 - w by ring, one_law]
  unfold CutMatches at h1
  rw [e] at h1
  filter_upwards [ae_of_ae_map measurable_one.aemeasurable h1, Measure.quasiMeasurePreserving_snd.ae (ae_arm hγ hw hw')] with q hq hc p hp
  obtain ⟨⟨d, hd⟩, hM⟩ := hq
  have hg : S13C0.GoodWalls (lw q.2) := S13C0.goodWalls_chord (c := fun _ => q.2) hc.1.simple hc.1.order _
  obtain ⟨d', m, l, hd', hm⟩ := of_swap hg (hd .left) hp
  have h2 := hM (fun s => match s with | .left => d' | .right => d .right) (fun s => by cases s; exacts [hd', hd .right])
  exact exists_lim (h2.diffuse .left m l _ hm .left)

/-! ## The model -/

theorem banks_congr {h h' : HField} {c : Curve} (e : near 1 h = near 1 h') (H : AllRead γ h c) {r : ℝ} (hr : r ≤ 1) : S15A4.BanksRead γ r h' c := by
  intro p hp hU
  obtain ⟨h1, h2⟩ := piece_conf hp
  have hc : Conf (localCoord p.F) hWin (ballWin hWin 1) := ⟨h1.diff, h1.inj, fun z hz => mem_ballH.2 ⟨?_, h1.maps hz⟩⟩
  · have e1 := S03S2.chg_rest γ hc (S11ZG.ballWin_le hWin 1) h
    have e2 := S03S2.chg_rest γ hc (S11ZG.ballWin_le hWin 1) h'
    have e3 : restrictField (ballWin hWin 1) h = restrictField (ballWin hWin 1) h' := e
    rw [← e2, ← e3, e1]
    exact H p hp
  · obtain ⟨y, hy, ey⟩ := hU (h2 z hz)
    rw [← OnePoint.coe_injective ey]
    exact (mem_ball_zero_iff.1 hy).trans_le hr

/-- **In the model the banks near the root can be read, on every radius up to `1`.** -/
theorem banks_model (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) :
    ∀ᵐ q ∂(modelH 0).prod (arm γ w), ∀ r ≤ 1, S15A4.BanksRead γ r q.1 q.2 := by
  have := prob_arm hγ w
  have mL := measurable_lzF γ (Q γ)
  have h1 : ∀ᵐ q ∂Smp.prod (arm γ w), AllRead γ (lzF γ (Q γ) q.1) q.2 := by
    have h := ae_allRead hγ hw hw'
    have e : (Lz γ).prod (arm γ w) = (Smp.prod (arm γ w)).map (Prod.map (lzF γ (Q γ)) id) := by
      have := Measure.map_prod_map Smp (arm γ w) mL measurable_id
      rwa [Measure.map_id] at this
    rw [e] at h
    exact ae_of_ae_map (mL.prodMap measurable_id).aemeasurable h
  obtain ⟨hm, hl⟩ := modF_law 0
  have h2 : ∀ᵐ q ∂Smp.prod (arm γ w), ∀ r ≤ 1, S15A4.BanksRead γ r (hm.mk _ q.1) q.2 := by
    filter_upwards [h1, Measure.quasiMeasurePreserving_fst.ae (ae_couple hγ (Q_pos hγ)), Measure.quasiMeasurePreserving_fst.ae hm.ae_eq_mk]
      with q a b c r hr
    rw [← c]
    refine banks_congr ?_ a hr
    have := b.2.2
    rw [sub_zero] at this
    exact this.symm
  have e : (modelH 0).prod (arm γ w) = (Smp.prod (arm γ w)).map (Prod.map (hm.mk _) id) := by
    have := Measure.map_prod_map Smp (arm γ w) hm.measurable_mk measurable_id
    rw [Measure.map_id, ← Measure.map_congr hm.ae_eq_mk, hl] at this
    exact this
  rw [e]
  exact S03F2.ae_law (hm.measurable_mk.prodMap measurable_id) h2

end MoT.S15A52
