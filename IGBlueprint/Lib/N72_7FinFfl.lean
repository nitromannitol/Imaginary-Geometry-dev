import IGBlueprint.Lib.N72_7FinFflMea
import IGBlueprint.Lib.N72_7FinFflCrv
import IGBlueprint.Lib.N72_7FinFflFld
import IGBlueprint.Lib.N72_7FinFflWrd
import IGBlueprint.Lib.N42_1FinInit
import IGBlueprint.Lib.N7_4FinY2

/-!
# Node 72.7: an active stage keeps the link

`flowStep : FlowStep`. The two turned words are linked (`Trd`, `trd_of`). At the matched times `T`, `T'` the charts, the pieces, the transported words and the
fields are linked with the new numbers `e'`, `κ'` (`Nxt`): `nxt_pos` for `0 < T`, `nxt_zero` for `T = 0`. Both numbers are read by `Fq`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Fot.Tu

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin

namespace Ffl

variable {k θ φ m e κ e' κ' : ℝ} {v v' w w' : Word} {a a' : Stage} {T T' : ℝ≥0}

/-- Two linked words, at the angle `φ`. -/
structure Trd (k θ φ : ℝ) (v v' : Word) (e κ : ℝ) : Prop where
  ord : v.ordered
  ord' : v'.ordered
  sites : ∀ (s : Side) (x : ℝ), 0 ≤ s.sign * x → 0 < e + κ * x → (x ∈ v'.sites s ↔ mr e κ x ∈ v.sites s)
  none : ∀ y ∈ v.sites .right, y < e
  none' : ∀ x ∈ v'.sites .left, 0 ≤ e + κ * x
  word : ∃ E : Set ℝ, E.Finite ∧ ∀ x ∉ E, v'.heights k x = v.heights k (mr e κ x) + if e + κ * x < 0 then 2 * π * chi k else 0
  far : ∃ E : Set ℝ, E.Finite ∧ ∀ y ∉ E, e < y → v.heights k y = lam k * (k - 3) - (θ - φ) * chi k

/-- The link after the pieces up to `T`, `T'`. -/
structure Nxt (k θ φ : ℝ) (v v' : Word) (a a' : Stage) (e κ : ℝ) (T T' : ℝ≥0) (e' κ' : ℝ) : Prop where
  pe : 0 < e'
  pk : 0 < κ'
  maps : MapsTo (a'.zipChart T') (closure half) (closure half)
  ch : ∀ z ∈ closure half, mv e κ (a'.zipChart T' z) = a.zipChart T (mv e' κ' z)
  seg : (a'.segment T').map (mv e κ) = a.segment T
  trd : Trd k θ φ (a.reword v T) (a'.reword v' T') e' κ'
  field : ∀ g : HField, a'.active k (tf e κ k g) T' = tf e' κ' k (a.active k g T)

theorem turn_sites {δ : ℝ} {s : Side} {x : ℝ} : x ∈ (turnW k w δ).sites s ↔ x = 0 ∨ x ∈ w.sites s := by
  cases s
  · show (∃ b, (x, b) ∈ (0, -(δ * chi k / lam k)) :: w.left) ↔ x = 0 ∨ ∃ b, (x, b) ∈ w.left
    simp only [List.mem_cons, Prod.mk.injEq]
    constructor
    · rintro ⟨b, ⟨h, -⟩ | h⟩
      exacts [Or.inl h, Or.inr ⟨b, h⟩]
    · rintro (h | ⟨b, h⟩)
      exacts [⟨_, Or.inl ⟨h, rfl⟩⟩, ⟨b, Or.inr h⟩]
  · show (∃ b, (x, b) ∈ (0, δ * chi k / lam k) :: w.right) ↔ x = 0 ∨ ∃ b, (x, b) ∈ w.right
    simp only [List.mem_cons, Prod.mk.injEq]
    constructor
    · rintro ⟨b, ⟨h, -⟩ | h⟩
      exacts [Or.inl h, Or.inr ⟨b, h⟩]
    · rintro (h | ⟨b, h⟩)
      exacts [⟨_, Or.inl ⟨h, rfl⟩⟩, ⟨b, Or.inr h⟩]

/-- **The turned words of linked states are linked.** -/
theorem trd_of (hk : 0 < k) {c c' : SwitchState} (h : Lnk k θ m c c' e κ) (hw : c.w.ordered) (hw' : c'.w.ordered) (φ : ℝ) :
    Trd k θ φ (c.turn k φ) (c'.turn k φ) e κ := by
  have he := h.pe
  have hκ := h.pk
  rw [turn_eq, turn_eq, h.last]
  refine ⟨turnW_ordered hw _, turnW_ordered hw' _, fun s x hx hR => ?_, fun y hy => ?_, fun x hx => ?_, ?_, ?_⟩
  · rw [turn_sites, turn_sites]
    by_cases h0 : x = 0
    · subst h0; simp [mr]
    · have h1 : x ∈ s.ray := show 0 < s.sign * x from lt_of_le_of_ne hx (mul_ne_zero (N7_3Fin.sign_ne s) h0).symm
      rw [h.sites s x h1 hR]
      simp [h0, mr_ne he hκ hR.ne' h0]
  · rcases turn_sites.1 hy with h1 | h1
    · rw [h1]; exact he
    · exact h.none y h1
  · rcases turn_sites.1 hx with h1 | h1
    · rw [h1, mul_zero, add_zero]; exact he.le
    · exact h.none' x h1
  · obtain ⟨E, hE, h1⟩ := h.word
    refine ⟨E ∪ {0} ∪ {-(e / κ)}, (hE.union (finite_singleton _)).union (finite_singleton _), fun x hx => ?_⟩
    simp only [mem_union, mem_singleton_iff, not_or] at hx
    have hR : e + κ * x ≠ 0 := fun h2 => hx.2 (by field_simp; linear_combination h2)
    rw [turnW_heights hk _ _ hx.1.2, turnW_heights hk _ _ (mr_ne he hκ hR hx.1.2), h1 x hx.1.1]
    ring
  · obtain ⟨E, hE, h1⟩ := h.far
    refine ⟨E, hE, fun y hy hey => ?_⟩
    rw [turnW_heights hk _ _ (he.trans hey).ne', h1 y hy hey]
    ring

/-- **The piece is not trivial.** -/
theorem nxt_pos (hv : StrandOK k v a) (hv' : StrandOK k v' a') (ht : Trd k θ φ v v' e κ) (he : 0 < e) (hκ : 0 < κ) (hT : 0 < T) (hT' : 0 < T')
    (hl : (T : ℝ≥0∞) ≤ a.life) (hl' : (T' : ℝ≥0∞) ≤ a'.life) (hM : Mat e κ a a' T T') (hoff : ∀ t ≤ T, ∀ y : ℝ, e ≤ y → a.η t ≠ (y : ℂ)) :
    ∃ e' κ' : ℝ, Fq ((e, κ), cutStage a T) = (e', κ') ∧ Nxt k θ φ v v' a a' e κ T T' e' κ' := by
  have o := one_of hv.reg hT hl
  have o' := one_of hv'.reg hT' hl'
  obtain ⟨κ', h⟩ := Two.tre ⟨o, o', he, hκ, hM, hoff⟩
  have h1 := o.ord ht.ord
  have h1' := o'.ord ht.ord'
  refine ⟨_, κ', h.Fq_eq hv.reg.fr.1 hl, h.pe', h.pk', o'.sem.maps, h.ch, seg_eq he hκ hv.reg.cont hv'.reg.cont hT hM, ?_, h.field hv.reg hv'.reg hl hl'⟩
  rw [o.word] at h1 ⊢
  rw [o'.word] at h1' ⊢
  exact ⟨h1, h1', fun s x _ hR => h.sites ht.ord ht.ord' ht.sites ht.none ht.none' s hR, fun y hy => h.none ht.none hy, fun x hx => h.none' ht.ord' ht.none' hx,
    h.word ht.ord ht.ord' _ ht.word, h.far _ ht.far⟩

theorem active_zero (h : Reg v a) (g : HField) : a.active k g 0 = g := by
  have hW : Continuous a.toDrive.realDriver := h.fr.1.comp continuous_real_toNNReal
  have h0 : a.toDrive.realDriver 0 = 0 := by
    show a.W (Real.toNNReal 0) = 0
    rw [Real.toNNReal_zero, h.zero]
  rw [N40_1Fin.active_eq]
  refine (N42_1Fin.pullAdd_congr (fun z hz => ?_) (fun z hz => ?_) g).trans (pullAdd_zero g)
  · show a.unzip 0 z = z + ((0 : ℝ) : ℂ)
    rw [Complex.ofReal_zero, add_zero]
    exact InteractingSLE.fwdMapInv_zero_time hW h0 hz
  · show chi k * (QuantumZipper.logDerivFwd a.toDrive.realDriver ((0 : ℝ≥0) : ℝ) _).im = 0
    simp [QuantumZipper.logDerivFwd]

/-- **The trivial piece.** -/
theorem nxt_zero (hv : StrandOK k v a) (hv' : StrandOK k v' a') (ht : Trd k θ φ v v' e κ) (he : 0 < e) (hκ : 0 < κ) :
    Fq ((e, κ), cutStage a (0 : ℝ≥0)) = (e, κ) ∧ Nxt k θ φ v v' a a' e κ 0 0 e κ := by
  have h1 : ∀ z ∈ closure half, a.zipChart 0 z = z := fun z hz => zipChart_zero hv.reg hz
  have h1' : ∀ z ∈ closure half, a'.zipChart 0 z = z := fun z hz => zipChart_zero hv'.reg hz
  refine ⟨?_, he, hκ, fun z hz => by rw [h1' z hz]; exact hz, fun z hz => by rw [h1' z hz, h1 _ ((mv_sem he.ne' hκ).maps hz)], ?_, ?_, fun g => ?_⟩
  · unfold Fq
    exact ite_eq_left (cutStage_life (by simp))
  · rw [StrongMarkov.segment_zero hv.reg.gen, StrongMarkov.segment_zero hv'.reg.gen]
    show (Curve.const (pt 0)).map (mv e κ) = Curve.const (pt 0)
    rw [N7_4Fin.const_map, mv_zero he.ne']
  · rw [reword_zero hv.reg hv.pos, reword_zero hv'.reg hv'.pos]; exact ht
  · rw [active_zero hv.reg, active_zero hv'.reg]

end Ffl

open Ffl in
/-- **An active stage keeps the link.** -/
theorem flowStep : FlowStep := by
  intro k hk
  refine ⟨Fq, measurable_Fq, ?_⟩
  intro θ m b b' U V c c' e κ i i' T T' hm hS hS' hl hi hi' hθ hr hr' hv hv' hT hT' hM hoff
  obtain ⟨hf, -⟩ := hS.live hl.live
  obtain ⟨hf', -⟩ := hS'.live hl.live'
  have he := hl.pe
  have hκ := hl.pk
  have hTl : (T : ℝ≥0∞) ≤ (c.state.strand k i.θ).life := hT ▸ min_le_right _ _
  have hTl' : (T' : ℝ≥0∞) ≤ (c'.state.strand k i.θ).life := by
    rw [← hθ, ← hT']; exact min_le_right _ _
  have ht := trd_of hk.1 hl hf.ord hf'.ord i.θ
  obtain ⟨e', κ', hF, hN⟩ : ∃ e' κ' : ℝ, Fq ((e, κ), cutStage (c.state.strand k i.θ) T) = (e', κ') ∧
      Nxt k θ i.θ (c.state.turn k i.θ) (c'.state.turn k i.θ) (c.state.strand k i.θ) (c'.state.strand k i.θ) e κ T T' e' κ' := by
    obtain ⟨σ, h1, h2, h3, h4, h5⟩ := id hM
    rcases eq_or_lt_of_le (a := (0 : ℝ≥0)) (b := T') bot_le with h0 | h0
    · have h6 : T = 0 := by rw [← h4, ← h0, h3]
      subst h6; subst h0
      exact ⟨e, κ, nxt_zero hv hv' ht he hκ⟩
    · have h6 : 0 < T := by
        have := h2 ⟨le_rfl, bot_le⟩ ⟨bot_le, le_rfl⟩ h0
        rwa [h3, h4] at this
      exact nxt_pos hv hv' ht he hκ h6 h0 hTl hTl' hM hoff
  have hfin : ftime c k i < ⊤ := hT ▸ ENNReal.coe_lt_top
  have hfin' : ftime c' k i' < ⊤ := hT' ▸ ENNReal.coe_lt_top
  show Lnk k θ m _ _ (Fq ((e, κ), cutStage (c.state.strand k i.θ) T)).1 (Fq ((e, κ), cutStage (c.state.strand k i.θ) T)).2
  rw [hF, flow_fin hfin, flow_fin hfin', hT, hT', hθ, ENNReal.toNNReal_coe, ENNReal.toNNReal_coe]
  refine ⟨hN.pe, hN.pk, rfl, rfl, rfl, fun z hz => ?_, ?_, fun s x hx hR => hN.trd.sites s x (le_of_lt hx) hR, hN.trd.none, hN.trd.none',
    zero_eq hk.1 hN.pe hN.pk hN.trd.ord hN.trd.ord' _ hN.trd.word, hN.trd.word, hN.trd.far, ?_⟩
  · show targetMap m (c'.state.chart ((c'.state.strand k i.θ).zipChart T' z)) = c.state.chart ((c.state.strand k i.θ).zipChart T (mv e' κ' z))
    rw [hl.chart _ (hN.maps hz), hN.ch z hz]
  · exact past_eq hm he hκ hf.geo.cont hf'.geo hl.chart hl.past hv'.reg hTl' hN.seg
  · show (c'.state.strand k i.θ).active k c'.state.h T' = tf e' κ' k ((c.state.strand k i.θ).active k c.state.h T)
    rw [hl.field]; exact hN.field _

end IGBlueprint.Lib.N72_7Fin.Fot.Tu
