import IGBlueprint.Lib.N78_MwaLns
import IGBlueprint.Lib.N78_MwaGlu
import IGBlueprint.Lib.N78_MwaWlk
import IGBlueprint.Lib.N78_MokGlu

/-!
# Node 78.1, `GlueStep`: the glued path

`exists_path`: good pieces in the complete chambers and a good rest are the parts of one injective path, which goes through all contacts of the two
walls. The time is that of the lower wall, up to the last contact `σ`; the rest takes the time from `σ` to `σ + 1`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Classical

namespace IGBlueprint.Lib.N78_Mwa
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib
open IGBlueprint.Lib.N78_Mok
open IGBlueprint.Lib.N79_1Rul IGBlueprint.Lib.N79_1RulHld IGBlueprint.Lib.N79_1RulPas
open IGBlueprint.Lib.N79_1RulMov (i0 i1)
open IGBlueprint.Lib.N60_4Fin (run_cont)
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (Below Gap)

attribute [-instance] IGBlueprint.curveTopology

variable {I : AnnularCut} {A : Curve} {s : Bool} {f g : ℝ → ℂ} {e e' s₀ s₀' H Y Y' ρ σ : ℝ}

/-- The ends of a complete chamber on the lower wall. -/
structure Span (F K : ℝ → ℂ) (σ : ℝ) (D : Chamber) (a b : ℝ) : Prop where
  pos : 0 ≤ a
  lt : a < b
  le : b ≤ σ
  fst : F a ∈ range K
  snd : F b ∈ range K
  enter : D.enter = pt (F a)
  leave : D.leave = pt (F b)

/-- The times of the contacts, and the end. -/
def times (F K : ℝ → ℂ) (σ : ℝ) : Set ℝ := {t ∈ Icc 0 σ | F t ∈ range K} ∪ {σ + 1}

theorem image_closure {W : Set ℂ} (h : Bornology.IsBounded W) : closure (pt '' W) ⊆ pt '' closure W :=
  closure_minimal (image_mono subset_closure) (h.isCompact_closure.image OnePoint.continuous_coe).isClosed

theorem room_bounded {F K : ℝ → ℂ} {M a b : ℝ} {W : Set ℂ} (T : Two F K M ρ σ) (h : Room F K a b W) : Bornology.IsBounded W := by
  obtain ⟨u, u', L, rfl⟩ := lens T h
  exact InteractingSLE.WangWu.isBounded_jordanIn L.jordan

/-- The rooms of two pairs of ends are the same or disjoint. -/
theorem room_disjoint {F K : ℝ → ℂ} {M a b a' b' : ℝ} {W W' : Set ℂ} (T : Two F K M ρ σ) (h : Room F K a b W) (h' : Room F K a' b' W')
    (hne : a ≠ a') : Disjoint W W' := by
  have R := T.room_facts h
  have R' := T.room_facts h'
  have c : ∀ {x y : ℝ} {V : Set ℂ}, Room F K x y V → F x ∈ closure V := fun {x y V} hV => by
    obtain ⟨u, u', L, rfl⟩ := lens T hV
    exact L.rim_closure (Or.inl ⟨x, ⟨le_rfl, L.lt.le⟩, rfl⟩)
  by_contra hn
  have hn := Set.not_disjoint_iff_nonempty_inter.1 hn
  have h1 := R'.max W R.pre R.sub hn
  have h2 := R.max W' R'.pre R'.sub (by rwa [inter_comm])
  have h3 := (R'.contact a (closure_mono h1 (c h)) R.fst).resolve_left hne
  have h4 := (R.contact a' (closure_mono h2 (c h')) R'.fst).resolve_left hne.symm
  linarith [R.lt, R'.lt]

/-- **The glued path.** -/
theorem exists_path (S : N79_1RulPas.Stage I A s f g e e' s₀ s₀' H Y Y' ρ σ) {D₀ : Chamber} (hD₀ : D₀ ∈ I.disks A s)
    (hE : (closure D₀.U ∩ I.oneEdge).Nonempty) (c : full I A s → Curve) (hc : ∀ D, GoodPiece I s D.1 (c D)) (r : Curve) (hr : GoodRest I A s D₀ r) :
    ∃ β : ℝ → Sph, ContinuousOn β (Icc 0 (σ + 1)) ∧ InjOn β (Icc 0 (σ + 1)) ∧
      (∀ t ∈ Icc 0 σ, dev f s₀ H t ∈ range (dev g s₀' H) → β t = pt (dev f s₀ H t)) ∧
      (∀ D : full I A s, ∃ a b, Span (dev f s₀ H) (dev g s₀' H) σ D.1 a b ∧ ∀ t ∈ Icc a b, β t = (c D).run ((t - a) / (b - a))) ∧
      (∀ t ∈ Icc σ (σ + 1), β t = r.run (t - σ)) ∧
      ∀ t ∈ Icc 0 σ, dev f s₀ H t ∈ range (dev g s₀' H) ∨
        ∃ (D : full I A s) (a b : ℝ), Span (dev f s₀ H) (dev g s₀' H) σ D.1 a b ∧ t ∈ Ioo a b ∧ ∀ t ∈ Icc a b, β t = (c D).run ((t - a) / (b - a)) := by
  obtain ⟨U, hU, hUG, hUre, hent, hUb, honly, hUdis⟩ := last_region S hD₀ hE
  have T := S.two
  set F := dev f s₀ H
  set K := dev g s₀' H
  have hσ := T.pos
  set k := times F K σ with hk
  have mem_c : ∀ {t}, t ∈ k → t ≤ σ → 0 ≤ t ∧ F t ∈ range K := fun {t} ht h => by
    rcases ht with ⟨h1, h2⟩ | h1
    · exact ⟨h1.1, h2⟩
    · have : t = σ + 1 := h1
      linarith
  have mem_e : ∀ {t}, t ∈ k → σ < t → t = σ + 1 := fun {t} ht h => by
    rcases ht with ⟨h1, h2⟩ | h1
    · linarith [h1.2]
    · exact h1
  have in_k : ∀ {t}, 0 ≤ t → F t ∈ range K → t ∈ k := fun {t} h0 h => Or.inl ⟨⟨h0, T.last t h⟩, h⟩
  have top_k : σ + 1 ∈ k := Or.inr rfl
  let P : ℝ → Sph := fun t => if t ≤ σ then pt (F t) else r.finish
  let q : ℝ → ℝ → ℝ → Sph := fun a b =>
    if h : ∃ D : full I A s, D.1.enter = pt (F a) ∧ D.1.leave = pt (F b) then (c h.choose).run else r.run
  have Pc : ∀ {t}, t ≤ σ → P t = pt (F t) := fun {t} h => ite_eq_left h
  have Pe : P (σ + 1) = r.finish := ite_eq_right (by linarith)
  -- consecutive times
  have cases_ : ∀ a b, Nxt k a b → (∃ (D : full I A s) (W : Set ℂ), Room F K a b W ∧ D.1.U = pt '' W ∧ D.1.enter = pt (F a) ∧ D.1.leave = pt (F b) ∧
      0 ≤ a ∧ b ≤ σ ∧ q a b = (c D).run) ∨ (a = σ ∧ b = σ + 1 ∧ q a b = r.run) := by
    intro a b hn
    rcases le_or_gt b σ with hb | hb
    · left
      obtain ⟨a0, aK⟩ := mem_c hn.1 (hn.2.2.1.le.trans hb)
      obtain ⟨b0, bK⟩ := mem_c hn.2.1 hb
      obtain ⟨D, hD, h1, h2⟩ := S.complete_exists a0 hn.2.2.1 aK bK fun t ht h => hn.2.2.2 t ht (in_k (a0.trans ht.1.le) h)
      have hex : ∃ D : full I A s, D.1.enter = pt (F a) ∧ D.1.leave = pt (F b) := ⟨⟨D, hD⟩, h1, h2⟩
      obtain ⟨x, x', W, hR, hW, e1, e2⟩ := S.complete_spec hex.choose.2
      have q1 := T.pF.inj (pt_emb.injective (hex.choose_spec.1.symm.trans e1))
      have q2 := T.pF.inj (pt_emb.injective (hex.choose_spec.2.symm.trans e2))
      subst q1 q2
      exact ⟨hex.choose, W, hR, hW, e1, e2, a0, hb, dite_eq_left hex⟩
    · right
      have hb1 := mem_e hn.2.1 hb
      have ha : a = σ := by
        have h1 : a ≤ σ := by
          by_contra h
          have := mem_e hn.1 (not_le.1 h)
          linarith [hn.2.2.1]
        refine le_antisymm h1 (not_lt.1 fun h => ?_)
        exact hn.2.2.2 σ ⟨h, hb⟩ (in_k hσ T.meet)
      refine ⟨ha, hb1, dite_eq_right ?_⟩
      rintro ⟨D, -, h2⟩
      obtain ⟨x, x', W, hR, hW, e1, e2⟩ := S.complete_spec D.2
      have q2 := T.pF.inj (pt_emb.injective (h2.symm.trans e2))
      have := T.last x' (T.room_facts hR).snd
      linarith
  have rrun : ∀ x ∈ Icc (0 : ℝ) 1, ∃ z ∈ closure U, r.run x = pt z := fun x hx => by
    obtain ⟨z, hz, h⟩ := image_closure hUb (hU ▸ hr.1.inside ⟨x, hx, rfl⟩)
    exact ⟨z, hz, h.symm⟩
  have crun : ∀ (D : full I A s) (W : Set ℂ) (a b : ℝ), Room F K a b W → D.1.U = pt '' W → ∀ x ∈ Icc (0 : ℝ) 1, ∃ z ∈ closure W, (c D).run x = pt z :=
    fun D W a b hR hW x hx => by
      obtain ⟨z, hz, h⟩ := image_closure (room_bounded T hR) (hW ▸ (hc D).1.inside ⟨x, hx, rfl⟩)
      exact ⟨z, hz, h.symm⟩
  obtain ⟨m, hm, hme⟩ : ∃ m : ℂ, m.re = I.modulus ∧ r.finish = pt m := by
    obtain ⟨m, hm, h⟩ := hr.2.1; exact ⟨m, hm, h.symm⟩
  have rstart : r.run 0 = pt (F σ) := hr.1.start.trans hent
  have Fre : ∀ t, 0 ≤ t → F t ∈ range K → (F t).re ≤ ρ := fun t h0 ⟨u, hu⟩ => (T.cap t u h0 hu.symm).1 t ⟨h0, le_rfl⟩
  have Wre : ∀ {a b : ℝ} {W : Set ℂ}, Room F K a b W → ∀ z ∈ closure W, 0 ≤ z.re ∧ z.re ≤ ρ := fun {a b W} hR z hz =>
    ⟨closure_minimal (fun z hz => (T.gap z ((T.room_facts hR).sub hz)).le) (isClosed_le continuous_const Complex.continuous_re) hz,
      closure_minimal (T.room_facts hR).left (isClosed_le Complex.continuous_re continuous_const) hz⟩
  -- a common point of the closures is a contact
  have cont_pt : ∀ z : ℂ, 0 ≤ z.re → z ∈ range F ∩ range K → pt z ∈ P '' k := by
    rintro _ h0 ⟨⟨t, rfl⟩, hK⟩
    have ht : 0 ≤ t := by
      by_contra h; exact absurd (T.neg t (not_le.1 h)) (not_lt.2 h0)
    exact ⟨t, in_k ht hK, Pc (T.last t hK)⟩
  have G : Glue k (σ + 1) P q := by
    refine ⟨?_, ?_, in_k le_rfl ⟨0, (T.same 0 le_rfl).symm⟩, top_k, ?_, fun a b hn => ?_, fun a b hn => ?_, fun a b hn => ?_, fun t ht V hV => ?_⟩
    · exact (isClosed_Icc.inter ((N78_Pockets.isClosedMap_of T.pK).isClosed_range.preimage T.pF.cont)).union isClosed_singleton
    · rintro t (⟨h, -⟩ | h)
      · exact ⟨h.1, by linarith [h.2]⟩
      · have : t = σ + 1 := h
        rw [this]; exact ⟨by linarith, le_rfl⟩
    · intro t ht
      rcases le_or_gt t σ with h | h
      · have h1 : ContinuousWithinAt (fun x => pt (F x)) k t := (OnePoint.continuous_coe.comp T.pF.cont).continuousWithinAt
        refine h1.congr_of_eventuallyEq ?_ (Pc h)
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show t < σ + 1 by linarith))] with x hx hx'
        refine Pc (not_lt.1 fun h2 => ?_)
        have := mem_e hx h2
        have hx' : x < σ + 1 := hx'
        linarith
      · refine (continuousWithinAt_const (b := P t)).congr_of_eventuallyEq ?_ rfl
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)] with x hx hx'
        rw [mem_e hx hx', mem_e ht h]
    · rcases cases_ a b hn with ⟨D, W, -, -, -, -, -, -, h⟩ | ⟨-, -, h⟩ <;> rw [h] <;> exact (run_cont _).continuousOn
    · rcases cases_ a b hn with ⟨D, W, -, -, h1, -, -, h3, h⟩ | ⟨h1, -, h⟩
      · rw [h, Pc (hn.2.2.1.le.trans h3), ← h1]; exact (hc D).1.start
      · rw [h, h1, Pc le_rfl]; exact rstart
    · rcases cases_ a b hn with ⟨D, W, -, -, -, h1, -, h3, h⟩ | ⟨-, h1, h⟩
      · rw [h, Pc h3, ← h1]; exact (hc D).2
      · rw [h, h1, Pe]; rfl
    · rcases le_or_gt t σ with h | h
      · rw [Pc h] at hV
        obtain ⟨ε, ε0, hε⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (OnePoint.continuous_coe.continuousAt hV : pt ⁻¹' V ∈ 𝓝 (F t))
        obtain ⟨δ, δ0, hδ⟩ := small T (mem_c ht h).2 ε0
        refine ⟨min δ 1, lt_min δ0 one_pos, fun a b hn ha hb => ?_⟩
        have m1 := min_le_left δ 1
        have m2 := min_le_right δ 1
        rcases cases_ a b hn with ⟨D, W, hR, hW, -, -, -, -, hq⟩ | ⟨-, h1, -⟩
        · rintro _ ⟨x, hx, rfl⟩
          rw [hq]
          obtain ⟨z, hz, he⟩ := crun D W a b hR hW x hx
          rw [he]
          exact hε (hδ a b W hR ⟨by linarith [ha.1], by linarith [ha.2]⟩ ⟨by linarith [hb.1], by linarith [hb.2]⟩ hz)
        · linarith [hb.2]
      · refine ⟨1, one_pos, fun a b hn ha hb => ?_⟩
        have h1 := mem_e ht h
        rcases cases_ a b hn with ⟨D, W, hR, hW, -, -, -, h3, hq⟩ | ⟨h1', -, -⟩
        · linarith [ha.1, hn.2.2.1]
        · linarith [ha.1]
  have inj : InjOn (glued k P q) (Icc 0 (σ + 1)) := by
    have fin_ne : ∀ t ∈ k, t ≤ σ → pt (F t) ≠ r.finish := fun t ht h he => by
      rw [hme] at he
      have h1 := Fre t (mem_c ht h).1 (mem_c ht h).2
      rw [pt_emb.injective he, hm] at h1
      linarith [T.ρM]
    refine G.injOn ?_ ?_ ?_ ?_
    · intro x hx y hy he
      rcases le_or_gt x σ with h | h <;> rcases le_or_gt y σ with h' | h'
      · rw [Pc h, Pc h'] at he; exact T.pF.inj (pt_emb.injective he)
      · rw [Pc h, mem_e hy h', Pe] at he; exact absurd he (fin_ne x hx h)
      · rw [Pc h', mem_e hx h, Pe] at he; exact absurd he.symm (fin_ne y hy h')
      · rw [mem_e hx h, mem_e hy h']
    · intro a b hn
      rcases cases_ a b hn with ⟨D, W, -, -, -, -, -, -, h⟩ | ⟨-, -, h⟩ <;> rw [h]
      · exact (hc D).1.simple
      · exact hr.1.simple
    · intro a b hn x hx t ht he
      rcases cases_ a b hn with ⟨D, W, hR, hW, h1, h2, h3, h4, h⟩ | ⟨-, -, h⟩ <;> rw [h] at he
      · obtain ⟨z, hz, hz'⟩ := crun D W a b hR hW x hx
        rcases le_or_gt t σ with h' | h'
        · rw [Pc h'] at he
          have hz1 : z = F t := pt_emb.injective (hz'.symm.trans he)
          rcases (T.room_facts hR).contact t (hz1 ▸ hz) (mem_c ht h').2 with rfl | rfl
          · exact Or.inl ((hc D).1.simple hx i0 (he.trans (((hc D).1.start.trans h1).symm)))
          · exact Or.inr ((hc D).1.simple hx i1 (he.trans (((hc D).2.trans h2).symm)))
        · rw [mem_e ht h', Pe, hme, hz'] at he
          have := (Wre hR z hz).2
          rw [pt_emb.injective he, hm] at this
          linarith [T.ρM]
      · rcases le_or_gt t σ with h' | h'
        · obtain ⟨z, hz, hz'⟩ := rrun x hx
          rw [Pc h'] at he
          have hz1 : z = F t := pt_emb.injective (hz'.symm.trans he)
          have := honly t (hz1 ▸ hz) (mem_c ht h').2
          subst this
          exact Or.inl (hr.1.simple hx i0 (he.trans rstart.symm))
        · rw [mem_e ht h', Pe] at he
          exact Or.inr (hr.1.simple hx i1 he)
    · intro a b a' b' hn hn' x hx y hy he
      by_cases hab : a = a'
      · exact Or.inl hab
      right
      rcases cases_ a b hn with ⟨D, W, hR, hW, -, -, -, -, h⟩ | ⟨h1, -, h⟩ <;>
        rcases cases_ a' b' hn' with ⟨D', W', hR', hW', -, -, -, -, h'⟩ | ⟨h1', -, h'⟩ <;> rw [h, h'] at he <;> rw [h]
      · obtain ⟨z, hz, hz'⟩ := crun D W a b hR hW x hx
        obtain ⟨w, hw, hw'⟩ := crun D' W' a' b' hR' hW' y hy
        have hzw : z = w := pt_emb.injective (hz'.symm.trans (he.trans hw'))
        rw [hz']
        exact cont_pt z (Wre hR z hz).1 (apart T hR (T.room_facts hR').sub (room_disjoint T hR' hR (Ne.symm hab)) hz (hzw ▸ hw))
      · obtain ⟨z, hz, hz'⟩ := crun D W a b hR hW x hx
        obtain ⟨w, hw, hw'⟩ := rrun y hy
        have hzw : z = w := pt_emb.injective (hz'.symm.trans (he.trans hw'))
        rw [hz']
        exact cont_pt z (Wre hR z hz).1 (apart T hR hUG (hUdis a b W hR) hz (hzw ▸ hw))
      · obtain ⟨z, hz, hz'⟩ := crun D' W' a' b' hR' hW' y hy
        obtain ⟨w, hw, hw'⟩ := rrun x hx
        have hzw : z = w := pt_emb.injective (hz'.symm.trans (he.symm.trans hw'))
        rw [he, hz']
        exact cont_pt z (Wre hR' z hz).1 (apart T hR' hUG (hUdis a' b' W' hR') hz (hzw ▸ hw))
      · exact absurd (h1.trans h1'.symm) hab
  have nxt_last : Nxt k σ (σ + 1) := ⟨in_k hσ T.meet, top_k, by linarith, fun t ht h => by linarith [mem_e h ht.1, ht.2]⟩
  refine ⟨glued k P q, G.continuous, inj, fun t ht hK => ?_, fun D => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rw [on (in_k ht.1 hK), Pc ht.2]
  · obtain ⟨a, b, W, hR, hW, h1, h2⟩ := S.complete_spec D.2
    have R := T.room_facts hR
    have hn : Nxt k a b := ⟨in_k R.pos R.fst, in_k (R.pos.trans R.lt.le) R.snd, R.lt, fun t ht h =>
      R.free t ht (mem_c h (ht.2.le.trans (T.last b R.snd))).2⟩
    refine ⟨a, b, ⟨R.pos, R.lt, T.last b R.snd, R.fst, R.snd, h1, h2⟩, fun t ht => ?_⟩
    rcases cases_ a b hn with ⟨D', W', hR', hW', h1', h2', -, -, h⟩ | ⟨-, h3, -⟩
    · have hDD : D' = D := by
        obtain ⟨⟨V, x, y⟩, hD⟩ := D
        obtain ⟨⟨V', x', y'⟩, hD'⟩ := D'
        simp only at h1 h2 h1' h2' hW hW'
        have e := Two.room_eq T.pK hR' hR
        subst e h1 h2 h1' h2' hW hW'
        rfl
      rw [G.val' hn ht, h, hDD]
    · linarith [T.last b R.snd]
  · rw [G.val' nxt_last ht, add_sub_cancel_left, div_one]
    rcases cases_ _ _ nxt_last with ⟨D', W', hR', hW', h1', h2', -, h3, h⟩ | ⟨-, -, h⟩
    · linarith
    · rw [h]
  · by_cases hK : F t ∈ range K
    · exact Or.inl hK
    right
    obtain ⟨a, b, hn, hab⟩ := G.exists_nxt ⟨ht.1, by linarith [ht.2]⟩ fun h => hK (mem_c h ht.2).2
    rcases cases_ a b hn with ⟨D', W', hR', hW', h1', h2', h0, h3, h⟩ | ⟨h1, -, -⟩
    · have R := T.room_facts hR'
      exact ⟨D', a, b, ⟨h0, R.lt, h3, R.fst, R.snd, h1', h2'⟩, hab, fun t ht => by rw [G.val' hn ht, h]⟩
    · linarith [hab.1, ht.2]

end IGBlueprint.Lib.N78_Mwa
