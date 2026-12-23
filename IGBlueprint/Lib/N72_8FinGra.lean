import IGBlueprint.Lib.N72_8FinAsm

/-!
# Node 72.8: the first clause from the passages of 72.7

For the first clause the walks at the seam need not be clear, so the three parts of 72.7 serve with their own texts: `FootStep`, `AboveStep`, `CriticalStep`.
`graphClause_of_passages`: **the first clause of 72.8** from the ground inputs, these three, `StartStep`, `InnerStep` and `MirStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T reflected reverseDriver collisionTime)
open IGBlueprint.Lib.N72_5Fin (Reflects Facts)
open IGBlueprint.Lib.N72_7Fin (Cur)

variable {p : ConeProfile} {S : WalkTests} {x : DiskPair} {d : IGBlueprint.ConeCollision}

theorem visit_of_seen {s : Side} {X : Curve} {t : ℝ} (h : Seen p S x s X t) : Visit p S x s X t := by
  obtain ⟨l, hl, r, hr, h1⟩ := h
  exact ⟨l, hl, r, hr, passes_of h1⟩

/-- What is used of one sample at the increasing collision, for the first clause. -/
structure Some' (p : ConeProfile) (S : WalkTests) (x : DiskPair) : Prop where
  known : N72_7Fin.Known p S x
  late : LateF p S x
  inner : shape p x (banks p x) → ∀ d : IGBlueprint.ConeCollision, Cur p S x d →
    ∀ s, ∀ c ∈ Ioo (0 : ℝ) 1, (banks p x s).run c = N72_7Fin.seam d s → ∀ t ∈ Ioo (0 : ℝ) c, Seen p S x s (banks p x s) t

/-- **At the increasing collision each bank follows its walk at all inner times** (not random). -/
theorem visits_of (h : Some' p S x) (hp : Fit p) (hs : shape p x (banks p x)) (hd : Cur p S x d) (s : Side) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    Visit p S x s (banks p x s) t := by
  obtain ⟨c, hc, e, h1⟩ := tail_follows h.known.facts.good hp hs hd h.late s
  rcases lt_trichotomy t c with h2 | rfl | h2
  · exact visit_of_seen (h.inner hs d hd s c hc e t ⟨ht.1, h2⟩)
  · cases s with
    | left => exact h.known.start hs d hd t ht e
    | right => exact h.known.foot hs d hd t ht e
  · exact visit_of_seen (seen_of_follows hc.1.le h1 ⟨h2, ht.2⟩)

theorem some_ae (h42 : N72_2Fin.Open42_2L) (f1 : N72_7Fin.FootStep) (f2 : N72_7Fin.AboveStep) (f3 : N72_7Fin.CriticalStep) (s2 : InnerStep) (hp : Fit p)
    (hS : Full (dual p.K) S) : ∀ᵐ x ∂markedLaw p, x.1.fullFusion (markedWord p) (T p x.1) → Some' p S x := by
  filter_upwards [N72_7Fin.known_ae h42 f1 f2 f3 hp hS, lateF h42 hp hS, s2 p hp S hS] with x a b c hf
  exact ⟨a hf, b, c hf⟩

/-- **For `c < avoid K` each bank follows its walk at all inner times.** -/
theorem visits_ae (h42 : N72_2Fin.Open42_2L) (hO : N72_3Fin.OldStep) (hR : N72_3Fin.RootStep) (f1 : N72_7Fin.FootStep) (f2 : N72_7Fin.AboveStep)
    (f3 : N72_7Fin.CriticalStep) (s2 : InnerStep) (s3 : MirStep) (hp : Fit p) (hS : Full (dual p.K) S) :
    ∀ᵐ x ∂markedLaw p, ∀ s, ∀ t ∈ Ioo (0 : ℝ) 1, Visit p S x s (banks p x s) t := by
  have hq : ∀ᵐ x ∂markedLaw p, (reflected p).good → ∀ g, Reflects p x g →
      (shape (reflected p) (reverseDriver p x.1, g) (banks (reflected p) (reverseDriver p x.1, g)) ∧
        ((reverseDriver p x.1).fullFusion (markedWord (reflected p)) (T (reflected p) (reverseDriver p x.1)) →
          ∃ S', Some' (reflected p) S' (reverseDriver p x.1, g) ∧ ∀ (s : Side) (X : Curve), X.Simple → halfChord X → ∀ l ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioo l 1,
            Passes (reflected p) S' (reverseDriver p x.1, g) (s.opp.θ+π) (X.map mirror) l r → Passes p S x (s.θ+π) X l r)) := by
    by_cases h : (reflected p).good
    · have hf := N72_5Fin.fit_reflected hp h
      obtain ⟨S', hS', hC⟩ := s3 p hp hf S hS
      filter_upwards [N72_5Fin.mirrorStep p hp hf _ (((N72_6Fin.seamed h42 N72_3Fin.used72 hO hR _ hf).mono fun x hx => hx.1).and
        (some_ae h42 f1 f2 f3 s2 hf (S := S') hS'))] with x hx _ g hg
      exact ⟨(hx g hg).1, fun hu => ⟨S', (hx g hg).2 hu, fun s X hX hX' l hl r hr => (hC x g hg s X hX hX' l hl r hr).2⟩⟩
    · exact ae_of_all _ fun x h' => (h h').elim
  filter_upwards [N72_6Fin.seamed h42 N72_3Fin.used72 hO hR p hp, some_ae h42 f1 f2 f3 s2 hp hS, hq] with x ⟨h0, h1⟩ h2 h3
  rcases h1 with ⟨a, d, hd, hr, hg⟩ | ⟨a, g, hφ, b1, b2, b3, b4, b5, d, hd, hr, hg⟩
  · have f := h2 a
    exact fun s t ht => visits_of f hp h0 ⟨hd, N72_5Fin.old_lap N72_5Fin.lapStep N72_5Fin.tailStep f.known.facts hd, hg, hr⟩ s ht
  · obtain ⟨h4, h5⟩ := h3 b1 g hφ
    have e : T (reflected p) (reverseDriver p x.1) = collisionTime p x := b2
    obtain ⟨S', f, hC⟩ := h5 (by rw [e]; exact b3)
    intro s t ht
    obtain ⟨hb, hh⟩ := bank_half h0 s
    obtain ⟨l, hl, r, hr, h7⟩ := visits_of f (N72_5Fin.fit_reflected hp b1) h4
      ⟨hd, N72_5Fin.old_lap N72_5Fin.lapStep N72_5Fin.tailStep f.known.facts hd, hg, hr⟩ s.opp ht
    have e1 : banks (reflected p) (reverseDriver p x.1, g) s.opp = (banks p x s).map mirror := by
      have := b5 s.opp
      rwa [show s.opp.opp = s by cases s <;> rfl] at this
    rw [e1] at h7
    exact ⟨l, hl, r, hr, hC s _ hb hh l ⟨hl.1, hl.2.trans ht.2⟩ r ⟨hl.2.trans hr.1, hr.2⟩ h7⟩

/-- **The first clause of 72.8** from the ground inputs, the three parts of 72.7 and `StartStep`, `InnerStep`, `MirStep`. -/
theorem graphClause_of_passages (hs : N46_2Fin.Split) (h2 : N34_5Fin.Open34_2) (h3 : N34_5Fin.Open34_3) (h4 : N34_5Fin.Open34_4)
    (h25 : N43_2Fin.R25.Repaired25_6) (h35 : N36_2Fin.Open35_3) (h42 : N47_2Fin.Open42_2) (h46 : N46_3Fin.Open46_1)
    (s1 : StartStep) (f1 : N72_7Fin.FootStep) (f2 : N72_7Fin.AboveStep) (f3 : N72_7Fin.CriticalStep) (s2 : InnerStep) (s3 : MirStep)
    (hp : p.good) (hr : p.a₀ ≤ p.r) : GraphClause p := by
  by_cases hc : p.c < avoid p.K
  · intro S hS
    have h72 := N72_2Fin.n72_2_of h42
    have hu := N72_3Fin.used_of h72
    obtain ⟨c, hc1, hc2⟩ := read_ae hp hr
    filter_upwards [visits_ae (N72_2Fin.legal_of_42 h42)
      (N72_3Fin.oldStep_of (N72_3Fin.soundStep_of hu) (N72_3Fin.denseStep_of h72 hu) (N72_3Fin.bandStep_of hu N72_3Fin.lapStep) N72_3Fin.nullStep)
      (N72_3Fin.Roo.rootStep_of hs h2 h3 h4 h25 h35 h42 h46 N72_3Fin.Cfg.cfgStep) f1 f2 f3 s2 s3 ⟨hp, hr, hc⟩ hS, shape_ae hs h2 h3 h4 h25 h35 h42 h46 hp hr,
      s1 p ⟨hp, hr, hc⟩, hc2] with x a b c d
    exact ⟨germs_of_starts hc1 d c, fun s => ⟨(bank_half b s).2.1, (bank_half b s).2.2.1, (bank_half b s).1, a s⟩⟩
  · exact graphClause_wide hs h2 h3 h4 h25 h35 h42 h46 hp hr (not_lt.1 hc)

end IGBlueprint.Lib.N72_8Fin
