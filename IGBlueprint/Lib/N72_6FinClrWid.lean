import IGBlueprint.Lib.N72_8FinAsm
import IGBlueprint.Lib.N72_6FinWlkRea

/-!
# Node 72.6: `ClearAt`

`readAt_wide`: **`ReadAt p` for `avoid K ≤ c`** from the ground inputs. `clearAt_of_parts`: **`ClearAt p` for `Fit p`** from the ground inputs and two parts of 72.8,
`InnerStep` (the banks before the seam) and `MirStep` (the reflection). `SeamStep` is not needed: the time of the seam goes into the exceptional set.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T reflected reverseDriver collisionTime)
open IGBlueprint.Lib.N72_5Fin (Reflects Facts)
open IGBlueprint.Lib.N72_7Fin (Cur)
open IGBlueprint.Lib.N72_8Fin (InnerStep MirStep Seen LateF bank_half tail_follows seen_of_follows)

variable {p : ConeProfile} {S : WalkTests} {x : DiskPair} {d : IGBlueprint.ConeCollision}

/-- What is used of one sample at the increasing collision. -/
structure Rih (p : ConeProfile) (S : WalkTests) (x : DiskPair) : Prop where
  facts : Facts p S x
  late : LateF p S x
  inner : shape p x (banks p x) → ∀ d : IGBlueprint.ConeCollision, Cur p S x d →
    ∀ s, ∀ c ∈ Ioo (0 : ℝ) 1, (banks p x s).run c = N72_7Fin.seam d s → ∀ t ∈ Ioo (0 : ℝ) c, Seen p S x s (banks p x s) t

theorem rih_ae (h42 : N72_2Fin.Open42_2L) (s2 : InnerStep) (hp : Fit p) (hS : Full (dual p.K) S) :
    ∀ᵐ x ∂markedLaw p, x.1.fullFusion (markedWord p) (T p x.1) → Rih p S x := by
  filter_upwards [N72_5Fin.facts_ae N72_5Fin.tipStep (N72_5Fin.nullStep h42) (N72_5Fin.walkStep h42) hp hS, N72_8Fin.lateF h42 hp hS, s2 p hp S hS] with x a b d hf
  exact ⟨a hf, b, d hf⟩

/-- **At the increasing collision each bank is seen off one time** (not random). -/
theorem seen_off (h : Rih p S x) (hp : Fit p) (hs : shape p x (banks p x)) (hd : Cur p S x d) (s : Side) :
    ∃ c, ∀ t ∈ Ioo (0 : ℝ) 1, t ≠ c → Seen p S x s (banks p x s) t := by
  obtain ⟨c, hc, e, h1⟩ := tail_follows h.facts.good hp hs hd h.late s
  refine ⟨c, fun t ht hn => ?_⟩
  rcases lt_or_gt_of_ne hn with h2 | h2
  · exact h.inner hs d hd s c hc e t ⟨ht.1, h2⟩
  · exact seen_of_follows hc.1.le h1 ⟨h2, ht.2⟩

/-- **`ClearAt`** from `InnerStep` and `MirStep` of 72.8. (ADAPTED COPY of `N72_8Fin.allSeen_of`, without `SeamStep`.) -/
theorem clearAt_of_inner (h42 : N72_2Fin.Open42_2L) (hO : N72_3Fin.OldStep) (hR : N72_3Fin.RootStep) (s2 : InnerStep) (s3 : MirStep) (hp : Fit p) : ClearAt p := by
  intro S hS
  have hq : ∀ᵐ x ∂markedLaw p, (reflected p).good → ∀ g, Reflects p x g →
      (shape (reflected p) (reverseDriver p x.1, g) (banks (reflected p) (reverseDriver p x.1, g)) ∧
        ((reverseDriver p x.1).fullFusion (markedWord (reflected p)) (T (reflected p) (reverseDriver p x.1)) →
          ∃ S', Rih (reflected p) S' (reverseDriver p x.1, g) ∧ ∀ (s : Side) (X : Curve), X.Simple → halfChord X → ∀ l ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioo l 1,
            Clear (reflected p) S' (reverseDriver p x.1, g) (s.opp.θ+π) (X.map mirror) l r → Clear p S x (s.θ+π) X l r)) := by
    by_cases h : (reflected p).good
    · have hf := N72_5Fin.fit_reflected hp h
      obtain ⟨S', hS', hC⟩ := s3 p hp hf S hS
      filter_upwards [N72_5Fin.mirrorStep p hp hf _ (((seamed h42 N72_3Fin.used72 hO hR _ hf).mono fun x hx => hx.1).and
        (rih_ae h42 s2 hf (S := S') hS'))] with x hx _ g hg
      exact ⟨(hx g hg).1, fun hu => ⟨S', (hx g hg).2 hu, fun s X hX hX' l hl r hr => (hC x g hg s X hX hX' l hl r hr).1⟩⟩
    · exact ae_of_all _ fun x h' => (h h').elim
  filter_upwards [seamed h42 N72_3Fin.used72 hO hR p hp, rih_ae h42 s2 hp hS, hq] with x ⟨h0, h1⟩ h2 h3 s
  rcases h1 with ⟨a, d, hd, hr, hg⟩ | ⟨a, g, hφ, b1, b2, b3, b4, b5, d, hd, hr, hg⟩
  · have f := h2 a
    obtain ⟨c, h6⟩ := seen_off f hp h0 ⟨hd, N72_5Fin.old_lap N72_5Fin.lapStep N72_5Fin.tailStep f.facts hd, hg, hr⟩ s
    exact ⟨{c}, countable_singleton c, fun t ht hn => h6 t ht hn⟩
  · obtain ⟨h4, h5⟩ := h3 b1 g hφ
    have e : T (reflected p) (reverseDriver p x.1) = collisionTime p x := b2
    obtain ⟨S', f, hC⟩ := h5 (by rw [e]; exact b3)
    obtain ⟨hb, hh⟩ := bank_half h0 s
    obtain ⟨c, h6⟩ := seen_off f (N72_5Fin.fit_reflected hp b1) h4 ⟨hd, N72_5Fin.old_lap N72_5Fin.lapStep N72_5Fin.tailStep f.facts hd, hg, hr⟩ s.opp
    have e1 : banks (reflected p) (reverseDriver p x.1, g) s.opp = (banks p x s).map mirror := by
      have := b5 s.opp
      rwa [show s.opp.opp = s by cases s <;> rfl] at this
    refine ⟨{c}, countable_singleton c, fun t ht hn => ?_⟩
    obtain ⟨l, hl, r, hr, h7⟩ := h6 t ht hn
    rw [e1] at h7
    exact ⟨l, hl, r, hr, hC s _ hb hh l ⟨hl.1, hl.2.trans ht.2⟩ r ⟨hl.2.trans hr.1, hr.2⟩ h7⟩

section Inputs

variable (hs : N46_2Fin.Split) (h2 : N34_5Fin.Open34_2) (h3 : N34_5Fin.Open34_3) (h4 : N34_5Fin.Open34_4) (h25 : N43_2Fin.R25.Repaired25_6)
  (h35 : N36_2Fin.Open35_3) (h42 : N47_2Fin.Open42_2) (h46 : N46_3Fin.Open46_1)
include hs h2 h3 h4 h25 h35 h42 h46

/-- **`ReadAt` for `avoid K ≤ c`**, from the ground inputs only. -/
theorem readAt_wide (hp : p.good) (hr : p.a₀ ≤ p.r) (hc : avoid p.K ≤ p.c) : ReadAt p :=
  readAt_of_clearAt hp (N72_8Fin.shape_ae hs h2 h3 h4 h25 h35 h42 h46 hp hr) (N72_8Fin.clearAt_wide hs h2 h3 h4 h25 h35 h42 h46 hp hr hc)

/-- **`ClearAt`** from the ground inputs and the two parts of 72.8. -/
theorem clearAt_of_parts (s2 : InnerStep) (s3 : MirStep) : ∀ p, Fit p → ClearAt p := fun p hp => by
  have h72 := N72_2Fin.n72_2_of h42
  have hu := N72_3Fin.used_of h72
  exact clearAt_of_inner (N72_2Fin.legal_of_42 h42)
    (N72_3Fin.oldStep_of (N72_3Fin.soundStep_of hu) (N72_3Fin.denseStep_of h72 hu) (N72_3Fin.bandStep_of hu N72_3Fin.lapStep) N72_3Fin.nullStep)
    (N72_3Fin.Roo.rootStep_of hs h2 h3 h4 h25 h35 h42 h46 N72_3Fin.Cfg.cfgStep) s2 s3 hp

end Inputs

end IGBlueprint.Lib.N72_6Fin
