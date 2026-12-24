import IGBlueprint.Lib.N72_7FinGeo
import IGBlueprint.Lib.N72_6FinSea
import IGBlueprint.Lib.N72_5Fin
import IGBlueprint.Lib.N72_4FinTop

/-!
# Node 72.7: the assembly

`statement_of_steps`: 72.7 from the three passages `FootStep`, `AboveStep`, `CriticalStep` and the inputs of 72.3. `statement_of_parts`: the same
from the ground inputs.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N72_7Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T reflected reverseDriver collisionTime)
open IGBlueprint.Lib.N72_5Fin (Facts Reflects)

/-- The conclusion of 72.7 at one sample. -/
def Concl (S : WalkTests) (p : ConeProfile) (x : DiskPair) : Prop :=
  ∃ d : ConeCollision, d.record p x ∧ OldLap d S p x ∧ glued d p x ∧
  let Z := banks p x
  let F := coneProjection
  let q := d.embed (realPt d.foot)
  (∃ t ∈ Ioo (0 : ℝ) 1, (Z .right).run t = q ∧ Visit p S x .right (Z .right) t) ∧
  (crit p.K < p.c → ∃ s t, t ∈ Ioo (0 : ℝ) 1 ∧ (Z s).run t = d.lap.start ∧
    F d.lap.start ∈ disc ∧ Visit p S x s (Z s) t) ∧
  (p.c = crit p.K →
    ∃ t ∈ Ioo (0 : ℝ) 1, (Z .left).run t = d.lap.start ∧
      Visit p S x .left (Z .left) t ∧
      ∃ v ∈ Ioo (0 : ℝ) t, (Z .left).run v = d.embed (realPt (1+d.foot)) ∧
        ((Z .left).part v t).map F = (d.lap.between q d.lap.finish).map F)

/-- What is used of one sample at the increasing collision. -/
structure Known (p : ConeProfile) (S : WalkTests) (x : DiskPair) : Prop where
  facts : Facts p S x
  foot : shape p x (banks p x) → ∀ d : ConeCollision, Cur p S x d → ∀ t ∈ Ioo (0 : ℝ) 1, (banks p x .right).run t = d.embed (realPt d.foot) →
    Visit p S x .right (banks p x .right) t
  start : shape p x (banks p x) → ∀ d : ConeCollision, Cur p S x d → ∀ t ∈ Ioo (0 : ℝ) 1, (banks p x .left).run t = d.lap.start →
    Visit p S x .left (banks p x .left) t

variable {p : ConeProfile} {S : WalkTests} {x : DiskPair} {d : ConeCollision}

/-- **72.7 at one sample** (not random). -/
theorem concl_of (hp : Fit p) (h : Known p S x) (hs : shape p x (banks p x)) (hd : Cur p S x d) : Concl S p x := by
  have hg := h.facts.good
  obtain ⟨t, ht, e⟩ := foot_time hg hs hd
  obtain ⟨u, hu, e1, e2⟩ := start_time hg hp hs hd
  refine ⟨d, hd.rcd, hd.lap, hd.glu, ⟨t, ht, e, h.foot hs d hd t ht e⟩, fun hc => ⟨.left, u, hu, e1, start_disc hg hd hc, h.start hs d hd u hu e1⟩, fun hc => ?_⟩
  exact ⟨u, hu, e1, h.start hs d hd u hu e1, lap_run hg hp hd hc hu e2⟩

theorem known_ae (h42 : N72_2Fin.Open42_2L) (s1 : FootStep) (s2 : AboveStep) (s3 : CriticalStep) (hp : Fit p) (hS : Full (dual p.K) S) :
    ∀ᵐ x ∂markedLaw p, x.1.fullFusion (markedWord p) (T p x.1) → Known p S x := by
  have h1 : ∀ᵐ x ∂markedLaw p, x.1.fullFusion (markedWord p) (T p x.1) → shape p x (banks p x) → ∀ d : ConeCollision, Cur p S x d →
      ∀ t ∈ Ioo (0 : ℝ) 1, (banks p x .left).run t = d.lap.start → Visit p S x .left (banks p x .left) t := by
    rcases (N72_3Fin.crit_le hp).lt_or_eq with h | h
    · exact s2 p hp h S hS
    · exact s3 p hp h.symm S hS
  filter_upwards [N72_5Fin.facts_ae N72_5Fin.tipStep (N72_5Fin.nullStep h42) (N72_5Fin.walkStep h42) hp hS, s1 p hp S hS, h1] with x a b c hf
  exact ⟨a hf, b hf, c hf⟩

/-- **72.7 from the three passages** and the steps of 72.3. -/
theorem statement_of_steps (h42 : N72_2Fin.Open42_2L) (hO : N72_3Fin.OldStep) (hR : N72_3Fin.RootStep) (s1 : FootStep) (s2 : AboveStep) (s3 : CriticalStep) :
    Statement := by
  intro p hg hr hc S hS
  have hp : Fit p := ⟨hg, hr, hc⟩
  show ∀ᵐ x ∂markedLaw p, oriented p x (Concl S)
  have hq : ∀ᵐ x ∂markedLaw p, (reflected p).good → ∀ g, Reflects p x g →
      (shape (reflected p) (reverseDriver p x.1, g) (banks (reflected p) (reverseDriver p x.1, g)) ∧
        ((reverseDriver p x.1).fullFusion (markedWord (reflected p)) (T (reflected p) (reverseDriver p x.1)) → Known (reflected p) S (reverseDriver p x.1, g))) := by
    by_cases h : (reflected p).good
    · have hf := N72_5Fin.fit_reflected hp h
      filter_upwards [N72_5Fin.mirrorStep p hp hf _ (((N72_6Fin.seamed h42 N72_3Fin.used72 hO hR _ hf).mono fun x hx => hx.1).and
        (known_ae h42 s1 s2 s3 hf hS))] with x hx _ using hx
    · exact ae_of_all _ fun x h' => (h h').elim
  filter_upwards [N72_6Fin.seamed h42 N72_3Fin.used72 hO hR p hp, known_ae h42 s1 s2 s3 hp hS, hq] with x ⟨h0, h1⟩ h2 h3
  rcases h1 with ⟨a, d, hd, hr, hg⟩ | ⟨a, g, hφ, b1, b2, b3, b4, b5, d, hd, hr, hg⟩
  · exact Or.inl ⟨a, concl_of hp (h2 a) h0 ⟨hd, N72_5Fin.old_lap N72_5Fin.lapStep N72_5Fin.tailStep (h2 a).facts hd, hg, hr⟩⟩
  · obtain ⟨h4, h5⟩ := h3 b1 g hφ
    have e : T (reflected p) (reverseDriver p x.1) = collisionTime p x := b2
    have h6 := h5 (by rw [e]; exact b3)
    exact Or.inr ⟨a, g, hφ, b1, b2, b3, b4, b5, concl_of (N72_5Fin.fit_reflected hp b1) h6 h4
      ⟨hd, N72_5Fin.old_lap N72_5Fin.lapStep N72_5Fin.tailStep h6.facts hd, hg, hr⟩⟩

/-- **72.7 from the three parts and the ground inputs.** -/
theorem statement_of_parts (hs : N46_2Fin.Split) (h2 : N34_5Fin.Open34_2) (h3 : N34_5Fin.Open34_3) (h4 : N34_5Fin.Open34_4) (h25 : N43_2Fin.R25.Repaired25_6)
    (h35 : N36_2Fin.Open35_3) (h42 : N47_2Fin.Open42_2) (h46 : N46_3Fin.Open46_1)
    (p1 : FootStep) (p2 : AboveStep) (p3 : CriticalStep) : Statement := by
  have h72 := N72_2Fin.n72_2_of h42
  have hu := N72_3Fin.used_of h72
  exact statement_of_steps (N72_2Fin.legal_of_42 h42)
    (N72_3Fin.oldStep_of (N72_3Fin.soundStep_of hu) (N72_3Fin.denseStep_of h72 hu) (N72_3Fin.bandStep_of hu N72_3Fin.lapStep) N72_3Fin.nullStep)
    (N72_3Fin.Roo.rootStep_of hs h2 h3 h4 h25 h35 h42 h46 N72_3Fin.Cfg.cfgStep) p1 p2 p3

end IGBlueprint.Lib.N72_7Fin
