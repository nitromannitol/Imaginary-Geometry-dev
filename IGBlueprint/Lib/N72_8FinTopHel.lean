import IGBlueprint.Lib.N72_8FinHelAsm
import IGBlueprint.Lib.N72_8FinHelMir
import IGBlueprint.Lib.N72_8FinRealDefs
import IGBlueprint.Lib.N72_7FinCrtEnd

/-!
# Node 72.8: the banks are held, with a corner at the critical weight

The clause at real points is `SeenP ∨ CorAt` (`HeldC`). A corner occurs only at the seam, for the left bank at the critical weight; so before the seam `InnerStep'` stays, and only the
seam step is retyped (`SeamStepC`, from `CritCorner` in place of `CritReal`). The mirror of a corner is a corner (`corAt_mir`), so `MirStep'` is enough.
* `goStepC_of`: two curves which are held go on together, from `GoOfRid` and `GoRealC`.
* `seamStepC_of`, `heldC_of`, `allHeldC_of`: the banks are held. (ADAPTED COPIES of `seamStep'_of`, `held'_of`, `allHeld_of`.)
* `localClauseC_of`, `exitClauseC_of`: the third and the fourth clause of 72.8.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T reflected reverseDriver collisionTime)
open IGBlueprint.Lib.N72_5Fin (WalkTests Full Reflects Facts)
open IGBlueprint.Lib.N72_6Fin.Lcl (arm_of)
open IGBlueprint.Lib.N72_7Fin (Cur seam start_disc)
open IGBlueprint.Lib.N59_1Fin (Ahead)
open IGBlueprint.Lib.N62_8Fin (Sample)

variable {C : Set Sample} {p : ConeProfile} {S S' : WalkTests} {x : DiskPair} {d : IGBlueprint.ConeCollision} {s : Side} {X : Curve} {t : ℝ}

/-- What `HeldC` asks at one time. -/
def KeptC (C : Set Sample) (p : ConeProfile) (S : WalkTests) (x : DiskPair) (s : Side) (X : Curve) (t : ℝ) : Prop :=
  Rid C p x s X t ∧ ∀ y : ℝ, X.run t = realPt y → SeenP p S x s X t ∨ CorAt p S x s X t

theorem Kept.toC (h : Kept C p S x s X t) : KeptC C p S x s X t := ⟨h.1, fun y hy => Or.inl (h.2 y hy)⟩

theorem CorAt.mono (hS : ∀ b u, S b u ⊆ S' b u) (h : CorAt p S x s X t) : CorAt p S' x s X t :=
  h.imp (CorLeft.mono hS) fun ⟨h1, g, hg, h2⟩ => ⟨h1, g, hg, h2.mono hS⟩

theorem HeldC.mono (hS : ∀ b u, S b u ⊆ S' b u) (h : HeldC C p S x s X) : HeldC C p S' x s X :=
  ⟨h.simple, h.half, h.inner, fun t ht y hy => (h.real t ht y hy).imp (SeenP.mono hS) (CorAt.mono hS)⟩

/-- The point of a corner is real. -/
theorem CorLeft.real (h : CorLeft p S x s X t) : ∃ y : ℝ, X.run t = realPt y := by
  obtain ⟨-, -, t₀, Φ, U, a, h, G, hc⟩ := h
  obtain ⟨l, hl, hd⟩ := hc.down
  have h1 : (X.part l t).finish = realPt t₀ := by
    rw [← hd, N63_6Fin.finish_mapK (hc.chart.1.2.mono (by
      rw [N62_7Fin.Slit.line_trace]; rintro _ ⟨y, -, rfl⟩; exact N57_2Fin.clH_half (N47_2FinLaw.cl_iff.2 (by simp)))), N72_7Fin.line_finish]
    exact hc.at_zero
  exact ⟨t₀, by rwa [N60_4Fin.part_finish] at h1⟩

/-- `GoStep'` with `HeldC`. -/
def GoStepC : Prop := ∀ p : ConeProfile, p.good → p.a₀ ≤ p.r → ∀ C, Rig (dual p.K) C → ∃ S : WalkTests, Full (dual p.K) S ∧
  ∃ A : Set DiskPair, (∀ᵐ x ∂markedLaw p, x ∈ A) ∧ ∀ x ∈ A, ∀ y ∈ A, ∀ (s : Side) (X Y : Curve), HeldC C p S x s X → HeldC C p S y s Y →
    ∀ U : Window, restrictField (U ⊓ dWin) (p.signed x) = restrictField (U ⊓ dWin) (p.signed y) →
      ∀ t ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1, X.part 0 t = Y.part 0 v → coneProjection (X.run t) ∈ onSphere U → Ahead X Y t v

/-- **`GoStepC`** from its halves. (ADAPTED COPY of `goStep'_of_halves`.) -/
theorem goStepC_of (h1 : GoOfRid) (h2 : GoRealC) : GoStepC := by
  intro p hp hr C hC
  obtain ⟨S, hS, A, hA, k⟩ := h2 p hp hr
  refine ⟨S, hS, A, hA, fun x hx y hy s X Y hX hY U e t ht v hv e1 hU => ?_⟩
  have hne : ∀ r ∈ Icc (0:ℝ) 1, r ≠ t → X.run t ≠ X.run r := fun r hr' h h' => h (hX.simple (Ioo_subset_Icc_self ht) hr' h').symm
  rcases N7_3Fin.closed_cases (hX.half.2.2 ⟨t, Ioo_subset_Icc_self ht, rfl⟩) with h | h | ⟨z, h⟩
  · exact h1 p hp C hC x y s X Y hX.simple hY.simple U e t ht v hv e1 h hU (hX.inner t ht) (hY.inner v hv)
  · exact absurd (h.trans hX.half.2.1.symm) (hne 1 ⟨zero_le_one, le_rfl⟩ ht.2.ne')
  · refine k C x hx y hy s X Y hX hY U e t ht v hv e1 ⟨z, fun h0 => ?_, h.symm⟩ hU
    refine hne 0 ⟨le_rfl, zero_le_one⟩ ht.1.ne (h.trans (Eq.trans ?_ hX.half.1.symm))
    rw [h0]; exact congrArg pt Complex.ofReal_zero

/-- **Each bank is kept where it joins the old side**, at the critical weight by a corner. -/
def SeamStepC : Prop := ∀ p, Fit p → ∀ C, Rig (dual p.K) C → ∀ S : WalkTests, Full (dual p.K) S → AtCur p S fun x d =>
  ∀ s, ∀ t ∈ Ioo (0 : ℝ) 1, (banks p x s).run t = seam d s → KeptC C p S x s (banks p x s) t

/-- **`SeamStepC`** from its parts. (ADAPTED COPY of `seamStep'_of`.) -/
theorem seamStepC_of (h42 : N72_2Fin.Open42_2L) (b1 : StartRid) (b2 : FootRid) (b3 : CritCorner) : SeamStepC := by
  intro p hp C hC S hS
  have hL : ∀ᵐ x ∂markedLaw p, x.1.fullFusion (markedWord p) (T p x.1) → shape p x (banks p x) → ∀ d : IGBlueprint.ConeCollision, Cur p S x d →
      ∀ t ∈ Ioo (0 : ℝ) 1, (banks p x .left).run t = d.lap.start → KeptC C p S x .left (banks p x .left) t := by
    rcases (N72_3Fin.crit_le hp).lt_or_eq with h | h
    · filter_upwards [facts_all h42 hp hS, b1 p hp h C hC S hS] with x a0 a hf hs d hd t ht e
      obtain ⟨hb, hh⟩ := bank_half hs .left
      refine ⟨a hf hs d hd t ht e, fun y hy => absurd hy (not_real ?_ ?_ y)⟩
      · rw [e]; exact start_disc (a0 hf).good hd h
      · exact fun h0 => ht.1.ne' (hb (Ioo_subset_Icc_self ht) ⟨le_rfl, zero_le_one⟩ (h0.trans hh.1.symm))
    · filter_upwards [b3 p hp h.symm S hS] with x a hf hs d hd t ht e
      have h1 := a hf hs d hd t ht e
      obtain ⟨y, hy⟩ := h1.real
      refine ⟨fun P hP h2 => ?_, fun _ _ => Or.inr (Or.inl h1)⟩
      have h3 : P = (y : ℂ) := OnePoint.coe_injective (h2.symm.trans hy)
      rw [h3] at hP; exact absurd hP (lt_irrefl (0 : ℝ))
  filter_upwards [hL, b2 p hp C hC S hS] with x a b hf hs d hd s t ht e
  cases s with
  | left => exact a hf hs d hd t ht e
  | right =>
    obtain ⟨hb, hh⟩ := bank_half hs .right
    refine ⟨b hf hs d hd t ht e, fun y hy => absurd hy (not_real ?_ ?_ y)⟩
    · rw [e]; obtain ⟨-, -, -, -, -, -, -, -, h4, -⟩ := hd.glu; exact h4
    · exact fun h0 => ht.1.ne' (hb (Ioo_subset_Icc_self ht) ⟨le_rfl, zero_le_one⟩ (h0.trans hh.1.symm))

/-! ### All inner times -/

/-- `Rich'` with a corner at the seam. -/
structure RichC (C : Set Sample) (p : ConeProfile) (S : WalkTests) (x : DiskPair) : Prop where
  facts : Facts p S x
  late : LateF p S x
  rid : ∀ (s : Side) (X : Curve), X.Simple → ∀ t ∈ Ioo (0 : ℝ) 1, SeenP p S x s X t → Rid C p x s X t
  seam : shape p x (banks p x) → ∀ d : IGBlueprint.ConeCollision, Cur p S x d →
    ∀ s, ∀ t ∈ Ioo (0 : ℝ) 1, (banks p x s).run t = seam d s → KeptC C p S x s (banks p x s) t
  inner : shape p x (banks p x) → ∀ d : IGBlueprint.ConeCollision, Cur p S x d →
    ∀ s, ∀ c ∈ Ioo (0 : ℝ) 1, (banks p x s).run c = N72_7Fin.seam d s → ∀ t ∈ Ioo (0 : ℝ) c, Kept C p S x s (banks p x s) t

/-- **At the increasing collision each bank is held** (not random). -/
theorem heldC_of (h : RichC C p S x) (hp : Fit p) (hs : shape p x (banks p x)) (hd : Cur p S x d) (s : Side) : HeldC C p S x s (banks p x s) := by
  obtain ⟨c, hc, e, h1⟩ := tail_follows h.facts.good hp hs hd h.late s
  obtain ⟨hb, hh⟩ := bank_half hs s
  have hk : ∀ t ∈ Ioo (0 : ℝ) 1, KeptC C p S x s (banks p x s) t := fun t ht => by
    rcases lt_trichotomy t c with h2 | rfl | h2
    · exact (h.inner hs d hd s c hc e t ⟨ht.1, h2⟩).toC
    · exact h.seam hs d hd s t ht e
    · have h3 := SeenP.of_seen (seen_of_follows hc.1.le h1 ⟨h2, ht.2⟩)
      exact ⟨h.rid s _ hb t ht h3, fun _ _ => Or.inl h3⟩
  exact ⟨hb, hh, fun t ht => (hk t ht).1, fun t ht => (hk t ht).2⟩

/-- For each full family of tests there is a smaller one which gives `RichC`. -/
theorem richC_ae (h42 : N72_2Fin.Open42_2L) (g1 : RidOfSeen) (s1 : SeamStepC) (s2 : InnerStep') (hp : Fit p) (hC : Rig (dual p.K) C) (hS : Full (dual p.K) S) :
    ∃ S₁ : WalkTests, (∀ b u, S₁ b u ⊆ S b u) ∧ ∀ᵐ x ∂markedLaw p, x.1.fullFusion (markedWord p) (T p x.1) → RichC C p S₁ x := by
  obtain ⟨S₁, hS₁, hR⟩ := g1 p hp.1 C hC
  have h2 := full_inter hS hS₁
  refine ⟨fun b u => S b u ∩ S₁ b u, fun _ _ => inter_subset_left, ?_⟩
  filter_upwards [facts_all h42 hp h2, lateF h42 hp h2, s1 p hp C hC _ h2, s2 p hp C hC _ h2] with x a b c d hf
  exact ⟨a hf, b, fun s X hX t ht h => hR x s X hX t ht (h.mono fun _ _ => inter_subset_right), c hf, d hf⟩

/-- **The banks are held**, with corners. -/
def AllHeldC (C : Set Sample) (p : ConeProfile) : Prop :=
  ∀ S : WalkTests, Full (dual p.K) S → ∀ᵐ x ∂markedLaw p, ∀ s, HeldC C p S x s (banks p x s)

/-- **From the reflected pair to the pair.** -/
theorem HeldC.of_mir {C' : Set Sample} {g : DiskField} (hg : Reflects p x g) (hX : X.Simple) (hXh : halfChord X) (hS : ∀ b u, S' b u ⊆ S b u)
    (hM : ∀ t ∈ Ioo (0 : ℝ) 1, (Rid C' (reflected p) (reverseDriver p x.1, g) s.opp (X.map mirror) t → Rid C p x s X t) ∧
      (SeenP (reflected p) S' (reverseDriver p x.1, g) s.opp (X.map mirror) t → SeenP p S x s X t))
    (h : HeldC C' (reflected p) S' (reverseDriver p x.1, g) s.opp (X.map mirror)) : HeldC C p S x s X := by
  refine ⟨hX, hXh, fun t ht => (hM t ht).1 (h.inner t ht), fun t ht y hy => ?_⟩
  refine (h.real t ht (-y) ?_).imp (hM t ht).2 fun h1 => corAt_mir hg (h1.mono hS)
  rw [Mi.mir_eq, N9_4Fin.mir_run, hy, N8_4Fin.mirror_real]

/-- **For `c < avoid K` each bank is held.** (ADAPTED COPY of `allHeld_of`.) -/
theorem allHeldC_of (h42 : N72_2Fin.Open42_2L) (hO : N72_3Fin.OldStep) (hR : N72_3Fin.RootStep) (g1 : RidOfSeen) (s1 : SeamStepC) (s2 : InnerStep') (s3 : MirStep')
    (hp : Fit p) (hC : Rig (dual p.K) C) : AllHeldC C p := by
  intro S hS
  have hq : ∀ᵐ x ∂markedLaw p, (reflected p).good → ∀ g, Reflects p x g →
      (shape (reflected p) (reverseDriver p x.1, g) (banks (reflected p) (reverseDriver p x.1, g)) ∧
        ((reverseDriver p x.1).fullFusion (markedWord (reflected p)) (T (reflected p) (reverseDriver p x.1)) →
          ∃ C' S', RichC C' (reflected p) S' (reverseDriver p x.1, g) ∧ ∀ (s : Side) (X : Curve), X.Simple → halfChord X →
            HeldC C' (reflected p) S' (reverseDriver p x.1, g) s.opp (X.map mirror) → HeldC C p S x s X)) := by
    by_cases h : (reflected p).good
    · have hf := N72_5Fin.fit_reflected hp h
      obtain ⟨C', hC', hM⟩ := s3 p hp hf C hC
      obtain ⟨S', hS', hM⟩ := hM S hS
      obtain ⟨S₁, hle, hr⟩ := richC_ae h42 g1 s1 s2 hf hC' (full_inter hS' hS)
      filter_upwards [N72_5Fin.mirrorStep p hp hf _ (((N72_6Fin.seamed h42 N72_3Fin.used72 hO hR _ hf).mono fun x hx => hx.1).and hr)] with x hx _ g hg
      refine ⟨(hx g hg).1, fun hu => ⟨C', S₁, (hx g hg).2 hu, fun s X hX hX' h => ?_⟩⟩
      exact h.of_mir hg hX hX' (fun b u a ha => (hle b u ha).2) fun t ht =>
        ⟨(hM x g hg s X hX hX' t ht).1, fun h1 => (hM x g hg s X hX hX' t ht).2 (h1.mono fun b u a ha => (hle b u ha).1)⟩
    · exact ae_of_all _ fun x h' => (h h').elim
  obtain ⟨S₁, hle, hr⟩ := richC_ae h42 g1 s1 s2 hp hC hS
  filter_upwards [N72_6Fin.seamed h42 N72_3Fin.used72 hO hR p hp, hr, hq] with x ⟨h0, h1⟩ h2 h3
  rcases h1 with ⟨a, d, hd, hr, hg⟩ | ⟨a, g, hφ, b1, b2, b3, b4, b5, d, hd, hr, hg⟩
  · have f := h2 a
    exact fun s => (heldC_of f hp h0 ⟨hd, N72_5Fin.old_lap N72_5Fin.lapStep N72_5Fin.tailStep f.facts hd, hg, hr⟩ s).mono hle
  · obtain ⟨h4, h5⟩ := h3 b1 g hφ
    have e : T (reflected p) (reverseDriver p x.1) = collisionTime p x := b2
    obtain ⟨C', S', f, hM⟩ := h5 (by rw [e]; exact b3)
    intro s
    obtain ⟨hb, hh⟩ := bank_half h0 s
    have h6 := heldC_of f (N72_5Fin.fit_reflected hp b1) h4 ⟨hd, N72_5Fin.old_lap N72_5Fin.lapStep N72_5Fin.tailStep f.facts hd, hg, hr⟩ s.opp
    have e1 : banks (reflected p) (reverseDriver p x.1, g) s.opp = (banks p x s).map mirror := by
      have := b5 s.opp
      rwa [show s.opp.opp = s by cases s <;> rfl] at this
    rw [e1] at h6
    exact hM s _ hb hh h6

/-- **The third clause of 72.8** from `GoStepC` and the held banks. (ADAPTED COPY of `local'_of`.) -/
theorem localC_of (hg : GoStepC) (hC : Rig (dual p.K) C) (hp : p.good) (hr : p.a₀ ≤ p.r) (hs : ∀ᵐ x ∂markedLaw p, shape p x (banks p x)) (h1 : AllHeldC C p)
    (h2 : ∀ᵐ x ∂markedLaw p, Starts p x (banks p x)) : LocalClause p := by
  obtain ⟨S, hS, A, hA, hgo⟩ := hg p hp hr C hC
  obtain ⟨c, -, hc⟩ := read_ae hp hr
  refine ⟨{x | x ∈ A ∧ shape p x (banks p x) ∧ (∀ s, HeldC C p S x s (banks p x s)) ∧ Starts p x (banks p x) ∧ Read p c x}, ?_, ?_⟩
  · filter_upwards [hA, hs, h1 S hS, h2, hc] with x a b c d e using ⟨a, b, c, d, e⟩
  · rintro U s x ⟨a1, a2, a3, a4, a5⟩ y ⟨b1, b2, b3, b4, b5⟩ e
    exact code_eq (arm_of a2 s) (arm_of b2 s) (fun h => common a5 b5 a4 b4 h e s) fun t ht v hv e1 h =>
      hgo x a1 y b1 s _ _ (a3 s) (b3 s) U e t ht v hv e1 h

section Inputs

variable (hs : N46_2Fin.Split) (h2 : N34_5Fin.Open34_2) (h3 : N34_5Fin.Open34_3) (h4 : N34_5Fin.Open34_4) (h25 : N43_2Fin.R25.Repaired25_6)
  (h35 : N36_2Fin.Open35_3) (h42 : N47_2Fin.Open42_2) (h46 : N46_3Fin.Open46_1)
include hs h2 h3 h4 h25 h35 h42 h46

/-- **The banks are held**, in both cases of `c`. -/
theorem allHeldC (g1 : RidOfSeen) (s1 : SeamStepC) (s2 : InnerStep') (s3 : MirStep') (hC : Rig (dual p.K) C) (hp : p.good) (hr : p.a₀ ≤ p.r) : AllHeldC C p := by
  by_cases hc : p.c < avoid p.K
  · have h72 := N72_2Fin.n72_2_of h42
    have hu := N72_3Fin.used_of h72
    exact allHeldC_of (N72_2Fin.legal_of_42 h42)
      (N72_3Fin.oldStep_of (N72_3Fin.soundStep_of hu) (N72_3Fin.denseStep_of h72 hu) (N72_3Fin.bandStep_of hu N72_3Fin.lapStep) N72_3Fin.nullStep)
      (N72_3Fin.Roo.rootStep_of hs h2 h3 h4 h25 h35 h42 h46 N72_3Fin.Cfg.cfgStep) g1 s1 s2 s3 ⟨hp, hr, hc⟩ hC
  · exact fun S hS => (allHeld_wide hs h2 h3 h4 h25 h35 h42 h46 g1 hC hp hr (not_lt.1 hc) S hS).mono fun x h s =>
      ⟨(h s).simple, (h s).half, (h s).inner, fun t ht y hy => Or.inl ((h s).real t ht y hy)⟩

/-- **The third clause of 72.8**, from the parts. -/
theorem localClauseC_of (g1 : RidOfSeen) (s0 : GoStepC) (s1 : SeamStepC) (s2 : InnerStep') (s3 : MirStep') (hp : p.good) (hr : p.a₀ ≤ p.r) : LocalClause p := by
  obtain ⟨C, hC⟩ := exists_rig (N47_2Fin.dual_flowing hp.1)
  exact localC_of s0 hC hp hr (shape_ae hs h2 h3 h4 h25 h35 h42 h46 hp hr) (allHeldC hs h2 h3 h4 h25 h35 h42 h46 g1 s1 s2 s3 hC hp hr)
    (starts hs h2 h3 h4 h25 h35 h42 h46 (startStep hs h2 h3 h4 h25 h35 h42 h46) hp hr)

/-- **The fourth clause of 72.8**, from the parts. -/
theorem exitClauseC_of (g1 : RidOfSeen) (s0 : GoStepC) (s1 : SeamStepC) (s2 : InnerStep') (s3 : MirStep') (hp : p.good) (hr : p.a₀ ≤ p.r) : ExitClause p :=
  exit_of hp (low hp hr) (shape_ae hs h2 h3 h4 h25 h35 h42 h46 hp hr) (localClauseC_of hs h2 h3 h4 h25 h35 h42 h46 g1 s0 s1 s2 s3 hp hr)

end Inputs

end IGBlueprint.Lib.N72_8Fin
