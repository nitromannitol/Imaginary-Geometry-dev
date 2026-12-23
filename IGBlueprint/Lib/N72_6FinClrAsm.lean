import IGBlueprint.Lib.N72_6FinClrCar
import IGBlueprint.Lib.N72_6FinClrNea
import IGBlueprint.Lib.N72_6FinClrMir
import IGBlueprint.Lib.N72_6FinWlk
import IGBlueprint.Lib.N72_6FinGen
import IGBlueprint.Lib.N72_7FinOldA

/-!
# Node 72.6: `ReadStep` from the parts before the seam

`beyond_rd`: beyond the seam the banks give the right values, from the clear walks of 72.7 (`banks_clear`). `before_rd`: before the seam, from `ShiftStep` and `AnchorStep`.
`near_ae`: both, for both collisions, with `mirRead`. `readStep_of_seam`: **`ReadStep`** from the ground inputs and the two parts. `ClearAt` is not used.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T reflected reverseDriver collisionTime flipB)
open IGBlueprint.Lib.N72_5Fin (Reflects)
open IGBlueprint.Lib.N72_7Fin (Cur seam banks_clear)

variable {p : ConeProfile} {x : DiskPair}

/-- What `ShiftStep` and `AnchorStep` say of one sample. -/
structure Bef (p : ConeProfile) (x : DiskPair) : Prop where
  shift : shape p x (banks p x) → ∀ d : IGBlueprint.ConeCollision, d.record p x → glued d p x → N72_3Fin.Rec4.Rt p d → ∃ m : ℝ, ∀ s, ∀ c ∈ Ioo (0 : ℝ) 1,
    (banks p x s).run c = seam d s → ∃ E : Set ℝ, E.Countable ∧ ∀ t ∈ Ioo 0 c, t ∉ E → Rd m p x (banks p x) s t
  anch : shape p x (banks p x) → ∀ d : IGBlueprint.ConeCollision, d.record p x → glued d p x → N72_3Fin.Rec4.Rt p d → ∃ s, ∃ c ∈ Ioo (0 : ℝ) 1,
    (banks p x s).run c = seam d s ∧ ¬ {t ∈ Ioo 0 c | Anch p x (banks p x) s t}.Countable

theorem bef_ae (h1 : ShiftStep) (h2 : AnchorStep) (hp : Fit p) : ∀ᵐ x ∂markedLaw p, x.1.fullFusion (markedWord p) (T p x.1) → Bef p x := by
  filter_upwards [h1 p hp, h2 p hp] with x a b hf
  exact ⟨a hf, b hf⟩

/-- **Before the seam** (not random). -/
theorem before_rd (h : Bef p x) (hs : shape p x (banks p x)) {d : IGBlueprint.ConeCollision} (hd : d.record p x) (hg : glued d p x) (hr : N72_3Fin.Rec4.Rt p d)
    (s : Side) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) (e : (banks p x s).run c = seam d s) : RdOn p x (banks p x) s 0 c := by
  obtain ⟨m, hm⟩ := h.shift hs d hd hg hr
  obtain ⟨s', c', hc', e', hu⟩ := h.anch hs d hd hg hr
  obtain ⟨E', hE', h1⟩ := hm s' c' hc' e'
  have hm0 : m = 0 := by
    by_contra hne
    exact hu (hE'.mono fun t ht => by_contra fun hn => hne (zero_of_anch (h1 t ht.1 hn) ht.2))
  subst hm0
  exact hm s c hc e

/-- **Beyond the seam** (not random). -/
theorem beyond_rd (hp : p.good) (hs : shape p x (banks p x)) (s : Side) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) {E : Set ℝ} (hE : E.Countable)
    (h : ∀ t ∈ Ioo c 1, t ∉ E → ∃ l ∈ Ioo (0 : ℝ) t, ∃ r ∈ Ioo t 1, Clear p (tameWalk (dual p.K)) x (s.θ+π) (banks p x s) l r) :
    RdOn p x (banks p x) s c 1 :=
  rdOn_cover hE (fun t ht hn => by
    obtain ⟨l, hl, r, hr, hcl⟩ := h t ht hn
    exact ⟨l, r, hl.2, hr.1, carry_rd p hp x _ hs s l r hl.1 (hl.2.trans hr.1) hr.2 hcl⟩) hc.1.le le_rfl

/-- **The whole bank at the increasing collision** (not random). -/
theorem whole_rd (hp : p.good) (h : Bef p x) (hs : shape p x (banks p x)) (hb : N72_7Fin.BeyondSeam (tameWalk (dual p.K)) p x) (s : Side) : RdOn p x (banks p x) s 0 1 := by
  obtain ⟨d, hd, h1⟩ := hb
  obtain ⟨c, hc, e, E, hE, h2⟩ := h1 s
  exact rdOn_glue (before_rd h hs hd.rcd hd.glu hd.root s hc e) (beyond_rd hp hs s hc hE h2)

/-- **Almost surely the banks give the right values.** -/
theorem near_ae (h42 : N72_2Fin.Open42_2L) (hO : N72_3Fin.OldStep) (hR : N72_3Fin.RootStep) (s1 : ShiftStep) (s2 : AnchorStep) (hp : Fit p) :
    ∀ᵐ x ∂markedLaw p, ∀ s, RdOn p x (banks p x) s 0 1 := by
  have hq : ∀ᵐ x ∂markedLaw p, (reflected p).good → ∀ g, Reflects p x g →
      shape (reflected p) (reverseDriver p x.1, g) (banks (reflected p) (reverseDriver p x.1, g)) ∧
        ((reverseDriver p x.1).fullFusion (markedWord (reflected p)) (T (reflected p) (reverseDriver p x.1)) → Bef (reflected p) (reverseDriver p x.1, g)) := by
    by_cases h : (reflected p).good
    · have hf := N72_5Fin.fit_reflected hp h
      filter_upwards [N72_5Fin.mirrorStep p hp hf _ (((seamed h42 N72_3Fin.used72 hO hR _ hf).mono fun x hx => hx.1).and (bef_ae s1 s2 hf))] with x hx _ using hx
    · exact ae_of_all _ fun x h' => (h h').elim
  filter_upwards [seamed h42 N72_3Fin.used72 hO hR p hp, banks_clear h42 hO hR p hp _ (tame_full walkStep hp.1.1), bef_ae s1 s2 hp, hq] with x ⟨h0, _⟩ h1 h2 h3 s
  rcases h1 with ⟨a, hb⟩ | ⟨a, g, hφ, b1, b2, b3, b4, b5, hb⟩
  · exact whole_rd hp.1 (h2 a) h0 hb s
  · obtain ⟨h4, h5⟩ := h3 b1 g hφ
    have e : T (reflected p) (reverseDriver p x.1) = collisionTime p x := b2
    obtain ⟨E, hE, h6⟩ := whole_rd b1 (h5 (by rw [e]; exact b3)) h4 hb s.opp
    have e1 : banks (reflected p) (reverseDriver p x.1, g) = flipB (banks p x) := funext b5
    rw [e1] at h4 h6
    exact ⟨E, hE, fun t ht hn => Mir.mirRead p hp x g hφ _ h0 h4 s t (h6 t ht hn)⟩

section Inputs

variable (hs : N46_2Fin.Split) (h2 : N34_5Fin.Open34_2) (h3 : N34_5Fin.Open34_3) (h4 : N34_5Fin.Open34_4) (h25 : N43_2Fin.R25.Repaired25_6)
  (h35 : N36_2Fin.Open35_3) (h42 : N47_2Fin.Open42_2) (h46 : N46_3Fin.Open46_1)
include hs h2 h3 h4 h25 h35 h42 h46

/-- **`ReadStep`** from the ground inputs and the parts before the seam. -/
theorem readStep_of_seam (s1 : ShiftStep) (s2 : AnchorStep) : ReadStep := fun p hp => by
  have h72 := N72_2Fin.n72_2_of h42
  have hu := N72_3Fin.used_of h72
  have hO := N72_3Fin.oldStep_of (N72_3Fin.soundStep_of hu) (N72_3Fin.denseStep_of h72 hu) (N72_3Fin.bandStep_of hu N72_3Fin.lapStep) N72_3Fin.nullStep
  have hR := N72_3Fin.Roo.rootStep_of hs h2 h3 h4 h25 h35 h42 h46 N72_3Fin.Cfg.cfgStep
  have h42' := N72_2Fin.legal_of_42 h42
  exact readAt_of_near genStep hp.1 ((seamed h42' N72_3Fin.used72 hO hR p hp).mono fun x hx => hx.1) (near_ae h42' hO hR s1 s2 hp)

end Inputs

end IGBlueprint.Lib.N72_6Fin
