import IGBlueprint.Lib.N47_3FinTal
import IGBlueprint.Lib.N47_3FinRet

/-!
# Node 47.3, `ContStep`: the tests of the program, and paths in two coordinates

`aimed_of`: the tests of the plan of a program are the first visits of the targets of the program. `common_iff`: common pieces of two paths and of their
images.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N47_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N47_2Fin (runOf Seen)
open IGBlueprint.Lib.N62_8Fin (Sample)
open IGBlueprint.Lib.N59_1Fin (arc_eq arc_image arc_run)

local notation "𝕀" => unitInterval

variable {k : ℝ} {C : Set Sample} {b : Steps} {r : ℝ} {c : Outward} {ω : HField} {p : HitProgram} {D : HitBook} {F₀ G : SphereMap}

theorem aimed_of (hF₀ : ContinuousOn F₀ (closure half)) (hG : ∀ q, F₀ q = G (translate (r : ℂ) q))
    (hl : ∀ z : HP, pt (mv c.log z) = c.state.chart (pt z)) (h : Prg k C b r (after (planOf p D F₀) c.log) c ω) :
    Aimed k r (after (planOf p D F₀) c.log) c fun j => {q | G q ∈ p.aim D j} := by
  intro n i hd hidx
  set x := runOf k (after (planOf p D F₀) c.log) c n with hx
  have hj : x.index < p.letters.length := by
    have := (List.getElem?_eq_some_iff.1 hidx).1
    rwa [after_length, planOf_length] at this
  have hi : i = shiftT c.log (hitTurn F₀ (p.aim D x.index) (p.letters[x.index]?.getD 0 - π)) := by
    have h1 := hidx
    rw [after_get, planOf_get hj] at h1
    exact (Option.some.inj h1).symm
  subst hi
  have hgeo := ((h.st n).live hd).1.geo
  have hc := h.fit.geo
  have hΓ : ContinuousOn (fun z : ℂ => F₀ (c.state.chart (x.state.chart (pt z)))) {z | 0 ≤ z.im} := by
    have h1 : ContinuousOn (fun q => F₀ (c.state.chart q)) (closure half) := hF₀.comp hc.cont hc.maps
    have h2 : ContinuousOn (fun z : ℂ => x.state.chart (pt z)) {z | 0 ≤ z.im} :=
      hgeo.cont.comp OnePoint.continuous_coe.continuousOn fun z hz => mem_cl hz
    exact h1.comp h2 fun z hz => hgeo.maps (mem_cl hz)
  have hGG : ∀ z : HP, logG F₀ (c.log ++ x.log) z = F₀ (c.state.chart (x.state.chart (pt z))) := fun z => by
    unfold logG
    have h1 : pt (mv x.log z) = x.state.chart (pt z) := mv_run h.path n hd z
    rw [mv_append, hl, h1]
  have hlog : Continuous (logG F₀ (c.log ++ x.log)) := continuous_logG (hF₀.mono subset_closure) _
  refine ⟨fun hr t => ?_, fun s t => ?_⟩
  · have hg := h.launch n _ hidx hr
    show robT (p.aim D x.index) (logG F₀ (c.log ++ x.log)) _ ≤ t ↔ _
    rw [robT_le hlog, hitBy_iff (aim_closed p D _) hΓ hGG (Good.cont hg).2 (eta_im hg.ok.reg)]
    simp only [hG]; exact Iff.rfl
  · show robT (p.aim D x.index) (logG F₀ (c.log ++ x.log)) _ ≤ t ↔ _
    rw [robT_le hlog, hitBy_iff (X := fun t : ℝ≥0 => ((s.sign * t : ℝ) : ℂ)) (aim_closed p D _) hΓ hGG (by fun_prop) (fun t => by simp)]
    simp only [hG]; exact Iff.rfl

/-- The image of an arc. -/
theorem seen_arc {A Z : Curve} {σ : ℝ → ℝ} (hσ : Seen A Z G σ) {t t' : ℝ} (ht : t ∈ 𝕀) (ht' : t' ∈ 𝕀) (hle : t ≤ t') :
    Z.run '' Icc (σ t) (σ t') = G '' (A.run '' Icc t t') := by
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ := intermediate_value_Icc hle hσ.cont.continuousOn hx
    exact ⟨_, ⟨y, hy, rfl⟩, (hσ.run y ⟨ht.1.trans hy.1, hy.2.trans ht'.2⟩).symm⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    have hy' : y ∈ 𝕀 := ⟨ht.1.trans hy.1, hy.2.trans ht'.2⟩
    exact ⟨σ y, ⟨hσ.mono.monotoneOn ht hy' hy.1, hσ.mono.monotoneOn hy' ht' hy.2⟩, hσ.run y hy'⟩

/-- Common pieces of two paths and of their images. -/
theorem common_iff {A B Z Y : Curve} {σ ρ : ℝ → ℝ} {S : Set Sph} (hG : InjOn G S) (hA : A.Simple) (hB : B.Simple) (hZ : Z.Simple) (hY : Y.Simple)
    (hAS : A.trace ⊆ S) (hBS : B.trace ⊆ S) (hσ : Seen A Z G σ) (hρ : Seen B Y G ρ) {t t' v v' : ℝ} (ht : 0 ≤ t) (htt : t < t') (ht' : t' ≤ 1)
    (hv : 0 ≤ v) (hvv : v < v') (hv' : v' ≤ 1) : Z.part (σ t) (σ t') = Y.part (ρ v) (ρ v') ↔ A.part t t' = B.part v v' := by
  have m1 : t ∈ 𝕀 := ⟨ht, htt.le.trans ht'⟩
  have m2 : t' ∈ 𝕀 := ⟨ht.trans htt.le, ht'⟩
  have n1 : v ∈ 𝕀 := ⟨hv, hvv.le.trans hv'⟩
  have n2 : v' ∈ 𝕀 := ⟨hv.trans hvv.le, hv'⟩
  have p : ∀ {A Z : Curve} {σ : ℝ → ℝ} {t : ℝ}, Seen A Z G σ → t ∈ 𝕀 → σ t ∈ 𝕀 := fun hσ h =>
    ⟨hσ.zero ▸ hσ.mono.monotoneOn ⟨le_rfl, zero_le_one⟩ h h.1, hσ.one ▸ hσ.mono.monotoneOn h ⟨zero_le_one, le_rfl⟩ h.2⟩
  have l1 := hσ.mono m1 m2 htt
  have l2 := hρ.mono n1 n2 hvv
  have hsub : ∀ {A : Curve} {t t' : ℝ}, A.trace ⊆ S → t ∈ 𝕀 → t' ∈ 𝕀 → A.run '' Icc t t' ⊆ S := by
    rintro A t t' h h1 h2 _ ⟨x, hx, rfl⟩; exact h ⟨x, ⟨h1.1.trans hx.1, hx.2.trans h2.2⟩, rfl⟩
  constructor
  · intro h
    refine arc_eq hA hB ht htt ht' hv hvv hv' ?_ ?_
    · refine hG (hAS ⟨t, m1, rfl⟩) (hBS ⟨v, n1, rfl⟩) ?_
      rw [← hσ.run t m1, ← hρ.run v n1]; exact (arc_run h).1
    · have h1 := arc_image (p hσ m1).1 l1.le (p hσ m2).2 (p hρ n1).1 l2.le (p hρ n2).2 h
      rw [seen_arc hσ m1 m2 htt.le, seen_arc hρ n1 n2 hvv.le] at h1
      exact (hG.image_eq_image_iff (hsub hAS m1 m2) (hsub hBS n1 n2)).1 h1
  · intro h
    refine arc_eq hZ hY (p hσ m1).1 l1 (p hσ m2).2 (p hρ n1).1 l2 (p hρ n2).2 ?_ ?_
    · rw [hσ.run t m1, hρ.run v n1, (arc_run h).1]
    · rw [seen_arc hσ m1 m2 htt.le, seen_arc hρ n1 n2 hvv.le, arc_image ht htt.le ht' hv hvv.le hv' h]

end IGBlueprint.Lib.N47_3Fin
