import IGBlueprint.Lib.N27_1HalfData
import IGBlueprint.Lib.N26_1ShiftInvariance
import IGBlueprint.Lib.N21_2

/-! Node 27.1, piece 1.09: the launch data after an index shift. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib LQGMetric
open N25_6


theorem opening_word_shift (w v ρ : ℝ) (n : ℤ) (z : ℂ) (R x c : ℝ)
    (hc : ∀ y, cis (y - c) = cis y) :
    ({a := ⟨w - c, [(v - c, ρ, n)]⟩, z := z, R := R, x := x} : Opening).word =
      ({a := ⟨w, [(v, ρ, n)]⟩, z := z, R := R, x := x} : Opening).word := by
  have hpole : ({a := ⟨w - c, [(v - c, ρ, n)]⟩, z := z, R := R, x := x} : Opening).poleImage =
      ({a := ⟨w, [(v, ρ, n)]⟩, z := z, R := R, x := x} : Opening).poleImage := by
    simp only [Opening.poleImage, hc]
  have hpiv : ({a := ⟨w - c, [(v - c, ρ, n)]⟩, z := z, R := R, x := x} : Opening).pivot =
      ({a := ⟨w, [(v, ρ, n)]⟩, z := z, R := R, x := x} : Opening).pivot := by
    unfold Opening.pivot
    rw [hpole]
    congr 1
    funext y
    have e : cis (w - c + y) = cis (w + y) := by
      rw [show w - c + y = w + y - c by ring, hc]
    simp only [e]
  unfold Opening.word
  rw [hpiv]
  have hloc : ∀ i : Fin 1,
      ({a := ⟨w - c, [(v - c, ρ, n)]⟩, z := z, R := R, x := x} : Opening).location i =
      ({a := ⟨w, [(v, ρ, n)]⟩, z := z, R := R, x := x} : Opening).location i := by
    intro i
    obtain rfl := Subsingleton.elim i 0
    show (Opening.inv _ (cis (v - c))).re = (Opening.inv _ (cis v)).re
    unfold Opening.inv
    rw [hpole, hc]
  have hgap : ∀ i : Fin 1, CircleWord.gap ⟨w - c, [(v - c, ρ, n)]⟩ i =
      CircleWord.gap ⟨w, [(v, ρ, n)]⟩ i := by
    intro i
    obtain rfl := Subsingleton.elim i 0
    show v - c + 2*π*(n : ℝ) - (w - c) = v + 2*π*(n : ℝ) - w
    ring
  have hρ : ∀ i : Fin 1, CircleWord.ρ ⟨w - c, [(v - c, ρ, n)]⟩ i =
      CircleWord.ρ ⟨w, [(v, ρ, n)]⟩ i := by
    intro i
    obtain rfl := Subsingleton.elim i 0
    rfl
  have h1 : List.ofFn (fun i : (⟨w - c, [(v - c, ρ, n)]⟩ : CircleWord).Idx => i) =
      [(0 : Fin 1)] := rfl
  have h2 : List.ofFn (fun i : (⟨w, [(v, ρ, n)]⟩ : CircleWord).Idx => i) = [(0 : Fin 1)] := rfl
  simp only [h1, h2, List.reverse_cons, List.reverse_nil, List.nil_append, List.filter_cons,
    List.filter_nil, hgap, hρ, hloc]
  split_ifs <;> simp [hloc, hρ]

namespace Q025

theorem shiftLaunch {b : PlaneRay} {t k : ℝ} {f : ℂ → ℂ} {a : ℂ → ℝ}
    (hl : LaunchData b t k f a) (j : ℤ) :
    LaunchData (b.addIndex j) t k f (fun z => a z + (j : ℝ)*fullTurn) := by
  obtain ⟨hm, hX, hrec, o, r₁, g, Gd, R, δ, θ, ho, hv, hu, hr₁, hmk, hR, hgd, hgi, hgm, hgc,
    hGd, heq, hnorm, hGd0, hfg, hfc, hfm, hδc, hδa, hθ, hδt, hθt, ha, hgj, hder⟩ := hl
  set c : ℝ := (j : ℝ)*fullTurn with hcdef
  have hcis : ∀ y, cis (y - c) = cis y := by
    intro y
    have h := N26_1.cis_add_int_fullTurn (y - c) j
    rw [← hcdef, sub_add_cancel] at h
    exact h.symm
  obtain ⟨⟨ow, odata⟩, oz, oR, ox⟩ := o
  have ho' := ho
  simp only [PlaneRay.lifted, CircleWord.reciprocal, CircleWord.mk.injEq] at ho'
  obtain ⟨rfl, rfl⟩ := ho'
  set ρ : ℝ := (Seed.flow k 0 0).ρ with hρdef
  have hword := opening_word_shift (-b.U t) (-b.V t) ρ 1 oz oR ox c hcis
  have hpole : ({a := ⟨-b.U t - c, [(-b.V t - c, ρ, 1)]⟩, z := oz, R := oR, x := ox} :
      Opening).poleImage =
      ({a := ⟨-b.U t, [(-b.V t, ρ, 1)]⟩, z := oz, R := oR, x := ox} : Opening).poleImage := by
    simp only [Opening.poleImage, hcis]
  have hgap : ∀ i : Fin 1, CircleWord.gap ⟨-b.U t - c, [(-b.V t - c, ρ, 1)]⟩ i =
      CircleWord.gap ⟨-b.U t, [(-b.V t, ρ, 1)]⟩ i := by
    intro i
    obtain rfl := Subsingleton.elim i 0
    show -b.V t - c + 2*π*((1:ℤ) : ℝ) - (-b.U t - c) = -b.V t + 2*π*((1:ℤ) : ℝ) - -b.U t
    ring
  have hpiv : ({a := ⟨-b.U t - c, [(-b.V t - c, ρ, 1)]⟩, z := oz, R := oR, x := ox} :
      Opening).pivot =
      ({a := ⟨-b.U t, [(-b.V t, ρ, 1)]⟩, z := oz, R := oR, x := ox} : Opening).pivot := by
    unfold Opening.pivot
    rw [hpole]
    congr 1
    funext y
    have e : cis (-b.U t - c + y) = cis (-b.U t + y) := by
      rw [show -b.U t - c + y = -b.U t + y - c by ring, hcis]
    simp only [e]
  refine ⟨hm, hX, hrec,
    ⟨⟨-b.U t - c, [(-b.V t - c, ρ, 1)]⟩, oz, oR, ox⟩, r₁, g, Gd, R, fun z => δ z - c,
    fun z => θ z - c, ?_, ?_, ?_, hr₁, ?_, hR, hgd, hgi, hgm, hgc, hGd, heq, hnorm, ?_, hfg, hfc,
    hfm, hδc.sub continuousOn_const, ?_, ?_, ?_, ?_, ?_, hgj, hder⟩
  · show (⟨-b.U t - c, [(-b.V t - c, ρ, 1)]⟩ : CircleWord) =
      CircleWord.reciprocal (-(b.U t + c)) (-(b.U t + c + b.X t)) ρ
    unfold CircleWord.reciprocal PlaneRay.V
    congr 1
    · ring
    · congr 2
      ring
  · obtain ⟨hlegal, h1, h2, h3, h4, h5⟩ := hv
    refine ⟨?_, h1, h2, fun i => ?_, h4, ?_⟩
    · refine ⟨⟨fun i i' _ => le_of_eq ?_, fun i => ?_⟩, fun x hx => ?_⟩
      · rw [Subsingleton.elim (α := Fin 1) i i']
      · exact (hgap i).symm ▸ hlegal.1.2 i
      · have h := hlegal.2 x hx
        have e1 : ∀ i : Fin 1, CircleWord.ρ ⟨-b.U t - c, [(-b.V t - c, ρ, 1)]⟩ i =
            CircleWord.ρ ⟨-b.U t, [(-b.V t, ρ, 1)]⟩ i := fun i => by
          obtain rfl := Subsingleton.elim i 0
          rfl
        constructor
        · refine lt_of_lt_of_eq h.1 (Finset.sum_congr rfl fun i _ => ?_)
          rw [show CircleWord.gap ⟨-b.U t - c, [(-b.V t - c, ρ, 1)]⟩ i = _ from hgap i]
          obtain rfl := Subsingleton.elim (α := Fin 1) i 0
          rfl
        · refine lt_of_lt_of_eq h.2 (Finset.sum_congr rfl fun i _ => ?_)
          rw [show CircleWord.gap ⟨-b.U t - c, [(-b.V t - c, ρ, 1)]⟩ i = _ from hgap i]
          obtain rfl := Subsingleton.elim (α := Fin 1) i 0
          rfl
    · have h := h3 i
      obtain rfl := Subsingleton.elim (α := Fin 1) i 0
      rw [hpole]
      show cis (-b.V t - c) ≠ _
      rw [hcis]
      exact h
    · rw [hword]
      exact h5
  · intro i
    have h := hu i
    obtain rfl := Subsingleton.elim (α := Fin 1) i 0
    rw [show CircleWord.gap ⟨-b.U t - c, [(-b.V t - c, ρ, 1)]⟩ (0 : Fin 1) = _ from hgap 0, hpiv]
    exact h
  · rw [hword]
    exact hmk
  · show Gd 0 = cis (-b.U t - c)
    rw [hcis]
    exact hGd0
  · intro z hz
    obtain ⟨h0, h1⟩ := hδa z hz
    refine ⟨h0, ?_⟩
    rw [hcis]
    exact h1
  · refine ⟨hθ.1.sub continuousOn_const, fun z hz => ?_⟩
    obtain ⟨h0, h1⟩ := hθ.2 z hz
    refine ⟨h0, ?_⟩
    rw [hcis]
    exact h1
  · exact hδt.sub_const c
  · have h := hθt.sub_const c
    rwa [show -b.U t + π/2 - c = -b.U t - c + π/2 by ring] at h
  · intro z hz
    have e : exteriorPhase (b.addIndex j) t (f z) = exteriorPhase b t (f z) := rfl
    show a z + c = exteriorPhase (b.addIndex j) t (f z) - 2 * (δ z - c) + (θ z - c)
    rw [e, ha z hz]
    ring

end Q025

end IGBlueprint.Lib.N27_1
