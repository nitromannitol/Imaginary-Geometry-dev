import IGBlueprint.Lib.N8_1_ConnectSite
import IGBlueprint.Lib.N8_1_PassCases
import IGBlueprint.Lib.N42_1RootCode
import IGBlueprint.Lib.N8_1_MarkLimits

/-!
# The jumps keep their order under an increasing move (8.1, card 10).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N8_1StageAlign

open IGBlueprint IGBlueprint.Lib N8_2PassPrem N7_3Base
open InteractingSLE InteractingSLE.PiecewiseConstantBoundaryData N42_1RootCode

theorem jump_order {k : ℝ} {w u : Word} {f : ℝ → ℝ} (h0 : f 0 = 0)
    (he : ∀ d, u.atSide d = (w.atSide d).map (fun p => (f p.1,p.2)))
    (ho : StrictMonoOn f (↑w.breaks : Set ℝ))
    {x : ℝ} (hx : x ∈ w.breaks) (p : ℝ → ℝ → Prop)
    (hp : ∀ y ∈ w.breaks, p (f y) (f x) ↔ p y x) :
    let A := (jumpSet (w.heights k) w.breaks).filter (fun y => p y x)
    let B := (jumpSet (u.heights k) u.breaks).filter (fun y => p y (f x))
    ∃ h : B.card = A.card, ∀ i : Fin A.card,
      B.orderEmbOfFin h i = f (A.orderEmbOfFin rfl i) := by
  intro A B
  have hbreaks : u.breaks = w.breaks.image f := by
    have hl : u.left = w.left.map (fun p => (f p.1,p.2)) := he .left
    have hr : u.right = w.right.map (fun p => (f p.1,p.2)) := he .right
    ext y
    simp only [Word.breaks, Finset.mem_insert, Finset.mem_image, List.mem_toFinset, List.mem_map,
      List.mem_append, hl, hr]
    constructor
    · rintro (rfl | ⟨q, (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩), rfl⟩)
      · exact ⟨0, Or.inl rfl, h0⟩
      · exact ⟨p.1, Or.inr ⟨p, Or.inl hp, rfl⟩, rfl⟩
      · exact ⟨p.1, Or.inr ⟨p, Or.inr hp, rfl⟩, rfl⟩
    · rintro ⟨z, (rfl | ⟨p, (hp | hp), rfl⟩), rfl⟩
      · exact Or.inl h0
      · exact Or.inr ⟨(f p.1, p.2), Or.inl ⟨p, hp, rfl⟩, rfl⟩
      · exact Or.inr ⟨(f p.1, p.2), Or.inr ⟨p, hp, rfl⟩, rfl⟩
  have hmem : ∀ y ∈ w.breaks,
      (f y ∈ jumpSet (u.heights k) u.breaks ↔ y ∈ jumpSet (w.heights k) w.breaks) := by
    intro y hy
    obtain ⟨h1, h2⟩ := mark_limits (k := k) h0 he ho hy
    simp only [jumpSet, Finset.mem_filter, h1, h2, hbreaks]
    exact and_congr_left' (iff_of_true (Finset.mem_image_of_mem f hy) hy)
  have himg : B = A.image f := by
    ext z
    simp only [B, A, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hz, hpz⟩
      have hzb : z ∈ u.breaks := (Finset.mem_filter.mp hz).1
      rw [hbreaks] at hzb
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hzb
      exact ⟨y, ⟨(hmem y hy).mp hz, (hp y hy).mp hpz⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hpy⟩, rfl⟩
      have hyb : y ∈ w.breaks := (Finset.mem_filter.mp hy).1
      exact ⟨(hmem y hyb).mpr hy, (hp y hyb).mpr hpy⟩
  have hsub : (A : Set ℝ) ⊆ ↑w.breaks := fun y hy =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).1).1
  have hmono : StrictMonoOn f ↑A := ho.mono hsub
  have hcard : B.card = A.card := by rw [himg, Finset.card_image_of_injOn hmono.injOn]
  refine ⟨hcard, fun i => ?_⟩
  have h := Finset.orderEmbOfFin_unique hcard (f := fun j => f (A.orderEmbOfFin rfl j))
    (fun j => by rw [himg]; exact Finset.mem_image_of_mem _ (A.orderEmbOfFin_mem rfl j))
    (fun a b hab => hmono (A.orderEmbOfFin_mem rfl a) (A.orderEmbOfFin_mem rfl b)
      ((A.orderEmbOfFin rfl).strictMono hab))
  exact (congrFun h i).symm

end IGBlueprint.Lib.N8_1StageAlign
