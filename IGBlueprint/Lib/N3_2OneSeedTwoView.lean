import InteractingSLE.Spec.ZhanGT4.A1EightFinView

set_option autoImplicit false
noncomputable section
open Set
namespace IGBlueprint.Lib.N3_2
open QuantumZipper InteractingSLE InteractingSLE.ZhanGT4 InteractingSLE.ZhanGT4.A1SeedField
open InteractingSLE.ZhanGT4.A1EightFin

/-- Actual protected two-hull driver geometry, independent of any seed
coordinate hypotheses. -/
structure OneSeedViewSetup (H₁ H₂ : Set ℂ) (δ p q dd Tm : ℝ) (W₁ V₂ : ℝ → ℝ) (S Y : ℝ) : Prop where
  pp : IsProtectedPair H₁ H₂ δ p q dd
  cont₁ : Continuous W₁
  zero₁ : W₁ 0 = 0
  pos₁ : 0 < S
  le₁ : S ≤ Tm
  K₁ : fwdHull W₁ S ⊆ H₁
  cont₂ : Continuous V₂
  zero₂ : V₂ 0 = p
  pos₂ : 0 < Y
  le₂ : Y ≤ Tm
  K₂ : fwdHull V₂ Y ⊆ H₂

namespace OneSeedViewSetup

variable {H₁ H₂ : Set ℂ} {δ p q dd Tm : ℝ} {W₁ V₂ : ℝ → ℝ} {S Y : ℝ}
  (h : OneSeedViewSetup H₁ H₂ δ p q dd Tm W₁ V₂ S Y)
include h

/-- The single-rectangle two-curve enclosure (A15's `TwoEncl`, no ordinary marks). -/
theorem twoEncl :
    TwoEncl W₁ V₂ (fun _ : Unit => S) (fun _ : Unit => Y) (fun _ => H₁) (fun _ => H₂) (fun _ => δ) (fun _ => q)
      (fun _ => dd) (Fin.elim0 : Fin 0 → ℝ) Tm where
  cont₁ := h.cont₁
  cont₂ := h.cont₂
  zero₁ := h.zero₁
  hull₁ := fun _ => h.pp.hull₁
  hull₂ := fun _ => h.pp.hull₂
  δpos := fun _ => h.pp.sep_pos
  sep := fun _ => h.pp.sep
  dpos := fun _ => h.pp.rad_pos
  qpos := fun _ => h.pp.prot_pos
  qH := fun _ => h.pp.prot
  pH := fun _ m => Fin.elim0 m
  pinj := fun m => Fin.elim0 m
  start₂ := fun _ => by rw [h.zero₂]; exact h.pp.src
  qW := fun _ => by rw [h.zero₂]; exact h.pp.prot_lt
  S₁pos := fun _ => h.pos₁
  S₂pos := fun _ => h.pos₂
  S₁le := fun _ => h.le₁
  S₂le := fun _ => h.le₂
  K₁ := fun _ => h.K₁
  K₂ := fun _ => h.K₂

/-- **The column view at every height `t ≤ Y`**: the canonical image data up to the horizon `S`, with the frozen tip
`V₂ t` alive for the image chain. -/
theorem sOwn {t : ℝ} (ht : t ∈ Icc (0 : ℝ) Y) :
    OwnData W₁ (fwdHull V₂ t) (frzChart V₂ t) S (sSelA W₁ V₂ (fun _ : Unit => S) (fun _ : Unit => Y) t)
        (sSelW W₁ V₂ (fun _ : Unit => S) (fun _ : Unit => Y) t) ∧
      ∃ v, IsForwardSol (sSelW W₁ V₂ (fun _ : Unit => S) (fun _ : Unit => Y) t) ((V₂ t : ℝ) : ℂ)
        (sSelA W₁ V₂ (fun _ : Unit => S) (fun _ : Unit => Y) t S) v := by
  obtain ⟨-, hown, htip, -⟩ := h.twoEncl.sView_encl () ht
  rw [stairH_unit h.pos₁.le ht.2] at hown htip
  exact ⟨hown, htip⟩

/-- **The opposite view at every own time `u ≤ S`** (coordinates translated by `−p`): the canonical image data up to
the horizon `Y`, with the frozen small tip `W₁ u − p` alive for the image chain. -/
theorem tOwn {u : ℝ} (hu : u ∈ Icc (0 : ℝ) S) :
    OwnData (fun s => V₂ s - V₂ 0) (fwdHull (fun s => W₁ s - V₂ 0) u) (frzChart (fun s => W₁ s - V₂ 0) u) Y
        (tSelA W₁ V₂ (fun _ : Unit => S) (fun _ : Unit => Y) u)
        (tSelW W₁ V₂ (fun _ : Unit => S) (fun _ : Unit => Y) u) ∧
      ∃ v, IsForwardSol (tSelW W₁ V₂ (fun _ : Unit => S) (fun _ : Unit => Y) u) ((W₁ u - V₂ 0 : ℝ) : ℂ)
        (tSelA W₁ V₂ (fun _ : Unit => S) (fun _ : Unit => Y) u Y) v := by
  obtain ⟨-, hown, htip, -⟩ := h.twoEncl.tView_encl () hu
  rw [stairH_unit h.pos₂.le hu.2] at hown htip
  exact ⟨hown, htip⟩

/-- **The two-view rectangle** of the canonical selections. -/
theorem twoViewRect :
    TwoViewRect W₁ V₂ S Y (sSelA W₁ V₂ (fun _ : Unit => S) (fun _ : Unit => Y))
      (sSelW W₁ V₂ (fun _ : Unit => S) (fun _ : Unit => Y)) (tSelA W₁ V₂ (fun _ : Unit => S) (fun _ : Unit => Y))
      (tSelW W₁ V₂ (fun _ : Unit => S) (fun _ : Unit => Y)) :=
  h.twoEncl.twoViewRect ()

end OneSeedViewSetup

end IGBlueprint.Lib.N3_2
