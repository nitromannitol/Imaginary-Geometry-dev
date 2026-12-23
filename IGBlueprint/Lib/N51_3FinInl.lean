import IGBlueprint.Lib.N51_3FinOrd

/-!
# Node 51.3: a component is filled without interruption, in one cell

`order_in`: the block of the cell of `z i` is the image of a curve `F` with blocks. Let the time `s` be in this block, and let `z i`, `z j` be in one
component of the half-plane off the curve at the time `s`. Then each seed which is visited between them is in this component.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N51_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N17_3Fin (Clocked)
open IGBlueprint.Lib.N36_2Fin (Past Sv isClosed_past past_mono)
open IGBlueprint.Lib.N49_2Fin (half_of_img)
open IGBlueprint.Lib.N51_1Fin.Tre (trace_past)

local notation "I" => unitInterval

namespace Brs

variable {Z X : Curve} {t : ℕ → ℝ} {C : ℕ → Region} {b : ℕ → Curve} {T : ℝ → ℝ} {S : Set Sph} {B : Sph → Curve} {e : BoundaryList} {v : Curve → ℝ}
  {c : ℕ → Curve} {a : ℕ → ℝ} {z : ℕ → ℂ} (h : Brs Z t C b X T S B e v c a z)
include h

theorem csub (i : ℕ) : C i ⊆ half := by rw [h.cell i]; exact fun _ hx => (N51_1Fin.Tre.atPoint_sub hx).1

theorem cmem (i : ℕ) : pt (z i) ∈ C i := by rw [h.cell i]; exact (h.sit i).cut.mem

theorem order_in {s : ℝ} (hs : s ∈ I) {i j k : ℕ} (hTi : T s = t i) (hni : pt (z i) ∉ Past X s) (hnk : pt (z k) ∉ Past X s)
    (hij : pt (z j) ∈ Sv (Past X s) (pt (z i))) (hk : pt (z k) ∈ C i) {f : SphereMap} {F : Curve} {φ : ℝ → ℝ} (hf : Extended f half (C i))
    (hb : b i = F.map f) (hF : F.trace = closure half) (hφ : Clocked (F.map f) (f ∘ F.run) φ) (hφ' : StrictMonoOn φ I) (hbl : F.blocks half)
    (hlt : X.firstIn (C i) < X.lastIn (C i)) {p q r : ℝ} (hp : p ∈ I) (hq : q ∈ I) (hr : r ∈ I) (hp' : X.run p = pt (z i)) (hq' : X.run q = pt (z k))
    (hr' : X.run r = pt (z j)) (hpq : p ≤ q ∧ q ≤ r ∨ r ≤ q ∧ q ≤ p) : pt (z k) ∈ Sv (Past X s) (pt (z i)) := by
  have hP := isClosed_past X s
  obtain ⟨g1, g2, g3⟩ := h.flt.rng i
  have hU := h.csub i
  have hbf : ∀ s, 0 ≤ s → s < X.firstIn (C i) → X.run s ∉ C i := fun s h5 h6 h7 =>
    absurd (csInf_le ⟨0, fun _ h' => h'.1.1⟩ (show s ∈ X.inRegion (C i) from ⟨⟨h5, h6.le.trans (g2.trans g3)⟩, h7⟩)) (not_le.2 h6)
  obtain ⟨R, hR, hR'⟩ := exists_tail hf hU g1 hlt g3 hF.subset ((h.flt.block i).2.1.trans hb) hbf hφ
  -- the past contains the cut
  have hcut : Past (c i) (a i) ⊆ Past X s := by
    refine ((h.sit i).past_sub ⟨(h.sit i).pos.le, le_rfl⟩).trans ?_
    rw [← h.pos i, ← hTi]; exact h.flt.sup hs
  have con : ∀ y ∈ C i, ∀ A : Set Sph, IsPreconnected A → y ∈ A → A ⊆ half \ Past X s → A ⊆ C i := by
    intro y hy A hA hm hAs
    rw [h.cell i] at hy ⊢
    rw [show ((c i).part 0 (a i)).atPoint (z i) = connectedComponentIn (half \ ((c i).part 0 (a i)).trace) y from connectedComponentIn_eq hy]
    refine hA.subset_connectedComponentIn hm fun x hx => ⟨(hAs hx).1, fun h' => (hAs hx).2 (hcut ?_)⟩
    rwa [trace_past _ (h.sit i).mem] at h'
  have himg : f '' half = C i := hf.1.2.2.1.image_eq
  have hin := hf.1.2.2.1.injOn
  have hsb := ((h.flt.block i).2.2 s hs).1 hTi
  obtain ⟨ρ, hρ, hρs⟩ := hR.right s hsb
  have pre : ∀ y ∈ C i, ∃ w ∈ H, f (pt w) = y := fun y hy => by
    obtain ⟨_, ⟨w, hw, rfl⟩, e'⟩ := himg.symm.subset hy; exact ⟨w, hw, e'⟩
  obtain ⟨vi, hvi, ei⟩ := pre _ (h.cmem i)
  obtain ⟨vk, hvk, ek⟩ := pre _ hk
  have csv : ∀ w ∈ H, f (pt w) ∈ C i → (f (pt w) ∈ Past X s ↔ pt w ∈ Past F ρ) ∧ (pt w ∉ Past F ρ → Sv (Past X s) (f (pt w)) = f '' Sv (Past F ρ) (pt w)) :=
    fun w hw hwC => chart_sv hf hU hP (isClosed_past F ρ) (hR.past ρ s hρs) hw (con _ hwC)
  obtain ⟨i1, i2⟩ := csv vi hvi (ei ▸ h.cmem i)
  obtain ⟨k1, k2⟩ := csv vk hvk (ek ▸ hk)
  have hni' : pt vi ∉ Past F ρ := fun h' => hni (ei ▸ i1.2 h')
  have hnk' : pt vk ∉ Past F ρ := fun h' => hnk (ek ▸ k1.2 h')
  have eV := i2 hni'
  rw [ei] at eV
  have hih : pt vi ∈ half := ⟨vi, hvi, rfl⟩
  have hkh : pt vk ∈ half := ⟨vk, hvk, rfl⟩
  obtain ⟨y, hy, ej⟩ := eV.subset hij
  have hQ := isClosed_past F ρ
  have hyh : y ∈ half := (sv_sub hQ hih hni' hy).1
  have hjC : pt (z j) ∈ C i := by rw [← ej, ← himg]; exact ⟨y, hyh, rfl⟩
  -- the times of the visits in the chart
  have hTC : ∀ {p : ℝ}, p ∈ I → X.run p ∈ C i → p ∈ Icc (X.firstIn (C i)) (X.lastIn (C i)) := fun {p} hp h' =>
    ⟨csInf_le ⟨0, fun _ h' => h'.1.1⟩ ⟨hp, h'⟩, le_csSup ⟨1, fun _ h' => h'.1.2⟩ ⟨hp, h'⟩⟩
  have vis : ∀ {p : ℝ} {y : Sph}, p ∈ I → y ∈ half → X.run p = f y → ∃ x ∈ I, R x p ∧ F.run x = y := fun {p y} hp hy hpy => by
    have h7 : f y ∈ C i := himg ▸ mem_image_of_mem f hy
    obtain ⟨x, hx, hxp⟩ := hR.right p (hTC hp (hpy ▸ h7))
    have h8 := (hR.run x p hxp).symm.trans hpy
    exact ⟨x, hx, hxp, hin (half_of_img hf hU (hF.subset ⟨x, hx, rfl⟩) (h8 ▸ h7)) hy h8⟩
  obtain ⟨xi, hxi, ri, fi⟩ := vis hp hih (hp'.trans ei.symm)
  obtain ⟨xk, hxk, rk, fk⟩ := vis hq hkh (hq'.trans ek.symm)
  obtain ⟨xj, hxj, rj, fj⟩ := vis hr hyh (hr'.trans ej.symm)
  have ord : ∀ {x s x' s'}, R x s → R x' s' → s ≤ s' → x ≤ x' := fun {x s x' s'} h1 h2 h3 => not_lt.1 fun h4 => absurd (hR' hφ' _ _ _ _ h2 h1 h4) (not_lt.2 h3)
  -- the block property
  have hcomp : IsComp (F.remaining half ρ) (Sv (Past F ρ) (pt vi)) := by
    have e3 : F.remaining half ρ = half \ Past F ρ := by
      show half \ (F.part 0 ρ).trace = _
      rw [trace_past F hρ]
    rw [e3, sv_half hQ hih hni']; exact ⟨pt vi, ⟨hih, hni'⟩, rfl⟩
  obtain ⟨⟨-, hcl, -⟩, -⟩ := hbl ρ hρ _ hcomp
  have mi : xi ∈ F.inRegion (Sv (Past F ρ) (pt vi)) := ⟨hxi, by rw [fi]; exact sv_self hQ hih hni'⟩
  have mj : xj ∈ F.inRegion (Sv (Past F ρ) (pt vi)) := ⟨hxj, by rw [fj]; exact hy⟩
  have mk : xk ∈ closure (F.inRegion (Sv (Past F ρ) (pt vi))) := by
    have mi' := hcl ▸ subset_closure mi
    have mj' := hcl ▸ subset_closure mj
    rw [hcl]
    rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨mi'.1.trans (ord ri rk h1), (ord rk rj h2).trans mj'.2⟩
    · exact ⟨mj'.1.trans (ord rj rk h1), (ord rk ri h2).trans mi'.2⟩
  obtain ⟨x, hx, hx'⟩ := mem_closure_iff.1 mk _ ((sv_open hQ hkh hnk').preimage (N17_2Window.continuous_run F))
    (show F.run xk ∈ _ by rw [fk]; exact sv_self hQ hkh hnk')
  rw [eV, ← ek, sv_eq hQ hih hni' hkh hnk' hx'.2 hx]
  exact mem_image_of_mem f (sv_self hQ hkh hnk')

end Brs

end IGBlueprint.Lib.N51_3Fin
