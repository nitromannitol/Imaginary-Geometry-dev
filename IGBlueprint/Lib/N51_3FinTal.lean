import IGBlueprint.Lib.N51_3FinInc
import IGBlueprint.Lib.N49_2FinPro

/-!
# Node 51.3: survivors in a chart

`chart_sv`: in the chart `f` of a cell the survivors of a curve are the images of the survivors in the half-plane. `exists_tail`: the clock of a part of
a curve which is the image of a curve. `proj_times`: the criterion `N49_2Fin.proj_of` with the times of the branch in `[0,1)`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal Classical

namespace IGBlueprint.Lib.N51_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N17_3Fin (Clocked clocked_fun)
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N49_1Fin (Ur Cr mem_chalf sv_cr)
open IGBlueprint.Lib.N49_2Fin (half_of_img chart_inv img_cc tipH branch_clock proj_of Ur_time)
open IGBlueprint.Lib.N36_2Fin (Past Sv sv_empty exists_cell isClosed_past)

local notation "I" => unitInterval

/-- For a point of the half-plane the survivor is its component. -/
theorem sv_half {Q : Set Sph} (hQ : IsClosed Q) {x : Sph} (hx : x ∈ half) (hn : x ∉ Q) : Sv Q x = connectedComponentIn (half \ Q) x := by
  have h1 := exists_cell hQ (subset_closure hx) hn
  obtain ⟨N, n1, n2, n3⟩ := h1.near
  exact h1.comp_eq (n3 ⟨n2, hx⟩)

/-- **The survivor in a chart.** -/
theorem chart_sv {f : SphereMap} {U : Region} (hf : Extended f half U) (hU : U ⊆ half) {Q A : Set Sph} (hQ : IsClosed Q) (hA : IsClosed A)
    (h : U ∩ Q = f '' (half ∩ A)) {v : ℂ} (hv : v ∈ H)
    (hS : ∀ S : Set Sph, IsPreconnected S → f (pt v) ∈ S → S ⊆ half \ Q → S ⊆ U) :
    (f (pt v) ∈ Q ↔ pt v ∈ A) ∧ (pt v ∉ A → Sv Q (f (pt v)) = f '' Sv A (pt v)) := by
  have hv' : pt v ∈ half := ⟨v, hv, rfl⟩
  have hfv : f (pt v) ∈ U := hf.1.2.2.1.mapsTo hv'
  have h0 : f (pt v) ∈ Q ↔ pt v ∈ A := by
    constructor
    · intro h1
      obtain ⟨y, hy, e⟩ := h.subset ⟨hfv, h1⟩
      rw [hf.1.2.2.1.injOn hv' hy.1 e.symm]; exact hy.2
    · intro h1; exact (h.symm.subset ⟨_, ⟨hv', h1⟩, rfl⟩).2
  refine ⟨h0, fun hs => ?_⟩
  have hn : f (pt v) ∉ Q := fun h1 => hs (h0.1 h1)
  rw [sv_half hA hv' hs, sv_half hQ (hU hfv) hn]
  obtain ⟨g, g1, g2⟩ := chart_inv hf hU
  have h2 : f '' (half \ A) = U \ Q := by
    rw [show half \ A = half \ (half ∩ A) by ext x; simp only [Set.mem_sdiff, mem_inter_iff]; tauto,
      (hf.1.2.2.1.injOn.image_sdiff_subset inter_subset_left), hf.1.2.2.1.image_eq, ← h]
    ext x; simp only [Set.mem_sdiff, mem_inter_iff]; tauto
  rw [img_cc (hf.1.2.2.2.1.mono sdiff_subset) (g1.mono (image_mono sdiff_subset)) (fun y hy => g2 y hy.1) ⟨hv', hs⟩, h2]
  have h1 : f (pt v) ∈ half \ Q := ⟨hU hfv, hn⟩
  apply Subset.antisymm
  · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn h1) fun x hx =>
      ⟨hS _ isPreconnected_connectedComponentIn (mem_connectedComponentIn h1) (connectedComponentIn_subset _ _) hx, (connectedComponentIn_subset _ _ hx).2⟩
  · exact connectedComponentIn_mono _ (sdiff_subset_sdiff_left hU)

/-- The part of `Y` between `l` and `r` is the image of `G`: `R x s` relates the times. -/
structure Tail (f : SphereMap) (U : Region) (Y G : Curve) (l r : ℝ) (R : ℝ → ℝ → Prop) : Prop where
  left : ∀ x ∈ I, ∃ s ∈ Icc l r, R x s
  right : ∀ s ∈ Icc l r, ∃ x ∈ I, R x s
  run : ∀ x s, R x s → Y.run s = f (G.run x)
  past : ∀ x s, R x s → U ∩ Past Y s = f '' (half ∩ Past G x)

theorem exists_tail {f : SphereMap} {U : Region} (hf : Extended f half U) (hU : U ⊆ half) {Y G : Curve} {l r : ℝ} (hl : 0 ≤ l) (hlr : l < r)
    (hr : r ≤ 1) (hG : G.trace ⊆ closure half) (h : Y.part l r = G.map f) (hb : ∀ s, 0 ≤ s → s < l → Y.run s ∉ U) {φ : ℝ → ℝ}
    (hφ : Clocked (G.map f) (f ∘ G.run) φ) : ∃ R, Tail f U Y G l r R ∧ (StrictMonoOn φ I → ∀ x s x' s', R x s → R x' s' → x < x' → s < s') := by
  have hd : 0 < r - l := sub_pos.2 hlr
  have hin : ∀ y ∈ I, l + (r - l) * y ∈ I := fun y hy => ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩
  obtain ⟨ψ, hψ⟩ := clocked_fun (q := fun y => Y.run (l + (r - l) * y)) ((N17_2Window.continuous_run Y).comp (by fun_prop)).continuousOn
  have hψ' : Clocked (G.map f) (fun y => Y.run (l + (r - l) * y)) ψ := h ▸ hψ
  set R : ℝ → ℝ → Prop := fun x s => x ∈ I ∧ ∃ y ∈ I, s = l + (r - l) * y ∧ φ x = ψ y with hR
  have rn : ∀ x s, R x s → Y.run s = f (G.run x) := by
    rintro x _ ⟨hx, y, hy, rfl, e⟩
    have h1 := hψ'.run y hy
    rw [← h1, ← e, hφ.run x hx]; rfl
  have ri : ∀ s ∈ Icc l r, ∃ x ∈ I, R x s := fun s hs => by
    have hy : (s - l) / (r - l) ∈ I := ⟨div_nonneg (by linarith [hs.1]) hd.le, (div_le_one hd).2 (by linarith [hs.2])⟩
    obtain ⟨x, hx, e⟩ := hφ.surj (hψ'.maps hy)
    exact ⟨x, hx, hx, _, hy, by rw [mul_div_cancel₀ _ hd.ne']; ring, e⟩
  refine ⟨R, ⟨fun x hx => ?_, ri, rn, fun x s hxs => Subset.antisymm ?_ ?_⟩, ?_⟩
  · obtain ⟨y, hy, e⟩ := hψ'.surj (hφ.maps hx)
    exact ⟨_, ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩, hx, y, hy, rfl, e.symm⟩
  · obtain ⟨hx, y, hy, rfl, e⟩ := hxs
    rintro _ ⟨hyU, s, hs, rfl⟩
    have hls : l ≤ s := not_lt.1 fun h' => hb s hs.1 h' hyU
    obtain ⟨x', hx', hR'⟩ := ri s ⟨hls, hs.2.trans (by nlinarith [hy.2])⟩
    have h2 := rn _ _ hR'
    rw [h2] at hyU ⊢
    have hh := half_of_img hf hU (hG ⟨x', hx', rfl⟩) hyU
    rcases le_total x' x with h1 | h1
    · exact ⟨_, ⟨hh, x', ⟨hx'.1, h1⟩, rfl⟩, rfl⟩
    · -- then the point is the point at `x`
      obtain ⟨-, y', hy', rfl, e'⟩ := hR'
      have h3 : y' ≤ y := by have := hs.2; nlinarith
      have h4 : φ x' = φ x := le_antisymm (e'.trans_le ((hψ'.mono hy' hy h3).trans e.symm.le)) (hφ.mono hx hx' h1)
      have h5 : f (G.run x') = f (G.run x) := by
        have h6 := hφ.run x' hx'
        rw [h4, hφ.run x hx] at h6; exact h6.symm
      rw [h5] at hyU ⊢
      exact ⟨_, ⟨half_of_img hf hU (hG ⟨x, hx, rfl⟩) hyU, x, ⟨hx.1, le_rfl⟩, rfl⟩, rfl⟩
  · obtain ⟨hx, y, hy, rfl, e⟩ := hxs
    rintro _ ⟨_, ⟨hh, x', hx', rfl⟩, rfl⟩
    have hxI : x' ∈ I := ⟨hx'.1, hx'.2.trans hx.2⟩
    refine ⟨hf.1.2.2.1.mapsTo hh, ?_⟩
    obtain ⟨y', hy', e'⟩ := hψ'.surj (hφ.maps hxI)
    have h2 := rn x' _ ⟨hxI, y', hy', rfl, e'.symm⟩
    rcases le_total y' y with h1 | h1
    · exact ⟨_, ⟨(hin y' hy').1, by nlinarith⟩, h2⟩
    · have h3 : ψ y' = ψ y := le_antisymm (e'.trans_le ((hφ.mono hxI hx hx'.2).trans e.le)) (hψ'.mono hy hy' h1)
      have h4 := hψ'.run y' hy'
      rw [h3, hψ'.run y hy] at h4
      exact ⟨_, ⟨(hin y hy).1, le_rfl⟩, h4.trans h2⟩
  · rintro hs x _ x' _ ⟨hx, y, hy, rfl, e⟩ ⟨hx', y', hy', rfl, e'⟩ hlt
    have h1 : ψ y < ψ y' := by rw [← e, ← e']; exact hs hx hx' hlt
    have h2 : y < y' := not_le.1 fun h3 => absurd (hψ'.mono hy' hy h3) (not_le.2 h1)
    nlinarith

/-- **The criterion for the projection**, with the times of the branch. -/
theorem proj_times {q : ℂ} {r : Radial} (h : Whole r) (hq : q ∈ H) {b G : Curve} (hb : b = r.path.map (diskToHalf q)) (h0 : G.start = pt 0)
    (ht : G.trace = closure half)
    (S1 : ∀ s ∈ I, pt q ∉ Past G s → ∃ σ ∈ Ico (0:ℝ) 1, Sv (Past G s) (pt q) = Sv (Past b σ) (pt q))
    (S2 : ∀ σ ∈ Ico (0:ℝ) 1, ∃ s ∈ I, pt q ∉ Past G s ∧ Sv (Past G s) (pt q) = Sv (Past b σ) (pt q))
    (S3 : ∀ s ∈ I, pt q ∉ Past G s → (∀ s₁ ∈ I, ∀ s₂ ∈ I, s₁ < s → s < s₂ → pt q ∉ Past G s₂ → Sv (Past G s₁) (pt q) ≠ Sv (Past G s₂) (pt q)) →
      ∃ σ ∈ Ico (0:ℝ) 1, Sv (Past G s) (pt q) = Sv (Past b σ) (pt q) ∧ G.run s = b.run σ) : G.projectsTo half (pt q) b := by
  subst hb
  obtain ⟨Φ, -, ΦI, Φr, ΦP, Φs, -⟩ := branch_clock h hq
  have e : ∀ t, Sv (Past (r.path.map (diskToHalf q)) (Φ t)) (pt q) = Ur q r t := fun t => by rw [ΦP]; exact (sv_cr h hq t).2.1
  refine proj_of h hq h0 ht (fun s hs hn => ?_) (fun t => ?_) fun s hs t hn h1 h2 => ?_
  · obtain ⟨σ, hσ, h1⟩ := S1 s hs hn
    obtain ⟨t, rfl⟩ := Φs σ hσ
    exact ⟨t, h1.trans (e t)⟩
  · obtain ⟨s, hs, h1, h2⟩ := S2 (Φ t) (ΦI t)
    exact ⟨s, hs, h1, h2.trans (e t)⟩
  · obtain ⟨σ, hσ, h3, h4⟩ := S3 s hs hn h2
    obtain ⟨t', rfl⟩ := Φs σ hσ
    have h5 : t = t' := Ur_time h hq (h1.symm.trans (h3.trans (e t')))
    rw [h4, h5, Φr]

/-- The target of a radial branch is visited only at the end. -/
theorem branch_free {q : ℂ} {r : Radial} (h : Whole r) (hq : q ∈ H) {σ : ℝ} (hσ : σ ∈ Ico (0:ℝ) 1) :
    pt q ∉ Past (r.path.map (diskToHalf q)) σ ∧ (r.path.map (diskToHalf q)).run 1 = pt q := by
  obtain ⟨Φ, -, ΦI, Φr, ΦP, Φs, h1⟩ := branch_clock h hq
  obtain ⟨t, rfl⟩ := Φs σ hσ
  exact ⟨by rw [ΦP]; exact N49_2Fin.off_cr h hq t, h1⟩

end IGBlueprint.Lib.N51_3Fin
