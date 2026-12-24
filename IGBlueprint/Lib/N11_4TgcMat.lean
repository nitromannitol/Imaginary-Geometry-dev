import IGBlueprint.Lib.N11_4TgcKey

/-! # Two chords with the same key: their flanks match in order near the first end (node 11.4) -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tgc
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg IGBlueprint.Lib.N11_4Tfa
  IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Tgm IGBlueprint.Lib.N11_4Tgf

local notation "I" => unitInterval

variable {J J₀ J₁ : Junction} {t : Side} {D : ℝ} {c c' : Curve}

/-- Two increasing changes of clock, one after the other. -/
theorem glue {φ χ : ℝ → ℝ} {q q' : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) (m1 : StrictMonoOn φ (Icc 0 q)) (e1 : φ '' Icc 0 q = Icc 0 q')
    (m2 : StrictMonoOn χ (Icc q 1)) (e2 : χ '' Icc q 1 = Icc q' 1) :
    ∃ ψ : ℝ → ℝ, StrictMonoOn ψ I ∧ ψ '' I = I ∧ (∀ u ∈ Icc 0 q, ψ u = φ u) ∧ ∀ u ∈ Icc q 1, ψ u = χ u ∧ q' ≤ ψ u := by
  obtain ⟨a1, a2⟩ := N11_4Rdp.ends_of hq m1 e1
  obtain ⟨b1, b2⟩ := N11_4Rdp.ends_of hq1 m2 e2
  have hq' : 0 ≤ q' := a1 ▸ a2 ▸ m1.monotoneOn ⟨le_rfl, hq⟩ ⟨hq, le_rfl⟩ hq
  have hq1' : q' ≤ 1 := b1 ▸ b2 ▸ m2.monotoneOn ⟨le_rfl, hq1⟩ ⟨hq1, le_rfl⟩ hq1
  set ψ : ℝ → ℝ := fun u => if u ≤ q then φ u else χ u with hψ
  have lo : ∀ u, u ≤ q → ψ u = φ u := fun u hu => ite_eq_left hu
  have hi : ∀ u, q ≤ u → ψ u = χ u := fun u hu => by
    rcases hu.eq_or_lt with rfl | hu
    · rw [lo _ le_rfl, a2, b1]
    · exact ite_eq_right (not_le.2 hu)
  have ge : ∀ u ∈ Icc q 1, q' ≤ ψ u := fun u hu => by rw [hi u hu.1]; exact (e2 ▸ mem_image_of_mem χ hu : χ u ∈ Icc q' 1).1
  have le : ∀ u ∈ Icc 0 q, ψ u ≤ q' := fun u hu => by rw [lo u hu.2]; exact (e1 ▸ mem_image_of_mem φ hu : φ u ∈ Icc 0 q').2
  refine ⟨ψ, fun u hu v hv huv => ?_, Subset.antisymm ?_ fun v hv => ?_, fun u hu => lo u hu.2, fun u hu => ⟨hi u hu.1, ge u hu⟩⟩
  · rcases le_total v q with h | h
    · rw [lo u (huv.le.trans h), lo v h]; exact m1 ⟨hu.1, huv.le.trans h⟩ ⟨hv.1, h⟩ huv
    · rcases le_or_gt q u with h' | h'
      · rw [hi u h', hi v h]; exact m2 ⟨h', hu.2⟩ ⟨h, hv.2⟩ huv
      · calc ψ u < q' := by rw [lo u h'.le, ← a2]; exact m1 ⟨hu.1, h'.le⟩ ⟨hq, le_rfl⟩ h'
          _ ≤ ψ v := ge v ⟨h, hv.2⟩
  · rintro _ ⟨u, hu, rfl⟩
    rcases le_total u q with h | h
    · rw [lo u h]
      have : φ u ∈ Icc 0 q' := e1 ▸ mem_image_of_mem φ ⟨hu.1, h⟩
      exact ⟨this.1, this.2.trans hq1'⟩
    · rw [hi u h]
      have : χ u ∈ Icc q' 1 := e2 ▸ mem_image_of_mem χ ⟨h, hu.2⟩
      exact ⟨hq'.trans this.1, this.2⟩
  · rcases le_total v q' with h | h
    · obtain ⟨u, hu, e⟩ : v ∈ φ '' Icc 0 q := e1 ▸ ⟨hv.1, h⟩
      exact ⟨u, ⟨hu.1, hu.2.trans hq1⟩, by rw [lo u hu.2]; exact e⟩
    · obtain ⟨u, hu, e⟩ : v ∈ χ '' Icc q 1 := e2 ▸ ⟨h, hv.2⟩
      exact ⟨u, ⟨hq.trans hu.1, hu.2⟩, by rw [hi u hu.1]; exact e⟩

/-- The affine change of clock. -/
theorem affine {q q' : ℝ} (h : q < 1) (h' : q' < 1) : ∃ χ : ℝ → ℝ, StrictMonoOn χ (Icc q 1) ∧ χ '' Icc q 1 = Icc q' 1 := by
  have h0 : 0 < 1 - q := sub_pos.2 h
  have h1 : 0 < 1 - q' := sub_pos.2 h'
  have k : 0 < (1 - q') / (1 - q) := div_pos h1 h0
  have k1 : (1 - q') / (1 - q) * (1 - q) = 1 - q' := div_mul_cancel₀ _ h0.ne'
  set m := (1 - q') / (1 - q) with hm
  refine ⟨fun u => q' + m * (u - q), fun u _ v _ huv => by show q' + m * (u - q) < q' + m * (v - q); nlinarith, ?_⟩
  ext v
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  · intro hv
    refine ⟨q + (v - q') / m, ⟨by have := div_nonneg (sub_nonneg.2 hv.1) k.le; linarith, ?_⟩, ?_⟩
    · have : (v - q') / m ≤ 1 - q := (div_le_iff₀ k).2 (by nlinarith [hv.2])
      linarith
    · show q' + m * (q + (v - q') / m - q) = v
      field_simp; ring

/-- Matching on the clock from an end. -/
theorem ordered_dir (J : Junction) {Z : Region} {ψ : ℝ → ℝ} (m : StrictMonoOn ψ I) (e : ψ '' I = I)
    (h : ∀ u ∈ I, c.run (N11_4Tfa.dir J u) ∈ Z ∨ c'.run (N11_4Tfa.dir J (ψ u)) ∈ Z → c.run (N11_4Tfa.dir J u) = c'.run (N11_4Tfa.dir J (ψ u))) :
    OrderedMatch Z c c' := by
  have fl : ∀ {u : ℝ}, u ∈ I → 1 - u ∈ I := fun hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩
  refine N11_4Rdp.Mat.ordered ?_
  unfold N11_4Tfa.dir at h
  by_cases hJ : J.e = .bottom
  · simp only [hJ, ite_true] at h
    exact ⟨ψ, m, e, h⟩
  · simp only [hJ, ite_false] at h
    refine ⟨fun u => 1 - ψ (1 - u), fun u hu v hv huv => ?_, ?_, fun u hu k => ?_⟩
    · have := m (fl hv) (fl hu) (by linarith)
      show 1 - ψ (1 - u) < 1 - ψ (1 - v); linarith
    · refine Subset.antisymm ?_ fun v hv => ?_
      · rintro _ ⟨u, hu, rfl⟩
        exact fl (e ▸ mem_image_of_mem ψ (fl hu))
      · obtain ⟨u, hu, k⟩ : 1 - v ∈ ψ '' I := e.symm ▸ fl hv
        exact ⟨1 - u, fl hu, by show 1 - ψ (1 - (1 - u)) = v; rw [sub_sub_cancel, k, sub_sub_cancel]⟩
    · have := h (1 - u) (fl hu)
      rw [sub_sub_cancel] at this
      exact this k

variable {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ} {x y : MidChord}

/-- **The flanks of two chords with the same key match in order near the first end.** -/
theorem match_key (E : MidChord.Ends J₀ J₁) (ox : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) (oy : y.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) (hx : HalfFlanks x) (hy : HalfFlanks y)
    (e : x.key J₀ J₁ .redraw = y.key J₀ J₁ .redraw) (t : Side) : OrderedMatch (J₀.e.near (J₀.deep x.D₀ - 6 * J₀.L)) (x.c t) (y.c t) := by
  obtain ⟨k0, -, -, k3⟩ := key_parts e
  obtain ⟨s, α, τ, r, l, -⟩ := exists_times E ox hx t
  obtain ⟨s', α', τ', r', l', -⟩ := exists_times E oy hy t
  rw [← k0] at l'
  have one : ∀ {c : Curve} {s α τ : ℝ}, halfChord c → Low J₀ t x.D₀ c s α τ → τ < 1 := fun hc l => l.τ1.lt_of_ne fun k => by
    have h1 := l.top'
    rw [k, (path_ends hc).2] at h1
    exact ((mem_level J₀).1 h1).1 rfl
  obtain ⟨φ, C, P, -, -⟩ := clocks (hx t).2 (hy t).2 l l' (k3 t)
  obtain ⟨χ, m2, e2⟩ := affine (one (hx t).1 l) (one (hy t).1 l')
  obtain ⟨ψ, m, im, lo, hi⟩ := glue l.τ0.le l.τ1 C.mono (Subset.antisymm C.maps.image_subset C.surj) m2 e2
  refine ordered_dir J₀ m im fun u hu h => ?_
  rcases le_total u τ with k | k
  · rw [lo u ⟨hu.1, k⟩, ← up_path J₀ x.D₀ (y.c t), ← up_path J₀ x.D₀ (x.c t), P u ⟨hu.1, k⟩]
  · exfalso
    rcases h with h | h
    · exact l.late u ⟨l.ατ.le.trans k, hu.2⟩ ((lev_run J₀ x.D₀ 6 (x.c t) u).2 h)
    · have h1 : ψ u ∈ I := im ▸ mem_image_of_mem ψ hu
      exact l'.late (ψ u) ⟨l'.ατ.le.trans (hi u ⟨k, hu.2⟩).2, h1.2⟩ ((lev_run J₀ x.D₀ 6 (y.c t) (ψ u)).2 h)

end IGBlueprint.Lib.N11_4Tgc
