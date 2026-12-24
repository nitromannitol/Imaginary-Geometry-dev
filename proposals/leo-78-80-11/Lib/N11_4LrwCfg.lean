import IGBlueprint.Lib.N11_4GeoKeep
import IGBlueprint.Lib.N13_3FinGeo

/-!
# Node 11.4, the short curve at a label: a realized triple, with the order of its chords

`config_ordered`: `N11_4Geo.config`, and the two walks are shields of the middle, on their sides.  The proof is that of `config`, with `N13_3Fin.gp_region`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N11_4Lrw
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4GeoA IGBlueprint.Lib.N11_4Geo

theorem config_ordered {p : Profile} {e : End} {L ρ : ℝ} {T : BandTests} {d : Data} {i h j a b}
    (hT : T.valid p e 40 L (fun i => gates i * L)) (hL : 0 < L) (hρ0 : 0 < ρ)
    (hρ1 : ρ ≤ 1 / 16) (hρ2 : ρ ≤ T.margin / 16)
    (hnar : ∀ i c, (d.mid i).longer.follows c → (d.mid i).broad.follows c)
    (hf : d.Realized p e L T i h j a b) :
    ∃ (D : ℝ) (u v : Curve) (c : Side → Curve),
      (Middle u ∧ ∀ s, N9_3Fin.Shield s u (c s)) ∧
      (0 ≤ (a : ℝ) * L ∧ (a : ℝ) * L ≤ ((max a b : ℕ) : ℝ) * L ∧
        0 ≤ (b : ℝ) * L ∧ (b : ℝ) * L ≤ ((max a b : ℕ) : ℝ) * L ∧
        ((max a b : ℕ) : ℝ) * L ≤ L) ∧
      (Uses (d.mid i) e (moveHeight (e.sign * (D + a * L)) u) ∧
        (d.mid i).uses e true (moveHeight (e.sign * (D + a * L)) u)) ∧
      (Uses (d.mid j) e (moveHeight (e.sign * (D + b * L)) v) ∧
        (d.mid j).uses e true (moveHeight (e.sign * (D + b * L)) v)) ∧
      (∀ s, e.wallValue (p.wall s) ≠ 0 →
        Uses (d.edge h s) e (moveHeight (e.sign * (D + (max a b : ℕ) * L)) (c s))) ∧
      (halfChord u ∧ u.Simple ∧ ∀ s, halfChord (c s) ∧ (c s).Simple) ∧
      (∀ s, ∀ q ∈ u.trace, q ∈ (c s).trace → q = pt 0 ∨ q = pole) ∧
      (∀ s s', s ≠ s' → ∀ q ∈ (c s).trace, q ∈ (c s').trace → q = pt 0 ∨ q = pole) ∧
      (∀ s, Lib.N11_4GeoA.Setting ρ (30 * L) (e.sign * (D + a * L)) (40 * L) T.margin u (c s)) ∧
      (∀ s, Lib.N11_4GeoA.Setting ρ (30 * L) (e.sign * (D + b * L)) (40 * L) T.margin v (c s)) ∧
      ∀ s s', s ≠ s' →
        Lib.N11_4GeoA.Setting ρ (30 * L) (e.sign * (D + a * L)) (40 * L) T.margin (c s) (c s') := by
  have hμ : 0 < T.margin := hT.1
  obtain ⟨ha, hb, -, D, u, w, v, hw', hu, hv, -, g1, g2, f1, f2, f3⟩ := hf
  have cast1 : ∀ n : ℕ, n ≤ 1 → 0 ≤ (n : ℝ) * L ∧ (n : ℝ) * L ≤ L := by
    intro n hn
    have : (n : ℝ) ≤ 1 := by exact_mod_cast hn
    exact ⟨mul_nonneg (Nat.cast_nonneg _) hL.le, mul_le_of_le_one_left hL.le this⟩
  have mono : ∀ n m : ℕ, n ≤ m → (n : ℝ) * L ≤ (m : ℝ) * L := fun n m h =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast h) hL.le
  have hmax : max (D + (a : ℝ) * L) (D + (b : ℝ) * L) = D + ((max a b : ℕ) : ℝ) * L := by
    rw [max_add_add_left, Nat.cast_max, max_mul_of_nonneg _ _ hL.le]
  have hw1 := hw'
  obtain ⟨⟨s1, s2, s3, s4, -⟩, -⟩ := hw1
  have hc : ∀ s, halfChord (walkArc w s false) ∧ (walkArc w s false).Simple := by
    intro s
    cases s
    · exact ⟨s1, s3⟩
    · exact ⟨s2, s4⟩
  have mid : ∀ (i : Fin d.m) (x : ℝ) (u : Curve), halfChord u → u.Simple →
      (d.mid i).fits e x true u → Uses (d.mid i) e (moveHeight (e.sign * x) u) ∧
        (d.mid i).uses e true (moveHeight (e.sign * x) u) := by
    intro i x u h1 h2 h3
    obtain ⟨m1, m2⟩ := moved_chord (e.sign * x) h1 h2
    exact ⟨⟨m1, m2, h3.1, h3.2.1, hnar i _ h3.2.2⟩, h3⟩
  have G1 := Lib.N11_4GeoA.far_of_good hT hu.1.1 hv.1.1 s1 s2 g1
  have G2 := Lib.N11_4GeoA.far_of_good hT hu.1.1 hv.1.1 s1 s2 g2
  have set : ∀ (h : ℝ) (c c' : Curve), halfChord c → halfChord c' →
      Lib.N11_4GeoA.Far T.margin h (40 * L) c c' →
      Lib.N11_4GeoA.Setting ρ (30 * L) h (40 * L) T.margin c c' :=
    fun h c c' h1 h2 h3 => ⟨hρ0.le, hρ1, hρ2, hμ, h3, h1.2.2, h2.2.2⟩
  have hgp := N13_3Fin.gp_region hw'.1 hu.1 hu.2
  have hsh : ∀ s, N9_3Fin.Shield s u (walkArc w s false) := by
    intro s
    cases s
    · exact hgp.1.2
    · exact hgp.2.2
  refine ⟨D, u, v, fun s => walkArc w s false, ⟨hu.1, hsh⟩,
    ⟨(cast1 a ha).1, mono _ _ (le_max_left _ _), (cast1 b hb).1, mono _ _ (le_max_right _ _),
      (cast1 _ (max_le ha hb)).2⟩,
    mid i _ u hu.1.1 hu.1.2.1 f1, mid j _ v hv.1.1 hv.1.2.1 f2, fun s hs => ?_,
    ⟨hu.1.1, hu.1.2.1, hc⟩, fun s => central_meet hw' hu s,
    fun s s' hss => walk_meet hw' hss, fun s => ?_, fun s => ?_, fun s s' hss => ?_⟩
  · have f := f3 s hs
    rw [hmax] at f
    obtain ⟨m1, m2⟩ := moved_chord (e.sign * (D + (max a b : ℕ) * L)) (hc s).1 (hc s).2
    exact ⟨m1, m2, f⟩
  · refine set _ _ _ hu.1.1 (hc s).1 ?_
    cases s
    · exact G1.1
    · exact G1.2.1
  · refine set _ _ _ hv.1.1 (hc s).1 ?_
    cases s
    · exact G2.2.2.1
    · exact G2.2.2.2.1
  · refine set _ _ _ (hc s).1 (hc s').1 ?_
    cases s <;> cases s'
    · exact absurd rfl hss
    · exact G1.2.2.2.2
    · exact G1.2.2.2.2.symm
    · exact absurd rfl hss

end IGBlueprint.Lib.N11_4Lrw
