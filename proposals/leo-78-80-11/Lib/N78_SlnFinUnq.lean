import IGBlueprint.Lib.N78_SlnFinCht
import IGBlueprint.Lib.N17_2Glue

/-!
# Node 78.1, `SecondFromStub`: the data fix the second path

`rel_unique`: two second paths which belong to the same data are equal. The charts are equal (`chart_eq`), so the pieces in the faces are equal;
the clocks of the right walls give the order of the faces, and paths with equal pieces in the same order at dense times are equal
(`N17_2Glue.fd_le_of_pieces`). `exists_map`: so the second path is a Borel function of the data.
-/

set_option autoImplicit false
noncomputable section

attribute [-instance] IGBlueprint.curveTopology

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N78_SlnFin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N50_2Fin (Khf)

local notation "I" => unitInterval

/-- The pieces: the outer part and the faces. -/
def ix (S : Curve) : Set ℕ := {n | n = 0 ∨ ∃ m, Fc S m ∧ n = m + 1}
def lo (c : Cds) : ℕ → ℝ
  | 0 => c.2.2
  | m + 1 => (c.1 m).2.2.1
def hi (c : Cds) : ℕ → ℝ
  | 0 => 1
  | m + 1 => (c.1 m).2.2.2

theorem push_map (f : C(Khf, Sph)) (r : C(I, Khf)) :
    Curve.ofRaw (push f r) = (Curve.ofRaw (push incl r)).map (sm f) := by
  rw [N17_2Chart.map_ofRaw (K := closure half) isClosed_closure.isCompact (fun u => (r u).2) (sm_cont f)]
  congr 1
  exact ContinuousMap.ext fun u => (sm_eq f (r u)).symm

variable {c c' : Cds} {d : Dat} {B B' : Curve}

theorem Rel.data (h : Rel c d B) : N17_2Glue.Data (ix d.1.1) (lo c) (hi c) := by
  refine ⟨?_, ?_, fun a b ha hab hb => ?_⟩
  · rintro _ (rfl | ⟨m, hm, rfl⟩)
    · exact ⟨h.s0, h.s1, le_rfl⟩
    · have k := h.cell m hm
      exact ⟨k.u0, k.uv, k.vσ.trans h.s1.le⟩
  · rintro _ (rfl | ⟨m, hm, rfl⟩) _ (rfl | ⟨j, hj, rfl⟩) hne
    · exact absurd rfl hne
    · exact Or.inr (h.cell j hj).vσ
    · exact Or.inl (h.cell m hm).vσ
    · rcases h.pair m j hm hj (fun e => hne (by rw [e])) with k | k
      · exact Or.inl k.2
      · exact Or.inr k.2
  · by_cases hs : c.2.2 < b
    · refine ⟨0, Or.inl rfl, (max a c.2.2 + b) / 2, ?_⟩
      have h1 : max a c.2.2 < b := max_lt hab hs
      have h2 := le_max_left a c.2.2
      have h3 := le_max_right a c.2.2
      exact ⟨⟨by linarith, by linarith⟩, ⟨show c.2.2 < _ by linarith, show _ < (1 : ℝ) by linarith⟩⟩
    · obtain ⟨q, h1, h2⟩ := exists_rat_btwn hab
      obtain ⟨q', h3, h4⟩ := exists_rat_btwn h2
      obtain ⟨m, hm, h5, h6⟩ := h.dens q q' (ha.trans h1.le) h3 (h4.le.trans (not_lt.1 hs))
      have k := (h.cell m hm).uv
      have h7 : max (q : ℝ) (c.1 m).2.2.1 < min (q' : ℝ) (c.1 m).2.2.2 := max_lt (lt_min h3 h5) (lt_min h6 k)
      obtain ⟨x, h8, h9⟩ := exists_between h7
      exact ⟨m + 1, Or.inr ⟨m, hm, rfl⟩, x, ⟨h1.trans ((le_max_left _ _).trans_lt h8), (h9.trans_le (min_le_left _ _)).trans h4⟩,
        ⟨(le_max_right _ _).trans_lt h8, h9.trans_le (min_le_right _ _)⟩⟩

theorem Rel.order (h : Rel c d B) {m j : ℕ} (hm : Fc d.1.1 m) (hj : Fc d.1.1 j) (hne : m ≠ j) :
    (c.1 m).2.2.2 ≤ (c.1 j).2.2.1 ↔ ∀ x y : ℝ, (c.1 m).1.2.2.1 x ≤ (c.1 j).1.2.2.1 y := by
  have k := h.cell m hm
  have l := h.cell j hj
  rcases h.pair m j hm hj hne with e | e
  · exact ⟨fun _ => e.1, fun _ => e.2⟩
  · constructor
    · intro h1; linarith [e.2, k.uv, l.uv]
    · intro h1
      exact absurd (((e.1 0 (-1)).trans_lt (k.chart.mP (by norm_num : (-1 : ℝ) < 0))).trans_le (h1 0 0)) (lt_irrefl _)

/-- **The data fix the second path.** -/
theorem rel_unique (h : Rel c d B) (h' : Rel c' d B') : B = B' := by
  have hch : ∀ m, Fc d.1.1 m → (c.1 m).1.1 = (c'.1 m).1.1 ∧ (c.1 m).1.2.2.1 = (c'.1 m).1.2.2.1 := fun m hm =>
    chart_eq (h.cell m hm).once (h.cell m hm).chart (h'.cell m hm).chart
  have h0 : B.fd B' ≤ 0 := by
    refine N17_2Glue.fd_le_of_pieces h.data h'.data ?_ ?_
    · rintro _ (rfl | ⟨m, hm, rfl⟩) _ (rfl | ⟨j, hj, rfl⟩) hne
      · exact absurd rfl hne
      · have k := h.cell j hj
        have k' := h'.cell j hj
        have e1 : ¬ (1 : ℝ) ≤ (c.1 j).2.2.1 := by linarith [k.uv, k.vσ, h.s1]
        have e2 : ¬ (1 : ℝ) ≤ (c'.1 j).2.2.1 := by linarith [k'.uv, k'.vσ, h'.s1]
        exact ⟨fun e => absurd e e1, fun e => absurd e e2⟩
      · exact ⟨fun _ => (h'.cell m hm).vσ, fun _ => (h.cell m hm).vσ⟩
      · have hmj : m ≠ j := fun e => hne (by rw [e])
        show (c.1 m).2.2.2 ≤ (c.1 j).2.2.1 ↔ (c'.1 m).2.2.2 ≤ (c'.1 j).2.2.1
        rw [h.order hm hj hmj, h'.order hm hj hmj, (hch m hm).2, (hch j hj).2]
    · have eq0 : ∀ {x y : Curve}, x = y → x.fd y ≤ 0 := fun {x y} e => by rw [e]; exact (dist_self y).le
      rintro _ (rfl | ⟨m, hm, rfl⟩)
      · exact eq0 (h.out.trans h'.out.symm)
      · refine eq0 ?_
        show B.part (c.1 m).2.2.1 (c.1 m).2.2.2 = B'.part (c'.1 m).2.2.1 (c'.1 m).2.2.2
        rw [← (h.cell m hm).part, ← (h'.cell m hm).part, push_map (c.1 m).1.1 (c.1 m).2.1, push_map (c'.1 m).1.1 (c'.1 m).2.1,
          (h.cell m hm).chord, (h'.cell m hm).chord, (hch m hm).1]
  exact dist_le_zero.1 h0

instance sb1 : StandardBorelSpace C(Khf, Sph) := inferInstance
instance sb2 : StandardBorelSpace C(IGBlueprint.Lib.N29_8Plane.Hs, ℂ) := inferInstance
instance sb3 : StandardBorelSpace C(ℝ, I) := inferInstance
instance sb4 : StandardBorelSpace C(I, Khf) := inferInstance
instance sb5 : StandardBorelSpace Cht := inferInstance
instance sb6 : StandardBorelSpace Cell := inferInstance
instance sb7 : StandardBorelSpace (ℕ → Cell) := inferInstance
instance sb8 : StandardBorelSpace (ℕ → ℕ → I) := inferInstance
instance sb9 : StandardBorelSpace Cds := inferInstance
instance sbC : StandardBorelSpace Curve := inferInstance
instance sbD : StandardBorelSpace Dat := inferInstance

/-- **The second path is a Borel function of the data.** -/
theorem exists_map : ∃ f : Dat → Curve, Measurable f ∧ ∀ c d B, Rel c d B → B = f d := by
  obtain ⟨f, hf, h⟩ := exists_factor (X := (Cds × Dat) × Curve) (g := fun y => y.1.2) (by fun_prop) (f := fun y => y.2) (by fun_prop) meas_rel
    (fun x hx x' hx' e => by
      have h1 : Rel x.1.1 x.1.2 x.2 := hx
      have h2 : Rel x'.1.1 x'.1.2 x'.2 := hx'
      have e : x.1.2 = x'.1.2 := e
      rw [e] at h1
      exact rel_unique h1 h2)
  exact ⟨f, hf, fun c d B hr => h ((c, d), B) hr⟩

end IGBlueprint.Lib.N78_SlnFin
